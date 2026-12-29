import argparse
import asyncio
import base64
import calendar
from collections import deque
import inspect
import io
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

import edge_tts
import feedparser
import requests
import trafilatura
from groq import Groq
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont, ImageOps

BASE_DIR = Path(__file__).resolve().parent
VIDEOS_IA_DIR = BASE_DIR / "videos_ia"
HISTORY_PATH = BASE_DIR / "data" / "history.json"
OUTPUT_DIR = BASE_DIR / "output"
TEMP_DIR = OUTPUT_DIR / "temp"
GREENSCREEN_DIR = OUTPUT_DIR / "poulpy_fond_vert"
PENDING_POST_PATH = OUTPUT_DIR / "pending_post.json"

VOICE_NAME = os.getenv("POULPY_VOICE", "fr-FR-RemyMultilingualNeural")
VOICE_RATE = os.getenv("POULPY_VOICE_RATE", "+6%")
VOICE_PITCH = os.getenv("POULPY_VOICE_PITCH", "+0Hz")

# Durée minimale ciblée à 66.5s pour rester au-dessus de 1 min 05 s (65s)
MIN_VIDEO_DURATION_SEC = float(os.getenv("MIN_VIDEO_DURATION_SEC", "66.5"))
COVER_INTRO_SEC = 0.12  # 4 frames à 30 fps en début de vidéo (0 ms) pour la miniature

RSS_FEEDS = [
    ("Google News 1h", "https://news.google.com/rss/search?q=when:1h&hl=fr&gl=FR&ceid=FR:fr"),
    ("Franceinfo", "https://www.francetvinfo.fr/titres.rss"),
    ("20 Minutes", "https://www.20minutes.fr/feeds/rss-une.xml"),
    ("BFMTV", "https://www.bfmtv.com/rss/news-24-7/"),
    ("Numerama", "https://www.numerama.com/feed/"),
]

THEME_PALETTES = {
    "red_fire": ((210, 35, 25), (90, 10, 10)),
    "emerald_green": ((25, 165, 95), (10, 60, 35)),
    "neon_purple": ((145, 40, 220), (45, 10, 85)),
    "steel_blue": ((25, 115, 210), (10, 35, 80)),
}

# Tables de correspondance C (Pillow) pré-calculées pour le détourage vidéo fond vert / bleu
LUT_INV_CORE = [0 if i >= 250 else 255 for i in range(256)]
LUT_FG_INT = [255 if i <= 6 else 0 for i in range(256)]
LUT_NEAR_MSK = [255 if i > 6 else 0 for i in range(256)]
LUT_SOFT_CAP = [min(255, i + 18) for i in range(256)]
LUT_DOM_75 = [255 if i >= 75 else 0 for i in range(256)]
LUT_DOM_115 = [255 if i >= 115 else 0 for i in range(256)]


def get_asset_subdir(subdir_name: str, patterns: tuple[str, ...]) -> Path:
    """Cherche dans assets/<nom> ET asset/<nom> pour tolérer les deux orthographes."""
    candidates = [BASE_DIR / "assets" / subdir_name, BASE_DIR / "asset" / subdir_name]
    for folder in candidates:
        if folder.exists():
            for pat in patterns:
                if any(folder.glob(pat)):
                    return folder
    for folder in candidates:
        if folder.exists():
            return folder
    return candidates[0]


def load_history() -> list:
    if HISTORY_PATH.exists():
        try:
            return json.loads(HISTORY_PATH.read_text(encoding="utf-8"))
        except Exception:
            return []
    return []


def save_history(history: list, item: dict) -> None:
    HISTORY_PATH.parent.mkdir(parents=True, exist_ok=True)
    history.append(item)
    HISTORY_PATH.write_text(
        json.dumps(history[-60:], ensure_ascii=False, indent=2),
        encoding="utf-8",
    )


def cleanup_old_transit_videos(max_age_hours: int = 48) -> None:
    VIDEOS_IA_DIR.mkdir(parents=True, exist_ok=True)
    cutoff = time.time() - (max_age_hours * 3600)
    for path in VIDEOS_IA_DIR.iterdir():
        if path.name.lower() in {"readme.md", ".gitkeep"}:
            continue
        if not path.is_file():
            continue
        # Sur GitHub Actions, git checkout remet st_mtime à l'heure actuelle : on lit le timestamp du nom
        ts_match = re.search(r"_(\d{10,})\.", path.name)
        file_ts = float(ts_match.group(1)) if ts_match else path.stat().st_mtime
        if file_ts < cutoff:
            path.unlink(missing_ok=True)
            print(f"[CLEANUP] Ancien fichier supprimé : {path.name}")


def fetch_fresh_news(history: list) -> list:
    seen_urls = {h.get("url", "") for h in history}
    seen_slugs = {h.get("topic_slug", "").lower() for h in history}
    now = time.time()

    def collect(max_age_minutes: int) -> list:
        candidates = []
        for source_name, feed_url in RSS_FEEDS:
            try:
                parsed = feedparser.parse(feed_url)
            except Exception as exc:
                print(f"[RSS] Erreur sur {source_name}: {exc}")
                continue

            for entry in parsed.entries[:20]:
                title = entry.get("title", "").strip()
                link = entry.get("link", "").strip()
                summary = re.sub(r"<[^>]+>", " ", entry.get("summary", "")).strip()
                if not title or link in seen_urls:
                    continue

                if entry.get("published_parsed"):
                    pub_ts = calendar.timegm(entry.published_parsed)
                    age_min = (now - pub_ts) / 60.0
                    if age_min > max_age_minutes or age_min < -15:
                        continue
                elif source_name != "Google News 1h":
                    continue

                norm_title = re.sub(r"\W+", " ", title.lower()).strip()
                if any(slug and slug in norm_title for slug in seen_slugs):
                    continue

                candidates.append({
                    "source": source_name,
                    "title": title,
                    "url": link,
                    "summary": summary[:400],
                })
        return candidates

    fresh = collect(max_age_minutes=90)
    if len(fresh) < 4:
        print("[RSS] Heure creuse détectée, élargissement à 240 minutes.")
        fresh = collect(max_age_minutes=240)
    if not fresh:
        raise RuntimeError("Aucune actualité récente non traitée trouvée dans les flux RSS.")
    return fresh[:18]


def get_ranked_groq_models(client: Groq) -> list[str]:
    models_resp = client.models.list()
    available = [m.id for m in getattr(models_resp, "data", []) if getattr(m, "id", None)]
    print(f"[GROQ] Modèles détectés sur le compte : {available}")

    excluded_keywords = (
        "whisper",
        "guard",
        "safeguard",
        "tts",
        "playai",
        "orpheus",
        "embed",
        "compound",
        "allam",
    )
    chat_models = [
        m for m in available
        if not any(k in m.lower() for k in excluded_keywords)
    ]
    if not chat_models:
        raise RuntimeError(
            f"Aucun modèle de génération de texte disponible sur cette clé Groq. Liste reçue : {available}"
        )

    preferred_patterns = [
        "llama-4",
        "llama-3.3",
        "gpt-oss-120b",
        "gpt-oss",
        "kimi",
        "moonshot",
        "qwen",
        "deepseek",
        "llama",
        "gemma",
        "mixtral",
    ]

    ranked = []
    forced = os.getenv("GROQ_MODEL", "").strip()
    if forced and forced in chat_models:
        ranked.append(forced)

    for pattern in preferred_patterns:
        for m in chat_models:
            if pattern in m.lower() and "8b" not in m.lower() and m not in ranked:
                ranked.append(m)

    for pattern in preferred_patterns:
        for m in chat_models:
            if pattern in m.lower() and m not in ranked:
                ranked.append(m)

    for m in chat_models:
        if m not in ranked:
            ranked.append(m)

    print(f"[GROQ] Ordre d'essai des modèles : {ranked[:5]}")
    return ranked[:5]


def extract_json_object(raw_text: str) -> dict:
    if not raw_text or not raw_text.strip():
        raise ValueError("Réponse texte vide (message.content est vide).")
    cleaned = re.sub(r"<think>.*?</think>", "", raw_text, flags=re.DOTALL).strip()
    if "<think>" in cleaned and "{" in cleaned:
        cleaned = cleaned[cleaned.find("{"):]
    cleaned = re.sub(r"^```(?:json)?\s*", "", cleaned)
    cleaned = re.sub(r"\s*```$", "", cleaned).strip()
    try:
        return json.loads(cleaned)
    except json.JSONDecodeError:
        start = cleaned.find("{")
        end = cleaned.rfind("}")
        if start != -1 and end != -1 and end > start:
            return json.loads(cleaned[start : end + 1])
        raise


def _default_reasoning_effort(model_id: str) -> str | None:
    low = model_id.lower()
    if "gpt-oss" in low:
        return "low"
    if "qwen3" in low or "qwen-3" in low:
        return "none"
    return None


def ask_groq_json(
    client: Groq,
    candidate_models: list[str],
    system_prompt: str,
    user_prompt: str,
    temperature: float = 0.4,
    max_output_tokens: int = 3200,
    min_needed_tokens: int = 850,
) -> dict:
    create_fn = client.chat.completions.create
    try:
        sig_params = set(inspect.signature(create_fn).parameters.keys())
    except Exception:
        sig_params = {"model", "messages", "temperature", "max_tokens", "response_format", "extra_body"}

    token_param = "max_completion_tokens" if "max_completion_tokens" in sig_params else "max_tokens"
    has_native_effort = "reasoning_effort" in sig_params
    has_extra_body = "extra_body" in sig_params

    last_error = None

    for model_id in candidate_models:
        cur_max_tokens = max_output_tokens
        effort = _default_reasoning_effort(model_id)
        use_json_mode = True
        waited_rate_limit = False

        for _ in range(4):
            sys_content = system_prompt
            if not use_json_mode:
                sys_content += "\n\nRéponds UNIQUEMENT avec un objet JSON valide sur une seule ligne, sans texte autour."
            if cur_max_tokens <= 1050 and min_needed_tokens >= 700:
                sys_content += (
                    "\nIMPORTANT : sois ultra-concis dans bg_prompt (5 mots anglais max) et compacte le JSON "
                    "sans indentation pour tenir sous 900 tokens."
                )

            kwargs = {
                "model": model_id,
                "temperature": temperature,
                token_param: cur_max_tokens,
                "messages": [
                    {"role": "system", "content": sys_content},
                    {"role": "user", "content": user_prompt},
                ],
            }
            if use_json_mode:
                kwargs["response_format"] = {"type": "json_object"}
            if effort:
                if has_native_effort:
                    kwargs["reasoning_effort"] = effort
                elif has_extra_body:
                    kwargs["extra_body"] = {"reasoning_effort": effort}

            try:
                resp = create_fn(**kwargs)
                choice = resp.choices[0]
                finish_reason = getattr(choice, "finish_reason", "")
                content = getattr(choice.message, "content", None) or ""

                if not content.strip():
                    has_reasoning = bool(getattr(choice.message, "reasoning", None))
                    print(
                        f"[GROQ] Contenu vide sur {model_id} (finish_reason={finish_reason}, "
                        f"reasoning={has_reasoning}, max_tokens={cur_max_tokens}, effort={effort})"
                    )
                    if finish_reason == "length" and cur_max_tokens < 4500:
                        cur_max_tokens = min(4500, int(cur_max_tokens * 1.5))
                        continue
                    if use_json_mode:
                        use_json_mode = False
                        continue
                    raise ValueError(f"Réponse vide sur {model_id} (finish_reason={finish_reason})")

                return extract_json_object(content)

            except Exception as exc:
                last_error = exc
                err_str = str(exc)
                err_low = err_str.lower()

                if effort and ("reasoning_effort" in err_low or "reasoning" in err_low) and "400" in err_low:
                    print(f"[GROQ] reasoning_effort='{effort}' refusé par {model_id}, retrait du paramètre...")
                    effort = None
                    continue

                otpm_match = re.search(r"limit\s+(\d+),\s*requested\s+(\d+)", err_low)
                if otpm_match and ("otpm" in err_low or "output tokens" in err_low or "max_tokens" in err_low):
                    limit_val = int(otpm_match.group(1))
                    if limit_val >= min_needed_tokens and cur_max_tokens > limit_val - 30:
                        cur_max_tokens = max(min_needed_tokens, limit_val - 30)
                        print(f"[GROQ] Ajustement max_tokens={cur_max_tokens} selon plafond OTPM ({limit_val}) sur {model_id}...")
                        continue
                    print(f"[GROQ] Plafond OTPM trop bas sur {model_id} (Limit {limit_val} < {min_needed_tokens}), modèle suivant...")
                    break

                if "429" in err_low and not waited_rate_limit:
                    wait_match = re.search(r"try again in\s+(\d+(?:\.\d+)?)s", err_low)
                    if wait_match:
                        wait_s = float(wait_match.group(1))
                        if wait_s <= 15.0:
                            waited_rate_limit = True
                            print(f"[GROQ] Pause rate-limit de {wait_s + 0.5:.1f}s sur {model_id}...")
                            time.sleep(wait_s + 0.5)
                            continue

                if use_json_mode and ("response_format" in err_low or "json_validate_failed" in err_low or "400" in err_low):
                    print(f"[GROQ] Repli sans response_format sur {model_id} ({err_str[:160]})")
                    use_json_mode = False
                    if "json_validate_failed" in err_low and cur_max_tokens < 4200:
                        cur_max_tokens = min(4200, cur_max_tokens + 800)
                    continue

                print(f"[GROQ] Modèle {model_id} indisponible ({err_str[:220]}), passage au suivant...")
                break

    raise RuntimeError(f"Tous les modèles Groq testés ont échoué. Dernière erreur : {last_error}")


def select_and_script_news(candidates: list) -> tuple[dict, dict]:
    client = Groq(api_key=os.environ["GROQ_API_KEY"])
    candidate_models = get_ranked_groq_models(client)

    numbered = "\n".join(
        f"{idx}. [{c['source']}] {c['title']} — {c['summary']}"
        for idx, c in enumerate(candidates)
    )
    pick_data = ask_groq_json(
        client=client,
        candidate_models=candidate_models,
        temperature=0.3,
        max_output_tokens=450,
        min_needed_tokens=150,
        system_prompt=(
            "Tu es le rédacteur en chef du compte TikTok 'Poulpy t'explique' (10k+ abonnés). "
            "Choisis l'actualité à plus fort potentiel de rétention à vulgariser en 1 minute 10 "
            "(vie quotidienne, tech, pouvoir d'achat, météo, sport, société, science, insolite). "
            "Écarte les faits divers sanglants, attentats ou drames violents. "
            "Réponds en JSON : {\"selected_index\": 0, \"topic_slug\": \"2-3 mots clés minuscules\"}."
        ),
        user_prompt=f"Voici les actus fraîches :\n{numbered}",
    )

    idx = max(0, min(len(candidates) - 1, int(pick_data.get("selected_index", 0))))
    chosen = candidates[idx]
    chosen["topic_slug"] = str(pick_data.get("topic_slug", chosen["title"][:30])).lower()
    print(f"[ACTU RETENUE] {chosen['title']} ({chosen['source']})")

    article_text = ""
    try:
        downloaded = trafilatura.fetch_url(chosen["url"])
        if downloaded:
            article_text = trafilatura.extract(downloaded) or ""
    except Exception as exc:
        print(f"[TRAFILATURA] Extraction partielle : {exc}")

    source_context = (
        f"Titre : {chosen['title']}\n"
        f"Source : {chosen['source']}\n"
        f"Résumé RSS : {chosen['summary']}\n"
        f"Contenu extrait : {article_text[:3600]}"
    )

    script_prompt = """
Génère en JSON strict le paquet de production d'une vidéo TikTok 'Poulpy t'explique' d'environ 1 minute 10 (~220 mots parlés au total).
Ne perds surtout pas de temps à compter les mots un par un : écris naturellement avec un rythme oral fluide.
Règles impératives :
1. Utilise UNIQUEMENT les faits présents dans la source fournie (n'invente aucun chiffre absent du texte).
2. Style 100 % ORAL et naturel pour synthèse vocale : phrases punchy, tutoiement ("tu"), connecteurs parlés naturels ("En gros,", "Concrètement,", "Le truc, c'est que...", "Résultat :"), virgules de respiration bien placées. Écris "euros" et "pour cent" en toutes lettres (jamais "€" ou "%") pour une diction fluide.
3. 14 segments dans "segments" :
   - Segment 1 (HOOK ÉCLAIR très court, ~10 mots, moins de 3 secondes) : question ou constat choc ultra-accrocheur qui finit par "Poulpy t'explique !"
   - Segments 2 à 5 (1 à 2 phrases fluides, ~16 mots par segment) : ce qui vient de tomber concrètement (qui, quoi, où, quand).
   - Segments 6 à 10 (1 à 2 phrases fluides, ~17 mots par segment) : pourquoi ça fait réagir, les chiffres ou mécanismes clés expliqués simplement.
   - Segments 11 à 13 (1 à 2 phrases fluides, ~16 mots par segment) : l'impact concret pour nous au quotidien ou le match des arguments.
   - Segment 14 (~14 mots) : question tranchée pour déclencher les avis en commentaires.
4. "cover_title" : 2 ou 3 mots COURTS MAXIMUM en MAJUSCULES sans émoji (ex: "PRIX DU TRAIN", "PANNE SUR L'ISS", "ALERTE MÉTÉO").
5. "theme_color" : une valeur parmi ["red_fire", "emerald_green", "neon_purple", "steel_blue"].
6. "cover_pose" et chaque "pose" de segment : une valeur parmi ["choque", "blase", "content", "zen", "serieux", "question"]. Change de pose à chaque segment !
7. "highlight_word" : 1 mot fort présent exactement dans "text" du segment à mettre en valeur à l'écran.
8. "bg_prompt" : courte description en anglais (8 à 12 mots) d'un décor lié au segment, SANS texte ni poulpe (ex: "modern supermarket checkout counter, dramatic warm light, no text, no characters").
9. "bg_query" : 2 mots anglais simples pour photo de secours (ex: "train station", "space station").

Format JSON attendu :
{
  "cover_title": "FIN DES TICKETS",
  "theme_color": "emerald_green",
  "cover_pose": "choque",
  "caption_seo": "Accroche SEO...\n\n📌 Ce qu'il faut retenir :\n• Point 1\n• Point 2\n• Point 3\n\nSource : ...\nTu trouves ça logique ou abusé ? 👇\n\n#poulpytexplique #actualites #decryptage #france #info",
  "segments": [
    {
      "text": "Les tickets de caisse bientôt finis pour de bon ? Poulpy t'explique !",
      "pose": "choque",
      "highlight_word": "finis",
      "bg_prompt": "modern supermarket checkout counter, warm light, no text, no characters",
      "bg_query": "supermarket checkout"
    }
  ]
}
"""
    plan = ask_groq_json(
        client=client,
        candidate_models=candidate_models,
        temperature=0.5,
        max_output_tokens=3200,
        min_needed_tokens=850,
        system_prompt=script_prompt,
        user_prompt=source_context,
    )

    total_words = sum(len(s.get("text", "").split()) for s in plan.get("segments", []))
    print(f"[SCRIPT] Premier jet : {len(plan.get('segments', []))} segments, {total_words} mots.")

    if total_words < 185 or len(plan.get("segments", [])) < 11:
        print("[SCRIPT] Texte un peu court pour >1m05s, enrichissement automatique via Groq...")
        try:
            plan = ask_groq_json(
                client=client,
                candidate_models=candidate_models,
                temperature=0.5,
                max_output_tokens=3400,
                min_needed_tokens=900,
                system_prompt=script_prompt,
                user_prompt=(
                    f"{source_context}\n\n"
                    f"Ton premier jet était trop court ({total_words} mots). "
                    f"Garde un Segment 1 très court, mais développe davantage chaque explication des segments 2 à 14 "
                    f"avec deux phrases parlées complètes par segment pour atteindre environ 220 mots au total, sans inventer de faits."
                ),
            )
            new_words = sum(len(s.get("text", "").split()) for s in plan.get("segments", []))
            print(f"[SCRIPT] Jet enrichi : {len(plan.get('segments', []))} segments, {new_words} mots.")
        except Exception as exc:
            print(f"[SCRIPT] Conservation du premier jet ({exc})")

    return chosen, plan


def generate_bg_image(prompt: str, bg_query: str, theme_color: str, dest: Path) -> Path:
    cf_account = os.getenv("CF_ACCOUNT_ID", "").strip()
    cf_token = os.getenv("CF_API_TOKEN", "").strip()

    if cf_account and cf_token:
        cf_url = (
            f"https://api.cloudflare.com/client/v4/accounts/{cf_account}"
            f"/ai/run/@cf/black-forest-labs/flux-1-schnell"
        )
        full_prompt = f"{prompt}, vertical 9:16 composition, 3d stylized render, cinematic lighting"
        try:
            resp = requests.post(
                cf_url,
                headers={"Authorization": f"Bearer {cf_token}"},
                json={"prompt": full_prompt, "steps": 4},
                timeout=45,
            )
            if resp.status_code != 200:
                resp = requests.post(
                    cf_url,
                    headers={"Authorization": f"Bearer {cf_token}"},
                    json={"prompt": full_prompt},
                    timeout=45,
                )
            if resp.status_code == 200:
                ctype = resp.headers.get("Content-Type", "")
                if "application/json" in ctype:
                    b64 = resp.json().get("result", {}).get("image", "")
                    raw_bytes = base64.b64decode(b64)
                else:
                    raw_bytes = resp.content
                img = Image.open(io.BytesIO(raw_bytes)).convert("RGB")
                img = ImageOps.fit(img, (1080, 1920), method=Image.Resampling.LANCZOS)
                img.save(dest, "JPEG", quality=92)
                return dest
            print(f"[CLOUDFLARE AI] Code {resp.status_code}: {resp.text[:180]}")
        except Exception as exc:
            print(f"[CLOUDFLARE AI] Indisponible, passage au secours ({exc})")

    pixabay_key = os.getenv("PIXABAY_API_KEY", "").strip()
    if pixabay_key:
        try:
            r = requests.get(
                "https://pixabay.com/api/",
                params={
                    "key": pixabay_key,
                    "q": (bg_query or "news")[:90],
                    "orientation": "vertical",
                    "image_type": "photo",
                    "safesearch": "true",
                    "per_page": 5,
                },
                timeout=20,
            )
            if r.status_code == 200:
                hits = r.json().get("hits", [])
                if hits:
                    img_url = hits[0].get("largeImageURL") or hits[0].get("webformatURL")
                    img_bytes = requests.get(img_url, timeout=20).content
                    img = Image.open(io.BytesIO(img_bytes)).convert("RGB")
                    img = ImageOps.fit(img, (1080, 1920), method=Image.Resampling.LANCZOS)
                    img = img.filter(ImageFilter.GaussianBlur(radius=3))
                    img.save(dest, "JPEG", quality=90)
                    return dest
        except Exception as exc:
            print(f"[PIXABAY] Fallback dégradé ({exc})")

    top_c, bot_c = THEME_PALETTES.get(theme_color, THEME_PALETTES["red_fire"])
    grad = Image.new("RGB", (1080, 1920))
    draw = ImageDraw.Draw(grad)
    for y in range(1920):
        ratio = y / 1919
        c = tuple(int(top_c[i] * (1 - ratio) + bot_c[i] * ratio) for i in range(3))
        draw.line([(0, y), (1080, y)], fill=c)
    grad.save(dest, "JPEG", quality=90)
    return dest


def resolve_font(size: int) -> ImageFont.FreeTypeFont:
    fonts_dir = get_asset_subdir("fonts", ("*.ttf", "*.otf"))
    candidates = [
        fonts_dir / "Montserrat-ExtraBold.ttf",
        fonts_dir / "Montserrat-Black.ttf",
        BASE_DIR / "assets" / "fonts" / "Montserrat-ExtraBold.ttf",
        BASE_DIR / "asset" / "fonts" / "Montserrat-ExtraBold.ttf",
        Path("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"),
    ]
    for path in candidates:
        if path.exists():
            return ImageFont.truetype(str(path), size=size)
    return ImageFont.load_default()


def remove_outer_white_bg(src_path: Path) -> Path:
    cached = TEMP_DIR / f"sprite_{src_path.stem}.png"
    if cached.exists():
        return cached

    img = Image.open(src_path).convert("RGBA")
    img.thumbnail((920, 920), Image.Resampling.LANCZOS)
    w, h = img.size
    px = img.load()

    corners = [px[0, 0], px[w - 1, 0], px[0, h - 1], px[w - 1, h - 1]]
    already_transparent = sum(c[3] for c in corners) / 4 < 128

    if not already_transparent:
        white_corners = sum(1 for c in corners if c[0] >= 240 and c[1] >= 240 and c[2] >= 240)
        green_corners = sum(1 for c in corners if c[1] >= 150 and c[1] > c[0] + 45 and c[1] > c[2] + 45)

        if white_corners >= 2 or green_corners >= 2:
            visited = bytearray(w * h)
            queue = deque()

            def is_bg_pixel(r: int, g: int, b: int) -> bool:
                if white_corners >= 2:
                    return r >= 244 and g >= 244 and b >= 244 and (max(r, g, b) - min(r, g, b)) <= 10
                return g >= 135 and g > r + 35 and g > b + 35

            for x in range(w):
                for y in (0, h - 1):
                    r, g, b, _ = px[x, y]
                    if is_bg_pixel(r, g, b):
                        idx = y * w + x
                        visited[idx] = 1
                        queue.append((x, y))
            for y in range(h):
                for x in (0, w - 1):
                    idx = y * w + x
                    if not visited[idx]:
                        r, g, b, _ = px[x, y]
                        if is_bg_pixel(r, g, b):
                            visited[idx] = 1
                            queue.append((x, y))

            while queue:
                cx, cy = queue.popleft()
                px[cx, cy] = (0, 0, 0, 0)
                for nx, ny in ((cx - 1, cy), (cx + 1, cy), (cx, cy - 1), (cx, cy + 1)):
                    if 0 <= nx < w and 0 <= ny < h:
                        nidx = ny * w + nx
                        if not visited[nidx]:
                            r, g, b, a = px[nx, ny]
                            if is_bg_pixel(r, g, b):
                                visited[nidx] = 1
                                queue.append((nx, ny))
                            elif white_corners >= 2 and a > 0 and r >= 232 and g >= 232 and b >= 232 and (max(r, g, b) - min(r, g, b)) <= 14:
                                soft_a = max(0, min(a, int((250 - min(r, g, b)) * 12)))
                                px[nx, ny] = (r, g, b, soft_a)
                            elif green_corners >= 2 and a > 0 and g > max(r, b):
                                px[nx, ny] = (r, max(r, b), b, a)

    bbox = img.getbbox()
    if bbox:
        img = img.crop(bbox)

    img.thumbnail((880, 880), Image.Resampling.LANCZOS)
    canvas = Image.new("RGBA", (920, 920), (0, 0, 0, 0))
    cx = (920 - img.width) // 2
    cy = 920 - img.height - 12
    canvas.alpha_composite(img, (cx, max(0, cy)))
    canvas.save(cached, "PNG")
    return cached


def extract_first_frame(video_path: Path) -> Path:
    frame_png = TEMP_DIR / f"first_frame_{video_path.stem}.png"
    if not frame_png.exists():
        subprocess.run(
            ["ffmpeg", "-y", "-i", str(video_path), "-frames:v", "1", str(frame_png)],
            check=True,
        )
    return frame_png


def resolve_poulpy_png(pose: str) -> Path:
    poulpy_dir = get_asset_subdir("poulpy", ("*.png", "*.jpg", "*.jpeg", "*.webp", "*.mp4", "*.webm"))
    poulpy_dir.mkdir(parents=True, exist_ok=True)

    img_files = [
        p for p in sorted(poulpy_dir.iterdir())
        if p.is_file() and p.suffix.lower() in {".png", ".jpg", ".jpeg", ".webp"}
    ]
    for p in img_files:
        if p.stem.lower().startswith(pose.lower()):
            return remove_outer_white_bg(p)
    if img_files:
        return remove_outer_white_bg(img_files[0])

    vid_files = [
        p for p in sorted(poulpy_dir.iterdir())
        if p.is_file() and p.suffix.lower() in {".mp4", ".webm", ".mov"}
    ]
    for p in vid_files:
        if p.stem.lower().startswith(pose.lower()):
            return remove_outer_white_bg(extract_first_frame(p))
    if vid_files:
        return remove_outer_white_bg(extract_first_frame(vid_files[0]))

    fallback = TEMP_DIR / "placeholder_poulpy.png"
    if not fallback.exists():
        img = Image.new("RGBA", (920, 920), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)
        d.ellipse((110, 110, 810, 810), fill=(245, 130, 165, 255), outline=(40, 20, 30, 255), width=12)
        img.save(fallback, "PNG")
    return fallback


def export_greenscreen_kit() -> None:
    poulpy_dir = get_asset_subdir("poulpy", ("*.png", "*.jpg", "*.jpeg", "*.webp"))
    if not poulpy_dir.exists():
        return
    GREENSCREEN_DIR.mkdir(parents=True, exist_ok=True)
    for p in sorted(poulpy_dir.iterdir()):
        if p.is_file() and p.suffix.lower() in {".png", ".jpg", ".jpeg", ".webp"}:
            clean_sprite = Image.open(remove_outer_white_bg(p)).convert("RGBA")
            gs = Image.new("RGBA", (1080, 1080), (0, 255, 0, 255))
            gx = (1080 - clean_sprite.width) // 2
            gy = (1080 - clean_sprite.height) // 2
            gs.alpha_composite(clean_sprite, (gx, gy))
            gs.convert("RGB").save(GREENSCREEN_DIR / f"{p.stem}_greenscreen.png", "PNG")


def _read_exact_bytes(stream, size: int) -> bytes:
    buf = bytearray()
    while len(buf) < size:
        chunk = stream.read(size - len(buf))
        if not chunk:
            break
        buf.extend(chunk)
    return bytes(buf)


def calibrate_chroma_thresholds(rgb_img: Image.Image, mode: str = "greenscreen") -> tuple[int, int]:
    """Calibre dynamiquement les seuils de dominance vert/bleu sur les bords de la 1re frame."""
    w, h = rgb_img.size
    samples = []
    step_x = max(1, w // 40)
    step_y = max(1, h // 40)

    def sample_pixel(x: int, y: int) -> None:
        r, g, b = rgb_img.getpixel((x, y))
        if mode == "bluescreen":
            dom, other = b, max(r, g)
        else:
            dom, other = g, max(r, b)
        if dom > other + 25:
            samples.append(dom - other)

    for x in range(2, max(3, w - 2), step_x):
        for y in (2, min(h - 1, 8), max(0, h - 9), max(0, h - 3)):
            sample_pixel(x, y)
    for y in range(2, max(3, h - 2), step_y):
        for x in (2, min(w - 1, 8), max(0, w - 9), max(0, w - 3)):
            sample_pixel(x, y)

    if not samples:
        return 38, 72

    samples.sort()
    p10 = samples[max(0, int(len(samples) * 0.10))]
    p50 = samples[len(samples) // 2]
    # outer_thr : traverse le vignettage/ombres du fond vert sans franchir le contour de Poulpy
    outer_thr = max(34, min(52, int(p10 * 0.45)))
    # inner_thr : cible uniquement les poches de vert franc entre les tentacules
    inner_thr = max(outer_thr + 22, min(95, int(p50 * 0.55)))
    return outer_thr, inner_thr


def build_chroma_luts(outer_thr: int, inner_thr: int) -> dict:
    low_e = max(16, int(outer_thr * 0.46))
    high_e = max(low_e + 18, outer_thr + 10)
    edge_lut = [
        255 if i <= low_e else (0 if i >= high_e else int(round(255 * (high_e - i) / (high_e - low_e))))
        for i in range(256)
    ]
    return {
        "edge_lut": edge_lut,
        "lut_outer": [255 if i >= outer_thr else 0 for i in range(256)],
        "lut_inner": [255 if i >= inner_thr else 0 for i in range(256)],
    }


def key_chroma_frame_pillow(
    rgb_img: Image.Image,
    luts: dict,
    mode: str = "greenscreen",
) -> Image.Image:
    """
    Détoure une frame RGB fond vert/bleu par dominance chromatique + flood-fill extérieur :
    - L'intérieur de Poulpy (visage ombré, lunettes, yeux) reste verrouillé à alpha=255 (opaque).
    - Le contour bénéficie d'un alpha progressif lissé et d'un despill anti-halo vert.
    """
    w, h = rgb_img.size
    r, g, b = rgb_img.split()

    if mode == "bluescreen":
        dom = b
        other_max = ImageChops.lighter(r, g)
    else:
        dom = g
        other_max = ImageChops.lighter(r, b)

    excess = ImageChops.subtract(dom, other_max)

    sw = max(88, w // 6)
    sh = max(88, h // 6)
    small_exc = excess.resize((sw, sh), Image.Resampling.BILINEAR)
    small_dom = dom.resize((sw, sh), Image.Resampling.BILINEAR)

    cand_img = ImageChops.darker(small_exc.point(luts["lut_outer"]), small_dom.point(LUT_DOM_75))
    seed_inner_img = ImageChops.darker(small_exc.point(luts["lut_inner"]), small_dom.point(LUT_DOM_115))

    cand = bytearray(cand_img.tobytes())
    inner_seeds = seed_inner_img.tobytes()
    total_s = sw * sh
    bg_mask = bytearray(total_s)
    q = deque()
    append_q = q.append
    popleft_q = q.popleft

    # 1. Amorçage depuis les 4 bords extérieurs
    bot_offset = (sh - 1) * sw
    for x in range(sw):
        if cand[x]:
            cand[x] = 0
            bg_mask[x] = 255
            append_q(x)
        bi = bot_offset + x
        if cand[bi]:
            cand[bi] = 0
            bg_mask[bi] = 255
            append_q(bi)

    sw_m1 = sw - 1
    for y in range(1, sh - 1):
        li = y * sw
        if cand[li]:
            cand[li] = 0
            bg_mask[li] = 255
            append_q(li)
        ri = li + sw_m1
        if cand[ri]:
            cand[ri] = 0
            bg_mask[ri] = 255
            append_q(ri)

    # 2. Amorçage des espaces fermés de vert/bleu pur (ex: entre deux tentacules)
    pos = inner_seeds.find(255)
    while pos != -1:
        if cand[pos]:
            cand[pos] = 0
            bg_mask[pos] = 255
            append_q(pos)
        pos = inner_seeds.find(255, pos + 1)

    # 3. Propagation 4-connexe rapide
    sh_m1 = sh - 1
    while q:
        cur = popleft_q()
        cx = cur % sw
        cy = cur // sw
        if cx > 0 and cand[cur - 1]:
            cand[cur - 1] = 0
            bg_mask[cur - 1] = 255
            append_q(cur - 1)
        if cx < sw_m1 and cand[cur + 1]:
            cand[cur + 1] = 0
            bg_mask[cur + 1] = 255
            append_q(cur + 1)
        if cy > 0 and cand[cur - sw]:
            cand[cur - sw] = 0
            bg_mask[cur - sw] = 255
            append_q(cur - sw)
        if cy < sh_m1 and cand[cur + sw]:
            cand[cur + sw] = 0
            bg_mask[cur + sw] = 255
            append_q(cur + sw)

    bg_blur_s = Image.frombytes("L", (sw, sh), bytes(bg_mask)).filter(ImageFilter.BoxBlur(1))
    bg_band = bg_blur_s.resize((w, h), Image.Resampling.BILINEAR)

    inv_core = bg_band.point(LUT_INV_CORE)
    fg_interior = bg_band.point(LUT_FG_INT)
    bg_near = bg_band.point(LUT_NEAR_MSK)

    chroma_alpha = excess.point(luts["edge_lut"])
    alpha = ImageChops.lighter(chroma_alpha, fg_interior)
    alpha = ImageChops.darker(alpha, inv_core)
    alpha = alpha.filter(ImageFilter.BoxBlur(1))

    dom_strict = ImageChops.darker(dom, other_max)
    dom_soft = ImageChops.darker(dom, other_max.point(LUT_SOFT_CAP))
    dom_clean = Image.composite(dom_strict, dom_soft, bg_near)

    if mode == "bluescreen":
        return Image.merge("RGBA", (r, g, dom_clean, alpha))
    return Image.merge("RGBA", (r, dom_clean, b, alpha))


def prepare_keyed_video_loop(
    video_path: Path,
    mode: str,
    decoder_args: list[str],
    orig_size: tuple[int, int],
) -> Path | None:
    """Pré-détoure une boucle vidéo fond vert/bleu en fichier .mov RGBA sans perte mis en cache."""
    cached_mov = TEMP_DIR / f"keyed_{video_path.stem}.mov"
    if cached_mov.exists() and cached_mov.stat().st_size > 1024:
        return cached_mov

    orig_w, orig_h = orig_size
    scale_factor = min(830.0 / max(1, orig_w), 830.0 / max(1, orig_h))
    tw = max(2, (int(round(orig_w * scale_factor)) // 2) * 2)
    th = max(2, (int(round(orig_h * scale_factor)) // 2) * 2)
    frame_bytes_len = tw * th * 3

    dec_cmd = [
        "ffmpeg", "-v", "error",
        *decoder_args, "-i", str(video_path),
        "-t", "10",
        "-vf", f"fps=30,scale={tw}:{th}",
        "-f", "rawvideo", "-pix_fmt", "rgb24", "-",
    ]
    enc_cmd = [
        "ffmpeg", "-y", "-v", "error",
        "-f", "rawvideo", "-pix_fmt", "rgba",
        "-s", f"{tw}x{th}", "-r", "30", "-i", "-",
        "-an", "-c:v", "qtrle", "-pix_fmt", "argb",
        str(cached_mov),
    ]

    t0 = time.time()
    dec_proc = None
    enc_proc = None
    try:
        dec_proc = subprocess.Popen(dec_cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        enc_proc = subprocess.Popen(enc_cmd, stdin=subprocess.PIPE, stderr=subprocess.DEVNULL)

        frames_done = 0
        luts = None

        while True:
            raw_rgb = _read_exact_bytes(dec_proc.stdout, frame_bytes_len)
            if len(raw_rgb) < frame_bytes_len:
                break
            rgb_img = Image.frombytes("RGB", (tw, th), raw_rgb)
            if luts is None:
                outer_thr, inner_thr = calibrate_chroma_thresholds(rgb_img, mode=mode)
                luts = build_chroma_luts(outer_thr, inner_thr)
            rgba_img = key_chroma_frame_pillow(rgb_img, luts, mode=mode)
            enc_proc.stdin.write(rgba_img.tobytes())
            frames_done += 1

        enc_proc.stdin.close()
        dec_proc.wait(timeout=30)
        enc_proc.wait(timeout=60)

        if frames_done > 0 and enc_proc.returncode == 0 and cached_mov.exists():
            print(
                f"[POULPY KEYER] {video_path.name} pré-détouré proprement "
                f"({frames_done} frames {tw}x{th} en {time.time() - t0:.1f}s) -> {cached_mov.name}"
            )
            return cached_mov
    except Exception as exc:
        print(f"[POULPY KEYER] Repli filtre FFmpeg sur {video_path.name} ({exc})")
        for proc in (enc_proc, dec_proc):
            if proc and proc.poll() is None:
                proc.kill()

    cached_mov.unlink(missing_ok=True)
    return None


def inspect_video_loop(video_path: Path) -> dict:
    codec = ""
    try:
        codec = subprocess.check_output(
            [
                "ffprobe", "-v", "error", "-select_streams", "v:0",
                "-show_entries", "stream=codec_name",
                "-of", "default=noprint_wrappers=1:nokey=1",
                str(video_path),
            ],
            text=True,
        ).strip().lower()
    except Exception:
        pass

    decoder_args = []
    if video_path.suffix.lower() == ".webm":
        if "vp9" in codec:
            decoder_args = ["-c:v", "libvpx-vp9"]
        elif "vp8" in codec:
            decoder_args = ["-c:v", "libvpx"]

    probe_png = TEMP_DIR / f"probe_{video_path.stem}.png"
    if not probe_png.exists():
        subprocess.run(
            ["ffmpeg", "-y", *decoder_args, "-i", str(video_path), "-frames:v", "1", str(probe_png)],
            check=True,
        )

    im = Image.open(probe_png).convert("RGBA")
    w, h = im.size
    corners = [
        im.getpixel((2, 2)),
        im.getpixel((max(0, w - 3), 2)),
        im.getpixel((2, max(0, h - 3))),
        im.getpixel((max(0, w - 3), max(0, h - 3))),
    ]

    if sum(c[3] for c in corners) / 4 < 128:
        return {"mode": "alpha", "hex": "0x00FF00", "decoder_args": decoder_args, "size": (w, h)}

    green_candidates = [c for c in corners if c[1] > 115 and c[1] > c[0] + 30 and c[1] > c[2] + 30]
    if len(green_candidates) >= 2:
        best = max(green_candidates, key=lambda c: c[1] - max(c[0], c[2]))
        hex_val = f"0x{best[0]:02X}{best[1]:02X}{best[2]:02X}"
        print(f"[POULPY VIDEO] {video_path.name} ({w}x{h}) -> fond vert détecté ({hex_val})")
        return {
            "mode": "greenscreen",
            "hex": hex_val,
            "decoder_args": decoder_args,
            "size": (w, h),
        }

    blue_candidates = [c for c in corners if c[2] > 115 and c[2] > c[0] + 30 and c[2] > c[1] + 30]
    if len(blue_candidates) >= 2:
        best = max(blue_candidates, key=lambda c: c[2] - max(c[0], c[1]))
        return {
            "mode": "bluescreen",
            "hex": f"0x{best[0]:02X}{best[1]:02X}{best[2]:02X}",
            "decoder_args": decoder_args,
            "size": (w, h),
        }

    return {"mode": "opaque", "hex": "0x00FF00", "decoder_args": decoder_args, "size": (w, h)}


def _finalize_video_choice(chosen_video: Path) -> tuple[Path, bool, dict]:
    meta = inspect_video_loop(chosen_video)
    mode = meta.get("mode", "alpha")
    if mode in {"greenscreen", "bluescreen"}:
        keyed = prepare_keyed_video_loop(
            chosen_video,
            mode=mode,
            decoder_args=meta.get("decoder_args", []),
            orig_size=meta.get("size", (830, 830)),
        )
        if keyed is not None:
            return keyed, True, {"mode": "alpha", "hex": "0x00FF00", "decoder_args": []}
    return chosen_video, True, meta


def resolve_poulpy_visual(pose: str) -> tuple[Path, bool, dict]:
    loop_dirs = [
        get_asset_subdir("poulpy_loops", ("*.mp4", "*.webm", "*.mov")),
        get_asset_subdir("poulpy", ("*.mp4", "*.webm", "*.mov", "*.png")),
    ]
    vid_exts = {".webm", ".mp4", ".mov"}

    found_videos = []
    for d in loop_dirs:
        if d.exists():
            for p in sorted(d.iterdir()):
                if p.is_file() and p.suffix.lower() in vid_exts and p not in found_videos:
                    found_videos.append(p)

    for v in found_videos:
        if v.stem.lower().startswith(pose.lower()):
            return _finalize_video_choice(v)

    poulpy_dir = get_asset_subdir("poulpy", ("*.png", "*.jpg", "*.jpeg", "*.webp"))
    has_pngs = poulpy_dir.exists() and any(
        p.suffix.lower() in {".png", ".jpg", ".jpeg", ".webp"} for p in poulpy_dir.iterdir() if p.is_file()
    )
    if found_videos and not has_pngs:
        return _finalize_video_choice(found_videos[0])

    return resolve_poulpy_png(pose), False, {}


def build_cover(bg_path: Path, cover_title: str, theme_color: str, cover_pose: str, out_path: Path) -> None:
    base = Image.open(bg_path).convert("RGBA")
    top_c, bot_c = THEME_PALETTES.get(theme_color, THEME_PALETTES["red_fire"])

    tint = Image.new("RGBA", (1080, 1920), (*top_c, 115))
    base = Image.alpha_composite(base, tint)

    vignette = Image.new("RGBA", (1080, 1920), (0, 0, 0, 0))
    vdraw = ImageDraw.Draw(vignette)
    for y in range(1100, 1920):
        alpha = int(220 * ((y - 1100) / 820))
        vdraw.line([(0, y), (1080, y)], fill=(*bot_c, alpha))
    base = Image.alpha_composite(base, vignette)

    poulpy = Image.open(resolve_poulpy_png(cover_pose)).convert("RGBA")
    px = (1080 - poulpy.width) // 2
    py = 295
    base.alpha_composite(poulpy, (px, py))

    draw = ImageDraw.Draw(base)
    title = cover_title.upper().strip()
    words = title.split()
    if len(words) >= 3:
        lines = [" ".join(words[:2]), " ".join(words[2:])]
    elif len(title) > 11 and len(words) == 2:
        lines = words
    else:
        lines = [title]

    font_size = 122
    font = resolve_font(font_size)
    while font_size > 82:
        font = resolve_font(font_size)
        max_w = max(
            draw.textbbox((0, 0), line, font=font, stroke_width=12)[2]
            - draw.textbbox((0, 0), line, font=font, stroke_width=12)[0]
            for line in lines
        )
        if max_w <= 940:
            break
        font_size -= 6

    line_step = int(font_size * 1.16)
    y_text = 1355 if len(lines) == 2 else 1425
    for line in lines:
        bbox = draw.textbbox((0, 0), line, font=font, stroke_width=12)
        tw = bbox[2] - bbox[0]
        tx = (1080 - tw) // 2
        draw.text((tx, y_text + 10), line, font=font, fill=(0, 0, 0, 195), stroke_width=12, stroke_fill=(0, 0, 0, 195))
        draw.text((tx, y_text), line, font=font, fill=(255, 255, 255, 255), stroke_width=11, stroke_fill=(12, 12, 12, 255))
        y_text += line_step

    base.convert("RGB").save(out_path, "PNG")


async def synthesize_segment_tts(text: str, mp3_path: Path) -> list[dict]:
    spoken_input = re.sub(r"\bpoulpy\b", "Poulpi", text, flags=re.IGNORECASE)
    kwargs = {"text": spoken_input, "voice": VOICE_NAME, "rate": VOICE_RATE, "pitch": VOICE_PITCH}
    if "boundary" in inspect.signature(edge_tts.Communicate.__init__).parameters:
        kwargs["boundary"] = "WordBoundary"

    for attempt in range(1, 3):
        try:
            communicate = edge_tts.Communicate(**kwargs)
            words = []
            audio_bytes = bytearray()

            async for chunk in communicate.stream():
                ctype = chunk.get("type")
                if ctype == "audio":
                    audio_bytes.extend(chunk["data"])
                elif ctype == "WordBoundary":
                    start_s = chunk["offset"] / 10_000_000.0
                    dur_s = max(0.08, chunk["duration"] / 10_000_000.0)
                    w_txt = chunk["text"]
                    if w_txt.lower() == "poulpi":
                        w_txt = "Poulpy"
                    words.append({"word": w_txt, "start": start_s, "end": start_s + dur_s})

            if audio_bytes:
                mp3_path.write_bytes(bytes(audio_bytes))
                return words
        except Exception as exc:
            if attempt == 2:
                raise
            print(f"[TTS] Nouvel essai audio ({exc})")
            await asyncio.sleep(1.5)

    raise RuntimeError("Échec de génération audio edge-tts.")


def probe_duration(media_path: Path) -> float:
    out = subprocess.check_output(
        [
            "ffprobe", "-v", "error",
            "-show_entries", "format=duration",
            "-of", "default=noprint_wrappers=1:nokey=1",
            str(media_path),
        ],
        text=True,
    ).strip()
    return float(out)


def format_ass_time(seconds: float) -> str:
    seconds = max(0.0, seconds)
    h = int(seconds // 3600)
    m = int((seconds % 3600) // 60)
    s = int(seconds % 60)
    cs = int(round((seconds - int(seconds)) * 100))
    if cs == 100:
        s += 1
        cs = 0
    return f"{h}:{m:02d}:{s:02d}.{cs:02d}"


def escape_ass(text: str) -> str:
    return text.replace("\\", "").replace("{", "(").replace("}", ")")


def write_ass_subtitles(all_chunks: list[dict], ass_path: Path) -> None:
    header = """[Script Info]
ScriptType: v4.00+
PlayResX: 1080
PlayResY: 1920
WrapStyle: 0

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: Poulpy,Montserrat,82,&H00FFFFFF,&H000000FF,&H000D0D0D,&H96000000,-1,0,0,0,100,100,1.5,0,1,10,4,2,80,130,485,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    palette = ("\\c&H0000EAFF&", "\\c&H003838FF&", "\\c&H00FFE500&")
    lines = [header.strip()]

    for idx, ch in enumerate(all_chunks):
        start_str = format_ass_time(ch["start"])
        end_str = format_ass_time(ch["end"])
        hi_clean = re.sub(r"\W+", "", str(ch.get("highlight", "")).lower())
        color_tag = palette[idx % len(palette)]

        rendered_words = []
        for w in ch["words"]:
            clean_w = re.sub(r"\W+", "", w.lower())
            up_w = escape_ass(w.upper())
            if (hi_clean and clean_w == hi_clean) or any(c.isdigit() for c in w):
                rendered_words.append(
                    f"{{{color_tag}\\fscx107\\fscy107}}{up_w}{{\\c&H00FFFFFF&\\fscx100\\fscy100}}"
                )
            else:
                rendered_words.append(up_w)

        pop_anim = "{\\fscx86\\fscy86\\t(0,65,\\fscx106\\fscy106)\\t(65,125,\\fscx100\\fscy100)}"
        text_payload = f"{pop_anim}{' '.join(rendered_words)}"
        lines.append(f"Dialogue: 0,{start_str},{end_str},Poulpy,,0,0,0,,{text_payload}")

    ass_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def render_video(plan: dict, ass_path: Path, out_mp4: Path) -> None:
    cover_png = OUTPUT_DIR / "cover.png"
    cover_clip = TEMP_DIR / "cover_clip.mp4"
    subprocess.run(
        [
            "ffmpeg", "-y", "-loop", "1", "-i", str(cover_png),
            "-t", f"{COVER_INTRO_SEC:.2f}", "-r", "30",
            "-vf", "scale=1080:1920,format=yuv420p",
            "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p",
            str(cover_clip),
        ],
        check=True,
    )

    cover_wav = TEMP_DIR / "cover_silence.wav"
    subprocess.run(
        [
            "ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=44100:cl=stereo",
            "-t", f"{COVER_INTRO_SEC:.2f}", str(cover_wav),
        ],
        check=True,
    )

    video_clips = [cover_clip]
    audio_wavs = [cover_wav]

    for i, seg in enumerate(plan["segments"]):
        dur = seg["final_dur"]
        frames = max(15, int(round(dur * 30)))
        bg_path = seg["bg_path"]
        media_path, is_video, vid_meta = resolve_poulpy_visual(seg.get("pose", "serieux"))
        seg_clip = TEMP_DIR / f"seg_{i:02d}.mp4"

        cam_mode = i % 4
        if cam_mode == 0:
            z_expr = "if(lte(on,1),1.03,min(zoom+0.0019,1.18))"
            x_expr = "iw/2-(iw/zoom/2)"
            y_expr = "ih/2-(ih/zoom/2)"
        elif cam_mode == 1:
            z_expr = "if(lte(on,1),1.17,max(zoom-0.0016,1.02))"
            x_expr = f"(iw-iw/zoom)*(on/{frames})"
            y_expr = "ih/2-(ih/zoom/2)"
        elif cam_mode == 2:
            z_expr = "if(lte(on,1),1.02,min(zoom+0.0016,1.16))"
            x_expr = f"(iw-iw/zoom)*(1-on/{frames})"
            y_expr = "ih/2-(ih/zoom/2)"
        else:
            z_expr = "if(lte(on,1),1.16,max(zoom-0.0015,1.02))"
            x_expr = "iw/2-(iw/zoom/2)"
            y_expr = f"(ih-ih/zoom)*(on/{frames})"

        bg_chain = (
            f"[0:v]scale=1260:2240,"
            f"zoompan=z='{z_expr}':x='{x_expr}':y='{y_expr}':"
            f"d={frames}:s=1080x1920:fps=30,"
            f"eq=contrast=1.07:saturation=1.15:brightness=-0.04[bg]"
        )

        slide_dir = 1 if i % 2 == 0 else -1
        if is_video:
            mode = vid_meta.get("mode", "alpha")
            hex_c = vid_meta.get("hex", "0x00FF00")
            dec_args = vid_meta.get("decoder_args", [])

            if mode == "greenscreen":
                p_chain = (
                    f"[1:v]setpts=N/(30*TB),fps=30,format=rgba,chromakey={hex_c}:0.14:0.04,"
                    f"despill=type=green,scale=830:830:force_original_aspect_ratio=decrease[p]"
                )
            elif mode == "bluescreen":
                p_chain = (
                    f"[1:v]setpts=N/(30*TB),fps=30,format=rgba,chromakey={hex_c}:0.14:0.04,"
                    f"despill=type=blue,scale=830:830:force_original_aspect_ratio=decrease[p]"
                )
            else:
                p_chain = (
                    "[1:v]setpts=N/(30*TB),fps=30,format=rgba,"
                    "scale=830:830:force_original_aspect_ratio=decrease[p]"
                )

            ov_chain = (
                f"[bg][p]overlay=x='(W-w)/2+if(lt(t,0.15),{slide_dir}*(0.15-t)*240,0)':"
                "y='295+if(lt(t,0.15),(0.15-t)*260,0)':shortest=1,format=yuv420p[v]"
            )
            poulpy_input_args = ["-stream_loop", "-1", *dec_args, "-i", str(media_path)]
        else:
            p_chain = (
                "[1:v]format=rgba,scale=800:800,"
                "rotate='0.055*sin(2*PI*t/1.25)':ow=920:oh=920:c=none[p]"
            )
            ov_chain = (
                f"[bg][p]overlay=x='(W-w)/2+20*sin(2*PI*t/1.9)+if(lt(t,0.16),{slide_dir}*(0.16-t)*260,0)':"
                "y='265+18*sin(2*PI*t/0.90)+if(lt(t,0.16),(0.16-t)*290,0)':"
                "shortest=1,format=yuv420p[v]"
            )
            poulpy_input_args = ["-loop", "1", "-r", "30", "-i", str(media_path)]

        vf_complex = f"{bg_chain};{p_chain};{ov_chain}"
        subprocess.run(
            [
                "ffmpeg", "-y",
                "-i", str(bg_path),
                *poulpy_input_args,
                "-filter_complex", vf_complex,
                "-map", "[v]", "-t", f"{dur:.3f}", "-r", "30",
                "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p",
                str(seg_clip),
            ],
            check=True,
        )
        video_clips.append(seg_clip)

        seg_wav = TEMP_DIR / f"seg_{i:02d}.wav"
        subprocess.run(
            [
                "ffmpeg", "-y", "-i", str(seg["mp3_path"]),
                "-af", "apad", "-t", f"{dur:.3f}",
                "-ar", "44100", "-ac", "2",
                str(seg_wav),
            ],
            check=True,
        )
        audio_wavs.append(seg_wav)

    v_list = TEMP_DIR / "videos.txt"
    v_list.write_text("\n".join(f"file '{p.resolve()}'" for p in video_clips), encoding="utf-8")
    raw_video = TEMP_DIR / "raw_concat.mp4"
    subprocess.run(
        ["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(v_list), "-c", "copy", str(raw_video)],
        check=True,
    )

    a_list = TEMP_DIR / "audios.txt"
    a_list.write_text("\n".join(f"file '{p.resolve()}'" for p in audio_wavs), encoding="utf-8")
    full_voice = TEMP_DIR / "voice_full.wav"
    subprocess.run(
        ["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(a_list), "-c", "copy", str(full_voice)],
        check=True,
    )

    music_dir = get_asset_subdir("music", ("*.mp3", "*.wav", "*.m4a"))
    music_files = sorted(
        p for p in music_dir.glob("*") if p.suffix.lower() in {".mp3", ".wav", ".m4a"}
    ) if music_dir.exists() else []

    fonts_dir = get_asset_subdir("fonts", ("*.ttf", "*.otf"))
    rel_ass = ass_path.relative_to(BASE_DIR).as_posix()
    rel_fonts = fonts_dir.relative_to(BASE_DIR).as_posix()
    ass_filter = f"ass={rel_ass}:fontsdir={rel_fonts}"

    voice_fx = (
        "highpass=f=85,"
        "equalizer=f=210:width_type=o:width=1.2:g=2.2,"
        "equalizer=f=3600:width_type=o:width=1.4:g=2.0,"
        "acompressor=threshold=0.125:ratio=3:attack=8:release=110:makeup=1.55"
    )

    if music_files:
        subprocess.run(
            [
                "ffmpeg", "-y",
                "-i", str(raw_video),
                "-i", str(full_voice),
                "-stream_loop", "-1", "-i", str(music_files[0]),
                "-filter_complex",
                f"[0:v]{ass_filter}[v];"
                f"[1:a]{voice_fx}[va];"
                f"[2:a]highpass=f=120,lowpass=f=8500,volume=0.10[ma];"
                f"[va][ma]amix=inputs=2:duration=first:dropout_transition=2,"
                f"volume=1.92,alimiter=limit=0.95[a]",
                "-map", "[v]", "-map", "[a]",
                "-c:v", "libx264", "-preset", "fast", "-crf", "20",
                "-c:a", "aac", "-b:a", "192k", "-shortest",
                str(out_mp4),
            ],
            cwd=str(BASE_DIR),
            check=True,
        )
    else:
        subprocess.run(
            [
                "ffmpeg", "-y",
                "-i", str(raw_video),
                "-i", str(full_voice),
                "-filter_complex",
                f"[0:v]{ass_filter}[v];[1:a]{voice_fx},alimiter=limit=0.95[a]",
                "-map", "[v]", "-map", "[a]",
                "-c:v", "libx264", "-preset", "fast", "-crf", "20",
                "-c:a", "aac", "-b:a", "192k", "-shortest",
                str(out_mp4),
            ],
            cwd=str(BASE_DIR),
            check=True,
        )


def wait_for_public_url(url: str, retries: int = 10, delay_sec: int = 3) -> None:
    for attempt in range(1, retries + 1):
        try:
            r = requests.head(url, allow_redirects=True, timeout=15)
            if r.status_code == 200:
                print(f"[GITHUB RAW] URL vidéo accessible (200 OK) : {url}")
                return
            print(f"[GITHUB RAW] Tentative {attempt}/{retries} -> HTTP {r.status_code}")
        except Exception as exc:
            print(f"[GITHUB RAW] Tentative {attempt}/{retries} -> {exc}")
        time.sleep(delay_sec)
    raise RuntimeError(
        f"L'URL publique {url} reste inaccessible. Vérifie que le dépôt GitHub est bien en mode Public."
    )


def try_upload_buffer_hosted_asset(graphql_url: str, token: str, video_url: str) -> str:
    """Option de secours via uploads.buffer.com si Buffer exige un asset id hébergé."""
    org_resp = requests.post(
        graphql_url,
        headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
        json={"query": "query { account { organizations { id } } }"},
        timeout=20,
    )
    if org_resp.status_code != 200:
        return ""
    orgs = (((org_resp.json().get("data") or {}).get("account") or {}).get("organizations")) or []
    if not orgs or not orgs[0].get("id"):
        return ""
    org_id = orgs[0]["id"]

    up_resp = requests.post(
        "https://uploads.buffer.com/uploads/url",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "Prefer": "wait=55",
        },
        json={
            "url": video_url,
            "metadata": {
                "filename": Path(video_url).name,
                "organizationId": org_id,
            },
        },
        timeout=70,
    )
    if up_resp.status_code in (200, 201):
        asset_id = (up_resp.json() or {}).get("id", "")
        if asset_id:
            print(f"[BUFFER UPLOAD] Vidéo pré-hébergée sur Buffer (id={asset_id})")
            return asset_id
    elif up_resp.status_code == 202:
        asset_id = (up_resp.json() or {}).get("id", "")
        if asset_id:
            time.sleep(10)
            return asset_id
    return ""


def publish_via_buffer(video_url: str, cover_url: str, caption: str) -> None:
    wait_for_public_url(video_url)

    webhook_url = os.getenv("BUFFER_WEBHOOK_URL", "").strip()
    token = os.getenv("BUFFER_ACCESS_TOKEN", "").strip()
    channel_id = os.getenv("BUFFER_CHANNEL_ID", "").strip()
    api_mode = os.getenv("BUFFER_API_MODE", "graphql").strip().lower()
    post_mode = os.getenv("BUFFER_POST_MODE", "shareNow").strip()

    if webhook_url:
        resp = requests.post(
            webhook_url,
            json={
                "channel_id": channel_id,
                "caption": caption[:2150],
                "video_url": video_url,
                "cover_url": cover_url,
            },
            timeout=45,
        )
        resp.raise_for_status()
        print("[BUFFER WEBHOOK] Vidéo transmise avec succès.")
        return

    if not token or not channel_id:
        raise RuntimeError(
            "BUFFER_ACCESS_TOKEN ou BUFFER_CHANNEL_ID manquant dans les Secrets GitHub."
        )

    if api_mode == "rest_v1":
        resp = requests.post(
            "https://api.bufferapp.com/1/updates/create.json",
            data={
                "access_token": token,
                "profile_ids[]": channel_id,
                "text": caption[:2150],
                "media[video]": video_url,
                "media[thumbnail]": cover_url,
                "now": "true" if post_mode == "shareNow" else "false",
            },
            timeout=60,
        )
        if resp.status_code >= 400:
            raise RuntimeError(f"[BUFFER REST] Erreur {resp.status_code}: {resp.text}")
        print("[BUFFER REST] Publication programmée avec succès.")
        return

    graphql_url = os.getenv("BUFFER_API_URL", "https://api.buffer.com").strip()
    mutation = """
    mutation CreatePost($input: CreatePostInput!) {
      createPost(input: $input) {
        __typename
        ... on PostActionSuccess {
          post {
            id
            status
          }
        }
        ... on MutationError {
          message
        }
      }
    }
    """

    asset_candidates = [
        {"video": {"url": video_url, "metadata": {"thumbnailOffset": 0}}},
        {"video": {"url": video_url}},
        [{"video": {"url": video_url, "metadata": {"thumbnailOffset": 0}}}],
        [{"video": {"url": video_url}}],
    ]

    last_error = None
    tried_hosted_upload = False

    idx = 0
    while idx < len(asset_candidates):
        assets_payload = asset_candidates[idx]
        idx += 1

        variables = {
            "input": {
                "channelId": channel_id,
                "text": caption[:2150],
                "schedulingType": "automatic",
                "mode": post_mode,
                "assets": assets_payload,
            }
        }
        resp = requests.post(
            graphql_url,
            headers={
                "Authorization": f"Bearer {token}",
                "Content-Type": "application/json",
            },
            json={"query": mutation, "variables": variables},
            timeout=60,
        )

        try:
            payload = resp.json()
        except Exception:
            payload = {}

        if payload.get("errors"):
            last_error = payload["errors"]
            print(f"[BUFFER GRAPHQL] Format #{idx} refusé par le schéma : {last_error}")
            continue

        if resp.status_code >= 400:
            raise RuntimeError(f"[BUFFER GRAPHQL] HTTP {resp.status_code}: {resp.text}")

        result = (payload.get("data") or {}).get("createPost") or {}
        typename = result.get("__typename", "")

        if typename == "PostActionSuccess" and result.get("post"):
            print(
                f"[BUFFER GRAPHQL] Post créé avec succès sur le canal ...{channel_id[-6:]} "
                f"(mode={post_mode}) : {result['post']}"
            )
            return

        err_msg = result.get("message") or str(result)
        last_error = f"{typename}: {err_msg}"
        print(f"[BUFFER GRAPHQL] Essai #{idx} refusé ({last_error})")

        if typename in {"LimitReachedError", "UnauthorizedError"}:
            raise RuntimeError(f"[BUFFER GRAPHQL] Blocage compte Buffer -> {last_error}")

        if not tried_hosted_upload and idx == len(asset_candidates):
            tried_hosted_upload = True
            hosted_id = try_upload_buffer_hosted_asset(graphql_url, token, video_url)
            if hosted_id:
                asset_candidates.append({"video": {"id": hosted_id, "metadata": {"thumbnailOffset": 0}}})
                asset_candidates.append([{"video": {"id": hosted_id, "metadata": {"thumbnailOffset": 0}}}])

    raise RuntimeError(f"[BUFFER GRAPHQL] Échec de création du post Buffer. Dernière erreur : {last_error}")


async def step_generate() -> None:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    TEMP_DIR.mkdir(parents=True, exist_ok=True)
    cleanup_old_transit_videos(max_age_hours=48)
    export_greenscreen_kit()

    poulpy_dir = get_asset_subdir("poulpy", ("*.png", "*.jpg", "*.jpeg", "*.webp", "*.mp4", "*.webm"))
    found_media = [
        p.name for p in sorted(poulpy_dir.iterdir())
        if p.is_file() and p.suffix.lower() in {".png", ".jpg", ".jpeg", ".webp", ".mp4", ".webm", ".mov"}
    ] if poulpy_dir.exists() else []
    print(f"[POULPY] Médias détectés dans {poulpy_dir} -> {found_media}")

    history = load_history()
    candidates = fetch_fresh_news(history)
    chosen, plan = select_and_script_news(candidates)

    segments = [s for s in plan.get("segments", []) if s.get("text")]
    if not segments:
        raise RuntimeError("Le plan JSON généré ne contient aucun segment valide.")
    plan["segments"] = segments

    raw_voice_total = 0.0

    for i, seg in enumerate(segments):
        bg_dest = TEMP_DIR / f"bg_{i:02d}.jpg"
        generate_bg_image(
            seg.get("bg_prompt", "3D news studio"),
            seg.get("bg_query", "news"),
            plan.get("theme_color", "red_fire"),
            bg_dest,
        )
        seg["bg_path"] = bg_dest

        mp3_dest = TEMP_DIR / f"voice_{i:02d}.mp3"
        word_timings = await synthesize_segment_tts(seg["text"], mp3_dest)
        audio_dur = probe_duration(mp3_dest)
        seg["mp3_path"] = mp3_dest
        seg["word_timings"] = word_timings
        seg["audio_dur"] = audio_dur
        raw_voice_total += audio_dur

    base_pauses = [0.16 if idx == 0 else 0.06 for idx in range(len(segments))]
    extra_needed = max(0.0, MIN_VIDEO_DURATION_SEC - (COVER_INTRO_SEC + raw_voice_total + sum(base_pauses)))
    extra_per_seg = extra_needed / max(1, len(segments))

    ass_chunks = []
    cursor = COVER_INTRO_SEC

    for idx_seg, seg in enumerate(segments):
        seg["final_dur"] = seg["audio_dur"] + base_pauses[idx_seg] + extra_per_seg
        wt = seg["word_timings"]
        if not wt:
            raw_words = seg["text"].split()
            step = seg["audio_dur"] / max(1, len(raw_words))
            wt = [{"word": w, "start": k * step, "end": (k + 1) * step} for k, w in enumerate(raw_words)]

        grouped = []
        cur_grp = []
        cur_len = 0
        for item in wt:
            w_len = len(item["word"])
            if cur_grp and (len(cur_grp) >= 3 or cur_len + 1 + w_len > 15):
                grouped.append(cur_grp)
                cur_grp = [item]
                cur_len = w_len
            else:
                cur_grp.append(item)
                cur_len += (1 + w_len) if cur_len else w_len
        if cur_grp:
            grouped.append(cur_grp)

        for k, grp in enumerate(grouped):
            c_start = cursor + grp[0]["start"]
            raw_end = cursor + grp[-1]["end"] + 0.10
            if k + 1 < len(grouped):
                next_start = cursor + grouped[k + 1][0]["start"]
                if next_start - (cursor + grp[-1]["end"]) < 0.24:
                    c_end = next_start
                else:
                    c_end = min(raw_end, next_start - 0.01)
            else:
                c_end = min(raw_end, cursor + seg["final_dur"] - 0.02)

            ass_chunks.append({
                "words": [x["word"] for x in grp],
                "start": c_start,
                "end": max(c_start + 0.08, c_end),
                "highlight": seg.get("highlight_word", ""),
            })
        cursor += seg["final_dur"]

    cover_out = OUTPUT_DIR / "cover.png"
    build_cover(
        segments[0]["bg_path"],
        plan.get("cover_title", "FLASH ACTU"),
        plan.get("theme_color", "red_fire"),
        plan.get("cover_pose", "choque"),
        cover_out,
    )

    ass_path = OUTPUT_DIR / "subtitles.ass"
    write_ass_subtitles(ass_chunks, ass_path)

    final_video = OUTPUT_DIR / "final_poulpy.mp4"
    render_video(plan, ass_path, final_video)

    caption_text = plan.get("caption_seo", chosen["title"])
    (OUTPUT_DIR / "caption.txt").write_text(caption_text, encoding="utf-8")

    ts = int(time.time())
    video_filename = f"poulpy_{ts}.mp4"
    cover_filename = f"cover_{ts}.png"
    VIDEOS_IA_DIR.mkdir(parents=True, exist_ok=True)
    shutil.copy2(final_video, VIDEOS_IA_DIR / video_filename)
    shutil.copy2(cover_out, VIDEOS_IA_DIR / cover_filename)

    PENDING_POST_PATH.write_text(
        json.dumps(
            {
                "timestamp": ts,
                "video_filename": video_filename,
                "cover_filename": cover_filename,
                "caption": caption_text,
                "history_entry": {
                    "timestamp": ts,
                    "title": chosen["title"],
                    "url": chosen["url"],
                    "topic_slug": chosen["topic_slug"],
                },
            },
            ensure_ascii=False,
            indent=2,
        ),
        encoding="utf-8",
    )
    final_dur = probe_duration(final_video)
    print(f"[OK] Vidéo prête ({final_dur:.1f}s) -> videos_ia/{video_filename}")


def step_publish() -> None:
    if not PENDING_POST_PATH.exists():
        raise RuntimeError("Aucun fichier output/pending_post.json trouvé à publier.")

    meta = json.loads(PENDING_POST_PATH.read_text(encoding="utf-8"))
    repo = os.getenv("GITHUB_REPOSITORY", "").strip()
    branch = os.getenv("GITHUB_REF_NAME", "main").strip()
    if not repo:
        raise RuntimeError("Variable GITHUB_REPOSITORY absente.")

    base_raw = f"https://raw.githubusercontent.com/{repo}/{branch}/videos_ia"
    video_url = f"{base_raw}/{meta['video_filename']}"
    cover_url = f"{base_raw}/{meta['cover_filename']}"

    publish_via_buffer(video_url, cover_url, meta["caption"])

    history = load_history()
    save_history(history, meta["history_entry"])
    print("[OK] Publication Buffer validée et historique anti-doublon mis à jour.")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Agent TikTok Poulpy t'explique -> Buffer")
    parser.add_argument(
        "--step",
        choices=["generate", "publish"],
        default="generate",
        help="'generate' fabrique la vidéo ; 'publish' envoie l'URL GitHub à Buffer.",
    )
    return parser.parse_args()


if __name__ == "__main__":
    args = parse_args()
    if args.step == "generate":
        asyncio.run(step_generate())
    elif args.step == "publish":
        step_publish()
