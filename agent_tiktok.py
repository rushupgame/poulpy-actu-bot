import argparse
import array
import asyncio
import base64
import calendar
from collections import deque
import difflib
import inspect
import io
import json
import math
import os
import random
import re
import shutil
import subprocess
import time
import unicodedata
import wave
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

# Voix masculine conversationnelle HD identique au moteur Edge de SpinToKeep (vitesse naturelle +0%, 100% edge-tts)
VOICE_NAME = os.getenv("POULPY_VOICE", "fr-FR-RemyMultilingualNeural")
VOICE_FALLBACKS = ("fr-FR-RemyMultilingualNeural", "fr-FR-HenriNeural")
VOICE_RATE_HOOK = os.getenv("POULPY_VOICE_RATE_HOOK", "+0%")
VOICE_RATE_SIG = os.getenv("POULPY_VOICE_RATE_SIG", "+8%")
VOICE_PITCH_SIG = os.getenv("POULPY_VOICE_PITCH_SIG", "+0Hz")
VOICE_RATE_BODY = os.getenv("POULPY_VOICE_RATE", "+0%")
VOICE_PITCH = os.getenv("POULPY_VOICE_PITCH", "+0Hz")
STORY_ACT_MAX_SEGMENTS = int(os.getenv("POULPY_ACT_SEGMENTS", "5"))

# Durée minimale ciblée à 66.5s pour rester au-dessus de 1 min 05 s (65s)
MIN_VIDEO_DURATION_SEC = float(os.getenv("MIN_VIDEO_DURATION_SEC", "66.5"))
COVER_FRAMES = 3
COVER_INTRO_SEC = COVER_FRAMES / 30.0  # 3 frames exactes à 30 fps (0.10s) pour la miniature

# Dimensions et placements visuels optimisés (Poulpy agrandi + cover rééquilibrée + jingle 3D + emojis flottants)
POULPY_VIDEO_SCALE = int(os.getenv("POULPY_VIDEO_SCALE", "960"))
POULPY_VIDEO_Y = int(os.getenv("POULPY_VIDEO_Y", "225"))
COVER_POULPY_BOX = int(os.getenv("POULPY_COVER_BOX", "1060"))
COVER_POULPY_SCALE = int(os.getenv("POULPY_COVER_SCALE", "1035"))
COVER_POULPY_Y = int(os.getenv("POULPY_COVER_Y", "155"))
COVER_TEXT_Y_2L = int(os.getenv("POULPY_COVER_TEXT_Y_2L", "1125"))
COVER_TEXT_Y_1L = int(os.getenv("POULPY_COVER_TEXT_Y_1L", "1195"))
SIG_FX_SCALE = int(os.getenv("POULPY_SIG_FX_SCALE", "980"))
SIG_FX_Y = int(os.getenv("POULPY_SIG_FX_Y", "795"))
EMOJI_STICKER_BOX = int(os.getenv("POULPY_EMOJI_BOX", "230"))
EMOJI_LEFT_X = int(os.getenv("POULPY_EMOJI_LEFT_X", "58"))
EMOJI_RIGHT_X = int(os.getenv("POULPY_EMOJI_RIGHT_X", str(1080 - EMOJI_STICKER_BOX - 58)))
EMOJI_TOP_Y = int(os.getenv("POULPY_EMOJI_TOP_Y", "235"))
EMOJI_TARGET_MIN = int(os.getenv("POULPY_EMOJI_MIN", "5"))
EMOJI_TARGET_MAX = int(os.getenv("POULPY_EMOJI_MAX", "6"))

# Mode d'arrière-plan : "video_first" (vidéos gratuites Pixabay puis repli image IA Cloudflare / photo),
# "mix" (alterne vidéos B-roll Pixabay et images IA Cloudflare), ou "image_only"
BG_MEDIA_MODE = os.getenv("POULPY_BG_MODE", "video_first").strip().lower()

GENERIC_BROLL_ADJECTIVES = {
    "wide", "modern", "empty", "dark", "glowing", "shot", "view", "close",
    "closeup", "background", "scene", "high", "new", "big", "large", "small",
    "digital", "cinematic", "vertical", "bright", "dramatic", "abstract",
}

NON_COVER_POSES = {"salut", "outro", "tournoie"}

COVER_KEYWORD_POSE_RULES: list[tuple[tuple[str, ...], tuple[str, ...]]] = [
    (("pourquoi", "comment", "secret", "coulisse", "enquete", "enquête", "etude", "étude", "mystere", "mystère"), ("enquete", "question", "sceptique", "explique")),
    (("hausse", "explosion", "flambe", "prix", "tarif", "facture", "impot", "impôt", "taxe", "arnaque", "colere", "colère", "grève", "greve", "abus"), ("colere", "blase", "inquiet", "sceptique")),
    (("cyber", "pirate", "attaque", "alerte", "risque", "danger", "menace", "panne", "crise", "urgence", "tempete", "tempête", "meteo", "météo", "virus"), ("inquiet", "enquete", "serieux", "peur", "colere")),
    (("ia", "intelligence", "astuce", "conseil", "nouveau", "innovation", "decouverte", "découverte", "solution", "science"), ("idee", "malin", "enquete", "explique", "fier")),
    (("vraiment", "faux", "mythe", "piege", "piège", "doute", "promesse", "attention"), ("sceptique", "enquete", "question", "blase")),
    (("baisse", "chute", "perte", "fermeture", "fin", "crise", "interdit", "suppression"), ("triste", "inquiet", "blase", "serieux")),
    (("victoire", "record", "succes", "succès", "bonne nouvelle", "baisse des prix"), ("fier", "malin", "idee", "content")),
]

THEMATIC_EMOJI_POOLS: list[tuple[tuple[str, ...], tuple[str, ...]]] = [
    (("cyber", "pirate", "hack", "serveur", "donnée", "donnee", "mot de passe", "sécurité", "securite", "numérique", "numerique", "site"), ("💻", "🔒", "🛡️", "⚠️", "🤖", "📱", "🌐", "🔑")),
    (("ia", "robot", "tech", "algorithme", "application", "smartphone", "écran", "ecran", "internet", "réseau", "reseau"), ("🤖", "📱", "⚡", "💡", "💻", "🛰️", "🔍", "⚙️")),
    (("prix", "euro", "argent", "budget", "pouvoir d'achat", "inflation", "facture", "banque", "impôt", "impot", "taxe", "salaire", "coût", "cout", "dollar"), ("💶", "💸", "📈", "🧾", "🛒", "🏦", "💰", "📊")),
    (("train", "sncf", "avion", "aéroport", "aeroport", "voiture", "essence", "carburant", "route", "transport", "métro", "metro", "voyage"), ("🚄", "✈️", "🚗", "⛽", "🎫", "🧳", "🚦", "🗺️")),
    (("météo", "meteo", "pluie", "orage", "tempête", "tempete", "canicule", "chaleur", "froid", "neige", "climat", "volcan", "séisme", "seisme", "eau"), ("🌧️", "⚡", "🌡️", "🌪️", "🌋", "🌊", "☀️", "🌍")),
    (("santé", "sante", "médecin", "medecin", "hôpital", "hopital", "médicament", "medicament", "sommeil", "sport", "cerveau", "étude", "etude", "science"), ("🔬", "🏥", "💊", "🧬", "🧠", "📊", "🩺", "🏃")),
    (("magasin", "supermarché", "supermarche", "ticket", "achat", "consommateur", "alimentation", "repas", "logement", "maison", "électricité", "electricite"), ("🛒", "🧾", "🏠", "⚡", "📦", "🏷️", "🔋", "🍽️")),
    (("loi", "gouvernement", "état", "etat", "justice", "règle", "regle", "amende", "école", "ecole", "travail", "entreprise"), ("⚖️", "📋", "🏛️", "📢", "📌", "💼", "🎯", "🔍")),
]

DEFAULT_EMOJI_POOL = ("⚡", "🔍", "📊", "💡", "📌", "🎯", "📢", "⏳", "🌐")

EXCLUDED_POSE_KEYS = {
    "abc",
    "placeholder",
    "placeholderpoulpy",
    "textepoulpytexplique",
    "poulpytexplique",
    "logopoulpytexplique",
}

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

TINY_FR_WORDS = {
    "a", "à", "au", "ce", "de", "du", "en", "et", "il", "je", "la", "le",
    "ma", "me", "ne", "ni", "on", "ou", "où", "sa", "se", "si", "ta", "te",
    "tu", "un", "va", "vu", "y",
}

HOOK_STOPWORDS = TINY_FR_WORDS | {
    "les", "des", "aux", "ces", "ses", "mes", "tes", "nos", "vos", "leur", "leurs",
    "une", "dans", "pour", "avec", "sans", "sous", "vers", "chez", "par", "sur",
    "que", "qui", "quoi", "dont", "quand", "comment", "pourquoi", "est", "sont",
    "ont", "fait", "faire", "plus", "moins", "tres", "très", "tout", "tous", "toute",
    "cette", "cet", "comme", "mais", "donc", "alors", "encore", "deja", "déjà",
}

INTERROGATIVE_PREFIXES = (
    "pourquoi ", "comment ", "quand ", "combien ", "qui ", "quel ", "quelle ",
    "quels ", "quelles ", "où ", "ou ", "est-ce ", "qu'est-ce ", "qu’est-ce ",
    "faut-il ", "peut-on ", "va-t-on ", "vas-tu ", "as-tu ", "avez-vous ",
)

# Guide sémantique automatique pour toutes les poses connues (et détection auto de toute nouvelle pose)
KNOWN_POSE_GUIDES = {
    "choque": "alerte forte, record, phénomène spectaculaire, annonce choc ou statistique sidérante",
    "serieux": "explication factuelle posée, mesure officielle, cadre légal ou conséquence importante",
    "explique": "pédagogie active, décryptage clair d'un mécanisme ou d'une cause étape par étape",
    "enquete": "investigation, zoom sur un détail caché, étude précise, coulisses ou analyse technique",
    "tournoie": "rebondissement inattendu, bascule soudaine ('Mais attention...', 'Tout a changé'), effet waouh",
    "question": "interrogation franche, mystère, question d'ouverture ou question finale au public",
    "sceptique": "doute, nuance, promesse à vérifier, sourcil levé face à un paradoxe ou une limite",
    "inquiet": "préoccupation, risque cyber/météo/santé/économique, tension ou alerte à surveiller",
    "blase": "galère du quotidien, retard, hausse agaçante, ironie ou ras-le-bol léger",
    "colere": "indignation, cyberattaque/arnaque, abus manifeste, blocage ou injustice",
    "idee": "déclic, solution concrète, astuce pratique, innovation clé ou recommandation utile",
    "malin": "sourire complice yeux ouverts, stratégie habile, info insolite ou clin d'œil",
    "complice": "confidence sympathique, coulisses ou adresse directe au spectateur",
    "triste": "empathie, impact négatif, pertes subies, mauvaise nouvelle sociale ou écologique",
    "peur": "danger imminent, menace forte ou phénomène extrême",
    "fier": "succès, prouesse scientifique ou sportive, victoire ou avancée majeure",
    "facepalm": "constat absurde, erreur grossière, bug ou situation ridicule",
    "calcul": "énumération de chiffres, budget, facture ou comparaison chiffrée",
    "abandonne": "exaspération comique face à une complication excessive",
    "rire": "situation cocasse ou actu insolite légère (interdit sur un sujet grave)",
    "salut": "UNIQUEMENT pour le tout dernier segment (appel aux commentaires / au revoir)",
    "outro": "UNIQUEMENT pour le tout dernier segment (appel aux commentaires / départ final)",
    "content": (
        "UNIQUEMENT sur une vraie bonne nouvelle réjouissante "
        "(STRICTEMENT INTERDIT sur un danger, une attaque, une crise ou une statistique neutre)"
    ),
    "zen": (
        "UNIQUEMENT sur un conseil apaisant ou rassurant "
        "(max 1 fois par vidéo, interdit sur un danger ou une statistique brute)"
    ),
}

POSE_SYNONYM_CHAINS = {
    "surprise": ["choque", "tournoie", "question", "serieux"],
    "surpris": ["choque", "tournoie", "question", "serieux"],
    "alerte": ["choque", "inquiet", "colere", "serieux"],
    "etonne": ["choque", "tournoie", "question"],
    "rebondissement": ["tournoie", "choque", "sceptique"],
    "twist": ["tournoie", "choque", "malin"],
    "neutre": ["explique", "serieux", "enquete"],
    "grave": ["serieux", "inquiet", "triste"],
    "pedagogue": ["explique", "enquete", "serieux", "idee"],
    "explication": ["explique", "serieux", "enquete"],
    "analyse": ["enquete", "explique", "serieux"],
    "detective": ["enquete", "sceptique", "question"],
    "doute": ["sceptique", "question", "enquete", "blase"],
    "curieux": ["enquete", "question", "sceptique", "explique"],
    "perplexe": ["sceptique", "question", "blase"],
    "anxieux": ["inquiet", "peur", "triste", "serieux"],
    "stresse": ["inquiet", "peur", "choque"],
    "enerve": ["colere", "blase", "serieux"],
    "furieux": ["colere", "blase", "choque"],
    "agace": ["blase", "colere", "sceptique"],
    "ironique": ["malin", "sceptique", "blase"],
    "astuce": ["idee", "malin", "explique"],
    "conseil": ["idee", "explique", "zen", "serieux"],
    "heureux": ["malin", "complice", "fier", "content"],
    "joie": ["content", "fier", "malin"],
    "positif": ["malin", "idee", "complice", "content"],
    "sourire": ["malin", "complice", "content"],
    "calme": ["zen", "serieux", "explique"],
    "rassurant": ["zen", "explique", "idee", "serieux"],
    "decu": ["triste", "blase", "inquiet"],
    "desole": ["triste", "inquiet", "serieux"],
    "drole": ["rire", "malin", "tournoie"],
    "conclusion": ["salut", "outro", "question", "malin"],
    "fin": ["salut", "outro", "question"],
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


def normalize_pose_key(raw_name: str) -> str:
    """Normalise un nom de fichier ou de pose en clé sans accent ni numéro de variante."""
    base = re.sub(r"_greenscreen$", "", (raw_name or "").strip(), flags=re.IGNORECASE)
    base = unicodedata.normalize("NFKD", base.lower())
    base = "".join(ch for ch in base if not unicodedata.combining(ch))
    base = re.sub(r"[_\-\s]*\d+$", "", base)
    return re.sub(r"[^a-z]", "", base)


def is_excluded_non_pose_key(key: str) -> bool:
    """Exclut les vidéos d'habillage texte/logo (ex: textepoulpytexplique.mp4) du catalogue d'expressions."""
    if not key or key in EXCLUDED_POSE_KEYS:
        return True
    return key.startswith(("texte", "logo", "jingle", "titre"))


def discover_pose_catalog() -> dict[str, dict[str, list[Path]]]:
    """Scanne automatiquement asset/poulpy et asset/poulpy_loops pour détecter toutes les poses de Poulpy."""
    vid_exts = {".mp4", ".webm", ".mov"}
    img_exts = {".png", ".jpg", ".jpeg", ".webp"}
    folders = [
        get_asset_subdir("poulpy_loops", ("*.mp4", "*.webm", "*.mov")),
        get_asset_subdir("poulpy", ("*.mp4", "*.webm", "*.mov", "*.png", "*.jpg", "*.jpeg", "*.webp")),
    ]

    catalog: dict[str, dict[str, list[Path]]] = {}
    seen_paths: set[Path] = set()

    for folder in folders:
        if not folder.exists():
            continue
        for p in sorted(folder.iterdir()):
            if not p.is_file():
                continue
            resolved = p.resolve()
            if resolved in seen_paths:
                continue
            ext = p.suffix.lower()
            if ext not in vid_exts and ext not in img_exts:
                continue
            key = normalize_pose_key(p.stem)
            if is_excluded_non_pose_key(key):
                continue
            seen_paths.add(resolved)
            entry = catalog.setdefault(key, {"videos": [], "images": []})
            if ext in vid_exts:
                entry["videos"].append(p)
            else:
                entry["images"].append(p)

    if not catalog:
        for default_pose in ("choque", "blase", "content", "zen", "serieux", "question"):
            catalog[default_pose] = {"videos": [], "images": []}

    return dict(sorted(catalog.items()))


def resolve_sig_fx_video() -> Path | None:
    """Cherche automatiquement la vidéo d'habillage 'textepoulpytexplique.mp4' dans les dossiers assets."""
    vid_exts = {".mp4", ".mov", ".webm"}
    search_dirs = [
        get_asset_subdir("poulpy", ("*.mp4", "*.mov", "*.webm")),
        get_asset_subdir("poulpy_loops", ("*.mp4", "*.mov", "*.webm")),
        get_asset_subdir("sfx", ("*.mp4", "*.mov", "*.webm")),
        BASE_DIR / "asset",
        BASE_DIR / "assets",
        BASE_DIR,
    ]
    target_keys = {"textepoulpytexplique", "logopoulpytexplique"}
    for folder in search_dirs:
        if not folder.exists():
            continue
        for p in sorted(folder.iterdir()):
            if p.is_file() and p.suffix.lower() in vid_exts:
                if normalize_pose_key(p.stem) in target_keys:
                    return p
    return None


def match_available_pose(pose: str, catalog: dict[str, dict[str, list[Path]]]) -> str:
    clean = normalize_pose_key(pose)
    if clean in catalog:
        return clean

    for candidate in POSE_SYNONYM_CHAINS.get(clean, []):
        if candidate in catalog:
            return candidate

    for preferred in ("explique", "serieux", "enquete", "question", "choque"):
        if preferred in catalog:
            return preferred

    return next(iter(catalog.keys()))


def build_pose_prompt_rules(catalog: dict[str, dict[str, list[Path]]]) -> tuple[str, str]:
    pose_names = list(catalog.keys())
    poses_json_list = json.dumps(pose_names, ensure_ascii=False)
    rule_lines = []
    for p in pose_names:
        desc = KNOWN_POSE_GUIDES.get(
            p,
            f"utilise cette expression lorsque l'émotion ou l'action du segment correspond clairement à '{p}'",
        )
        rule_lines.append(f'   - "{p}" : {desc}.')
    return poses_json_list, "\n".join(rule_lines)


def diversify_segment_poses(plan: dict, catalog: dict[str, dict[str, list[Path]]]) -> None:
    """
    Valide toutes les poses, empêche deux poses identiques consécutives, réserve salut/outro
    au dernier segment, et limite la sur-répétition d'une même pose quand le catalogue est riche.
    """
    plan["cover_pose"] = match_available_pose(plan.get("cover_pose", "choque"), catalog)
    segments = plan.get("segments", [])
    n_seg = len(segments)
    available = [p for p in catalog.keys() if p not in {"salut", "outro"}] or list(catalog.keys())
    max_per_pose = 2 if len(available) >= 9 else (3 if len(available) >= 6 else 99)

    rotation_pool = [
        p for p in (
            "explique", "enquete", "serieux", "sceptique", "inquiet",
            "question", "tournoie", "idee", "malin", "colere", "triste", "blase", "choque",
        )
        if p in catalog
    ] + [p for p in available if p not in {"content", "zen"}]

    counts: dict[str, int] = {}
    prev_pose = ""

    for idx, seg in enumerate(segments):
        is_last = idx == n_seg - 1
        pose = match_available_pose(seg.get("pose", "serieux"), catalog)

        if is_last:
            if "salut" in catalog and pose not in {"salut", "outro"}:
                pose = "salut"
            elif "outro" in catalog and pose not in {"salut", "outro"}:
                pose = "outro"
        elif pose in {"salut", "outro"} and len(available) > 1:
            pose = match_available_pose("explique", catalog)

        next_raw = match_available_pose(segments[idx + 1].get("pose", ""), catalog) if not is_last else ""
        need_swap = (pose == prev_pose and len(available) > 1) or (
            not is_last and counts.get(pose, 0) >= max_per_pose
        )

        if need_swap:
            candidates_sorted = sorted(
                rotation_pool or available,
                key=lambda cand: (counts.get(cand, 0), rotation_pool.index(cand) if cand in rotation_pool else 99),
            )
            for alt in candidates_sorted:
                if alt != prev_pose and alt != next_raw and alt not in {"salut", "outro"}:
                    pose = alt
                    break

        seg["pose"] = pose
        counts[pose] = counts.get(pose, 0) + 1
        prev_pose = pose


def select_varied_cover_pose(
    plan: dict,
    catalog: dict[str, dict[str, list[Path]]],
    history: list | None = None,
    chosen_news: dict | None = None,
) -> str:
    """
    Sélectionne une expression de cover variée et pertinente :
    - Écarte les poses de mouvement/fin inadaptées en miniature fixe (salut, outro, tournoie).
    - Évite de répéter les poses des dernières vidéos publiées.
    - Empêche le réflexe systématique 'choque' en valorisant l'émotion spécifique du sujet.
    """
    cover_pool = [p for p in catalog.keys() if p not in NON_COVER_POSES] or list(catalog.keys())
    raw_cover = match_available_pose(plan.get("cover_pose", ""), catalog)
    if raw_cover not in cover_pool:
        raw_cover = cover_pool[0]

    recent_covers: list[str] = []
    for h in (history or [])[-4:]:
        cp = normalize_pose_key(h.get("cover_pose", ""))
        if cp:
            recent_covers.append(cp)
    recent_block = set(recent_covers[-2:]) if len(cover_pool) > 2 else set(recent_covers[-1:])

    title_txt = ((chosen_news or {}).get("title", "") + " " + plan.get("hook_question", "") + " " + plan.get("cover_title", "")).lower()
    seed_val = sum((idx + 1) * ord(ch) for idx, ch in enumerate(title_txt)) if title_txt else int(time.time())

    contextual_matches: list[str] = []
    for kw_tuple, pose_tuple in COVER_KEYWORD_POSE_RULES:
        if any(kw.lower() in title_txt for kw in kw_tuple):
            for candidate in pose_tuple:
                if candidate in cover_pool and candidate not in contextual_matches:
                    contextual_matches.append(candidate)

    opening_poses: list[str] = []
    for seg in (plan.get("segments") or [])[:5]:
        sp = match_available_pose(seg.get("pose", ""), catalog)
        if sp in cover_pool and sp != "choque" and sp not in opening_poses:
            opening_poses.append(sp)

    overused_choque = (raw_cover == "choque" and len(cover_pool) > 1 and (seed_val % 6 != 0))
    needs_replacement = (raw_cover in recent_block) or overused_choque

    if not needs_replacement:
        plan["cover_pose"] = raw_cover
        return raw_cover

    ranked_alternatives = [
        p for p in (contextual_matches + opening_poses)
        if p not in recent_block and (p != "choque" or not overused_choque)
    ]
    if ranked_alternatives:
        chosen_pose = ranked_alternatives[seed_val % len(ranked_alternatives)]
        plan["cover_pose"] = chosen_pose
        return chosen_pose

    fallback_pool = [
        p for p in cover_pool
        if p not in recent_block and p not in {"choque", "zen", "content"}
    ] or [p for p in cover_pool if p not in recent_block] or cover_pool

    chosen_pose = fallback_pool[seed_val % len(fallback_pool)]
    plan["cover_pose"] = chosen_pose
    return chosen_pose


def _clean_hook_sentence(raw_hook: str) -> str:
    """Nettoie une phrase d'accroche (retire émojis initiaux, hashtags et 'Poulpy t'explique')."""
    txt = (raw_hook or "").strip()
    txt = re.sub(r"\s*#\S+", "", txt).strip()
    txt = re.sub(r"^[^\wÀ-ÿ«\"']+", "", txt).strip()
    txt = re.sub(r"\s*poulpy\s+t['’]explique\s*[!?.…]*\s*$", "", txt, flags=re.IGNORECASE).strip()
    if not txt:
        return ""

    low = txt.lower()
    is_question = low.startswith(INTERROGATIVE_PREFIXES) or "?" in txt
    txt = txt.rstrip(" .,:;!?\t")
    if not txt:
        return ""
    return f"{txt} ?" if is_question else f"{txt} !"


def _pick_strong_highlight_word(hook_sentence: str, current_hi: str) -> str:
    """Vérifie que highlight_word figure bien dans l'accroche finale, sinon choisit le mot fort principal."""
    tokens = [re.sub(r"^[^\wÀ-ÿ]+|[^\wÀ-ÿ]+$", "", w) for w in hook_sentence.split()]
    tokens = [t for t in tokens if t]
    cur_clean = re.sub(r"\W+", "", (current_hi or "").lower())

    for t in tokens:
        if cur_clean and re.sub(r"\W+", "", t.lower()) == cur_clean:
            return t

    candidates = [
        t for t in tokens
        if t.lower() not in HOOK_STOPWORDS and t.lower() not in {"poulpy", "explique"}
    ]
    if candidates:
        return max(candidates, key=len)
    return tokens[0] if tokens else ""


def synchronize_hook_and_caption(plan: dict) -> None:
    """
    Aligne l'intro parlée du Segment 1 sur la meilleure accroche grand public ('hook_question'
    ou 1re ligne de 'caption_seo') suivie de 'Poulpy t'explique !'.
    """
    segments = plan.get("segments") or []
    if not segments:
        return

    caption_raw = (plan.get("caption_seo") or "").strip()
    caption_lines = [ln.strip() for ln in caption_raw.splitlines()]
    first_caption_line = next((ln for ln in caption_lines if ln), "")

    hook_from_field = _clean_hook_sentence(plan.get("hook_question", ""))
    hook_from_caption = _clean_hook_sentence(first_caption_line)
    hook_from_seg0 = _clean_hook_sentence(segments[0].get("text", ""))

    chosen_hook = ""
    for candidate in (hook_from_field, hook_from_caption, hook_from_seg0):
        wc = len(candidate.split())
        if 4 <= wc <= 15:
            chosen_hook = candidate
            break
    if not chosen_hook:
        chosen_hook = hook_from_field or hook_from_caption or hook_from_seg0

    if not chosen_hook:
        return

    plan["hook_question"] = chosen_hook
    segments[0]["text"] = f"{chosen_hook} Poulpy t'explique !"
    segments[0]["highlight_word"] = _pick_strong_highlight_word(
        chosen_hook,
        segments[0].get("highlight_word", ""),
    )

    if caption_raw:
        raw_lines = caption_raw.splitlines()
        for idx_ln, ln in enumerate(raw_lines):
            if ln.strip():
                lead_emoji_match = re.match(r"^([^\wÀ-ÿ«\"']+)", ln.strip())
                emoji_prefix = lead_emoji_match.group(1).strip() if lead_emoji_match else "🚨"
                if not hook_from_caption or len(hook_from_caption.split()) < 4:
                    raw_lines[idx_ln] = f"{emoji_prefix} {chosen_hook}"
                    plan["caption_seo"] = "\n".join(raw_lines)
                break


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
        json.dumps(history[-90:], ensure_ascii=False, indent=2),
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
        print("[RSS] Heure creuse détectée, élargissement à 240 minutes (4h).")
        fresh = collect(max_age_minutes=240)
    if len(fresh) < 2:
        print("[RSS] Matinée/week-end calme, élargissement à 720 minutes (12h).")
        fresh = collect(max_age_minutes=720)
    if not fresh:
        print("[RSS] Dernier filet de sécurité : élargissement à 1440 minutes (24h, hors sujets déjà traités).")
        fresh = collect(max_age_minutes=1440)
    if not fresh:
        raise RuntimeError("Aucune actualité récente non traitée trouvée dans les flux RSS sur 24h.")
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
    max_output_tokens: int = 3400,
    min_needed_tokens: int = 900,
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
                    "\nIMPORTANT : sois ultra-concis dans bg_prompt (6 mots anglais max) et compacte le JSON "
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


def select_and_script_news(
    candidates: list,
    pose_catalog: dict[str, dict[str, list[Path]]],
    history: list | None = None,
) -> tuple[dict, dict]:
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
        f"Contenu extrait : {article_text[:4000]}"
    )

    poses_json_list, pose_rules_block = build_pose_prompt_rules(pose_catalog)
    recent_covers = {normalize_pose_key(h.get("cover_pose", "")) for h in (history or [])[-3:] if h.get("cover_pose")}
    cover_example_pool = [
        p for p in ("enquete", "inquiet", "sceptique", "colere", "question", "idee", "malin", "blase", "serieux")
        if p in pose_catalog and p not in recent_covers
    ] or [p for p in pose_catalog.keys() if p not in NON_COVER_POSES and p != "choque"] or list(pose_catalog.keys())
    sample_cover_pose = cover_example_pool[sum(ord(c) for c in chosen["title"]) % len(cover_example_pool)]
    sample_hook_pose = "enquete" if "enquete" in pose_catalog else sample_cover_pose

    script_prompt = f"""
Génère en JSON strict le paquet de production d'une vidéo TikTok 'Poulpy t'explique' de 1 minute 08 à 1 minute 14 (~225 à 245 mots parlés au total).
Règles impératives :
1. FIDÉLITÉ & ZÉRO RÉPÉTITION : utilise UNIQUEMENT les faits présents dans la source fournie (n'invente aucun chiffre). INTERDICTION de répéter deux fois la même statistique ou la même idée reformulée ailleurs dans la vidéo.
2. ACCROCHE D'OUVERTURE LIMPIDE ("hook_question", générée EN PREMIER dans le JSON) :
   - C'est la toute première phrase entendue dans la vidéo (juste avant "Poulpy t'explique !") ET l'accroche de la description TikTok.
   - Elle doit être AUSSI CLAIRE, SIMPLE ET GRAND PUBLIC qu'un excellent titre TikTok (ex: "Pourquoi les cyberattaques explosent en fin d'année ?", "Pourquoi les billets de train augmentent encore cet hiver ?", "Comment des pirates ont ciblé Fnac, Ikea et le PSG ?").
   - SUJET EXPLICITE OBLIGATOIRE : nomme clairement le vrai sujet concret dès les premiers mots (jamais un mot vague ou tronqué comme "une attaque" ou "cette mesure").
   - ENJEU GLOBAL & ZÉRO ÉNIGME : pose la grande question centrale de l'actu ("Pourquoi...", "Comment...", "Qu'est-ce qui...") en 7 à 11 mots simples, sans émoji et sans écrire "Poulpy t'explique" dedans.
3. PARLÉ 100 % HUMAIN, CONVERSATIONNEL ET FLUIDE (COMME UN AMI QUI RACONTE UNE HISTOIRE) :
   - ATTENTION : les segments 2 à 15 vont être lus D'UNE SEULE TRAITE CONTINUE par une voix neuronale humaine. Ils doivent donc former UNE SEULE HISTOIRE FLUIDE où les phrases s'enchaînent naturellement d'un segment au suivant (PAS une liste robotique de 14 dépêches indépendantes !).
   - Parle comme un créateur français chaleureux qui explique une actu à un ami en face de lui : vraies phrases complètes (sujet + verbe), rythme varié (alterne phrases courtes percutantes et phrases explicatives souples), tutoiement naturel ("tu", "t'imagines", "pour toi").
   - INTERDIT : phrases télégraphiques sans verbe, ton administratif froid, jargon obscur (traduis en français simple : "piratages de sites" au lieu de "défaçages", "logiciels d'attaque" au lieu de "cadres offensifs"), et tics répétitifs (maximum 2 connecteurs du type "En fait," ou "Résultat," sur toute la vidéo).
   - Ponctue soigneusement chaque fin de segment par un point ".", "!" ou "?" et place des virgules uniquement là où un humain reprend naturellement sa respiration.
   - Arrondis les décimales lourdes à l'oral (ex: "près de 32 pour cent"). Écris les nombres suivis de "pour cent", "euros" ou "dollars" en toutes lettres (ex: "60 pour cent", "50 euros").
4. PROGRESSION NARRATIVE EN 15 SEGMENTS LIÉS ENTRE EUX :
   - Segment 1 : reprend EXACTEMENT "hook_question" suivi de " Poulpy t'explique !"
   - Acte 1 — Segments 2 à 5 (~15 à 18 mots par segment) : raconte concrètement ce qui vient de se passer (qui, quoi, où, quand) comme le début d'une histoire vivante.
   - Acte 2 — Segments 6 à 10 (~15 à 18 mots par segment) : explique simplement les coulisses, la cause précise et le fonctionnement sans aucun jargon.
   - Acte 3 — Segments 11 à 14 (~15 à 18 mots par segment) : donne le chiffre ou l'exemple le plus parlant et explique ce que ça change concrètement dans notre quotidien.
   - Segment 15 (~13 à 16 mots) : question simple, chaleureuse et proche du quotidien des gens pour donner envie de partager son avis en commentaire.
5. "cover_title" : 2 ou 3 mots COURTS EN FRANÇAIS et EN MAJUSCULES sans émoji (ex: "ALERTE CYBER", "PRIX DU TRAIN", "KILAUEA EN FEU").
6. "theme_color" : une valeur parmi ["red_fire", "emerald_green", "neon_purple", "steel_blue"].
7. "visual_topic_en" : le sujet visuel concret global de la vidéo en 2 ou 3 mots anglais physiques (ex: "server room datacenter", "high speed train").
8. VARIÉTÉ & COHÉRENCE DES POSES ("cover_pose" et chaque "pose" de segment, exactement parmi {poses_json_list}) :
{pose_rules_block}
   - Pour "cover_pose" : INTERDICTION de mettre systématiquement "choque" (et n'utilise ni "salut", ni "outro", ni "tournoie" en cover). Choisis l'expression la plus parlante selon l'angle du sujet.
   - Exploite toute la palette d'expressions sur les 15 segments : ne mets jamais deux fois la même pose d'affilée et évite de réutiliser une pose plus de 2 fois dans la vidéo.
9. "highlight_word" : 1 mot fort présent exactement dans "text" du segment à mettre en valeur.
10. "topic_emoji" : 1 seul émoji visuel concret et varié illustrant précisément l'idée ou l'objet du segment (change d'émoji à chaque segment).
11. "bg_prompt" : décor grand angle en anglais (10 à 14 mots) différent à chaque segment, lié au sujet, SANS aucun humain ni silhouette, SANS texte ni poulpe.
12. "bg_query" : 2 ou 3 mots anglais simples d'OBJETS, LIEUX OU ACTIONS PHYSIQUES CONCRETS idéaux pour chercher une vidéo stock B-roll sur Pixabay (ex: "server room", "high speed train", "supermarket checkout" — JAMAIS de mots abstraits).

Format JSON attendu :
{{
  "hook_question": "Pourquoi les cyberattaques explosent partout en fin d'année ?",
  "cover_title": "ALERTE CYBER",
  "theme_color": "steel_blue",
  "cover_pose": "{sample_cover_pose}",
  "visual_topic_en": "datacenter server cybersecurity",
  "caption_seo": "🚨 Pourquoi les cyberattaques explosent partout en fin d'année ?\\n\\n📌 Ce qu'il faut retenir :\\n• Point 1\\n• Point 2\\n• Point 3\\n\\nSource : ...\\nTu as déjà été ciblé ? Dis-le en commentaire 👇\\n\\n#poulpytexplique #actualites #decryptage #france #info",
  "segments": [
    {{
      "text": "Pourquoi les cyberattaques explosent partout en fin d'année ? Poulpy t'explique !",
      "pose": "{sample_hook_pose}",
      "highlight_word": "cyberattaques",
      "topic_emoji": "💻",
      "bg_prompt": "wide shot of glowing server racks inside dark modern datacenter, blue light, no people, no text",
      "bg_query": "datacenter server"
    }}
  ]
}}
"""
    plan = ask_groq_json(
        client=client,
        candidate_models=candidate_models,
        temperature=0.45,
        max_output_tokens=3600,
        min_needed_tokens=950,
        system_prompt=script_prompt,
        user_prompt=source_context,
    )

    synchronize_hook_and_caption(plan)
    total_words = sum(len(s.get("text", "").split()) for s in plan.get("segments", []))
    print(f"[SCRIPT] Premier jet : {len(plan.get('segments', []))} segments, {total_words} mots. Hook : {plan.get('hook_question')}")

    if total_words < 208 or len(plan.get("segments", [])) < 13:
        saved_hook = plan.get("hook_question", "")
        print("[SCRIPT] Texte un peu court pour >1m05s à vitesse naturelle, enrichissement via Groq...")
        try:
            plan = ask_groq_json(
                client=client,
                candidate_models=candidate_models,
                temperature=0.45,
                max_output_tokens=3800,
                min_needed_tokens=1000,
                system_prompt=script_prompt,
                user_prompt=(
                    f"{source_context}\n\n"
                    f"Ton premier jet faisait seulement {total_words} mots. "
                    f"Conserve exactement cette accroche limpide pour hook_question : \"{saved_hook}\" "
                    f"(et Segment 1 = \"{saved_hook} Poulpy t'explique !\"), "
                    f"mais développe les segments 2 à 15 comme une histoire parlée fluide et naturelle "
                    f"avec des détails concrets supplémentaires de l'article pour atteindre environ 230 à 245 mots sur 15 segments."
                ),
            )
            if saved_hook and not plan.get("hook_question"):
                plan["hook_question"] = saved_hook
            synchronize_hook_and_caption(plan)
            new_words = sum(len(s.get("text", "").split()) for s in plan.get("segments", []))
            print(f"[SCRIPT] Jet enrichi : {len(plan.get('segments', []))} segments, {new_words} mots.")
        except Exception as exc:
            print(f"[SCRIPT] Conservation du premier jet ({exc})")

    diversify_segment_poses(plan, pose_catalog)
    chosen_cover_pose = select_varied_cover_pose(plan, pose_catalog, history=history, chosen_news=chosen)
    print(f"[COVER POSE] Expression retenue pour la miniature : {chosen_cover_pose}")
    return chosen, plan


def ensure_bg_vignette_png() -> Path:
    """Crée et met en cache le calque RGBA d'assombrissement (contraste Poulpy + lisibilité sous-titres) pour les fonds vidéo."""
    vig_path = TEMP_DIR / "bg_vignette_1080x1920.png"
    if vig_path.exists() and vig_path.stat().st_size > 1024:
        return vig_path

    overlay = Image.new("RGBA", (1080, 1920), (0, 0, 0, 34))
    odraw = ImageDraw.Draw(overlay)
    for y in range(1000, 1920):
        ratio = (y - 1000) / 920.0
        alpha = int(34 + 128 * (ratio ** 1.25))
        odraw.line([(0, y), (1080, y)], fill=(0, 0, 0, min(176, alpha)))
    overlay.save(vig_path, "PNG")
    return vig_path


def polish_bg_image(img: Image.Image, blur_radius: float) -> Image.Image:
    """Recadre en 9:16, floute légèrement l'arrière-plan et assombrit la zone remontée des sous-titres."""
    img = ImageOps.fit(img.convert("RGB"), (1080, 1920), method=Image.Resampling.LANCZOS)
    if blur_radius > 0:
        img = img.filter(ImageFilter.GaussianBlur(radius=blur_radius))

    rgba = img.convert("RGBA")
    overlay = Image.open(ensure_bg_vignette_png()).convert("RGBA")
    return Image.alpha_composite(rgba, overlay).convert("RGB")


def _build_bg_tag_filters(visual_topic_en: str, bg_query: str) -> tuple[set[str], set[str]]:
    context_low = f"{visual_topic_en} {bg_query}".lower()
    raw_banned = {
        "portrait", "selfie", "face", "headshot", "model", "bride", "wedding",
        "christmas", "advent", "santa", "easter", "halloween", "baby", "gift",
        "flower", "flowers", "blossom", "petal", "flora", "butterfly", "insect",
        "makeup", "lipstick", "dance", "dancing", "yoga",
    }
    banned_tags = {t for t in raw_banned if t not in context_low}
    human_tags = {
        "person", "woman", "man", "girl", "boy", "people", "talking", "interview",
        "silhouette", "hoodie", "walking", "pedestrian", "human", "smiling", "couple",
    }
    return banned_tags, human_tags


def _build_broll_queries(bg_query: str, visual_topic_en: str) -> list[str]:
    """Construit une cascade de requêtes courtes et concrètes (1 à 3 mots) optimisées pour Pixabay Videos."""
    raw_q = [w for w in re.findall(r"[a-zA-Z0-9]+", (bg_query or "").lower()) if len(w) > 1]
    raw_t = [w for w in re.findall(r"[a-zA-Z0-9]+", (visual_topic_en or "").lower()) if len(w) > 1]

    q_nouns = [w for w in raw_q if w not in GENERIC_BROLL_ADJECTIVES] or raw_q
    t_nouns = [w for w in raw_t if w not in GENERIC_BROLL_ADJECTIVES] or raw_t

    raw_candidates: list[str] = []
    if q_nouns:
        raw_candidates.append(" ".join(q_nouns[:3]))
    if len(q_nouns) >= 3:
        raw_candidates.append(" ".join(q_nouns[:2]))
        raw_candidates.append(" ".join(q_nouns[1:3]))
    if len(q_nouns) == 2:
        raw_candidates.append(" ".join(q_nouns))
    if t_nouns and q_nouns:
        if t_nouns[0] not in q_nouns[:2]:
            raw_candidates.append(f"{t_nouns[0]} {q_nouns[0]}")
    if t_nouns:
        raw_candidates.append(" ".join(t_nouns[:2]))
    for w in q_nouns + t_nouns:
        if w not in GENERIC_BROLL_ADJECTIVES and len(w) >= 3:
            raw_candidates.append(w)

    deduped: list[str] = []
    seen: set[str] = set()
    for c in raw_candidates:
        c_clean = c.strip()
        if c_clean and c_clean not in seen:
            seen.add(c_clean)
            deduped.append(c_clean)
    return deduped


def _validate_and_extract_video_cover(video_path: Path, cover_jpg_dest: Path) -> bool:
    """Vérifie que le fichier vidéo téléchargé est décodable par FFmpeg et extrait une miniature 9:16 propre."""
    if not video_path.exists() or video_path.stat().st_size < 15_000:
        return False

    raw_frame = video_path.with_suffix(".probe_frame.jpg")
    try:
        for seek_s in ("0.35", "0.0"):
            res = subprocess.run(
                [
                    "ffmpeg", "-y", "-v", "error",
                    "-ss", seek_s, "-i", str(video_path),
                    "-frames:v", "1", str(raw_frame),
                ],
                check=False,
            )
            if res.returncode == 0 and raw_frame.exists() and raw_frame.stat().st_size > 1024:
                img = Image.open(raw_frame)
                polish_bg_image(img, blur_radius=2.6).save(cover_jpg_dest, "JPEG", quality=90)
                raw_frame.unlink(missing_ok=True)
                return True
    except Exception:
        pass

    raw_frame.unlink(missing_ok=True)
    return False


def _download_stream_to_file(url: str, dest: Path, max_bytes: int = 28_000_000) -> bool:
    """Télécharge un clip vidéo MP4 en streaming avec plafond de sécurité anti-4K."""
    try:
        with requests.get(url, stream=True, timeout=30) as resp:
            if resp.status_code != 200:
                return False
            clen = int(resp.headers.get("Content-Length") or 0)
            if clen > max_bytes:
                return False
            total = 0
            with open(dest, "wb") as fh:
                for chunk in resp.iter_content(chunk_size=65536):
                    if not chunk:
                        continue
                    total += len(chunk)
                    if total > max_bytes:
                        fh.close()
                        dest.unlink(missing_ok=True)
                        return False
                    fh.write(chunk)
        return dest.exists() and dest.stat().st_size > 15_000
    except Exception:
        dest.unlink(missing_ok=True)
        return False


def _pick_best_pixabay_mp4(videos_dict: dict) -> tuple[str, bool]:
    """Sélectionne le flux MP4 optimal sur Pixabay Videos ('medium' 720p ou 'large' 1080p léger)."""
    if not isinstance(videos_dict, dict):
        return "", False

    for tier_name in ("medium", "large", "small"):
        tier = videos_dict.get(tier_name) or {}
        url = (tier.get("url") or "").strip()
        if not url:
            continue
        size_b = int(tier.get("size") or 0)
        if size_b > 26_000_000:
            continue
        w = int(tier.get("width") or 0)
        h = int(tier.get("height") or 0)
        return url, (h >= w and h > 0)
    return "", False


def try_fetch_free_bg_video(
    bg_query: str,
    visual_topic_en: str,
    video_dest: Path,
    cover_jpg_dest: Path,
    used_ids: set[str],
) -> bool:
    """
    Cherche une vidéo B-roll gratuite et libre de droits à 0 € :
    1) Pixabay Videos API (via la clé PIXABAY_API_KEY existante).
    2) Dossier local optionnel asset/bg_videos/ si présent.
    """
    banned_tags, human_tags = _build_bg_tag_filters(visual_topic_en, bg_query)
    queries = _build_broll_queries(bg_query, visual_topic_en)

    pixabay_key = os.getenv("PIXABAY_API_KEY", "").strip()
    if pixabay_key:
        for q_str in queries[:6]:
            try:
                r = requests.get(
                    "https://pixabay.com/api/videos/",
                    params={
                        "key": pixabay_key,
                        "q": q_str[:95],
                        "video_type": "all",
                        "safesearch": "true",
                        "per_page": 25,
                    },
                    timeout=20,
                )
                if r.status_code != 200:
                    continue
                hits = r.json().get("hits", [])
                ranked_candidates: list[tuple[int, int, int, str, str]] = []

                for idx_h, h in enumerate(hits):
                    vid_id = f"pixabay_v_{h.get('id', '')}"
                    dur = float(h.get("duration") or 0)
                    if not h.get("id") or vid_id in used_ids or dur < 3.0 or dur > 120.0:
                        continue
                    htags = {t.strip().lower() for t in (h.get("tags") or "").split(",") if t.strip()}
                    if htags & banned_tags:
                        continue
                    mp4_url, is_portrait = _pick_best_pixabay_mp4(h.get("videos", {}))
                    if not mp4_url:
                        continue
                    no_human_score = 0 if (htags & human_tags) else 1
                    portrait_score = 1 if is_portrait else 0
                    ranked_candidates.append((no_human_score, portrait_score, -idx_h, vid_id, mp4_url))

                ranked_candidates.sort(reverse=True)
                for _, _, _, chosen_id, mp4_url in ranked_candidates[:2]:
                    if _download_stream_to_file(mp4_url, video_dest) and _validate_and_extract_video_cover(video_dest, cover_jpg_dest):
                        used_ids.add(chosen_id)
                        print(f"[BG VIDEO] Pixabay '{q_str}' -> {video_dest.name}")
                        return True
                    video_dest.unlink(missing_ok=True)
            except Exception as exc:
                print(f"[PIXABAY VIDEO] Essai '{q_str}' ignoré ({exc})")

    local_bg_dir = get_asset_subdir("bg_videos", ("*.mp4", "*.mov", "*.webm"))
    if local_bg_dir.exists():
        local_clips = [
            p for p in sorted(local_bg_dir.iterdir())
            if p.is_file() and p.suffix.lower() in {".mp4", ".mov", ".webm"}
        ]
        for clip in local_clips:
            cid = f"local_v_{clip.name}"
            if cid not in used_ids:
                shutil.copy2(clip, video_dest)
                if _validate_and_extract_video_cover(video_dest, cover_jpg_dest):
                    used_ids.add(cid)
                    print(f"[BG VIDEO] Boucle locale -> {clip.name}")
                    return True
                video_dest.unlink(missing_ok=True)

    return False


def generate_bg_image(
    prompt: str,
    bg_query: str,
    visual_topic_en: str,
    theme_color: str,
    dest: Path,
    used_ids: set[str] | None = None,
) -> Path:
    if used_ids is None:
        used_ids = set()

    cf_account = os.getenv("CF_ACCOUNT_ID", "").strip()
    cf_token = os.getenv("CF_API_TOKEN", "").strip()

    if cf_account and cf_token:
        cf_url = (
            f"https://api.cloudflare.com/client/v4/accounts/{cf_account}"
            f"/ai/run/@cf/black-forest-labs/flux-1-schnell"
        )
        full_prompt = (
            f"{prompt}, wide angle environment shot, vertical 9:16 composition, "
            f"cinematic lighting, shallow depth of field, no people, no silhouette, no faces, no text, no watermark"
        )
        try:
            resp = requests.post(
                cf_url,
                headers={"Authorization": f"Bearer {cf_token}"},
                json={"prompt": full_prompt, "steps": 4, "width": 576, "height": 1024},
                timeout=45,
            )
            if resp.status_code != 200:
                resp = requests.post(
                    cf_url,
                    headers={"Authorization": f"Bearer {cf_token}"},
                    json={"prompt": full_prompt, "steps": 4},
                    timeout=45,
                )
            if resp.status_code == 200:
                ctype = resp.headers.get("Content-Type", "")
                if "application/json" in ctype:
                    b64 = resp.json().get("result", {}).get("image", "")
                    raw_bytes = base64.b64decode(b64)
                else:
                    raw_bytes = resp.content
                img = Image.open(io.BytesIO(raw_bytes))
                polish_bg_image(img, blur_radius=2.0).save(dest, "JPEG", quality=92)
                return dest
            print(f"[CLOUDFLARE AI] Code {resp.status_code}: {resp.text[:180]}")
        except Exception as exc:
            print(f"[CLOUDFLARE AI] Indisponible, passage au secours ({exc})")

    pixabay_key = os.getenv("PIXABAY_API_KEY", "").strip()
    if pixabay_key:
        banned_tags, human_tags = _build_bg_tag_filters(visual_topic_en, bg_query)
        search_attempts = [
            (bg_query.strip(), "vertical"),
            (f"{visual_topic_en} {bg_query}".strip(), "vertical"),
            (bg_query.strip(), "all"),
            (f"{visual_topic_en} {bg_query}".strip(), "all"),
            (visual_topic_en.strip(), "all"),
        ]

        for q_str, orient in search_attempts:
            if not q_str:
                continue
            try:
                r = requests.get(
                    "https://pixabay.com/api/",
                    params={
                        "key": pixabay_key,
                        "q": q_str[:95],
                        "orientation": orient,
                        "image_type": "photo",
                        "safesearch": "true",
                        "per_page": 25,
                    },
                    timeout=20,
                )
                if r.status_code != 200:
                    continue
                hits = r.json().get("hits", [])
                valid_hits = []
                no_human_hits = []
                for h in hits:
                    u = h.get("largeImageURL") or h.get("webformatURL")
                    hit_key = f"pixabay_i_{h.get('id') or h.get('pageURL') or u or ''}"
                    if not u or not hit_key or hit_key in used_ids:
                        continue
                    htags = {t.strip().lower() for t in h.get("tags", "").split(",")}
                    if htags & banned_tags:
                        continue
                    valid_hits.append((hit_key, u))
                    if not (htags & human_tags):
                        no_human_hits.append((hit_key, u))

                chosen_pool = no_human_hits or valid_hits
                if chosen_pool:
                    chosen_key, img_url = chosen_pool[0]
                    used_ids.add(chosen_key)
                    img_bytes = requests.get(img_url, timeout=20).content
                    img = Image.open(io.BytesIO(img_bytes))
                    polish_bg_image(img, blur_radius=4.2).save(dest, "JPEG", quality=90)
                    return dest
            except Exception as exc:
                print(f"[PIXABAY] Essai '{q_str}' ({orient}) échoué ({exc})")

    top_c, bot_c = THEME_PALETTES.get(theme_color, THEME_PALETTES["red_fire"])
    grad = Image.new("RGB", (1080, 1920))
    draw = ImageDraw.Draw(grad)
    for y in range(1920):
        ratio = y / 1919
        c = tuple(int(top_c[i] * (1 - ratio) + bot_c[i] * ratio) for i in range(3))
        draw.line([(0, y), (1080, y)], fill=c)
    grad.save(dest, "JPEG", quality=90)
    return dest


def acquire_segment_background(
    seg_idx: int,
    prompt: str,
    bg_query: str,
    visual_topic_en: str,
    theme_color: str,
    used_ids: set[str],
) -> dict:
    """
    Fournit l'arrière-plan d'un segment à 0 € :
    - 'video_first' (défaut) : cherche une vraie vidéo B-roll gratuite via Pixabay Vidéos,
      et bascule automatiquement sur une image IA Cloudflare / photo animée si aucun clip propre ne correspond.
    - 'mix' : alterne vidéos B-roll (2 segments sur 3) et illustrations IA Cloudflare (1 segment sur 3).
    - 'image_only' : conserve uniquement les images animées par zoompan.
    """
    jpg_dest = TEMP_DIR / f"bg_{seg_idx:02d}.jpg"
    vid_dest = TEMP_DIR / f"bg_{seg_idx:02d}.mp4"

    want_video = BG_MEDIA_MODE == "video_first" or (BG_MEDIA_MODE == "mix" and (seg_idx % 3 != 2))
    if want_video:
        if try_fetch_free_bg_video(bg_query, visual_topic_en, vid_dest, jpg_dest, used_ids):
            return {"path": vid_dest, "is_video": True, "cover_path": jpg_dest}

    img_path = generate_bg_image(prompt, bg_query, visual_topic_en, theme_color, jpg_dest, used_ids=used_ids)
    return {"path": img_path, "is_video": False, "cover_path": img_path}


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


def resolve_emoji_font() -> ImageFont.FreeTypeFont | None:
    """Charge la police couleur NotoColorEmoji (installée sur Ubuntu / GitHub Actions) à sa taille bitmap native 109."""
    candidates = [
        Path("/usr/share/fonts/truetype/noto/NotoColorEmoji.ttf"),
        BASE_DIR / "assets" / "fonts" / "NotoColorEmoji.ttf",
        BASE_DIR / "asset" / "fonts" / "NotoColorEmoji.ttf",
    ]
    for p in candidates:
        if p.exists():
            try:
                return ImageFont.truetype(str(p), size=109)
            except Exception:
                continue
    return None


def extract_first_emoji(raw_text: str) -> str:
    """Extrait proprement le premier émoji complet (y compris séquences ZWJ / modificateurs) d'une chaîne."""
    s = (raw_text or "").strip()
    if not s:
        return ""
    chars: list[str] = []
    started = False
    for ch in s:
        cp = ord(ch)
        is_emoji_part = (
            cp >= 0x2600
            or cp in (0x200D, 0xFE0F, 0x20E3)
            or (0x2190 <= cp <= 0x25FF)
            or (0x1F000 <= cp <= 0x1FAFF)
        )
        if is_emoji_part:
            if not started and cp in (0x200D, 0xFE0F, 0x20E3):
                continue
            started = True
            chars.append(ch)
            if len(chars) >= 2 and chars[-2] != "\u200d" and cp not in (0x200D, 0xFE0F, 0x20E3) and not (0x1F3FB <= cp <= 0x1F3FF):
                if not (0x1F1E6 <= ord(chars[0]) <= 0x1F1FF and len(chars) == 2 and 0x1F1E6 <= cp <= 0x1F1FF):
                    chars.pop()
                    break
        elif started:
            break
    return "".join(chars)


def _fetch_noto_hd_emoji_png(emoji_str: str) -> Image.Image | None:
    """Tente de récupérer le PNG officiel 512x512 Google Noto Emoji pour un piqué vectoriel maximal."""
    codepoints = [f"{ord(ch):x}" for ch in emoji_str if ord(ch) != 0xFE0F]
    if not codepoints:
        return None
    slug = "_".join(codepoints)
    cache_raw = TEMP_DIR / f"noto512_{slug}.png"
    if cache_raw.exists() and cache_raw.stat().st_size > 256:
        try:
            return Image.open(cache_raw).convert("RGBA")
        except Exception:
            cache_raw.unlink(missing_ok=True)

    url = f"https://fonts.gstatic.com/s/e/notoemoji/latest/{slug}/512.png"
    try:
        r = requests.get(url, timeout=3.5)
        if r.status_code == 200 and len(r.content) > 256:
            cache_raw.write_bytes(r.content)
            return Image.open(io.BytesIO(r.content)).convert("RGBA")
    except Exception:
        pass
    return None


def render_emoji_sticker_png(
    emoji_str: str,
    side: str,
    out_png: Path,
    box_size: int = EMOJI_STICKER_BOX,
) -> bool:
    """
    Génère un sticker émoji RGBA haute définition avec légère inclinaison dynamique,
    contour blanc sticker et ombre portée douce pour ressortir sur n'importe quel fond vidéo.
    """
    clean_em = extract_first_emoji(emoji_str)
    if not clean_em:
        return False

    glyph: Image.Image | None = _fetch_noto_hd_emoji_png(clean_em)
    if glyph is None:
        font = resolve_emoji_font()
        if font is None:
            return False
        raw = Image.new("RGBA", (240, 240), (0, 0, 0, 0))
        d = ImageDraw.Draw(raw)
        try:
            d.text((40, 40), clean_em, font=font, embedded_color=True)
        except Exception:
            stripped = clean_em.replace("\ufe0f", "")
            if not stripped:
                return False
            try:
                d.text((40, 40), stripped, font=font, embedded_color=True)
            except Exception:
                return False
        bbox = raw.getbbox()
        if not bbox:
            return False
        glyph = raw.crop(bbox)

    g_bbox = glyph.getchannel("A").point(lambda a: 255 if a > 12 else 0).getbbox()
    if not g_bbox:
        return False
    glyph = glyph.crop(g_bbox)

    target_glyph = int(box_size * 0.68)
    gw, gh = glyph.size
    scale = min(target_glyph / max(1, gw), target_glyph / max(1, gh))
    nw = max(2, int(round(gw * scale)))
    nh = max(2, int(round(gh * scale)))
    glyph = glyph.resize((nw, nh), Image.Resampling.LANCZOS)

    tilt_deg = 9.0 if side == "left" else -9.0
    glyph = glyph.rotate(tilt_deg, resample=Image.Resampling.BICUBIC, expand=True)

    canvas = Image.new("RGBA", (box_size, box_size), (0, 0, 0, 0))
    gx = (box_size - glyph.width) // 2
    gy = (box_size - glyph.height) // 2

    alpha = glyph.getchannel("A")
    rim_alpha = alpha.filter(ImageFilter.MaxFilter(9)).filter(ImageFilter.GaussianBlur(1.4))
    rim = Image.new("RGBA", glyph.size, (255, 255, 255, 0))
    rim.putalpha(rim_alpha)

    shadow_alpha = alpha.filter(ImageFilter.MaxFilter(7)).filter(ImageFilter.GaussianBlur(6.5))
    shadow_alpha = shadow_alpha.point([int(i * 0.55) for i in range(256)])
    shadow = Image.new("RGBA", glyph.size, (0, 0, 0, 0))
    shadow.putalpha(shadow_alpha)

    canvas.alpha_composite(shadow, (gx, min(box_size - glyph.height, gy + 8)))
    canvas.alpha_composite(rim, (gx, gy))
    canvas.alpha_composite(glyph, (gx, gy))
    canvas.save(out_png, "PNG")
    return out_png.exists() and out_png.stat().st_size > 256


def _pick_fallback_topic_emoji(context_text: str, used_emojis: set[str]) -> str:
    low = context_text.lower()
    scored_pools: list[tuple[int, tuple[str, ...]]] = []
    for kw_tuple, em_tuple in THEMATIC_EMOJI_POOLS:
        hits = sum(1 for kw in kw_tuple if kw in low)
        if hits > 0:
            scored_pools.append((hits, em_tuple))
    scored_pools.sort(key=lambda x: x[0], reverse=True)

    for _, em_tuple in scored_pools:
        for em in em_tuple:
            if em not in used_emojis:
                return em
    for em in DEFAULT_EMOJI_POOL:
        if em not in used_emojis:
            return em
    return "⚡"


def prepare_floating_emojis(plan: dict, chosen_news: dict | None = None) -> int:
    """
    Sélectionne 5 ou 6 segments répartis harmonieusement sur la vidéo (hors Segment 1 déjà habillé
    par le jingle 3D), positionne chaque émoji aléatoirement en haut à gauche ou en haut à droite
    de Poulpy, et génère les stickers PNG correspondants au sujet.
    """
    segments = plan.get("segments") or []
    n_segs = len(segments)
    if n_segs <= 1:
        return 0

    seed_material = f"{time.time_ns()}_{(chosen_news or {}).get('title', '')}_{plan.get('cover_title', '')}"
    rng = random.Random(seed_material)

    lo_cnt = max(1, min(EMOJI_TARGET_MIN, EMOJI_TARGET_MAX))
    hi_cnt = max(lo_cnt, EMOJI_TARGET_MAX)
    eligible = list(range(1, n_segs))
    target_count = min(len(eligible), rng.randint(lo_cnt, hi_cnt))

    chosen_indices: list[int] = []
    n_elig = len(eligible)
    for b in range(target_count):
        s_i = int(round(b * n_elig / target_count))
        e_i = max(s_i + 1, int(round((b + 1) * n_elig / target_count)))
        bucket = eligible[s_i:e_i]
        if chosen_indices:
            spaced = [idx for idx in bucket if idx - chosen_indices[-1] >= 2]
            if spaced:
                bucket = spaced
        if bucket:
            chosen_indices.append(rng.choice(bucket))

    global_ctx = f"{(chosen_news or {}).get('title', '')} {plan.get('hook_question', '')} {plan.get('visual_topic_en', '')}"
    used_emojis: set[str] = set()
    side_history: list[str] = []
    created_count = 0

    for seg_idx in chosen_indices:
        seg = segments[seg_idx]
        side = rng.choice(["left", "right"])
        if len(side_history) >= 2 and side_history[-1] == side_history[-2] == side:
            side = "right" if side == "left" else "left"

        em = extract_first_emoji(seg.get("topic_emoji", ""))
        if not em or em in used_emojis:
            em = _pick_fallback_topic_emoji(f"{seg.get('text', '')} {global_ctx}", used_emojis)

        sticker_png = TEMP_DIR / f"emoji_seg_{seg_idx:02d}.png"
        if not render_emoji_sticker_png(em, side=side, out_png=sticker_png):
            em = _pick_fallback_topic_emoji(global_ctx, used_emojis | {em})
            if not render_emoji_sticker_png(em, side=side, out_png=sticker_png):
                continue

        used_emojis.add(em)
        side_history.append(side)
        seg["emoji_fx"] = {
            "path": sticker_png,
            "side": side,
            "emoji": em,
        }
        created_count += 1

    if created_count:
        summary = ", ".join(
            f"seg#{idx + 1}:{segments[idx]['emoji_fx']['emoji']}({segments[idx]['emoji_fx']['side']})"
            for idx in chosen_indices if segments[idx].get("emoji_fx")
        )
        print(f"[EMOJI FX] {created_count} émojis contextuels ajoutés -> {summary}")
    return created_count


def _fit_rgba_sprite(
    img: Image.Image,
    out_path: Path,
    box_size: int = 960,
    max_inner: int = 925,
    allow_upscale: bool = True,
) -> Path:
    alpha_mask = img.getchannel("A").point(lambda a: 255 if a > 18 else 0)
    bbox = alpha_mask.getbbox() or img.getbbox()
    if bbox:
        img = img.crop(bbox)

    if allow_upscale:
        scale = min(max_inner / max(1, img.width), max_inner / max(1, img.height))
        nw = max(2, int(round(img.width * scale)))
        nh = max(2, int(round(img.height * scale)))
        img = img.resize((nw, nh), Image.Resampling.LANCZOS)
    else:
        img.thumbnail((max_inner, max_inner), Image.Resampling.LANCZOS)

    canvas = Image.new("RGBA", (box_size, box_size), (0, 0, 0, 0))
    cx = (box_size - img.width) // 2
    cy = box_size - img.height - 10
    canvas.alpha_composite(img, (cx, max(0, cy)))
    canvas.save(out_path, "PNG")
    return out_path


def remove_outer_white_bg(
    src_path: Path,
    box_size: int = 960,
    max_inner: int = 925,
) -> Path:
    cached = TEMP_DIR / f"sprite_{box_size}_{max_inner}_{src_path.stem}.png"
    if cached.exists():
        return cached

    img = Image.open(src_path).convert("RGBA")
    img.thumbnail((max(1080, box_size), max(1080, box_size)), Image.Resampling.LANCZOS)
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

    return _fit_rgba_sprite(img, cached, box_size=box_size, max_inner=max_inner, allow_upscale=True)


def extract_first_frame(video_path: Path, decoder_args: list[str] | None = None) -> Path:
    frame_png = TEMP_DIR / f"first_frame_{video_path.stem}.png"
    if not frame_png.exists():
        dec = decoder_args or []
        subprocess.run(
            ["ffmpeg", "-y", "-v", "error", *dec, "-i", str(video_path), "-frames:v", "1", str(frame_png)],
            check=True,
        )
    return frame_png


def extract_clean_video_sprite(
    video_path: Path,
    box_size: int = 960,
    max_inner: int = 925,
) -> Path:
    cached = TEMP_DIR / f"vsprite_{box_size}_{max_inner}_{video_path.stem}.png"
    if cached.exists():
        return cached

    meta = inspect_video_loop(video_path)
    frame_png = extract_first_frame(video_path, meta.get("decoder_args", []))
    mode = meta.get("mode", "alpha")

    if mode in {"greenscreen", "bluescreen"}:
        rgb = Image.open(frame_png).convert("RGB")
        outer_thr, inner_thr = calibrate_chroma_thresholds(rgb, mode=mode)
        luts = build_chroma_luts(outer_thr, inner_thr)
        rgba = key_chroma_frame_pillow(rgb, luts, mode=mode)
        return _fit_rgba_sprite(rgba, cached, box_size=box_size, max_inner=max_inner, allow_upscale=True)

    return remove_outer_white_bg(frame_png, box_size=box_size, max_inner=max_inner)


def resolve_poulpy_png(
    pose: str,
    catalog: dict[str, dict[str, list[Path]]] | None = None,
    box_size: int = 960,
    max_inner: int = 925,
) -> Path:
    cat = catalog or discover_pose_catalog()
    matched = match_available_pose(pose, cat)
    entry = cat.get(matched, {"videos": [], "images": []})

    if entry["images"]:
        return remove_outer_white_bg(entry["images"][0], box_size=box_size, max_inner=max_inner)
    if entry["videos"]:
        return extract_clean_video_sprite(entry["videos"][0], box_size=box_size, max_inner=max_inner)

    for item in cat.values():
        if item["images"]:
            return remove_outer_white_bg(item["images"][0], box_size=box_size, max_inner=max_inner)
        if item["videos"]:
            return extract_clean_video_sprite(item["videos"][0], box_size=box_size, max_inner=max_inner)

    fallback = TEMP_DIR / f"placeholder_poulpy_{box_size}.png"
    if not fallback.exists():
        img = Image.new("RGBA", (box_size, box_size), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)
        m = int(box_size * 0.11)
        d.ellipse((m, m, box_size - m, box_size - m), fill=(245, 130, 165, 255), outline=(40, 20, 30, 255), width=12)
        img.save(fallback, "PNG")
    return fallback


def export_greenscreen_kit() -> None:
    poulpy_dir = get_asset_subdir("poulpy", ("*.png", "*.jpg", "*.jpeg", "*.webp"))
    if not poulpy_dir.exists():
        return
    GREENSCREEN_DIR.mkdir(parents=True, exist_ok=True)
    for p in sorted(poulpy_dir.iterdir()):
        if p.is_file() and p.suffix.lower() in {".png", ".jpg", ".jpeg", ".webp"}:
            if is_excluded_non_pose_key(normalize_pose_key(p.stem)):
                continue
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
    outer_thr = max(34, min(52, int(p10 * 0.45)))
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

    pos = inner_seeds.find(255)
    while pos != -1:
        if cand[pos]:
            cand[pos] = 0
            bg_mask[pos] = 255
            append_q(pos)
        pos = inner_seeds.find(255, pos + 1)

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


def calibrate_fx_chroma_bg(rgb_img: Image.Image, mode: str = "greenscreen") -> tuple[int, int, int, int]:
    """Mesure la couleur exacte (R0, G0, B0) et l'excès chromatique du fond vert/bleu d'un effet texte/particules."""
    w, h = rgb_img.size
    rs, gs, bs = [], [], []
    coords = (
        [(x, 4) for x in range(4, max(5, w - 4), max(1, w // 25))]
        + [(x, max(0, h - 5)) for x in range(4, max(5, w - 4), max(1, w // 25))]
        + [(4, y) for y in range(4, max(5, h - 4), max(1, h // 25))]
        + [(max(0, w - 5), y) for y in range(4, max(5, h - 4), max(1, h // 25))]
    )
    for x, y in coords:
        r, g, b = rgb_img.getpixel((x, y))
        dom, other = (b, max(r, g)) if mode == "bluescreen" else (g, max(r, b))
        if dom > other + 35:
            rs.append(r)
            gs.append(g)
            bs.append(b)
    if not gs:
        return (20, 40, 220, 180) if mode == "bluescreen" else (22, 222, 37, 185)
    rs.sort()
    gs.sort()
    bs.sort()
    m = len(gs) // 2
    r0, g0, b0 = rs[m], gs[m], bs[m]
    e0 = max(60, (b0 - max(r0, g0)) if mode == "bluescreen" else (g0 - max(r0, b0)))
    return r0, g0, b0, e0


def build_fx_unmix_luts(bg_calib: tuple[int, int, int, int]) -> dict:
    """Pré-calcule les tables de démêlage linéaire pour préserver le texte 3D ET les étincelles dorées sans halo vert."""
    r0, g0, b0, e0 = bg_calib
    hi_e = max(45, e0 - 14)
    lo_e = 5
    k_lut = [
        0 if i <= lo_e else (255 if i >= hi_e else int(round(255 * (i - lo_e) / (hi_e - lo_e))))
        for i in range(256)
    ]
    alpha_lut = [0 if k >= 245 else (255 - k) for k in k_lut]
    return {
        "k_lut": k_lut,
        "alpha_lut": alpha_lut,
        "kr_lut": [int(round((k / 255.0) * r0)) for k in range(256)],
        "kg_lut": [int(round((k / 255.0) * g0)) for k in range(256)],
        "kb_lut": [int(round((k / 255.0) * b0)) for k in range(256)],
    }


def _unmix_fx_channel(c: Image.Image, k_img: Image.Image, kc_lut: list[int], k2_img: Image.Image) -> Image.Image:
    u = ImageChops.subtract(c, k_img.point(kc_lut))
    u_plus_uk = ImageChops.add(u, ImageChops.multiply(u, k_img))
    return ImageChops.add(u_plus_uk, ImageChops.multiply(u_plus_uk, k2_img))


def key_fx_overlay_pillow(rgb_img: Image.Image, fx_luts: dict, mode: str = "greenscreen") -> Image.Image:
    """Détoure un titre 3D animé + étincelles lumineuses sur fond vert/bleu sans halo résiduel."""
    r, g, b = rgb_img.split()
    if mode == "bluescreen":
        other_max = ImageChops.lighter(r, g)
        excess = ImageChops.subtract(b, other_max)
    else:
        other_max = ImageChops.lighter(r, b)
        excess = ImageChops.subtract(g, other_max)

    k_img = excess.point(fx_luts["k_lut"])
    alpha = excess.point(fx_luts["alpha_lut"])
    k2_img = ImageChops.multiply(k_img, k_img)

    fr = _unmix_fx_channel(r, k_img, fx_luts["kr_lut"], k2_img)
    fg_raw = _unmix_fx_channel(g, k_img, fx_luts["kg_lut"], k2_img)
    fb_raw = _unmix_fx_channel(b, k_img, fx_luts["kb_lut"], k2_img)

    if mode == "bluescreen":
        fb = ImageChops.darker(fb_raw, ImageChops.lighter(fr, fg_raw))
        return Image.merge("RGBA", (fr, fg_raw, fb, alpha))

    fg = ImageChops.darker(fg_raw, ImageChops.lighter(fr, fb_raw))
    return Image.merge("RGBA", (fr, fg, fb_raw, alpha))


def prepare_keyed_fx_overlay(video_path: Path, target_box: int = SIG_FX_SCALE) -> dict | None:
    """
    Pré-détoure textepoulpytexplique.mp4 (texte 3D + étincelles sur fond vert) en .mov RGBA,
    rogne les frames vides de début/fin, et encadre par 1 frame transparente de sécurité.
    """
    cached_mov = TEMP_DIR / f"keyed_fx_{target_box}_{video_path.stem}.mov"
    cached_meta = TEMP_DIR / f"keyed_fx_{target_box}_{video_path.stem}.json"
    if cached_mov.exists() and cached_mov.stat().st_size > 1024 and cached_meta.exists():
        try:
            info = json.loads(cached_meta.read_text(encoding="utf-8"))
            return {"path": cached_mov, "active_dur": float(info["active_dur"])}
        except Exception:
            pass

    meta = inspect_video_loop(video_path)
    mode = meta.get("mode", "greenscreen")
    decoder_args = meta.get("decoder_args", [])
    orig_w, orig_h = meta.get("size", (1080, 1080))

    scale_factor = min(float(target_box) / max(1, orig_w), float(target_box) / max(1, orig_h))
    tw = max(2, (int(round(orig_w * scale_factor)) // 2) * 2)
    th = max(2, (int(round(orig_h * scale_factor)) // 2) * 2)
    px_fmt_in = "rgba" if mode == "alpha" else "rgb24"
    bpp = 4 if mode == "alpha" else 3
    frame_bytes_len = tw * th * bpp

    dec_cmd = [
        "ffmpeg", "-v", "error",
        *decoder_args, "-i", str(video_path),
        "-t", "10",
        "-vf", f"fps=30,scale={tw}:{th}",
        "-f", "rawvideo", "-pix_fmt", px_fmt_in, "-",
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

        blank_bytes = bytes(tw * th * 4)
        fx_luts = None
        started = False
        pending_empty = 0
        active_frames = 0

        enc_proc.stdin.write(blank_bytes)

        while True:
            raw_buf = _read_exact_bytes(dec_proc.stdout, frame_bytes_len)
            if len(raw_buf) < frame_bytes_len:
                break

            if mode == "alpha":
                rgba_img = Image.frombytes("RGBA", (tw, th), raw_buf)
            else:
                rgb_img = Image.frombytes("RGB", (tw, th), raw_buf)
                if fx_luts is None:
                    calib = calibrate_fx_chroma_bg(rgb_img, mode="bluescreen" if mode == "bluescreen" else "greenscreen")
                    fx_luts = build_fx_unmix_luts(calib)
                rgba_img = key_fx_overlay_pillow(
                    rgb_img,
                    fx_luts,
                    mode="bluescreen" if mode == "bluescreen" else "greenscreen",
                )

            max_alpha = rgba_img.getchannel("A").getextrema()[1]
            if max_alpha < 22:
                if started:
                    pending_empty += 1
                continue

            if not started:
                started = True
            elif pending_empty > 0:
                for _ in range(pending_empty):
                    enc_proc.stdin.write(blank_bytes)
                active_frames += pending_empty
                pending_empty = 0

            enc_proc.stdin.write(rgba_img.tobytes())
            active_frames += 1

        enc_proc.stdin.write(blank_bytes)
        enc_proc.stdin.close()
        dec_proc.wait(timeout=30)
        enc_proc.wait(timeout=60)

        if active_frames > 0 and enc_proc.returncode == 0 and cached_mov.exists():
            total_written = active_frames + 2
            total_dur = total_written / 30.0
            cached_meta.write_text(json.dumps({"active_dur": total_dur}), encoding="utf-8")
            print(
                f"[SIG FX KEYER] {video_path.name} détouré sans fond vert "
                f"({active_frames} frames actives {tw}x{th} en {time.time() - t0:.1f}s) -> {cached_mov.name}"
            )
            return {"path": cached_mov, "active_dur": total_dur}
    except Exception as exc:
        print(f"[SIG FX KEYER] Échec détourage sur {video_path.name} ({exc})")
        for proc in (enc_proc, dec_proc):
            if proc and proc.poll() is None:
                proc.kill()

    cached_mov.unlink(missing_ok=True)
    cached_meta.unlink(missing_ok=True)
    return None


def prepare_keyed_video_loop(
    video_path: Path,
    mode: str,
    decoder_args: list[str],
    orig_size: tuple[int, int],
) -> Path | None:
    cached_mov = TEMP_DIR / f"keyed_{POULPY_VIDEO_SCALE}_{video_path.stem}.mov"
    if cached_mov.exists() and cached_mov.stat().st_size > 1024:
        return cached_mov

    orig_w, orig_h = orig_size
    scale_factor = min(float(POULPY_VIDEO_SCALE) / max(1, orig_w), float(POULPY_VIDEO_SCALE) / max(1, orig_h))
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
            ["ffmpeg", "-y", "-v", "error", *decoder_args, "-i", str(video_path), "-frames:v", "1", str(probe_png)],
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
            orig_size=meta.get("size", (POULPY_VIDEO_SCALE, POULPY_VIDEO_SCALE)),
        )
        if keyed is not None:
            return keyed, True, {"mode": "alpha", "hex": "0x00FF00", "decoder_args": []}
    return chosen_video, True, meta


def resolve_poulpy_visual(
    pose: str,
    catalog: dict[str, dict[str, list[Path]]] | None = None,
    usage_counts: dict[str, int] | None = None,
) -> tuple[Path, bool, dict]:
    cat = catalog or discover_pose_catalog()
    matched = match_available_pose(pose, cat)
    idx_use = (usage_counts or {}).get(matched, 0)
    if usage_counts is not None:
        usage_counts[matched] = idx_use + 1

    entry = cat.get(matched, {"videos": [], "images": []})
    if entry["videos"]:
        chosen_vid = entry["videos"][idx_use % len(entry["videos"])]
        return _finalize_video_choice(chosen_vid)

    if entry["images"]:
        chosen_img = entry["images"][idx_use % len(entry["images"])]
        return remove_outer_white_bg(chosen_img), False, {}

    all_videos = [v for item in cat.values() for v in item["videos"]]
    if all_videos:
        return _finalize_video_choice(all_videos[idx_use % len(all_videos)])

    return resolve_poulpy_png(matched, cat), False, {}


def build_cover(
    bg_path: Path,
    cover_title: str,
    theme_color: str,
    cover_pose: str,
    out_path: Path,
    catalog: dict[str, dict[str, list[Path]]] | None = None,
) -> None:
    base = Image.open(bg_path).convert("RGBA")
    top_c, bot_c = THEME_PALETTES.get(theme_color, THEME_PALETTES["red_fire"])

    tint = Image.new("RGBA", (1080, 1920), (*top_c, 115))
    base = Image.alpha_composite(base, tint)

    vignette = Image.new("RGBA", (1080, 1920), (0, 0, 0, 0))
    vdraw = ImageDraw.Draw(vignette)
    for y in range(880, 1920):
        alpha = int(232 * ((y - 880) / 1040))
        vdraw.line([(0, y), (1080, y)], fill=(*bot_c, alpha))
    base = Image.alpha_composite(base, vignette)

    poulpy = Image.open(
        resolve_poulpy_png(
            cover_pose,
            catalog,
            box_size=COVER_POULPY_BOX,
            max_inner=COVER_POULPY_SCALE,
        )
    ).convert("RGBA")
    px = (1080 - poulpy.width) // 2
    py = COVER_POULPY_Y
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

    font_size = 124
    font = resolve_font(font_size)
    while font_size > 82:
        font = resolve_font(font_size)
        max_w = max(
            draw.textbbox((0, 0), line, font=font, stroke_width=12)[2]
            - draw.textbbox((0, 0), line, font=font, stroke_width=12)[0]
            for line in lines
        )
        if max_w <= 950:
            break
        font_size -= 6

    line_step = int(font_size * 1.16)
    y_text = COVER_TEXT_Y_2L if len(lines) == 2 else COVER_TEXT_Y_1L
    for line in lines:
        bbox = draw.textbbox((0, 0), line, font=font, stroke_width=12)
        tw = bbox[2] - bbox[0]
        tx = (1080 - tw) // 2
        draw.text((tx, y_text + 10), line, font=font, fill=(0, 0, 0, 195), stroke_width=12, stroke_fill=(0, 0, 0, 195))
        draw.text((tx, y_text), line, font=font, fill=(255, 255, 255, 255), stroke_width=11, stroke_fill=(12, 12, 12, 255))
        y_text += line_step

    base.convert("RGB").save(out_path, "PNG")


def sanitize_spoken_french(text: str) -> str:
    """
    Adapte uniquement la chaîne envoyée au synthétiseur vocal (RemyMultilingualNeural)
    pour garantir une prononciation 100 % française fluide (sans accent anglais sur 'cyber',
    'hacker', 'bug', 'wifi' et sans lire 'IA' comme 'y a'), tout en laissant le texte affiché intact.
    """
    spoken = str(text or "")
    spoken = re.sub(r"\bpoulpy\b", "Poulpi", spoken, flags=re.IGNORECASE)
    spoken = re.sub(r"\b([lLdD]['’])IA\b", r"\1I.A.", spoken)
    spoken = re.sub(r"\bIA\b", "I.A.", spoken)

    # Phonétique française naturelle pour les termes tech/internationaux sur voix multilingue
    phonetic_rules = (
        (r"\bcyberattaques\b", "sibèr-attaques"),
        (r"\bcyberattaque\b", "sibèr-attaque"),
        (r"\bcybersécurité\b", "sibèr-sécurité"),
        (r"\bcybersecurite\b", "sibèr-sécurité"),
        (r"\bcybercriminalité\b", "sibèr-criminalité"),
        (r"\bcybercriminels\b", "sibèr-criminels"),
        (r"\bcybercriminel\b", "sibèr-criminel"),
        (r"\bcyber\b", "sibèr"),
        (r"\bhackers\b", "hackeurs"),
        (r"\bhacker\b", "hackeur"),
        (r"\bbugs\b", "beugs"),
        (r"\bbug\b", "beug"),
        (r"\bwi-fi\b", "ouifi"),
        (r"\bwifi\b", "ouifi"),
        (r"(\d)\s*%", r"\1 pour cent"),
        (r"(\d)\s*€", r"\1 euros"),
        (r"(\d)\s*\$", r"\1 dollars"),
    )
    for pat, rep in phonetic_rules:
        spoken = re.sub(pat, rep, spoken, flags=re.IGNORECASE)
    return spoken


def extract_norm_subtokens(text: str) -> list[str]:
    """Extrait les sous-jetons alphanumériques normalisés sans accent pour l'alignement exact mot-à-mot."""
    decomposed = unicodedata.normalize("NFKD", (text or "").lower())
    ascii_str = "".join(ch for ch in decomposed if not unicodedata.combining(ch))
    return re.findall(r"[a-z0-9]+", ascii_str)


def _restore_display_punctuation(raw_words: list[dict], display_text: str) -> list[dict]:
    """Réinjecte la ponctuation et l'orthographe d'affichage exactes sur une phrase courte (Hook)."""
    if not raw_words:
        return []

    normalized_display = re.sub(r"\s+([?!;:])", r"\1", display_text)
    disp_tokens = [t for t in normalized_display.split() if t.strip()]
    if not disp_tokens:
        return []

    aligned_per_seg = align_act_words_to_segments([normalized_display], raw_words)
    return aligned_per_seg[0] if aligned_per_seg else []


def _estimate_word_timings(text: str, duration: float, pre_pad: float = 0.02) -> list[dict]:
    normalized_display = re.sub(r"\s+([?!;:])", r"\1", text)
    tokens = [w for w in normalized_display.split() if w.strip()]
    if not tokens:
        return []
    usable = max(0.10, duration - pre_pad - 0.03)
    weights = [max(1, len(re.sub(r"\W+", "", w))) + (2 if re.search(r"[,.;:?!]", w) else 0) for w in tokens]
    total_w = sum(weights)
    cursor = pre_pad
    out = []
    for w, weight in zip(tokens, weights):
        span = usable * (weight / total_w)
        out.append({"word": w, "start": cursor, "end": cursor + span})
        cursor += span
    return out


async def _raw_edge_tts(
    spoken_input: str,
    mp3_path: Path,
    rate: str,
    pitch: str = VOICE_PITCH,
) -> list[dict]:
    voice_candidates = [VOICE_NAME] + [v for v in VOICE_FALLBACKS if v != VOICE_NAME]
    has_boundary = "boundary" in inspect.signature(edge_tts.Communicate.__init__).parameters
    last_exc: Exception | None = None

    for v_name in voice_candidates:
        kwargs = {"text": spoken_input, "voice": v_name, "rate": rate, "pitch": pitch}
        if has_boundary:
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
                        dur_s = max(0.05, chunk["duration"] / 10_000_000.0)
                        w_txt = chunk["text"].strip()
                        if not w_txt:
                            continue
                        words.append({"word": w_txt, "start": start_s, "end": start_s + dur_s})

                if audio_bytes:
                    mp3_path.write_bytes(bytes(audio_bytes))
                    return words
            except Exception as exc:
                last_exc = exc
                print(f"[TTS] Essai {attempt}/2 sur {v_name} échoué ({exc})")
                await asyncio.sleep(1.2)

    raise RuntimeError(f"Échec de génération audio edge-tts ({last_exc}).")


def _try_groq_whisper_word_timings(wav_path: Path) -> list[dict]:
    """Filet de secours acoustique gratuit via Groq Whisper si WordBoundary venait à manquer."""
    api_key = os.getenv("GROQ_API_KEY", "").strip()
    if not api_key or not wav_path.exists():
        return []
    try:
        client = Groq(api_key=api_key)
        with open(wav_path, "rb") as fh:
            tr = client.audio.transcriptions.create(
                file=(wav_path.name, fh.read()),
                model="whisper-large-v3-turbo",
                language="fr",
                response_format="verbose_json",
                timestamp_granularities=["word"],
            )
        raw_words = getattr(tr, "words", None) or (tr.get("words") if isinstance(tr, dict) else None) or []
        out = []
        for item in raw_words:
            w = (item.get("word") if isinstance(item, dict) else getattr(item, "word", "")) or ""
            s = float((item.get("start") if isinstance(item, dict) else getattr(item, "start", 0.0)) or 0.0)
            e = float((item.get("end") if isinstance(item, dict) else getattr(item, "end", s + 0.08)) or (s + 0.08))
            if w.strip():
                out.append({"word": w.strip(), "start": s, "end": max(s + 0.04, e)})
        return out
    except Exception as exc:
        print(f"[WHISPER ALIGN] Info secours ignoré ({exc})")
        return []


def _compute_stereo_window_peaks(samples: array.array, sr: int, win_sec: float = 0.010) -> tuple[list[int], int]:
    """Calcule l'enveloppe crête par fenêtre de 10 ms sur un signal PCM 16-bit stéréo."""
    frames_per_win = max(1, int(sr * win_sec))
    samples_per_win = frames_per_win * 2
    n_total = len(samples)
    peaks: list[int] = []
    for base in range(0, n_total, samples_per_win):
        end = min(n_total, base + samples_per_win)
        pk = max((abs(samples[k]) for k in range(base, end, 6)), default=0)
        peaks.append(pk)
    return peaks, frames_per_win


def _write_sliced_stereo_wav(
    samples: array.array,
    sr: int,
    start_frame: int,
    end_frame: int,
    out_wav: Path,
) -> float:
    total_frames = len(samples) // 2
    sf = max(0, min(total_frames - 1, start_frame))
    ef = max(sf + 1, min(total_frames, end_frame))
    sliced = array.array("h", samples[sf * 2 : ef * 2])

    n_frames = len(sliced) // 2
    fade_f = min(280, n_frames // 6)
    for f in range(fade_f):
        g_in = f / max(1, fade_f)
        sliced[f * 2] = int(sliced[f * 2] * g_in)
        sliced[f * 2 + 1] = int(sliced[f * 2 + 1] * g_in)
        bi = (n_frames - 1 - f) * 2
        sliced[bi] = int(sliced[bi] * g_in)
        sliced[bi + 1] = int(sliced[bi + 1] * g_in)

    with wave.open(str(out_wav), "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(sliced.tobytes())

    return n_frames / float(sr)


def _strip_carrier_prefix_pcm(carrier_wav: Path, stripped_wav: Path) -> float:
    """
    Supprime le mot-amorce ('Ok.') en coupant dans la vallée de silence PCM réelle
    entre 'Ok.' et le premier mot de la phrase, puis retourne l'instant coupé en secondes.
    """
    with wave.open(str(carrier_wav), "rb") as wf:
        sr = wf.getframerate()
        raw = wf.readframes(wf.getnframes())

    samples = array.array("h")
    samples.frombytes(raw)
    peaks, frames_per_win = _compute_stereo_window_peaks(samples, sr, win_sec=0.010)
    if not peaks:
        shutil.copy2(carrier_wav, stripped_wav)
        return 0.0

    sorted_p = sorted(peaks)
    p95 = sorted_p[int(0.95 * (len(sorted_p) - 1))]
    speech_thr = max(450, int(p95 * 0.08))
    silence_thr = max(320, int(p95 * 0.038))

    n_w = len(peaks)
    w = 0
    while w < n_w and peaks[w] < speech_thr:
        w += 1
    while w < n_w and peaks[w] >= silence_thr:
        w += 1

    gap_start = w
    while w < n_w:
        if peaks[w] >= speech_thr and max(peaks[w : min(n_w, w + 3)]) >= int(p95 * 0.12):
            if (w - gap_start) >= 4:
                cut_win = max(gap_start, w - 2)
                start_frame = cut_win * frames_per_win
                _write_sliced_stereo_wav(samples, sr, start_frame, len(samples) // 2, stripped_wav)
                return cut_win * 0.010
        w += 1

    shutil.copy2(carrier_wav, stripped_wav)
    return 0.0


def trim_wav_outer_silence_and_scale_words(
    in_wav: Path,
    out_wav: Path,
    raw_words: list[dict],
    pre_pad_s: float = 0.025,
    post_pad_s: float = 0.035,
) -> tuple[list[dict], list[int], float]:
    """
    Rogne UNIQUEMENT le silence mort extérieur (début et fin du fichier TTS) tout en gardant
    100 % des respirations humaines internes intactes, puis recale linéairement les timestamps
    WordBoundary sur le vrai début et la vraie fin acoustiques du signal PCM.
    """
    with wave.open(str(in_wav), "rb") as wf:
        sr = wf.getframerate()
        raw = wf.readframes(wf.getnframes())

    samples = array.array("h")
    samples.frombytes(raw)
    total_frames = len(samples) // 2
    if total_frames == 0:
        shutil.copy2(in_wav, out_wav)
        return [], [], 0.4

    peaks, _ = _compute_stereo_window_peaks(samples, sr, win_sec=0.010)
    sorted_p = sorted(peaks)
    p95 = sorted_p[int(0.95 * (len(sorted_p) - 1))] if sorted_p else 0
    if p95 < 250:
        shutil.copy2(in_wav, out_wav)
        return raw_words, peaks, total_frames / float(sr)

    onset_thr = max(360, int(p95 * 0.065))
    offset_thr = max(300, int(p95 * 0.045))
    n_w = len(peaks)

    first_win = 0
    for k in range(n_w):
        if peaks[k] >= onset_thr and max(peaks[k : min(n_w, k + 3)]) >= int(p95 * 0.11):
            first_win = k
            break

    last_win = n_w - 1
    for k in range(n_w - 1, first_win, -1):
        if peaks[k] >= offset_thr:
            last_win = k
            break

    speech_start_s = first_win * 0.010
    speech_end_s = (last_win + 1) * 0.010
    cut_start_s = max(0.0, speech_start_s - pre_pad_s)
    cut_end_s = min(total_frames / float(sr), speech_end_s + post_pad_s)

    start_frame = int(round(cut_start_s * sr))
    end_frame = int(round(cut_end_s * sr))
    trimmed_dur = _write_sliced_stereo_wav(samples, sr, start_frame, end_frame, out_wav)

    trim_peaks = peaks[max(0, int(cut_start_s / 0.010)) : min(n_w, int(math.ceil(cut_end_s / 0.010)))]
    new_speech_start = max(0.0, speech_start_s - cut_start_s)
    new_speech_end = max(new_speech_start + 0.06, min(trimmed_dur, speech_end_s - cut_start_s))

    words_src = raw_words if raw_words else _try_groq_whisper_word_timings(out_wav)
    if not words_src:
        return [], trim_peaks, trimmed_dur

    wb_0 = words_src[0]["start"]
    wb_1 = max(wb_0 + 0.06, words_src[-1]["end"])
    scale = (new_speech_end - new_speech_start) / (wb_1 - wb_0)
    scale = max(0.85, min(1.18, scale))

    scaled_words: list[dict] = []
    for w in words_src:
        s = new_speech_start + (w["start"] - wb_0) * scale
        e = new_speech_start + (w["end"] - wb_0) * scale
        s = max(0.0, min(trimmed_dur - 0.04, s))
        e = max(s + 0.045, min(trimmed_dur, e))
        scaled_words.append({"word": w["word"], "start": s, "end": e})

    scaled_words[0]["start"] = new_speech_start
    scaled_words[-1]["end"] = max(scaled_words[-1]["start"] + 0.05, new_speech_end)
    return scaled_words, trim_peaks, trimmed_dur


def align_act_words_to_segments(
    segment_texts: list[str],
    emitted_words: list[dict],
    total_dur: float = 1.0,
) -> list[list[dict]]:
    """
    Aligne par programmation dynamique (SequenceMatcher sur sous-jetons normalisés) tous les mots
    d'un paragraphe continu (Acte de 4-5 segments) sur les timestamps vocaux réels, en conservant
    à 100 % l'orthographe et la ponctuation d'affichage originales ('cyberattaques', 'l'IA', '60%').
    """
    expected_entries: list[dict] = []
    for seg_local_idx, raw_seg_txt in enumerate(segment_texts):
        norm_disp = re.sub(r"\s+([?!;:])", r"\1", (raw_seg_txt or "").strip())
        tokens = [t for t in norm_disp.split() if t.strip()]
        for tok in tokens:
            spoken_tok = sanitize_spoken_french(tok)
            sub_keys = extract_norm_subtokens(spoken_tok)
            if not sub_keys:
                if expected_entries and expected_entries[-1]["seg_local_idx"] == seg_local_idx:
                    expected_entries[-1]["disp_word"] += tok
                continue
            expected_entries.append({
                "seg_local_idx": seg_local_idx,
                "disp_word": tok,
                "sub_keys": sub_keys,
                "start": None,
                "end": None,
            })

    n_segs = len(segment_texts)
    if not expected_entries:
        return [[] for _ in range(n_segs)]

    if not emitted_words:
        full_est = _estimate_word_timings(" ".join(segment_texts), total_dur)
        per_seg: list[list[dict]] = [[] for _ in range(n_segs)]
        for idx_e, entry in enumerate(expected_entries):
            est_w = full_est[min(idx_e, len(full_est) - 1)] if full_est else {"start": 0.0, "end": 0.2}
            per_seg[entry["seg_local_idx"]].append({
                "word": entry["disp_word"],
                "start": est_w["start"],
                "end": est_w["end"],
            })
        return per_seg

    flat_exp: list[tuple[int, str]] = []
    for exp_idx, entry in enumerate(expected_entries):
        for sk in entry["sub_keys"]:
            flat_exp.append((exp_idx, sk))

    flat_emit: list[tuple[int, str]] = []
    for emit_idx, wb in enumerate(emitted_words):
        for sk in extract_norm_subtokens(wb["word"]):
            flat_emit.append((emit_idx, sk))

    matcher = difflib.SequenceMatcher(
        None,
        [x[1] for x in flat_exp],
        [x[1] for x in flat_emit],
        autojunk=False,
    )

    for block in matcher.get_matching_blocks():
        for offset in range(block.size):
            exp_idx = flat_exp[block.a + offset][0]
            emit_idx = flat_emit[block.b + offset][0]
            wb = emitted_words[emit_idx]
            entry = expected_entries[exp_idx]
            entry["start"] = wb["start"] if entry["start"] is None else min(entry["start"], wb["start"])
            entry["end"] = wb["end"] if entry["end"] is None else max(entry["end"], wb["end"])

    # Interpolation fluide si un jeton isolé n'a pas eu de correspondance directe
    n_exp = len(expected_entries)
    idx_e = 0
    while idx_e < n_exp:
        if expected_entries[idx_e]["start"] is not None:
            idx_e += 1
            continue
        gap_start = idx_e
        while idx_e < n_exp and expected_entries[idx_e]["start"] is None:
            idx_e += 1
        gap_end = idx_e

        t0 = expected_entries[gap_start - 1]["end"] if gap_start > 0 else emitted_words[0]["start"]
        t1 = expected_entries[gap_end]["start"] if gap_end < n_exp else emitted_words[-1]["end"]
        if t1 <= t0:
            t1 = t0 + 0.08 * (gap_end - gap_start)
        step = (t1 - t0) / max(1, gap_end - gap_start)
        for k in range(gap_start, gap_end):
            s_val = t0 + (k - gap_start) * step
            expected_entries[k]["start"] = s_val
            expected_entries[k]["end"] = max(s_val + 0.045, s_val + step)

    per_seg_out: list[list[dict]] = [[] for _ in range(n_segs)]
    for entry in expected_entries:
        per_seg_out[entry["seg_local_idx"]].append({
            "word": entry["disp_word"],
            "start": float(entry["start"]),
            "end": float(max(entry["start"] + 0.045, entry["end"])),
        })
    return per_seg_out


def snap_pause_to_pcm_valley(
    trim_peaks: list[int],
    win_start_s: float,
    win_end_s: float,
) -> float:
    """Trouve le point de respiration le plus calme (vallée PCM 10 ms) entre deux phrases d'un même Acte."""
    mid_s = 0.5 * (win_start_s + win_end_s)
    if not trim_peaks or win_end_s <= win_start_s:
        return max(0.0, mid_s)

    lo_w = max(0, int(math.floor((win_start_s - 0.04) / 0.010)))
    hi_w = min(len(trim_peaks) - 1, int(math.ceil((win_end_s + 0.04) / 0.010)))
    if hi_w <= lo_w:
        return max(0.0, mid_s)

    # Moyenne glissante sur 30 ms pour viser le coeur de la respiration
    best_w = int(round(mid_s / 0.010))
    best_val = 10**9
    for w in range(lo_w, hi_w + 1):
        w0 = max(0, w - 1)
        w1 = min(len(trim_peaks), w + 2)
        avg_pk = sum(trim_peaks[w0:w1]) / max(1, w1 - w0)
        if avg_pk < best_val:
            best_val = avg_pk
            best_w = w
    return max(0.0, best_w * 0.010)


def _is_first_word_weak(wav_path: Path, words: list[dict]) -> bool:
    """Vérifie si le premier mot est étouffé par rapport au reste de la prise."""
    try:
        with wave.open(str(wav_path), "rb") as wf:
            sr = wf.getframerate()
            raw = wf.readframes(wf.getnframes())
        samples = array.array("h")
        samples.frombytes(raw)
        peaks, _ = _compute_stereo_window_peaks(samples, sr, win_sec=0.010)
        if len(peaks) < 8:
            return False
        p90 = sorted(peaks)[int(0.90 * (len(peaks) - 1))]
        if p90 < 500:
            return False
        w0_end = words[0]["end"] if words else 0.25
        first_span_wins = max(14, min(len(peaks), int((w0_end + 0.12) / 0.010)))
        first_pk = max(peaks[:first_span_wins], default=0)
        return first_pk < int(p90 * 0.26)
    except Exception:
        return False


async def synthesize_continuous_take_wav(
    spoken_text: str,
    out_wav: Path,
    rate: str,
    pitch: str = VOICE_PITCH,
    force_carrier: bool = False,
    pre_pad_s: float = 0.025,
    post_pad_s: float = 0.035,
) -> tuple[list[dict], list[int], float]:
    """
    Synthétise une prise vocale continue (Hook ou Acte narratif multi-phrases complet) à vitesse
    naturelle, sécurise l'attaque de la 1re syllabe par amorce vocodeur, et conserve toutes les
    respirations naturelles internes.
    """
    raw_mp3 = out_wav.with_suffix(".raw.mp3")
    raw_wav = out_wav.with_suffix(".raw.wav")

    use_carrier = force_carrier
    words: list[dict] = []

    if not use_carrier:
        words = await _raw_edge_tts(spoken_text, raw_mp3, rate=rate, pitch=pitch)
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error", "-i", str(raw_mp3),
                "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
                str(raw_wav),
            ],
            check=True,
        )
        raw_mp3.unlink(missing_ok=True)
        if _is_first_word_weak(raw_wav, words):
            print(f"[TTS] Attaque douce détectée sur '{spoken_text[:34]}...', réchauffage vocodeur...")
            use_carrier = True

    if use_carrier:
        carrier_mp3 = out_wav.with_suffix(".carrier.mp3")
        carrier_wav = out_wav.with_suffix(".carrier.wav")
        c_words = await _raw_edge_tts(f"Ok. {spoken_text}", carrier_mp3, rate=rate, pitch=pitch)
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error", "-i", str(carrier_mp3),
                "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
                str(carrier_wav),
            ],
            check=True,
        )
        carrier_mp3.unlink(missing_ok=True)

        cut_sec = _strip_carrier_prefix_pcm(carrier_wav, raw_wav)
        carrier_wav.unlink(missing_ok=True)

        if cut_sec > 0.05 and len(c_words) >= 2:
            drop_idx = 1
            while drop_idx < len(c_words) and not re.sub(r"\W+", "", c_words[drop_idx]["word"]):
                drop_idx += 1
            words = [
                {
                    "word": w["word"],
                    "start": max(0.0, w["start"] - cut_sec),
                    "end": max(0.05, w["end"] - cut_sec),
                }
                for w in c_words[drop_idx:]
            ]
        elif not raw_wav.exists():
            raise RuntimeError("Échec de découpe PCM du mot-amorce.")

    scaled_words, trim_peaks, trimmed_dur = trim_wav_outer_silence_and_scale_words(
        raw_wav,
        out_wav,
        words,
        pre_pad_s=pre_pad_s,
        post_pad_s=post_pad_s,
    )
    raw_wav.unlink(missing_ok=True)
    return scaled_words, trim_peaks, trimmed_dur


async def prepare_hook_segment_voice(text: str, wav_dest: Path) -> list[dict]:
    """Prépare l'audio du Segment 1 : question à vitesse naturelle (+0%) + micro-pause 0.12s + 'Poulpy t'explique !'."""
    m = re.match(r"^(.*?)\s*(poulpy\s+t['’]explique\s*[!?.]*)\s*$", text.strip(), flags=re.IGNORECASE)
    if m and m.group(1).strip():
        hook_disp = m.group(1).strip()
        if hook_disp[-1] not in ".?!:…":
            hook_disp += " ?"

        hook_wav = TEMP_DIR / "seg0_hook.wav"
        sig_wav = TEMP_DIR / "seg0_sig.wav"

        raw_w_hook, _, dur_hook = await synthesize_continuous_take_wav(
            sanitize_spoken_french(hook_disp),
            hook_wav,
            rate=VOICE_RATE_HOOK,
            force_carrier=True,
        )
        w_hook = _restore_display_punctuation(raw_w_hook, hook_disp) or _estimate_word_timings(hook_disp, dur_hook)

        sig_disp = "Poulpy t'explique !"
        raw_w_sig, _, dur_sig = await synthesize_continuous_take_wav(
            sanitize_spoken_french(sig_disp),
            sig_wav,
            rate=VOICE_RATE_SIG,
            pitch=VOICE_PITCH_SIG,
            force_carrier=False,
        )
        w_sig = _restore_display_punctuation(raw_w_sig, sig_disp) or _estimate_word_timings(sig_disp, dur_sig)

        lead_s = 0.06
        pause_s = 0.12
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error",
                "-f", "lavfi", "-t", f"{lead_s:.4f}", "-i", "anullsrc=r=44100:cl=stereo",
                "-i", str(hook_wav),
                "-f", "lavfi", "-t", f"{pause_s:.4f}", "-i", "anullsrc=r=44100:cl=stereo",
                "-i", str(sig_wav),
                "-filter_complex",
                "[0:a][1:a][2:a][3:a]concat=n=4:v=0:a=1,aformat=sample_rates=44100:channel_layouts=stereo[a]",
                "-map", "[a]", "-c:a", "pcm_s16le",
                str(wav_dest),
            ],
            check=True,
        )
        hook_wav.unlink(missing_ok=True)
        sig_wav.unlink(missing_ok=True)

        combined = [
            {"word": w["word"], "start": w["start"] + lead_s, "end": w["end"] + lead_s}
            for w in w_hook
        ]
        sig_offset = lead_s + dur_hook + pause_s
        for w in w_sig:
            combined.append({
                "word": w["word"],
                "start": w["start"] + sig_offset,
                "end": w["end"] + sig_offset,
                "is_sig": True,
            })
        return compact_subtitle_tokens(combined)

    lead_s = 0.06
    body_wav = TEMP_DIR / "seg0_single.wav"
    raw_w, _, dur_b = await synthesize_continuous_take_wav(
        sanitize_spoken_french(text),
        body_wav,
        rate=VOICE_RATE_HOOK,
        force_carrier=True,
    )
    w_aligned = _restore_display_punctuation(raw_w, text) or _estimate_word_timings(text, dur_b)
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error",
            "-f", "lavfi", "-t", f"{lead_s:.4f}", "-i", "anullsrc=r=44100:cl=stereo",
            "-i", str(body_wav),
            "-filter_complex",
            "[0:a][1:a]concat=n=2:v=0:a=1,aformat=sample_rates=44100:channel_layouts=stereo[a]",
            "-map", "[a]", "-c:a", "pcm_s16le",
            str(wav_dest),
        ],
        check=True,
    )
    body_wav.unlink(missing_ok=True)
    shifted = [{"word": w["word"], "start": w["start"] + lead_s, "end": w["end"] + lead_s} for w in w_aligned]
    return compact_subtitle_tokens(shifted)


def compute_act_frame_splits(valley_times_s: list[float], total_act_frames: int, min_seg_frames: int = 18) -> list[int]:
    """Convertit les vallées de respiration d'un Acte en numéros de frames entiers à 30 fps dont la somme = total_act_frames."""
    n_segs = len(valley_times_s) + 1
    if n_segs <= 1:
        return [0, total_act_frames]

    splits = [0] + [int(round(t * 30.0)) for t in valley_times_s] + [total_act_frames]
    for k in range(1, n_segs):
        min_allowed = splits[k - 1] + min_seg_frames
        max_allowed = total_act_frames - (n_segs - k) * min_seg_frames
        splits[k] = max(min_allowed, min(max_allowed, splits[k]))
    splits[-1] = total_act_frames
    return splits


async def synthesize_story_in_continuous_acts(
    segments: list[dict],
    use_sig_fx_seg0: bool,
) -> list[Path]:
    """
    Génère toute la voix off avec la même fluidité naturelle que SpinToKeep (0 € via edge-tts) :
      - Segment 1 (Intro) : Hook + 'Poulpy t'explique !'.
      - Segments 2..N : lus par ACTES NARRATIFS CONTINUS de 4 à 5 phrases d'une seule traite
        (prosodie liée, vraies respirations humaines conservées, zéro coupure audio entre les segments),
        tout en calant à la frame près les changements de plans B-roll, les poses de Poulpy et le karaoké !
    """
    n_segs = len(segments)
    audio_master_blocks: list[Path] = []

    # 1. Segment 0 (Hook + Jingle)
    seg0_raw_wav = TEMP_DIR / "voice_seg0_raw.wav"
    seg0_words = await prepare_hook_segment_voice(segments[0]["text"], seg0_raw_wav)
    seg0_audio_dur = probe_duration(seg0_raw_wav)
    has_sig = any(w.get("is_sig") for w in seg0_words)
    seg0_tail = 0.22 if (use_sig_fx_seg0 and has_sig) else 0.14

    seg0_frames = max(18, math.ceil((seg0_audio_dur + seg0_tail) * 30))
    segments[0]["frames"] = seg0_frames
    segments[0]["final_dur"] = seg0_frames / 30.0
    segments[0]["word_timings"] = seg0_words

    seg0_pad_wav = TEMP_DIR / "block_00_hook.wav"
    seg0_exact_samples = int(round(segments[0]["final_dur"] * 44100))
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error", "-i", str(seg0_raw_wav),
            "-af", f"apad,atrim=end_sample={seg0_exact_samples}",
            "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
            str(seg0_pad_wav),
        ],
        check=True,
    )
    audio_master_blocks.append(seg0_pad_wav)

    if n_segs <= 1:
        return audio_master_blocks

    # 2. Découpage des segments 1..N-1 en 3 Actes narratifs équilibrés (~4 à 5 phrases continues par Acte)
    body_indices = list(range(1, n_segs))
    n_acts = max(1, math.ceil(len(body_indices) / max(2, STORY_ACT_MAX_SEGMENTS)))
    acts_idx_groups: list[list[int]] = []
    for a_i in range(n_acts):
        s_pos = int(round(a_i * len(body_indices) / n_acts))
        e_pos = int(round((a_i + 1) * len(body_indices) / n_acts))
        if e_pos > s_pos:
            acts_idx_groups.append(body_indices[s_pos:e_pos])

    act_records: list[dict] = []
    for a_idx, grp_indices in enumerate(acts_idx_groups):
        disp_texts: list[str] = []
        spoken_sentences: list[str] = []
        for s_idx in grp_indices:
            t_clean = segments[s_idx]["text"].strip()
            disp_texts.append(t_clean)
            t_for_tts = t_clean if (t_clean and t_clean[-1] in ".?!…") else f"{t_clean}."
            spoken_sentences.append(sanitize_spoken_french(t_for_tts))

        act_spoken_paragraph = " ".join(spoken_sentences)
        act_core_wav = TEMP_DIR / f"act_{a_idx + 1:02d}_core.wav"
        emitted_words, trim_peaks, core_dur = await synthesize_continuous_take_wav(
            act_spoken_paragraph,
            act_core_wav,
            rate=VOICE_RATE_BODY,
            force_carrier=False,
            pre_pad_s=0.030,
            post_pad_s=0.040,
        )

        # Ajoute 0.05s d'attaque douce en tête d'acte pour respirer après la coupe précédente
        lead_s = 0.05
        act_lead_wav = TEMP_DIR / f"act_{a_idx + 1:02d}_lead.wav"
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error",
                "-f", "lavfi", "-t", f"{lead_s:.4f}", "-i", "anullsrc=r=44100:cl=stereo",
                "-i", str(act_core_wav),
                "-filter_complex",
                "[0:a][1:a]concat=n=2:v=0:a=1,aformat=sample_rates=44100:channel_layouts=stereo[a]",
                "-map", "[a]", "-c:a", "pcm_s16le",
                str(act_lead_wav),
            ],
            check=True,
        )
        act_core_wav.unlink(missing_ok=True)

        per_seg_words_core = align_act_words_to_segments(disp_texts, emitted_words, total_dur=core_dur)
        per_seg_words: list[list[dict]] = []
        for w_list in per_seg_words_core:
            shifted_w = [{"word": w["word"], "start": w["start"] + lead_s, "end": w["end"] + lead_s} for w in w_list]
            per_seg_words.append(compact_subtitle_tokens(shifted_w))

        # Repère la vallée exacte de respiration PCM entre chaque phrase à l'intérieur de l'Acte continu
        valleys_s: list[float] = []
        for k in range(len(grp_indices) - 1):
            w_prev = per_seg_words_core[k]
            w_next = per_seg_words_core[k + 1]
            end_prev_core = w_prev[-1]["end"] if w_prev else (core_dur * (k + 1) / len(grp_indices))
            start_next_core = w_next[0]["start"] if w_next else end_prev_core + 0.12
            v_core = snap_pause_to_pcm_valley(trim_peaks, end_prev_core, max(end_prev_core + 0.02, start_next_core))
            valleys_s.append(v_core + lead_s)

        act_audio_dur = probe_duration(act_lead_wav)
        tail_pause = 0.38 if (a_idx == len(acts_idx_groups) - 1) else 0.18
        act_records.append({
            "act_idx": a_idx,
            "seg_indices": grp_indices,
            "wav_path": act_lead_wav,
            "audio_dur": act_audio_dur,
            "tail_pause": tail_pause,
            "per_seg_words": per_seg_words,
            "valleys_s": valleys_s,
        })

    # 3. Vérification de la durée minimale > 1 min 05 (66.5 s) sans hacher l'audio
    est_total = COVER_INTRO_SEC + segments[0]["final_dur"] + sum(r["audio_dur"] + r["tail_pause"] for r in act_records)
    if est_total < MIN_VIDEO_DURATION_SEC:
        body_voice_sum = sum(r["audio_dur"] for r in act_records)
        needed = MIN_VIDEO_DURATION_SEC - est_total
        if body_voice_sum > 1.0:
            ideal_tempo = body_voice_sum / (body_voice_sum + needed)
            applied_tempo = max(0.94, min(0.995, ideal_tempo))
            if applied_tempo < 0.995:
                print(f"[PACING] Ajustement léger et fluide du tempo narratif ({applied_tempo:.3f}x) pour >1m05s.")
                for rec in act_records:
                    stretched = rec["wav_path"].with_name(f"{rec['wav_path'].stem}_tempo.wav")
                    subprocess.run(
                        [
                            "ffmpeg", "-y", "-v", "error", "-i", str(rec["wav_path"]),
                            "-af", f"atempo={applied_tempo:.5f}",
                            "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
                            str(stretched),
                        ],
                        check=True,
                    )
                    shutil.move(str(stretched), str(rec["wav_path"]))
                    rec["audio_dur"] = probe_duration(rec["wav_path"])
                    rec["valleys_s"] = [v / applied_tempo for v in rec["valleys_s"]]
                    for w_list in rec["per_seg_words"]:
                        for w in w_list:
                            w["start"] /= applied_tempo
                            w["end"] /= applied_tempo

    est_after_tempo = COVER_INTRO_SEC + segments[0]["final_dur"] + sum(r["audio_dur"] + r["tail_pause"] for r in act_records)
    residual_needed = max(0.0, MIN_VIDEO_DURATION_SEC - est_after_tempo)
    extra_per_act = residual_needed / max(1, len(act_records))

    # 4. Calage frame-exact (30 fps) des coupes visuelles sur l'audio continu de chaque Acte
    for rec in act_records:
        a_idx = rec["act_idx"]
        target_act_dur = rec["audio_dur"] + rec["tail_pause"] + extra_per_act
        min_needed_frames = 18 * len(rec["seg_indices"])
        act_frames = max(min_needed_frames, math.ceil(target_act_dur * 30))
        act_final_dur = act_frames / 30.0

        act_pad_wav = TEMP_DIR / f"block_{a_idx + 1:02d}_act.wav"
        exact_act_samples = int(round(act_final_dur * 44100))
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error", "-i", str(rec["wav_path"]),
                "-af", f"apad,atrim=end_sample={exact_act_samples}",
                "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
                str(act_pad_wav),
            ],
            check=True,
        )
        rec["wav_path"].unlink(missing_ok=True)
        audio_master_blocks.append(act_pad_wav)

        f_splits = compute_act_frame_splits(rec["valleys_s"], act_frames, min_seg_frames=18)
        for local_k, seg_global_idx in enumerate(rec["seg_indices"]):
            f0, f1 = f_splits[local_k], f_splits[local_k + 1]
            seg_f = f1 - f0
            seg_offset_in_act = f0 / 30.0
            seg_dur = seg_f / 30.0

            segments[seg_global_idx]["frames"] = seg_f
            segments[seg_global_idx]["final_dur"] = seg_dur

            rel_words = []
            for w in rec["per_seg_words"][local_k]:
                rs = max(0.0, w["start"] - seg_offset_in_act)
                re_val = max(rs + 0.045, min(seg_dur - 0.01, w["end"] - seg_offset_in_act))
                rel_words.append({"word": w["word"], "start": rs, "end": re_val})
            segments[seg_global_idx]["word_timings"] = rel_words

    print(
        f"[VOICE FLOW] Voix continue générée en {len(acts_idx_groups)} actes fluides "
        f"(modèle={VOICE_NAME}, débit={VOICE_RATE_BODY}) -> zéro coupure robotique entre les phrases."
    )
    return audio_master_blocks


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


def format_ass_centiseconds(cs_total: int) -> str:
    cs_total = max(0, cs_total)
    total_s, cs = divmod(cs_total, 100)
    h, rem = divmod(total_s, 3600)
    m, s = divmod(rem, 60)
    return f"{h}:{m:02d}:{s:02d}.{cs:02d}"


def escape_ass(text: str) -> str:
    return text.replace("\\", "").replace("{", "(").replace("}", ")")


def compact_subtitle_tokens(wt: list[dict]) -> list[dict]:
    """Fusionne '60' + 'pour' + 'cent' en '60%' (et 'euros'/'dollars' -> '€'/'$') pour les sous-titres."""
    out: list[dict] = []
    i = 0
    n = len(wt)
    while i < n:
        cur = dict(wt[i])
        w_low = re.sub(r"\W+", "", cur["word"].lower())
        prev_has_digit = bool(out) and any(c.isdigit() for c in out[-1]["word"])

        if prev_has_digit and w_low == "pour" and i + 1 < n:
            nxt_raw = wt[i + 1]["word"]
            nxt_low = re.sub(r"\W+", "", nxt_raw.lower())
            if nxt_low in {"cent", "cents"}:
                punct = re.findall(r"[.,!?;:]+$", nxt_raw)
                suffix = punct[0] if punct else ""
                out[-1]["word"] = f"{out[-1]['word'].rstrip('.,!?;:')}%{suffix}"
                out[-1]["end"] = wt[i + 1]["end"]
                i += 2
                continue

        if prev_has_digit and w_low in {"pourcent", "pourcents", "euro", "euros", "dollar", "dollars"}:
            punct = re.findall(r"[.,!?;:]+$", cur["word"])
            suffix = punct[0] if punct else ""
            sym = "%" if "pourcent" in w_low else ("€" if "euro" in w_low else "$")
            out[-1]["word"] = f"{out[-1]['word'].rstrip('.,!?;:')}{sym}{suffix}"
            out[-1]["end"] = cur["end"]
            i += 1
            continue

        out.append(cur)
        i += 1
    return out


def group_words_for_tiktok(wt: list[dict], include_sig: bool = True) -> list[list[dict]]:
    """
    Découpe les mots en micro-groupes dynamiques TikTok (1 à 2 mots, ou 3 si petit article <= 12 car.)
    en coupant sur chaque ponctuation ou pause >= 0.10s.
    Si include_sig=False (lorsque textepoulpytexplique.mp4 remplace le sous-titre), omet 'POULPY T'EXPLIQUE !'.
    """
    sig_items = [x for x in wt if x.get("is_sig")]
    normal_items = [x for x in wt if not x.get("is_sig")]

    groups: list[list[dict]] = []
    cur: list[dict] = []
    cur_chars = 0

    for item in normal_items:
        w_txt = item["word"]
        clean_len = len(re.sub(r"[,.;:?!…]+$", "", w_txt))

        if cur:
            prev = cur[-1]
            prev_has_punct = bool(re.search(r"[,.;:?!…]$", prev["word"]))
            gap = item["start"] - prev["end"]
            has_tiny = any(re.sub(r"\W+", "", x["word"].lower()) in TINY_FR_WORDS for x in cur) or (
                re.sub(r"\W+", "", w_txt.lower()) in TINY_FR_WORDS
            )
            max_words = 3 if (has_tiny and (cur_chars + 1 + clean_len) <= 12) else 2

            if prev_has_punct or gap >= 0.10 or len(cur) >= max_words or (cur_chars + 1 + clean_len) > 14:
                groups.append(cur)
                cur = [item]
                cur_chars = clean_len
            else:
                cur.append(item)
                cur_chars += 1 + clean_len
        else:
            cur = [item]
            cur_chars = clean_len

    if cur:
        groups.append(cur)
    if include_sig and sig_items:
        groups.append(sig_items)

    return groups


def write_ass_subtitles(all_chunks: list[dict], ass_path: Path) -> None:
    """
    Génère les sous-titres ASS remontés dans la zone optimale TikTok (MarginV=590)
    avec synchronisation karaoké mot-par-mot au centième de seconde.
    """
    header = """[Script Info]
ScriptType: v4.00+
PlayResX: 1080
PlayResY: 1920
WrapStyle: 0

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: Poulpy,Montserrat,84,&H00FFFFFF,&H000000FF,&H000D0D0D,&H96000000,-1,0,0,0,100,100,1.5,0,1,11,6,2,75,115,590,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    palette = ("\\c&H0000EAFF&", "\\c&H003838FF&", "\\c&H00FFE500&")
    lines = [header.strip()]

    for idx, ch in enumerate(all_chunks):
        color_tag = palette[idx % len(palette)]
        hi_clean = re.sub(r"\W+", "", str(ch.get("highlight", "")).lower())
        w_items = ch["items"]
        chunk_start_cs = int(round(ch["start"] * 100))
        chunk_end_cs = max(chunk_start_cs + 6, int(round(ch["end"] * 100)))

        word_bounds_cs: list[tuple[int, int]] = []
        cur_cs = chunk_start_cs
        for j, item in enumerate(w_items):
            if j + 1 < len(w_items):
                nxt_cs = int(round(w_items[j + 1]["start"] * 100))
                end_cs = max(cur_cs + 4, min(chunk_end_cs - (len(w_items) - 1 - j) * 3, nxt_cs))
            else:
                end_cs = max(cur_cs + 4, chunk_end_cs)
            word_bounds_cs.append((cur_cs, end_cs))
            cur_cs = end_cs

        for active_idx, (s_cs, e_cs) in enumerate(word_bounds_cs):
            if e_cs <= s_cs:
                continue
            start_str = format_ass_centiseconds(s_cs)
            end_str = format_ass_centiseconds(e_cs)

            rendered_words = []
            for j, item in enumerate(w_items):
                raw_w = re.sub(r"[,;:]+$", "", item["word"])
                clean_w = re.sub(r"\W+", "", raw_w.lower())
                up_w = escape_ass(raw_w.upper())
                is_active = j == active_idx
                is_special = (hi_clean and clean_w == hi_clean) or any(c.isdigit() for c in raw_w)

                if is_active:
                    rendered_words.append(f"{{{color_tag}}}{up_w}{{\\c&H00FFFFFF&}}")
                elif is_special:
                    rendered_words.append(f"{{\\c&H00A8F0FF&}}{up_w}{{\\c&H00FFFFFF&}}")
                else:
                    rendered_words.append(up_w)

            pop_anim = (
                "{\\fscx92\\fscy92\\t(0,45,\\fscx100\\fscy100)}"
                if active_idx == 0
                else "{\\fscx100\\fscy100}"
            )
            text_payload = f"{pop_anim}{' '.join(rendered_words)}"
            lines.append(f"Dialogue: 0,{start_str},{end_str},Poulpy,,0,0,0,,{text_payload}")

    ass_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def render_video(
    plan: dict,
    ass_path: Path,
    out_mp4: Path,
    audio_master_blocks: list[Path],
    catalog: dict[str, dict[str, list[Path]]] | None = None,
) -> None:
    cover_png = OUTPUT_DIR / "cover.png"
    cover_clip = TEMP_DIR / "cover_clip.mp4"
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error", "-loop", "1", "-r", "30", "-i", str(cover_png),
            "-frames:v", str(COVER_FRAMES),
            "-vf", "scale=1080:1920,format=yuv420p",
            "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p",
            str(cover_clip),
        ],
        check=True,
    )

    cover_wav = TEMP_DIR / "cover_silence.wav"
    cover_samples = int(round(COVER_INTRO_SEC * 44100))
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error", "-f", "lavfi", "-i", "anullsrc=r=44100:cl=stereo",
            "-af", f"atrim=end_sample={cover_samples}",
            "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le", str(cover_wav),
        ],
        check=True,
    )

    vignette_png = ensure_bg_vignette_png()
    video_clips = [cover_clip]
    audio_wavs = [cover_wav] + list(audio_master_blocks)
    pose_usage_counts: dict[str, int] = {}

    for i, seg in enumerate(plan["segments"]):
        frames = seg["frames"]
        dur = seg["final_dur"]
        bg_path = seg["bg_path"]
        bg_is_video = bool(seg.get("bg_is_video", False))
        media_path, is_video, vid_meta = resolve_poulpy_visual(
            seg.get("pose", "serieux"),
            catalog=catalog,
            usage_counts=pose_usage_counts,
        )
        seg_clip = TEMP_DIR / f"seg_{i:02d}.mp4"

        extra_input_args: list[str] = []
        next_input_idx = 2

        if bg_is_video:
            bg_input_args = ["-stream_loop", "-1", "-i", str(bg_path)]
            vig_idx = next_input_idx
            next_input_idx += 1
            extra_input_args.extend(["-i", str(vignette_png)])
            bg_chain = (
                f"[0:v]setpts=PTS-STARTPTS,fps=30,"
                f"scale=1120:1990:force_original_aspect_ratio=increase,"
                f"crop=1080:1920,"
                f"gblur=sigma=2.5,"
                f"eq=contrast=1.05:saturation=1.10:brightness=-0.01[bg_raw];"
                f"[bg_raw][{vig_idx}:v]overlay=0:0:eof_action=repeat:shortest=0[bg]"
            )
        else:
            bg_input_args = ["-i", str(bg_path)]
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
                f"eq=contrast=1.06:saturation=1.12:brightness=-0.01[bg]"
            )

        sig_fx = seg.get("sig_fx")
        emoji_fx = seg.get("emoji_fx")
        has_extra_overlays = bool(sig_fx or emoji_fx)
        out_label = "[vp]" if has_extra_overlays else ",format=yuv420p[v]"
        ov_fmt = ":format=rgb" if has_extra_overlays else ""

        slide_dir = 1 if i % 2 == 0 else -1
        if is_video:
            mode = vid_meta.get("mode", "alpha")
            hex_c = vid_meta.get("hex", "0x00FF00")
            dec_args = vid_meta.get("decoder_args", [])

            if mode == "greenscreen":
                p_chain = (
                    f"[1:v]setpts=N/(30*TB),fps=30,format=rgba,chromakey={hex_c}:0.14:0.04,"
                    f"despill=type=green,scale={POULPY_VIDEO_SCALE}:{POULPY_VIDEO_SCALE}:force_original_aspect_ratio=decrease[p]"
                )
            elif mode == "bluescreen":
                p_chain = (
                    f"[1:v]setpts=N/(30*TB),fps=30,format=rgba,chromakey={hex_c}:0.14:0.04,"
                    f"despill=type=blue,scale={POULPY_VIDEO_SCALE}:{POULPY_VIDEO_SCALE}:force_original_aspect_ratio=decrease[p]"
                )
            else:
                p_chain = (
                    "[1:v]setpts=N/(30*TB),fps=30,format=rgba,"
                    f"scale={POULPY_VIDEO_SCALE}:{POULPY_VIDEO_SCALE}:force_original_aspect_ratio=decrease[p]"
                )

            ov_chain = (
                f"[bg][p]overlay=x='(W-w)/2+if(lt(t,0.13),{slide_dir}*(0.13-t)*240,0)':"
                f"y='{POULPY_VIDEO_Y}+if(lt(t,0.13),(0.13-t)*240,0)':shortest=1{ov_fmt}{out_label}"
            )
            poulpy_input_args = ["-stream_loop", "-1", *dec_args, "-i", str(media_path)]
        else:
            p_chain = (
                "[1:v]format=rgba,scale=900:900,"
                "rotate='0.055*sin(2*PI*t/1.25)':ow=980:oh=980:c=none[p]"
            )
            ov_chain = (
                f"[bg][p]overlay=x='(W-w)/2+20*sin(2*PI*t/1.9)+if(lt(t,0.14),{slide_dir}*(0.14-t)*250,0)':"
                f"y='215+18*sin(2*PI*t/0.90)+if(lt(t,0.14),(0.14-t)*260,0)':"
                f"shortest=1{ov_fmt}{out_label}"
            )
            poulpy_input_args = ["-loop", "1", "-r", "30", "-i", str(media_path)]

        chains = [bg_chain, p_chain, ov_chain]
        cur_v = "[vp]"

        if sig_fx:
            fx_path = sig_fx["path"]
            fx_start = sig_fx["start"]
            fx_win = sig_fx["win_dur"]
            fx_src_dur = max(0.20, sig_fx["active_dur"])
            scale_ratio = fx_win / fx_src_dur
            fx_idx = next_input_idx
            next_input_idx += 1
            extra_input_args.extend(["-i", str(fx_path)])
            sig_out = "[vsig]" if emoji_fx else ",format=yuv420p[v]"
            fx_chain = (
                f"[{fx_idx}:v]format=rgba,"
                f"setpts='(PTS-STARTPTS)*{scale_ratio:.5f}+{fx_start:.4f}/TB',"
                f"fps=30:start_time=0[sigfx];"
                f"{cur_v}[sigfx]overlay=x='(W-w)/2':y='{SIG_FX_Y}':eof_action=pass:format=rgb{sig_out}"
            )
            chains.append(fx_chain)
            cur_v = "[vsig]"

        if emoji_fx:
            em_path = emoji_fx["path"]
            em_side = emoji_fx.get("side", "left")
            em_x = EMOJI_LEFT_X if em_side == "left" else EMOJI_RIGHT_X
            em_idx = next_input_idx
            next_input_idx += 1
            extra_input_args.extend(["-loop", "1", "-r", "30", "-i", str(em_path)])
            fade_out_st = max(0.65, dur - 0.36)
            em_chain = (
                f"[{em_idx}:v]format=rgba,"
                f"fade=t=in:st=0.20:d=0.18:alpha=1,"
                f"fade=t=out:st={fade_out_st:.3f}:d=0.22:alpha=1[em];"
                f"{cur_v}[em]overlay="
                f"x='{em_x}+8*sin(2*PI*t/2.1)':"
                f"y='{EMOJI_TOP_Y}+13*sin(2*PI*t/1.45)-if(lt(t,0.38),(0.38-t)*115,0)':"
                f"shortest=1:format=rgb,format=yuv420p[v]"
            )
            chains.append(em_chain)

        vf_complex = ";".join(chains)

        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error",
                *bg_input_args,
                *poulpy_input_args,
                *extra_input_args,
                "-filter_complex", vf_complex,
                "-map", "[v]", "-frames:v", str(frames), "-r", "30",
                "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p",
                str(seg_clip),
            ],
            check=True,
        )
        video_clips.append(seg_clip)

    v_list = TEMP_DIR / "videos.txt"
    v_list.write_text("\n".join(f"file '{p.resolve()}'" for p in video_clips), encoding="utf-8")
    raw_video = TEMP_DIR / "raw_concat.mp4"
    subprocess.run(
        ["ffmpeg", "-y", "-v", "error", "-f", "concat", "-safe", "0", "-i", str(v_list), "-c", "copy", str(raw_video)],
        check=True,
    )

    a_list = TEMP_DIR / "audios.txt"
    a_list.write_text("\n".join(f"file '{p.resolve()}'" for p in audio_wavs), encoding="utf-8")
    full_voice = TEMP_DIR / "voice_full.wav"
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error", "-f", "concat", "-safe", "0", "-i", str(a_list),
            "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le", str(full_voice),
        ],
        check=True,
    )

    music_dir = get_asset_subdir("music", ("*.mp3", "*.wav", "*.m4a"))
    music_files = sorted(
        p for p in music_dir.glob("*") if p.suffix.lower() in {".mp3", ".wav", ".m4a"}
    ) if music_dir.exists() else []

    sfx_dir = get_asset_subdir("sfx", ("*.mp3", "*.wav", "*.m4a"))
    sfx_files = sorted(
        p for p in sfx_dir.glob("*") if p.suffix.lower() in {".mp3", ".wav", ".m4a"}
    ) if sfx_dir.exists() else []

    if sfx_files:
        sfx_input_args = ["-i", str(sfx_files[0])]
        sfx_filter_tpl = "[{idx}:a]aformat=sample_rates=44100:channel_layouts=stereo,volume=0.18,adelay=60|60,apad[sfx]"
    else:
        sfx_input_args = ["-f", "lavfi", "-i", "anoisesrc=color=pink:r=44100:a=0.25:d=0.09"]
        sfx_filter_tpl = (
            "[{idx}:a]highpass=f=320,lowpass=f=2200,"
            "afade=t=in:st=0:d=0.02,afade=t=out:st=0.03:d=0.06,"
            "aformat=sample_rates=44100:channel_layouts=stereo,volume=0.16,adelay=60|60,apad[sfx]"
        )

    fonts_dir = get_asset_subdir("fonts", ("*.ttf", "*.otf"))
    rel_ass = ass_path.relative_to(BASE_DIR).as_posix()
    rel_fonts = fonts_dir.relative_to(BASE_DIR).as_posix()
    ass_filter = f"ass={rel_ass}:fontsdir={rel_fonts}"

    # Mastering voix chaleureux et naturel calqué sur SpinToKeep (loudnorm EBU R128 sans boost métallique 3.5 kHz)
    voice_fx = (
        "highpass=f=85,"
        "equalizer=f=190:width_type=o:width=1.2:g=1.1,"
        "lowpass=f=13000,"
        "loudnorm=I=-14.5:TP=-1.2:LRA=8"
    )

    if music_files:
        sfx_chain = sfx_filter_tpl.format(idx=3)
        music_chain = (
            "[2:a]highpass=f=120,lowpass=f=8200,"
            "volume='if(lt(t,1.8),0.052+0.022*(t/1.8),0.080)':eval=frame[ma]"
        )
        subprocess.run(
            [
                "ffmpeg", "-y",
                "-i", str(raw_video),
                "-i", str(full_voice),
                "-stream_loop", "-1", "-i", str(music_files[0]),
                *sfx_input_args,
                "-filter_complex",
                f"[0:v]{ass_filter}[v];"
                f"[1:a]{voice_fx}[va];"
                f"{music_chain};"
                f"{sfx_chain};"
                f"[va][ma][sfx]amix=inputs=3:duration=first:normalize=0,"
                f"alimiter=limit=0.95[a]",
                "-map", "[v]", "-map", "[a]",
                "-c:v", "libx264", "-preset", "fast", "-crf", "20",
                "-c:a", "aac", "-b:a", "192k", "-shortest",
                str(out_mp4),
            ],
            cwd=str(BASE_DIR),
            check=True,
        )
    else:
        sfx_chain = sfx_filter_tpl.format(idx=2)
        subprocess.run(
            [
                "ffmpeg", "-y",
                "-i", str(raw_video),
                "-i", str(full_voice),
                *sfx_input_args,
                "-filter_complex",
                f"[0:v]{ass_filter}[v];"
                f"[1:a]{voice_fx}[va];"
                f"{sfx_chain};"
                f"[va][sfx]amix=inputs=2:duration=first:normalize=0,"
                f"alimiter=limit=0.95[a]",
                "-map", "[v]", "-map", "[a]",
                "-c:v", "libx264", "-preset", "fast", "-crf", "20",
                "-c:a", "aac", "-b:a", "192k", "-shortest",
                str(out_mp4),
            ],
            cwd=str(BASE_DIR),
            check=True,
        )


def format_tiktok_caption(caption: str, max_hashtags: int = 5, max_chars: int = 2150) -> str:
    """
    Adapte la description aux règles TikTok / Buffer :
    - Maximum 5 hashtags (conserve #poulpytexplique en priorité si présent).
    - Maximum 2150 caractères (plafond TikTok Buffer = 2200).
    """
    raw = (caption or "").strip()
    if not raw:
        return "#poulpytexplique"

    tags_found = re.findall(r"#\w+", raw, flags=re.UNICODE)
    if len(tags_found) > max_hashtags:
        kept: list[str] = []
        for t in tags_found:
            if t.lower() == "#poulpytexplique" and t.lower() not in {k.lower() for k in kept}:
                kept.append(t)
        for t in tags_found:
            if len(kept) >= max_hashtags:
                break
            if t.lower() not in {k.lower() for k in kept}:
                kept.append(t)

        kept_low = {k.lower() for k in kept}
        seen_low: set[str] = set()

        def _filter_tag(match: re.Match) -> str:
            tag = match.group(0)
            low = tag.lower()
            if low in kept_low and low not in seen_low:
                seen_low.add(low)
                return tag
            return ""

        raw = re.sub(r"#\w+", _filter_tag, raw, flags=re.UNICODE)
        raw = re.sub(r"[ \t]{2,}", " ", raw)
        raw = re.sub(r"\n{3,}", "\n\n", raw).strip()

    return raw[:max_chars].strip()


def wait_for_public_url(url: str, retries: int = 20, delay_sec: int = 3) -> None:
    """Attend jusqu'à 60s que le CDN raw.githubusercontent.com serve bien la vidéo (200/206)."""
    for attempt in range(1, retries + 1):
        try:
            r = requests.head(url, allow_redirects=True, timeout=15)
            if r.status_code == 200:
                print(f"[GITHUB RAW] URL vidéo accessible (200 OK) : {url}")
                return
            if r.status_code in (403, 404, 405):
                rg = requests.get(
                    url,
                    headers={"Range": "bytes=0-1023"},
                    allow_redirects=True,
                    stream=True,
                    timeout=15,
                )
                rg.close()
                if rg.status_code in (200, 206):
                    print(f"[GITHUB RAW] URL vidéo accessible via GET Range ({rg.status_code}) : {url}")
                    return
            print(f"[GITHUB RAW] Tentative {attempt}/{retries} -> HTTP {r.status_code}")
        except Exception as exc:
            print(f"[GITHUB RAW] Tentative {attempt}/{retries} -> {exc}")
        time.sleep(delay_sec)
    raise RuntimeError(
        f"L'URL publique {url} reste inaccessible après {retries * delay_sec}s. "
        "Vérifie que le dépôt GitHub est bien en mode Public."
    )


def inspect_buffer_account(graphql_url: str, token: str, target_channel_id: str = "") -> str:
    """Récupère l'organizationId Buffer et vérifie optionnellement la présence du canal TikTok cible."""
    rich_query = """
    query {
      account {
        organizations {
          id
          channels {
            id
            name
            service
          }
        }
      }
    }
    """
    headers = {"Authorization": f"Bearer {token}", "Content-Type": "application/json"}
    try:
        resp = requests.post(graphql_url, headers=headers, json={"query": rich_query}, timeout=20)
        if resp.status_code == 200:
            data = (resp.json() or {}).get("data") or {}
            orgs = ((data.get("account") or {}).get("organizations")) or []
            if orgs:
                all_channels = []
                matched_org_id = orgs[0].get("id", "")
                for org in orgs:
                    oid = org.get("id", "")
                    for ch in org.get("channels") or []:
                        all_channels.append((oid, ch))
                        if target_channel_id and ch.get("id") == target_channel_id:
                            matched_org_id = oid
                if all_channels:
                    summary = ", ".join(
                        f"{ch.get('service')}:{ch.get('name')} (id={ch.get('id')})"
                        for _, ch in all_channels
                    )
                    print(f"[BUFFER ACCOUNT] Canaux détectés sur le compte -> {summary}")
                    if target_channel_id and not any(ch.get("id") == target_channel_id for _, ch in all_channels):
                        print(
                            f"[BUFFER WARNING] BUFFER_CHANNEL_ID='{target_channel_id}' ne figure pas dans la liste "
                            "ci-dessus ! Vérifie l'ID du canal TikTok dans tes Secrets GitHub."
                        )
                if matched_org_id:
                    return matched_org_id
    except Exception:
        pass

    try:
        min_resp = requests.post(
            graphql_url,
            headers=headers,
            json={"query": "query { account { organizations { id } } }"},
            timeout=20,
        )
        if min_resp.status_code == 200:
            orgs = (((min_resp.json().get("data") or {}).get("account") or {}).get("organizations")) or []
            if orgs and orgs[0].get("id"):
                return orgs[0]["id"]
    except Exception:
        pass
    return ""


def try_upload_buffer_hosted_asset(
    graphql_url: str,
    token: str,
    video_url: str,
    channel_id: str = "",
) -> str:
    """Transfère la vidéo sur le stockage officiel Buffer (uploads.buffer.com) et retourne son asset id."""
    org_id = inspect_buffer_account(graphql_url, token, target_channel_id=channel_id)
    if not org_id:
        print("[BUFFER UPLOAD] Impossible de lire organizationId, passage aux formats de secours.")
        return ""

    try:
        up_resp = requests.post(
            "https://uploads.buffer.com/uploads/url",
            headers={
                "Authorization": f"Bearer {token}",
                "Content-Type": "application/json",
                "Prefer": "wait=60",
            },
            json={
                "url": video_url,
                "metadata": {
                    "filename": Path(video_url).name,
                    "organizationId": org_id,
                },
            },
            timeout=75,
        )
    except Exception as exc:
        print(f"[BUFFER UPLOAD] Avertissement réseau uploads.buffer.com ({exc}), repli URL...")
        return ""

    if up_resp.status_code in (200, 201):
        asset_id = (up_resp.json() or {}).get("id", "")
        if asset_id:
            print(f"[BUFFER UPLOAD] Vidéo hébergée sur Buffer avec succès (id={asset_id})")
            return asset_id
    elif up_resp.status_code == 202:
        asset_id = (up_resp.json() or {}).get("id", "")
        if asset_id:
            print(f"[BUFFER UPLOAD] Téléchargement Buffer en cours (202, id={asset_id}), pause 12s...")
            time.sleep(12)
            return asset_id
    elif up_resp.status_code in (401, 403):
        print(
            f"[BUFFER UPLOAD] Code {up_resp.status_code} sur uploads.buffer.com : ta clé BUFFER_ACCESS_TOKEN "
            "n'a probablement pas encore le scope 'assets:write'. Repli sur URL directe..."
        )
    else:
        print(f"[BUFFER UPLOAD] Réponse {up_resp.status_code}: {up_resp.text[:200]} -> repli sur URL directe...")
    return ""


def publish_via_buffer(video_url: str, cover_url: str, caption: str) -> None:
    wait_for_public_url(video_url)
    clean_caption = format_tiktok_caption(caption, max_hashtags=5, max_chars=2150)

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
                "caption": clean_caption,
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
                "text": clean_caption,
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
            dueAt
          }
        }
        ... on MutationError {
          message
        }
      }
    }
    """

    asset_candidates: list = []
    hosted_id = try_upload_buffer_hosted_asset(graphql_url, token, video_url, channel_id=channel_id)
    if hosted_id:
        asset_candidates.extend([
            [{"video": {"id": hosted_id, "metadata": {"thumbnailOffset": 0}}}],
            [{"video": {"id": hosted_id}}],
            {"video": {"id": hosted_id, "metadata": {"thumbnailOffset": 0}}},
        ])

    asset_candidates.extend([
        [{"video": {"url": video_url, "metadata": {"thumbnailOffset": 0}}}],
        [{"video": {"url": video_url}}],
        {"video": {"url": video_url, "metadata": {"thumbnailOffset": 0}}},
        {"video": {"url": video_url}},
    ])

    last_error = None

    for idx, assets_payload in enumerate(asset_candidates, start=1):
        for attempt_ready in range(2):
            variables = {
                "input": {
                    "channelId": channel_id,
                    "text": clean_caption,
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
                break

            if resp.status_code >= 400:
                last_error = f"HTTP {resp.status_code}: {resp.text[:240]}"
                print(f"[BUFFER GRAPHQL] Erreur HTTP sur format #{idx} ({last_error})")
                break

            result = (payload.get("data") or {}).get("createPost") or {}
            typename = result.get("__typename", "")

            if typename == "PostActionSuccess" and result.get("post"):
                post_obj = result["post"]
                print(
                    f"[BUFFER GRAPHQL] Post envoyé avec succès sur le canal ...{channel_id[-6:]} "
                    f"(schedulingType=automatic, mode={post_mode}) : {post_obj}"
                )
                return

            err_msg = result.get("message") or str(result)
            last_error = f"{typename}: {err_msg}"

            if attempt_ready == 0 and hosted_id and any(w in err_msg.lower() for w in ("processing", "ready", "pending", "download")):
                print(f"[BUFFER GRAPHQL] Média encore en traitement chez Buffer ({err_msg}), nouvel essai dans 10s...")
                time.sleep(10)
                continue

            print(f"[BUFFER GRAPHQL] Essai #{idx} refusé ({last_error})")
            if typename in {"LimitReachedError", "UnauthorizedError"}:
                raise RuntimeError(f"[BUFFER GRAPHQL] Blocage compte Buffer -> {last_error}")
            break

    raise RuntimeError(f"[BUFFER GRAPHQL] Échec de création du post Buffer. Dernière erreur : {last_error}")


def step_check_buffer() -> None:
    """Vérifie la validité de BUFFER_ACCESS_TOKEN et BUFFER_CHANNEL_ID sans générer de vidéo."""
    token = os.getenv("BUFFER_ACCESS_TOKEN", "").strip()
    channel_id = os.getenv("BUFFER_CHANNEL_ID", "").strip()
    graphql_url = os.getenv("BUFFER_API_URL", "https://api.buffer.com").strip()
    if not token:
        raise RuntimeError("BUFFER_ACCESS_TOKEN est vide.")
    org_id = inspect_buffer_account(graphql_url, token, target_channel_id=channel_id)
    if not org_id:
        raise RuntimeError("Impossible d'authentifier BUFFER_ACCESS_TOKEN auprès de https://api.buffer.com.")
    print(f"[OK] Connexion Buffer GraphQL opérationnelle (organizationId={org_id}).")


async def step_generate() -> None:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    TEMP_DIR.mkdir(parents=True, exist_ok=True)
    cleanup_old_transit_videos(max_age_hours=48)
    export_greenscreen_kit()

    pose_catalog = discover_pose_catalog()
    summary_poses = {
        k: f"{len(v['videos'])} vidéo(s), {len(v['images'])} image(s)"
        for k, v in pose_catalog.items()
    }
    print(f"[POULPY] Expressions détectées automatiquement ({len(pose_catalog)}) -> {summary_poses}")

    sig_fx_info = None
    sig_video_src = resolve_sig_fx_video()
    if sig_video_src is not None:
        print(f"[SIG FX] Vidéo signature détectée : {sig_video_src}")
        sig_fx_info = prepare_keyed_fx_overlay(sig_video_src, target_box=SIG_FX_SCALE)

    history = load_history()
    candidates = fetch_fresh_news(history)
    chosen, plan = select_and_script_news(candidates, pose_catalog, history=history)

    segments = [s for s in plan.get("segments", []) if s.get("text")]
    if not segments:
        raise RuntimeError("Le plan JSON généré ne contient aucun segment valide.")
    plan["segments"] = segments
    prepare_floating_emojis(plan, chosen_news=chosen)

    used_bg_ids: set[str] = set()
    visual_topic_en = plan.get("visual_topic_en", "")

    video_bg_count = 0
    for i, seg in enumerate(segments):
        bg_info = acquire_segment_background(
            i,
            seg.get("bg_prompt", "wide 3D news environment, no people, no text"),
            seg.get("bg_query", "news"),
            visual_topic_en,
            plan.get("theme_color", "red_fire"),
            used_ids=used_bg_ids,
        )
        seg["bg_path"] = bg_info["path"]
        seg["bg_is_video"] = bg_info["is_video"]
        seg["bg_cover_path"] = bg_info["cover_path"]
        if bg_info["is_video"]:
            video_bg_count += 1

    print(f"[BG SUMMARY] {video_bg_count}/{len(segments)} segments en vidéo B-roll animée (mode={BG_MEDIA_MODE}).")

    # Synthèse vocale fluide par actes continus (sans hacher chaque phrase individuellement)
    audio_master_blocks = await synthesize_story_in_continuous_acts(
        segments,
        use_sig_fx_seg0=bool(sig_fx_info),
    )

    first_seg_has_sig = any(w.get("is_sig") for w in segments[0]["word_timings"])
    use_sig_fx_seg0 = bool(sig_fx_info and first_seg_has_sig)

    ass_chunks = []
    cursor = COVER_INTRO_SEC

    for idx_seg, seg in enumerate(segments):
        wt = seg.get("word_timings") or []
        if not wt:
            wt = compact_subtitle_tokens(_estimate_word_timings(seg["text"], seg["final_dur"]))

        is_seg0_with_video_sig = idx_seg == 0 and use_sig_fx_seg0
        if is_seg0_with_video_sig:
            sig_words = [w for w in wt if w.get("is_sig")]
            fx_start = max(0.0, sig_words[0]["start"] - 0.03)
            fx_end = min(seg["final_dur"] - 0.02, sig_words[-1]["end"] + 0.20)
            seg["sig_fx"] = {
                "path": sig_fx_info["path"],
                "active_dur": sig_fx_info["active_dur"],
                "start": fx_start,
                "win_dur": max(0.65, fx_end - fx_start),
            }

        grouped = group_words_for_tiktok(wt, include_sig=not is_seg0_with_video_sig)

        for k, grp in enumerate(grouped):
            c_start = cursor + grp[0]["start"]
            raw_end = cursor + grp[-1]["end"] + 0.06
            if k + 1 < len(grouped):
                next_start = cursor + grouped[k + 1][0]["start"]
                if next_start - (cursor + grp[-1]["end"]) < 0.18:
                    c_end = next_start
                else:
                    c_end = min(raw_end, next_start)
            elif is_seg0_with_video_sig:
                c_end = min(raw_end, cursor + seg["sig_fx"]["start"])
            else:
                c_end = min(raw_end, cursor + seg["final_dur"] - 0.02)

            shifted_items = [
                {
                    "word": x["word"],
                    "start": cursor + x["start"],
                    "end": cursor + x["end"],
                }
                for x in grp
            ]
            ass_chunks.append({
                "items": shifted_items,
                "start": c_start,
                "end": max(c_start + 0.08, c_end),
                "highlight": seg.get("highlight_word", ""),
            })
        cursor += seg["final_dur"]

    cover_out = OUTPUT_DIR / "cover.png"
    build_cover(
        segments[0].get("bg_cover_path", segments[0]["bg_path"]),
        plan.get("cover_title", "FLASH ACTU"),
        plan.get("theme_color", "red_fire"),
        plan.get("cover_pose", "choque"),
        cover_out,
        catalog=pose_catalog,
    )

    ass_path = OUTPUT_DIR / "subtitles.ass"
    write_ass_subtitles(ass_chunks, ass_path)

    final_video = OUTPUT_DIR / "final_poulpy.mp4"
    render_video(plan, ass_path, final_video, audio_master_blocks=audio_master_blocks, catalog=pose_catalog)

    caption_text = format_tiktok_caption(plan.get("caption_seo", chosen["title"]))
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
                    "cover_pose": plan.get("cover_pose", ""),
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
        choices=["generate", "publish", "check-buffer"],
        default="generate",
        help="'generate' fabrique la vidéo ; 'publish' l'envoie à Buffer ; 'check-buffer' teste la clé Buffer.",
    )
    return parser.parse_args()


if __name__ == "__main__":
    args = parse_args()
    if args.step == "generate":
        asyncio.run(step_generate())
    elif args.step == "publish":
        step_publish()
    elif args.step == "check-buffer":
        step_check_buffer()
