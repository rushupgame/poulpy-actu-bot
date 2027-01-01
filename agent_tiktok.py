import argparse
import array
import asyncio
import base64
import calendar
from collections import deque
from datetime import datetime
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

# Synthèse vocale française (débit vif et micro-variations prosodiques par acte en Partie 2)
VOICE_NAME = os.getenv("POULPY_VOICE", "fr-FR-RemyMultilingualNeural")
VOICE_RATE_HOOK = os.getenv("POULPY_VOICE_RATE_HOOK", "+10%")
VOICE_RATE_SIG = os.getenv("POULPY_VOICE_RATE_SIG", "+18%")
VOICE_PITCH_SIG = os.getenv("POULPY_VOICE_PITCH_SIG", "+2Hz")
VOICE_RATE_BODY = os.getenv("POULPY_VOICE_RATE", "+9%")
VOICE_PITCH = os.getenv("POULPY_VOICE_PITCH", "+0Hz")

# Jingle "Poulpy t'explique !" désactivé par défaut (0) pour préserver la rétention des 3 premières secondes.
# Mets POULPY_INTRO_JINGLE=1 si tu souhaites réactiver le jingle 3D + audio sur le segment 1.
USE_INTRO_JINGLE = os.getenv("POULPY_INTRO_JINGLE", "0").strip().lower() in {"1", "true", "yes"}

# Mode durée : par défaut calibré pour le programme TikTok >60s (62.5s - 65s sans remplissage de 75s).
# Mets POULPY_GROWTH_SHORT_MODE=1 si le compte a <10k abonnés pour viser 40-48s ultra-denses.
GROWTH_SHORT_MODE = os.getenv("POULPY_GROWTH_SHORT_MODE", "0").strip().lower() in {"1", "true", "yes"}
DEFAULT_HARD_MIN = "36.0" if GROWTH_SHORT_MODE else "62.0"
DEFAULT_TARGET_MIN = "40.0" if GROWTH_SHORT_MODE else "63.2"
HARD_MIN_DURATION_SEC = float(os.getenv("HARD_MIN_DURATION_SEC", DEFAULT_HARD_MIN))
MIN_VIDEO_DURATION_SEC = max(HARD_MIN_DURATION_SEC + 0.5, float(os.getenv("MIN_VIDEO_DURATION_SEC", DEFAULT_TARGET_MIN)))

TARGET_SEGMENTS = int(os.getenv("POULPY_TARGET_SEGMENTS", "9" if GROWTH_SHORT_MODE else "12"))
TARGET_WORDS_MIN = int(os.getenv("POULPY_MIN_WORDS", "135" if GROWTH_SHORT_MODE else "195"))
TARGET_WORDS_MAX = int(os.getenv("POULPY_MAX_WORDS", "155" if GROWTH_SHORT_MODE else "215"))

COVER_FRAMES = 1
COVER_INTRO_SEC = COVER_FRAMES / 30.0  # 1 frame exacte à 30 fps (0.033s) pour la miniature

# Dimensions et placements visuels (Poulpy + Cartes Chiffrées + Cover + Emojis flottants)
POULPY_VIDEO_SCALE = int(os.getenv("POULPY_VIDEO_SCALE", "920"))
POULPY_VIDEO_Y = int(os.getenv("POULPY_VIDEO_Y", "235"))
STAT_CARD_Y = int(os.getenv("POULPY_STAT_CARD_Y", "245"))
STAT_CARD_POULPY_SCALE = int(os.getenv("POULPY_STAT_SCALE", "690"))
STAT_CARD_POULPY_Y = int(os.getenv("POULPY_STAT_POULPY_Y", "545"))
COVER_POULPY_BOX = int(os.getenv("POULPY_COVER_BOX", "1060"))
COVER_POULPY_SCALE = int(os.getenv("POULPY_COVER_SCALE", "1035"))
COVER_POULPY_Y = int(os.getenv("POULPY_COVER_Y", "155"))
COVER_TEXT_Y_2L = int(os.getenv("POULPY_COVER_TEXT_Y_2L", "1125"))
COVER_TEXT_Y_1L = int(os.getenv("POULPY_COVER_TEXT_Y_1L", "1195"))
SIG_FX_SCALE = int(os.getenv("POULPY_SIG_FX_SCALE", "980"))
SIG_FX_Y = int(os.getenv("POULPY_SIG_FX_Y", "795"))
EMOJI_STICKER_BOX = int(os.getenv("POULPY_EMOJI_BOX", "220"))
EMOJI_LEFT_X = int(os.getenv("POULPY_EMOJI_LEFT_X", "58"))
EMOJI_RIGHT_X = int(os.getenv("POULPY_EMOJI_RIGHT_X", str(1080 - EMOJI_STICKER_BOX - 58)))
EMOJI_TOP_Y = int(os.getenv("POULPY_EMOJI_TOP_Y", "245"))
EMOJI_TARGET_MIN = int(os.getenv("POULPY_EMOJI_MIN", "4"))
EMOJI_TARGET_MAX = int(os.getenv("POULPY_EMOJI_MAX", "5"))

# Mode d'arrière-plan :
# - "ai_mix" (défaut recommandé) : privilégie Cloudflare Flux 9:16 sur-mesure (2/3) + B-rolls verticaux vérifiés Pexels/Pixabay (1/3)
# - "ai_only" : images IA Cloudflare animées (repli photo/gradient si pas de clé CF)
# - "video_first" : B-rolls Pexels/Pixabay filtrés d'abord, puis repli IA Cloudflare
# - "mix" : 2/3 B-rolls vérifiés + 1/3 IA Cloudflare
# - "image_only" : images uniquement
BG_MEDIA_MODE = os.getenv("POULPY_BG_MODE", "ai_mix").strip().lower()

GENERIC_BROLL_ADJECTIVES = {
    "wide", "modern", "empty", "dark", "glowing", "shot", "view", "close",
    "closeup", "background", "scene", "high", "new", "big", "large", "small",
    "digital", "cinematic", "vertical", "bright", "dramatic", "abstract",
    "night", "day", "street", "city", "urban", "french", "france",
}

NON_COVER_POSES = {"salut", "outro", "tournoie"}

COVER_KEYWORD_POSE_RULES: list[tuple[tuple[str, ...], tuple[str, ...]]] = [
    (("pourquoi", "comment", "secret", "coulisse", "enquete", "enquête", "etude", "étude", "mystere", "mystère"), ("enquete", "question", "sceptique", "explique")),
    (("hausse", "explosion", "flambe", "prix", "tarif", "facture", "impot", "impôt", "taxe", "arnaque", "colere", "colère", "grève", "greve", "abus"), ("colere", "blase", "inquiet", "sceptique")),
    (("cyber", "pirate", "attaque", "alerte", "risque", "danger", "menace", "panne", "crise", "urgence", "tempete", "tempête", "meteo", "météo", "virus", "incendie", "mortier", "police"), ("inquiet", "enquete", "serieux", "peur", "colere")),
    (("ia", "intelligence", "astuce", "conseil", "nouveau", "innovation", "decouverte", "découverte", "solution", "science"), ("idee", "malin", "enquete", "explique", "fier")),
    (("vraiment", "faux", "mythe", "piege", "piège", "doute", "promesse", "attention"), ("sceptique", "enquete", "question", "blase")),
    (("baisse", "chute", "perte", "fermeture", "fin", "crise", "interdit", "suppression"), ("triste", "inquiet", "blase", "serieux")),
    (("victoire", "record", "succes", "succès", "bonne nouvelle", "baisse des prix"), ("fier", "malin", "idee", "content")),
]

THEMATIC_EMOJI_POOLS: list[tuple[tuple[str, ...], tuple[str, ...]]] = [
    (("cyber", "pirate", "hack", "serveur", "donnée", "donnee", "mot de passe", "sécurité", "securite", "numérique", "numerique", "site"), ("💻", "🔒", "🛡️", "⚠️", "🤖", "📱", "🌐", "🔑")),
    (("ia", "robot", "tech", "algorithme", "application", "smartphone", "écran", "ecran", "internet", "réseau", "reseau"), ("🤖", "📱", "⚡", "💡", "💻", "🛰️", "🔍", "⚙️")),
    (("prix", "euro", "argent", "budget", "pouvoir d'achat", "inflation", "facture", "banque", "impôt", "impot", "taxe", "salaire", "coût", "cout", "dollar"), ("💶", "💸", "📈", "🧾", "🛒", "🏦", "💰", "📊")),
    (("train", "sncf", "avion", "aéroport", "aeroport", "voiture", "véhicule", "vehicule", "essence", "carburant", "route", "transport", "métro", "metro"), ("🚄", "✈️", "🚗", "⛽", "🎫", "🚦", "🗺️", "🚨")),
    (("police", "interpellation", "incendie", "mortier", "pompier", "urgence", "sécurité", "securite", "amende"), ("🚨", "🚒", "⚖️", "⚠️", "🛡️", "📊", "🔍", "🏛️")),
    (("météo", "meteo", "pluie", "orage", "tempête", "tempete", "canicule", "chaleur", "froid", "neige", "climat", "volcan", "séisme", "seisme", "eau"), ("🌧️", "⚡", "🌡️", "🌪️", "🌋", "🌊", "☀️", "🌍")),
    (("santé", "sante", "médecin", "medecin", "hôpital", "hopital", "médicament", "medicament", "sommeil", "sport", "cerveau", "étude", "etude", "science"), ("🔬", "🏥", "💊", "🧬", "🧠", "📊", "🩺", "🏃")),
    (("magasin", "supermarché", "supermarche", "ticket", "achat", "consommateur", "alimentation", "repas", "logement", "maison", "électricité", "electricite"), ("🛒", "🧾", "🏠", "⚡", "📦", "🏷️", "🔋", "🍽️")),
    (("loi", "gouvernement", "état", "etat", "justice", "règle", "regle", "école", "ecole", "travail", "entreprise"), ("⚖️", "📋", "🏛️", "📢", "📌", "💼", "🎯", "🔍")),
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
    ("Franceinfo", "https://www.francetvinfo.fr/titres.rss"),
    ("20 Minutes", "https://www.20minutes.fr/feeds/rss-une.xml"),
    ("BFMTV", "https://www.bfmtv.com/rss/news-24-7/"),
    ("Le Parisien", "https://feeds.leparisien.fr/leparisien/rss"),
    ("Le Monde", "https://www.lemonde.fr/rss/une.xml"),
    ("Numerama", "https://www.numerama.com/feed/"),
    ("Google News 1h", "https://news.google.com/rss/search?q=when:1h&hl=fr&gl=FR&ceid=FR:fr"),
]

# Mots-clés déclenchant automatiquement le ton "grave" côté Python (bloque tout sourire inapproprié)
GRAVE_KEYWORDS = (
    "incendie", "incendié", "incendie", "brûl", "brul", "blessé", "blesse", "mort", "tué",
    "victime", "violence", "mortier", "interpellation", "garde à vue", "attaque", "cyberattaque",
    "arnaque", "escroquerie", "crise", "hausse", "flambée", "inflation", "impôt", "impot",
    "taxe", "amende", "grève", "greve", "accident", "catastrophe", "tempête", "tempete",
    "inondation", "guerre", "pénurie", "penurie", "alerte", "danger", "menace", "faillite",
    "licenciement", "fermeture", "coupure", "panne",
)

UPBEAT_POSES = {"idee", "malin", "complice", "fier", "rire", "content", "zen", "salut", "outro"}
BANNED_EMOJIS = ("📅", "📆", "🗓")
BANNED_BG_SUBSTRINGS = (
    "greenscreen", "green screen", "green-screen", "chroma", "subscribe", "breaking news",
    "template", "overlay", "lower third", "cartoon", "animation", "white background",
    "new york times", "trump", "newspaper", "magazine", "mockup",
)

THEME_PALETTES = {
    "steel_blue": ((25, 115, 210), (10, 35, 80)),
    "neon_purple": ((145, 40, 220), (45, 10, 85)),
    "amber_gold": ((225, 135, 15), (85, 40, 5)),
    "cyber_cyan": ((0, 165, 195), (8, 45, 70)),
    "magenta_pop": ((205, 30, 125), (75, 10, 50)),
    "royal_indigo": ((65, 55, 215), (20, 15, 80)),
    "red_fire": ((210, 35, 25), (90, 10, 10)),
    "emerald_green": ((25, 165, 95), (10, 60, 35)),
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
    "salut": "UNIQUEMENT pour le tout dernier segment sur un sujet neutre ou positif",
    "outro": "UNIQUEMENT pour le tout dernier segment sur un sujet neutre ou positif",
    "content": "UNIQUEMENT sur une vraie bonne nouvelle réjouissante (STRICTEMENT INTERDIT sur un danger, une crise ou une violence)",
    "zen": "UNIQUEMENT sur un conseil apaisant ou rassurant (max 1 fois par vidéo, interdit sur un danger)",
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
    "conclusion": ["question", "serieux", "salut", "outro"],
    "fin": ["question", "serieux", "salut", "outro"],
}

LUT_INV_CORE = [0 if i >= 250 else 255 for i in range(256)]
LUT_FG_INT = [255 if i <= 6 else 0 for i in range(256)]
LUT_NEAR_MSK = [255 if i > 6 else 0 for i in range(256)]
LUT_SOFT_CAP = [min(255, i + 18) for i in range(256)]
LUT_DOM_75 = [255 if i >= 75 else 0 for i in range(256)]
LUT_DOM_115 = [255 if i >= 115 else 0 for i in range(256)]

FR_NUMBER_VALUES = {
    "un": 1, "une": 1, "deux": 2, "trois": 3, "quatre": 4, "cinq": 5, "six": 6, "sept": 7,
    "huit": 8, "neuf": 9, "dix": 10, "onze": 11, "douze": 12, "treize": 13, "quatorze": 14,
    "quinze": 15, "seize": 16, "vingt": 20, "vingts": 20, "trente": 30, "quarante": 40,
    "cinquante": 50, "soixante": 60, "cent": 100, "cents": 100, "mille": 1000,
}


def french_words_to_digits(text: str) -> str:
    """Convertit 'quarante-trois' (y compris tirets Unicode) en '43', 'trois cent mille' en '300000'."""
    text = re.sub(r"[\u2010\u2011\u2012\u2013\u2014\u2212]", "-", text or "")
    tokens = re.split(r"(\s+)", text)
    out: list[str] = []
    i, n = 0, len(tokens)

    def parts_of(tok: str):
        m = re.match(r"^([«(\"]*(?:[dl]['’])?)(.*?)([.,;:!?…»)\"]*)$", tok, flags=re.IGNORECASE)
        pre, core, post = m.groups()
        parts = core.lower().split("-")
        ok = bool(core) and all(x in FR_NUMBER_VALUES or x == "et" for x in parts) and parts != ["et"]
        return pre, parts if ok else None, post

    while i < n:
        pre, parts, post = parts_of(tokens[i]) if tokens[i].strip() else ("", None, "")
        prev = next((t.lower() for t in reversed(out) if t.strip()), "")
        if (
            parts is None
            or parts[0] == "et"
            or (parts in (["cent"], ["cents"]) and prev and (prev == "pour" or prev[-1].isdigit()))
            or (parts == ["neuf"] and prev in {"de", "tout", "flambant", "à"})
        ):
            out.append(tokens[i])
            i += 1
            continue
        words, j, end_post = list(parts), i, post
        while not end_post and j + 2 < n:
            pre2, nxt, post2 = parts_of(tokens[j + 2])
            if tokens[j + 2].lower() == "et" and j + 4 < n:
                _, after, post3 = parts_of(tokens[j + 4])
                if after and after[0] in {"un", "une", "onze"}:
                    words += ["et", *after]
                    j, end_post = j + 4, post3
                    continue
            if not nxt or pre2 or nxt[0] == "et":
                break
            words += nxt
            j, end_post = j + 2, post2

        if words in (["un"], ["une"]):
            out.append(tokens[i])
            i += 1
            continue
        total = current = 0
        for w in words:
            if w == "et":
                continue
            v = FR_NUMBER_VALUES[w]
            if w in {"vingt", "vingts"} and current % 100 == 4:
                current += 76
            elif w in {"cent", "cents"} and current < 10:
                current = (current or 1) * 100
            elif w in {"cent", "cents"}:
                end_post = " cents" + end_post
            elif w == "mille":
                total += (current or 1) * 1000
                current = 0
            else:
                current += v
        out.append(f"{pre}{total + current}{end_post}")
        i = j + 1

    result = "".join(out)
    return re.sub(r"(\d+) virgule (\d+)", r"\1,\2", result)


def space_thousands(text: str, sep: str = "\u202f") -> str:
    """Formate 43000 -> 43 000 sans toucher aux années à 4 chiffres."""
    return re.sub(r"\d{5,}", lambda m: f"{int(m.group(0)):,}".replace(",", sep), text)


def normalize_script_text(text: str) -> str:
    """Nettoie le script avant TTS et sous-titres (nombres, symboles, décimales, années, orthographe)."""
    text = french_words_to_digits(text)
    t = re.sub(r"\b((?:19|20)\d{2})\s*[-–]\s*((?:19|20)\d{2})\b", r"\1 à \2", text)
    t = re.sub(r"(\d)\s*%", r"\1 pour cent", t)
    t = re.sub(r"(\d)\s*€", r"\1 euros", t)
    t = re.sub(r"(\d)\s*\$", r"\1 dollars", t)
    t = re.sub(r"(\d)\s*°C\b", r"\1 degrés", t)

    def _round(m: re.Match) -> str:
        whole, dec = m.group(1), m.group(2)
        if int(whole) < 10:
            return m.group(0)
        return str(int(float(f"{whole}.{dec}") + 0.5))

    t = re.sub(r"\b(\d+),(\d+)(?=\s*(?:pour cent|dollars|euros))", _round, t)
    t = re.sub(r"\bgardés\s+à\s+vue\b", "gardes à vue", t, flags=re.IGNORECASE)
    t = re.sub(r"\bde l['’]El Ni[ñn]o\b", "d'El Niño", t, flags=re.IGNORECASE)
    t = re.sub(r"\bL['’]El Ni[ñn]o\b", "El Niño", t)
    t = re.sub(r"\bl['’]El Ni[ñn]o\b", "El Niño", t)
    return t


def slugify_seo(text: str, max_len: int = 52) -> str:
    """Crée un slug SEO propre sans accents pour nommer le fichier MP4 TikTok."""
    norm = unicodedata.normalize("NFKD", (text or "").lower())
    ascii_txt = "".join(ch for ch in norm if not unicodedata.combining(ch))
    slug = re.sub(r"[^a-z0-9]+", "-", ascii_txt).strip("-")
    if not slug:
        return "actu-france"
    return slug[:max_len].rstrip("-") or "actu-france"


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
    base = re.sub(r"_greenscreen$", "", (raw_name or "").strip(), flags=re.IGNORECASE)
    base = unicodedata.normalize("NFKD", base.lower())
    base = "".join(ch for ch in base if not unicodedata.combining(ch))
    base = re.sub(r"[_\-\s]*\d+$", "", base)
    return re.sub(r"[^a-z]", "", base)


def is_excluded_non_pose_key(key: str) -> bool:
    if not key or key in EXCLUDED_POSE_KEYS:
        return True
    return key.startswith(("texte", "logo", "jingle", "titre"))


def discover_pose_catalog() -> dict[str, dict[str, list[Path]]]:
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
    """Valide les poses, évite 2 poses identiques consécutives et respecte le ton grave sur la fin."""
    plan["cover_pose"] = match_available_pose(plan.get("cover_pose", "enquete"), catalog)
    segments = plan.get("segments", [])
    n_seg = len(segments)
    is_grave = str(plan.get("tone", "grave")).lower() == "grave"
    available = [p for p in catalog.keys() if p not in {"salut", "outro"}] or list(catalog.keys())
    max_per_pose = 2 if len(available) >= 8 else (3 if len(available) >= 5 else 99)

    rotation_pool = [
        p for p in (
            "explique", "enquete", "serieux", "sceptique", "inquiet",
            "question", "tournoie", "colere", "triste", "blase", "choque", "idee", "malin",
        )
        if p in catalog and (not is_grave or p not in UPBEAT_POSES)
    ] + [p for p in available if p not in {"content", "zen"}]

    counts: dict[str, int] = {}
    prev_pose = ""

    for idx, seg in enumerate(segments):
        is_last = idx == n_seg - 1
        pose = match_available_pose(seg.get("pose", "serieux"), catalog)

        if is_last:
            if is_grave:
                if "question" in catalog:
                    pose = "question"
                elif pose in UPBEAT_POSES:
                    pose = match_available_pose("serieux", catalog)
            else:
                if "question" in catalog and "?" in seg.get("text", ""):
                    pose = "question"
                elif "salut" in catalog and pose not in {"salut", "outro", "question"}:
                    pose = "salut"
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

    title_txt = (
        (chosen_news or {}).get("title", "")
        + " "
        + plan.get("hook_question", "")
        + " "
        + plan.get("cover_title", "")
    ).lower()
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

    overused_choque = raw_cover == "choque" and len(cover_pool) > 1 and (seed_val % 6 != 0)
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


def select_varied_theme_color(
    plan: dict,
    history: list | None = None,
    chosen_news: dict | None = None,
) -> str:
    all_themes = list(THEME_PALETTES.keys())
    recent_themes = [
        h.get("theme_color", "")
        for h in (history or [])[-4:]
        if h.get("theme_color") in THEME_PALETTES
    ]
    blocked = set(recent_themes[-3:])

    raw_theme = str(plan.get("theme_color", "")).strip()
    title_txt = ((chosen_news or {}).get("title", "") + plan.get("cover_title", "")).lower()
    seed_val = sum((i + 1) * ord(c) for i, c in enumerate(title_txt)) if title_txt else int(time.time())

    overused_rg = raw_theme in {"red_fire", "emerald_green"} and (seed_val % 3 != 0)

    if raw_theme in THEME_PALETTES and raw_theme not in blocked and not overused_rg:
        plan["theme_color"] = raw_theme
        return raw_theme

    pool = [t for t in all_themes if t not in blocked and t not in {"red_fire", "emerald_green"}]
    if not pool:
        pool = [t for t in all_themes if t not in blocked] or all_themes

    chosen_theme = pool[seed_val % len(pool)]
    plan["theme_color"] = chosen_theme
    return chosen_theme


def _clean_hook_sentence(raw_hook: str) -> str:
    txt = (raw_hook or "").strip()
    txt = re.sub(r"\s*#\S+", "", txt).strip()
    txt = re.sub(r"^[^\wÀ-ÿ«\"'\d]+", "", txt).strip()
    txt = re.sub(r"\s*poulpy\s+t['’]explique\s*[!?.…]*\s*$", "", txt, flags=re.IGNORECASE).strip()
    if not txt:
        return ""
    low = txt.lower()
    is_question = low.startswith(INTERROGATIVE_PREFIXES) or "?" in txt
    txt = txt.rstrip(" .,:;!?\t")
    if not txt:
        return ""
    return f"{txt} ?" if is_question else f"{txt}."


def _pick_strong_highlight_word(hook_sentence: str, current_hi: str) -> str:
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
    """Aligne l'intro parlée du Segment 1 sur la meilleure accroche, avec ou sans jingle selon USE_INTRO_JINGLE."""
    segments = plan.get("segments") or []
    if not segments:
        return

    hook_from_field = _clean_hook_sentence(plan.get("hook_question", ""))
    hook_from_seg0 = _clean_hook_sentence(segments[0].get("text", ""))

    chosen_hook = ""
    for candidate in (hook_from_field, hook_from_seg0):
        wc = len(candidate.split())
        if 5 <= wc <= 17:
            chosen_hook = candidate
            break
    if not chosen_hook:
        chosen_hook = hook_from_seg0 or hook_from_field
    if not chosen_hook:
        return

    plan["hook_question"] = chosen_hook
    if USE_INTRO_JINGLE:
        segments[0]["text"] = f"{chosen_hook} Poulpy t'explique !"
    else:
        # Si le segment 0 contenait déjà une phrase complémentaire après le hook, on la préserve sans le jingle
        seg0_clean = re.sub(r"\s*poulpy\s+t['’]explique\s*[!?.…]*", "", segments[0].get("text", ""), flags=re.IGNORECASE).strip()
        segments[0]["text"] = seg0_clean if len(seg0_clean.split()) >= len(chosen_hook.split()) else chosen_hook

    segments[0]["highlight_word"] = _pick_strong_highlight_word(
        segments[0]["text"],
        segments[0].get("highlight_word", ""),
    )


def _auto_extract_stat_card(text: str) -> dict | None:
    """Extrait automatiquement une carte chiffrée propre si le LLM n'en a pas fourni sur un segment statistique fort."""
    m = re.search(
        r"\b(\+?\-?\d[\d\s\u202f]*(?:,\d+)?)\s*(pour cent|%|euros?|€|dollars?|\$|milliards?|millions?|véhicules?|voitures?|mortiers?|policiers?|foyers?|interpellations?)\b",
        text,
        flags=re.IGNORECASE,
    )
    if not m:
        return None
    raw_num = m.group(1).strip()
    unit = m.group(2).strip().lower()
    if re.fullmatch(r"(?:19|20)\d{2}", raw_num.replace(" ", "")):
        return None

    display_num = space_thousands(raw_num.replace(" ", ""))
    if unit in {"pour cent", "%"}:
        big_number = f"{display_num} %"
        after = text[m.end():].strip(" ,.;:!?")
        words = [w for w in re.findall(r"[A-Za-zÀ-ÿ0-9']+", after) if w.lower() not in TINY_FR_WORDS][:3]
        label = " ".join(words).upper() or "ÉVOLUTION CLÉ"
    elif unit.startswith("euro") or unit == "€":
        big_number = f"{display_num} €"
        label = "MONTANT CLÉ"
    elif unit.startswith("dollar") or unit == "$":
        big_number = f"{display_num} $"
        label = "MONTANT CLÉ"
    else:
        big_number = display_num
        after_words = [w for w in re.findall(r"[A-Za-zÀ-ÿ]+", text[m.end():])[:2]]
        label = " ".join([unit.upper(), *[w.upper() for w in after_words]])[:24].strip()

    return {"big_number": big_number[:12], "label": label[:24], "sublabel": ""}


def enforce_script_quality(
    plan: dict,
    chosen_news: dict,
    pose_catalog: dict[str, dict[str, list[Path]]],
) -> dict[str, dict[str, list[Path]]]:
    """
    Garde-fous Python :
    1) Verrouille le ton 'grave' dès qu'un mot-clé sensible apparaît (interdit les poses souriantes).
    2) Élimine les répétitions robotiques de débuts de phrases ('Et pour toi, concrètement...').
    3) Adoucit les inversions sujet-verbe rigides ('brûlent-ils').
    4) Calibre 1 à 3 Big Stat Cards espacées pour casser la monotonie visuelle.
    """
    segments = plan.get("segments") or []
    full_txt = (
        f"{chosen_news.get('title', '')} {plan.get('hook_question', '')} "
        + " ".join(s.get("text", "") for s in segments)
    ).lower()

    if any(k in full_txt for k in GRAVE_KEYWORDS):
        plan["tone"] = "grave"

    repeated_openers = [
        ("et_pour_toi", re.compile(r"^(?:et\s+)?pour\s+toi\s*,?\s*concrètement\s*[,:?!\-–]*\s*", re.IGNORECASE)),
        ("concretement", re.compile(r"^concrètement\s*,?\s*(?:pour\s+toi\s*,?\s*)?", re.IGNORECASE)),
        ("cote_conseil", re.compile(r"^côté\s+pratique\s*[,:?!\-–]*\s*", re.IGNORECASE)),
    ]
    seen_openers: set[str] = set()

    for idx, seg in enumerate(segments):
        txt = (seg.get("text") or "").strip()
        if not USE_INTRO_JINGLE:
            txt = re.sub(r"\s*poulpy\s+t['’]explique\s*[!?.…]*", "", txt, flags=re.IGNORECASE).strip()

        for key_op, pat in repeated_openers:
            m = pat.match(txt)
            if m:
                if key_op in seen_openers:
                    txt = txt[m.end():].strip()
                    if txt:
                        txt = txt[0].upper() + txt[1:]
                else:
                    seen_openers.add(key_op)

        # Supprime l'inversion pronominale lourde ("brûlent-ils" -> "brûlent", "explosent-elles" -> "explosent")
        txt = re.sub(r"\b([a-zà-ÿ]{4,})-(?:t-)?(il|elle|ils|elles)\b", r"\1", txt, flags=re.IGNORECASE)
        txt = re.sub(r"\s{2,}", " ", txt).strip()
        seg["text"] = normalize_script_text(txt)

    # Validation et espacement des Big Stat Cards (max 3 par vidéo, jamais au segment 0 ni sur 2 segments collés)
    valid_card_indices: list[int] = []
    for idx, seg in enumerate(segments):
        raw_card = seg.get("stat_card")
        if idx == 0 or idx == len(segments) - 1:
            seg["stat_card"] = None
            continue
        if isinstance(raw_card, dict) and raw_card.get("big_number") and raw_card.get("label"):
            if len(valid_card_indices) < 3 and (not valid_card_indices or idx - valid_card_indices[-1] >= 2):
                raw_card["big_number"] = space_thousands(french_words_to_digits(str(raw_card["big_number"]).strip()))[:14]
                raw_card["label"] = french_words_to_digits(str(raw_card["label"]).strip().upper())[:26]
                raw_card["sublabel"] = french_words_to_digits(str(raw_card.get("sublabel") or "").strip())[:32]
                valid_card_indices.append(idx)
            else:
                seg["stat_card"] = None
        else:
            seg["stat_card"] = None

    if not valid_card_indices:
        for idx in range(1, max(1, len(segments) - 1)):
            if len(valid_card_indices) >= 2:
                break
            if valid_card_indices and idx - valid_card_indices[-1] < 3:
                continue
            auto_card = _auto_extract_stat_card(segments[idx].get("text", ""))
            if auto_card:
                segments[idx]["stat_card"] = auto_card
                valid_card_indices.append(idx)

    if str(plan.get("tone", "grave")).lower() == "grave":
        filtered = {k: v for k, v in pose_catalog.items() if k not in UPBEAT_POSES}
        return filtered or pose_catalog
    return pose_catalog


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

                pub_str = ""
                if entry.get("published_parsed"):
                    pub_ts = calendar.timegm(entry.published_parsed)
                    age_min = (now - pub_ts) / 60.0
                    if age_min > max_age_minutes or age_min < -15:
                        continue
                    pub_str = datetime.utcfromtimestamp(pub_ts).strftime("%d/%m/%Y %Hh%M UTC")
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
                    "published_str": pub_str,
                })
        by_source: dict[str, list] = {}
        for c in candidates:
            by_source.setdefault(c["source"], []).append(c)
        mixed = []
        while any(by_source.values()):
            for bucket in by_source.values():
                if bucket:
                    mixed.append(bucket.pop(0))
        return mixed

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
        "whisper", "guard", "safeguard", "tts", "playai",
        "orpheus", "embed", "compound", "allam",
    )
    chat_models = [m for m in available if not any(k in m.lower() for k in excluded_keywords)]
    if not chat_models:
        raise RuntimeError(f"Aucun modèle texte disponible sur cette clé Groq : {available}")

    preferred_patterns = [
        "llama-4", "llama-3.3", "gpt-oss-120b", "gpt-oss",
        "kimi", "moonshot", "qwen", "deepseek", "llama", "gemma", "mixtral",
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
    temperature: float = 0.38,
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
                    "\nIMPORTANT : sois ultra-concis dans bg_prompt (8 mots anglais max) et compacte le JSON "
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
                        print(f"[GROQ] Ajustement max_tokens={cur_max_tokens} selon plafond OTPM ({limit_val})...")
                        continue
                    print(f"[GROQ] Plafond OTPM trop bas sur {model_id} ({limit_val} < {min_needed_tokens}), suivant...")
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
    pick_system_prompt = (
        "Tu es le rédacteur en chef d'un compte TikTok d'actualité virale en France ('Poulpy t'explique'). "
        "Note chaque actualité sur 40 : "
        "1) Impact direct sur le quotidien ou le portefeuille des Français (prix, lois, carburants, santé, tech, emploi, sécurité) /10 ; "
        "2) Présence d'un PARADOXE fort, d'une surprise contre-intuitive ou d'une injustice /10 ; "
        "3) Capacité à déclencher un VRAI DÉBAT à deux camps légitimes en commentaires /10 ; "
        "4) Clarté narrative résumable en 3 chiffres maximum (pénalise les catalogues statistiques administratifs plats) /10. "
        "Écarte les faits divers sanglants sans enjeu national, attentats et résultats sportifs mineurs. "
        "Réponds en JSON strict avec les 3 meilleures : "
        '{"top": [{"index": 0, "topic_slug": "3-mots-cles-seo"}]}.'
    )
    pick_data = ask_groq_json(
        client=client,
        candidate_models=candidate_models,
        temperature=0.25,
        max_output_tokens=600,
        min_needed_tokens=150,
        system_prompt=pick_system_prompt,
        user_prompt=f"Voici les actus fraîches :\n{numbered}",
    )

    picks = []
    for item in (pick_data.get("top") or [])[:3]:
        try:
            i_pick = int(item.get("index", -1))
        except (TypeError, ValueError, AttributeError):
            continue
        if 0 <= i_pick < len(candidates):
            picks.append((i_pick, str(item.get("topic_slug") or candidates[i_pick]["title"][:30])))
    if not picks:
        picks = [(0, candidates[0]["title"][:30])]

    chosen, article_text = None, ""
    for i_pick, slug in picks:
        cand = candidates[i_pick]
        text = ""
        try:
            downloaded = trafilatura.fetch_url(cand["url"])
            if downloaded:
                text = trafilatura.extract(downloaded) or ""
        except Exception as exc:
            print(f"[TRAFILATURA] Extraction partielle : {exc}")
        if chosen is None or len(text) > len(article_text):
            chosen, article_text = cand, text
            chosen["topic_slug"] = slugify_seo(slug)
        if len(text) >= 500:
            break
    print(f"[ACTU RETENUE] {chosen['title']} ({chosen['source']}, {len(article_text)} caractères)")

    now_str = datetime.now().strftime("%d/%m/%Y à %Hh%M")
    pub_info = chosen.get("published_str") or "aujourd'hui"
    source_context = (
        f"Date et heure actuelles au moment du script : {now_str}\n"
        f"Date de publication de l'article : {pub_info}\n"
        f"Titre : {chosen['title']}\n"
        f"Source : {chosen['source']}\n"
        f"Résumé RSS : {chosen['summary']}\n"
        f"Contenu extrait : {article_text[:4200]}"
    )

    poses_json_list, pose_rules_block = build_pose_prompt_rules(pose_catalog)
    recent_covers = {normalize_pose_key(h.get("cover_pose", "")) for h in (history or [])[-3:] if h.get("cover_pose")}
    cover_example_pool = [
        p for p in ("enquete", "inquiet", "sceptique", "colere", "question", "idee", "malin", "blase", "serieux")
        if p in pose_catalog and p not in recent_covers
    ] or [p for p in pose_catalog.keys() if p not in NON_COVER_POSES and p != "choque"] or list(pose_catalog.keys())
    sample_cover_pose = cover_example_pool[sum(ord(c) for c in chosen["title"]) % len(cover_example_pool)]
    sample_hook_pose = "enquete" if "enquete" in pose_catalog else sample_cover_pose
    jingle_rule = (
        'suivi de " Poulpy t\'explique !"'
        if USE_INTRO_JINGLE
        else 'SANS ajouter "Poulpy t\'explique" (attaque directe dans le vif du sujet dès la 1re seconde)'
    )

    script_prompt = f"""
Génère en JSON strict le paquet de production d'une vidéo TikTok d'actualité virale ({TARGET_SEGMENTS} segments, {TARGET_WORDS_MIN} à {TARGET_WORDS_MAX} mots parlés au total).

RÈGLES ÉDITORIALES IMPÉRATIVES :
1. VÉRITÉ & COHÉRENCE TEMPORELLE : utilise UNIQUEMENT les faits présents dans la source. Vérifie la date actuelle ({now_str}) : si l'article dresse le bilan d'un événement DÉJÀ PASSÉ (ex: nuit dernière, réveillon passé, vote déjà effectué), parle exclusivement au PASSÉ ou au constat actuel — INTERDICTION d'écrire "ce soir", "avant de sortir" ou de donner des consignes fictives pour un événement terminé.
2. SOBRIÉTÉ DES CHIFFRES : sélectionne au MAXIMUM 3 ou 4 chiffres forts dans toute la vidéo pour illustrer un contraste ou un paradoxe. Ne fais JAMAIS une liste indigeste de 8 statistiques et ne répète JAMAIS deux fois le même chiffre.
3. ACCROCHE ("hook_question") : 9 à 13 mots en français parlé ultra-naturel, SANS inversion sujet-verbe ("brûlent-ils", "faut-il" INTERDITS). Ne commence par "Pourquoi" QUE si l'article explique réellement les causes profondes ; sinon ouvre sur le paradoxe choc ou l'impact direct sur les Français. Pas d'émoji.
4. ZÉRO RÉPÉTITION ROBOTIQUE : chaque segment doit commencer différemment. INTERDICTION ABSOLUE de répéter la tournure "Et pour toi, concrètement" (autorisée au grand maximum 1 seule fois dans toute la vidéo, jamais 2). Zéro mot bouche-trou ("aujourd'hui" en fin de phrase, "immédiatement et prudemment").
5. LANGUE ORALE : tous les nombres en chiffres arabes ("3 jours", "43000 mortiers", sauf "un"/"une"). Écris "pour cent", "euros", "dollars" en toutes lettres. Phrases vives, rythmées, tutoiement naturel.
6. STRUCTURE NARRATIVE EN {TARGET_SEGMENTS} SEGMENTS (environ 16 à 19 mots par segment) :
   - Segment 1 : "hook_question" {jingle_rule}.
   - Segments 2 à 3 : le fait majeur + le paradoxe ou contraste principal (ce qui surprend vraiment dans la source).
   - Segments 4 à {TARGET_SEGMENTS - 4} : décryptage clair du mécanisme, des causes documentées par la source ou des mesures prises.
   - Segments {TARGET_SEGMENTS - 3} à {TARGET_SEGMENTS - 2} : ce que ça implique réellement (enjeux légaux, financiers, sécurité ou suite attendue selon la source, sans conseils inventés).
   - Segment {TARGET_SEGMENTS} (dernier) : UNE question de débat clivante et précise opposant deux options légitimes liées au cœur du sujet (ex: "Face à X, tu penses qu'il faut interdire Y ou durcir les sanctions contre Z ?"). INTERDIT : "Dis-le en commentaire", "au revoir", questions banales hors-sujet.
7. "stat_card" : sur 2 segments clés contenant une statistique majeure (jamais sur le segment 1 ni le dernier, et pas sur deux segments collés), renseigne {{"big_number": "821", "label": "VÉHICULES INCENDIÉS", "sublabel": "-30 % sur un an"}} ; mets null sur tous les autres segments.
8. "cover_title" : 2 ou 3 mots COURTS EN FRANÇAIS MAJUSCULES AVEC ACCENTS (ex: "BILAN RÉVEILLON", "PRIX DU TRAIN") optimisés pour le SEO visuel TikTok.
9. "tone" : "grave" (incendie, blessés, violence, hausse de prix, crise, arnaque, danger, alerte), "neutre" ou "positif". Sur ton "grave", ZÉRO pose joyeuse/souriante.
10. POSES ("cover_pose" et "pose" de segment exactement parmi {poses_json_list}) :
{pose_rules_block}
   Varie les expressions : jamais 2 poses identiques d'affilée, pas de "choque" systématique en cover.
11. "highlight_word" : 1 mot fort présent exactement dans "text" du segment.
12. "topic_emoji" : 1 émoji concret différent à chaque segment.
13. "bg_prompt" : scène photoréaliste verticale 9:16 en anglais (12 à 16 mots) ancrée dans le contexte français réel du segment, SANS humain ni visage, SANS texte ni journal (ex: "dark Parisian street at night with blue police emergency lights reflecting on wet asphalt, no people, no text").
14. "bg_query" : 2 mots anglais physiques ultra-concrets pour stock vidéo vertical (ex: "police lights", "high speed train", "supermarket aisle").
15. DESCRIPTION SEO : "caption_points" = 3 faits courts distincts ; "caption_question" = la question de débat clivante ; "hashtags" = 3 mots-clés SEO précis sans #.

Format JSON attendu :
{{
  "tone": "grave",
  "hook_question": "Moins de voitures brûlées au réveillon, mais un autre chiffre inquiète vraiment.",
  "cover_title": "BILAN RÉVEILLON",
  "theme_color": "steel_blue",
  "cover_pose": "{sample_cover_pose}",
  "visual_topic_en": "police emergency lights night",
  "caption_points": ["fait 1", "fait 2", "fait 3"],
  "caption_question": "Faut-il interdire la vente de mortiers aux particuliers ou alourdir les peines ?",
  "hashtags": ["bilanreveillon", "securite", "actufrance"],
  "segments": [
    {{
      "text": "Moins de voitures brûlées au réveillon, mais un autre chiffre inquiète vraiment.",
      "pose": "{sample_hook_pose}",
      "highlight_word": "chiffre",
      "topic_emoji": "🚨",
      "stat_card": null,
      "bg_prompt": "dark Parisian street at night with flashing blue police lights on wet cobblestones, no people, no text",
      "bg_query": "police lights"
    }}
  ]
}}
"""
    plan = ask_groq_json(
        client=client,
        candidate_models=candidate_models,
        temperature=0.38,
        max_output_tokens=3600,
        min_needed_tokens=900,
        system_prompt=script_prompt,
        user_prompt=source_context,
    )

    synchronize_hook_and_caption(plan)
    total_words = sum(len(s.get("text", "").split()) for s in plan.get("segments", []))
    print(f"[SCRIPT] Jet initial : {len(plan.get('segments', []))} segments, {total_words} mots. Hook : {plan.get('hook_question')}")

    min_acceptable_words = TARGET_WORDS_MIN - 10
    for attempt in range(2):
        if total_words >= min_acceptable_words and len(plan.get("segments", [])) >= TARGET_SEGMENTS - 1:
            break
        saved_hook = plan.get("hook_question", "")
        print(f"[SCRIPT] Texte trop court ({total_words} mots < {min_acceptable_words}), enrichissement factuel {attempt + 1}/2...")
        try:
            new_plan = ask_groq_json(
                client=client,
                candidate_models=candidate_models,
                temperature=0.38,
                max_output_tokens=3800,
                min_needed_tokens=950,
                system_prompt=script_prompt,
                user_prompt=(
                    f"{source_context}\n\n"
                    f"Ton jet précédent faisait seulement {total_words} mots. Garde cette accroche : \"{saved_hook}\". "
                    f"Développe le mécanisme et le contexte factuel de la source (sans répéter de formule ni inventer de conseils) "
                    f"pour atteindre {TARGET_WORDS_MIN} à {TARGET_WORDS_MAX} mots sur {TARGET_SEGMENTS} segments."
                ),
            )
            new_words = sum(len(s.get("text", "").split()) for s in new_plan.get("segments", []))
            if new_words > total_words:
                new_plan["hook_question"] = new_plan.get("hook_question") or saved_hook
                synchronize_hook_and_caption(new_plan)
                plan, total_words = new_plan, new_words
            print(f"[SCRIPT] Jet enrichi : {len(plan.get('segments', []))} segments, {total_words} mots.")
        except Exception as exc:
            print(f"[SCRIPT] Conservation du jet précédent ({exc})")

    for key in ("hook_question", "cover_title"):
        if plan.get(key):
            plan[key] = french_words_to_digits(str(plan[key]))

    effective_catalog = enforce_script_quality(plan, chosen, pose_catalog)
    diversify_segment_poses(plan, effective_catalog)
    chosen_cover_pose = select_varied_cover_pose(plan, effective_catalog, history=history, chosen_news=chosen)
    chosen_theme = select_varied_theme_color(plan, history=history, chosen_news=chosen)
    print(f"[COVER POSE] Miniature : {chosen_cover_pose} | Thème : {chosen_theme} | Ton : {plan.get('tone')}")
    return chosen, plan


def ensure_bg_vignette_png() -> Path:
    vig_path = TEMP_DIR / "bg_vignette_1080x1920.png"
    if vig_path.exists() and vig_path.stat().st_size > 1024:
        return vig_path

    overlay = Image.new("RGBA", (1080, 1920), (0, 0, 0, 40))
    odraw = ImageDraw.Draw(overlay)
    for y in range(960, 1920):
        ratio = (y - 960) / 960.0
        alpha = int(40 + 138 * (ratio ** 1.22))
        odraw.line([(0, y), (1080, y)], fill=(0, 0, 0, min(185, alpha)))
    overlay.save(vig_path, "PNG")
    return vig_path


def polish_bg_image(img: Image.Image, blur_radius: float) -> Image.Image:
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
        # Bloque les soirées champagne, parades festives, touristes et journaux étrangers hors-sujet
        "champagne", "party", "toast", "celebration", "drinking", "wine", "cocktail",
        "parade", "carnival", "festival", "pride", "newspaper", "nytimes", "cathedral",
        "duomo", "milan", "venice", "rome", "tourism", "vacation", "beach",
    }
    banned_tags = {t for t in raw_banned if t not in context_low}
    human_tags = {
        "person", "woman", "man", "girl", "boy", "people", "talking", "interview",
        "silhouette", "hoodie", "walking", "pedestrian", "human", "smiling", "couple",
        "hand", "hands", "reporter", "journalist", "speaker", "presenter", "businessman",
        "crowd", "friends", "laughing", "guests",
    }
    return banned_tags, human_tags


def _build_broll_queries(bg_query: str, visual_topic_en: str) -> list[str]:
    raw_q = [w for w in re.findall(r"[a-zA-Z0-9]+", (bg_query or "").lower()) if len(w) > 2]
    raw_t = [w for w in re.findall(r"[a-zA-Z0-9]+", (visual_topic_en or "").lower()) if len(w) > 2]

    q_nouns = [w for w in raw_q if w not in GENERIC_BROLL_ADJECTIVES] or raw_q
    t_nouns = [w for w in raw_t if w not in GENERIC_BROLL_ADJECTIVES] or raw_t

    raw_candidates: list[str] = []
    if q_nouns:
        raw_candidates.append(" ".join(q_nouns[:3]))
    if len(q_nouns) >= 2:
        raw_candidates.append(" ".join(q_nouns[:2]))
    if t_nouns and q_nouns and t_nouns[0] not in q_nouns[:2]:
        raw_candidates.append(f"{t_nouns[0]} {q_nouns[0]}")
    if len(t_nouns) >= 2:
        raw_candidates.append(" ".join(t_nouns[:2]))

    deduped: list[str] = []
    seen: set[str] = set()
    for c in raw_candidates:
        c_clean = c.strip()
        if c_clean and c_clean not in seen:
            seen.add(c_clean)
            deduped.append(c_clean)
    return deduped


def _validate_and_extract_video_cover(video_path: Path, cover_jpg_dest: Path) -> bool:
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
                polish_bg_image(img, blur_radius=2.4).save(cover_jpg_dest, "JPEG", quality=90)
                raw_frame.unlink(missing_ok=True)
                return True
    except Exception:
        pass

    raw_frame.unlink(missing_ok=True)
    return False


def _download_stream_to_file(url: str, dest: Path, max_bytes: int = 28_000_000) -> bool:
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


def has_green_screen(video_path: Path) -> bool:
    for seek in ("0.5", "2.5", "5.0"):
        res = subprocess.run(
            [
                "ffmpeg", "-v", "error", "-ss", seek, "-i", str(video_path), "-frames:v", "1",
                "-vf", "scale=64:64,format=rgb24", "-f", "rawvideo", "-",
            ],
            capture_output=True,
            check=False,
        )
        raw = res.stdout
        if len(raw) < 64 * 64 * 3:
            continue
        green = sum(
            1 for i in range(0, 64 * 64 * 3, 3)
            if raw[i + 1] > 140 and raw[i] < raw[i + 1] * 0.65 and raw[i + 2] < raw[i + 1] * 0.65
        )
        if green > 64 * 64 * 0.18:
            return True
    return False


def try_fetch_pexels_vertical_video(
    bg_query: str,
    visual_topic_en: str,
    video_dest: Path,
    cover_jpg_dest: Path,
    used_ids: set[str],
) -> bool:
    """API gratuite Pexels Videos (0 €, 200 req/h) : privilégie de vrais plans 9:16 verticaux pertinents."""
    pexels_key = os.getenv("PEXELS_API_KEY", "").strip()
    if not pexels_key:
        return False

    banned_tags, human_tags = _build_bg_tag_filters(visual_topic_en, bg_query)
    queries = _build_broll_queries(bg_query, visual_topic_en)

    for q_str in queries[:3]:
        try:
            r = requests.get(
                "https://api.pexels.com/videos/search",
                headers={"Authorization": pexels_key},
                params={"query": q_str, "orientation": "portrait", "size": "medium", "per_page": 12},
                timeout=18,
            )
            if r.status_code != 200:
                continue
            for v in r.json().get("videos", []):
                vid_id = f"pexels_v_{v.get('id', '')}"
                dur = float(v.get("duration") or 0)
                if not v.get("id") or vid_id in used_ids or dur < 3.5 or dur > 60.0:
                    continue
                slug_url = str(v.get("url") or "").lower()
                if any(b in slug_url for b in BANNED_BG_SUBSTRINGS):
                    continue
                slug_tokens = set(re.findall(r"[a-z]+", slug_url))
                if slug_tokens & banned_tags or slug_tokens & human_tags:
                    continue

                vfiles = [
                    f for f in (v.get("video_files") or [])
                    if f.get("file_type") == "video/mp4"
                    and 480 <= int(f.get("width") or 0) <= 1080
                    and int(f.get("height") or 0) >= int(f.get("width") or 1)
                ]
                vfiles.sort(key=lambda f: abs(int(f.get("width") or 720) - 720))
                if not vfiles:
                    continue
                if (
                    _download_stream_to_file(vfiles[0]["link"], video_dest)
                    and not has_green_screen(video_dest)
                    and _validate_and_extract_video_cover(video_dest, cover_jpg_dest)
                ):
                    used_ids.add(vid_id)
                    print(f"[BG VIDEO] Pexels 9:16 '{q_str}' -> {video_dest.name}")
                    return True
                video_dest.unlink(missing_ok=True)
        except Exception as exc:
            print(f"[PEXELS VIDEO] Essai '{q_str}' ignoré ({exc})")
    return False


def try_fetch_free_bg_video(
    bg_query: str,
    visual_topic_en: str,
    video_dest: Path,
    cover_jpg_dest: Path,
    used_ids: set[str],
) -> bool:
    """
    Cherche une vidéo B-roll pertinente à 0 € :
    1) Pexels Vertical Videos (si PEXELS_API_KEY renseignée).
    2) Pixabay Videos avec contrôle strict de correspondance sémantique des tags (fini les vidéos hors-sujet).
    3) Dossier local optionnel assets/bg_videos/.
    """
    if try_fetch_pexels_vertical_video(bg_query, visual_topic_en, video_dest, cover_jpg_dest, used_ids):
        return True

    banned_tags, human_tags = _build_bg_tag_filters(visual_topic_en, bg_query)
    queries = _build_broll_queries(bg_query, visual_topic_en)
    core_keywords = {
        w for w in re.findall(r"[a-z]{3,}", f"{bg_query} {visual_topic_en}".lower())
        if w not in GENERIC_BROLL_ADJECTIVES
    }

    pixabay_key = os.getenv("PIXABAY_API_KEY", "").strip()
    if pixabay_key:
        for q_str in queries[:4]:
            try:
                r = requests.get(
                    "https://pixabay.com/api/videos/",
                    params={
                        "key": pixabay_key,
                        "q": q_str[:95],
                        "video_type": "film",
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
                    if not h.get("id") or vid_id in used_ids or dur < 3.0 or dur > 90.0:
                        continue
                    htags = {t.strip().lower() for t in (h.get("tags") or "").split(",") if t.strip()}
                    htag_words = {w for tag in htags for w in re.findall(r"[a-z]{3,}", tag)}
                    if htags & banned_tags or htag_words & banned_tags:
                        continue
                    if htags & human_tags or htag_words & human_tags:
                        continue
                    if any(b in tag for tag in htags for b in BANNED_BG_SUBSTRINGS):
                        continue

                    # Exige au moins un mot-clé concret commun entre la requête et les tags réels du clip
                    overlap = len(core_keywords & htag_words) if core_keywords else 1
                    if core_keywords and overlap == 0:
                        continue

                    mp4_url, is_portrait = _pick_best_pixabay_mp4(h.get("videos", {}))
                    if not mp4_url:
                        continue
                    ranked_candidates.append((1 if is_portrait else 0, overlap, -idx_h, vid_id, mp4_url))

                ranked_candidates.sort(reverse=True)
                for _, _, _, chosen_id, mp4_url in ranked_candidates[:3]:
                    if (
                        _download_stream_to_file(mp4_url, video_dest)
                        and not has_green_screen(video_dest)
                        and _validate_and_extract_video_cover(video_dest, cover_jpg_dest)
                    ):
                        used_ids.add(chosen_id)
                        print(f"[BG VIDEO] Pixabay vérifié '{q_str}' -> {video_dest.name}")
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
            f"{prompt}, France context, modern photorealistic editorial photography, vertical 9:16 composition, "
            f"cinematic lighting, shallow depth of field, no people, no faces, no text, no newspaper, no watermark"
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
                polish_bg_image(img, blur_radius=1.8).save(dest, "JPEG", quality=92)
                return dest
            print(f"[CLOUDFLARE AI] Code {resp.status_code}: {resp.text[:180]}")
        except Exception as exc:
            print(f"[CLOUDFLARE AI] Indisponible, passage au secours ({exc})")

    pixabay_key = os.getenv("PIXABAY_API_KEY", "").strip()
    if pixabay_key:
        banned_tags, human_tags = _build_bg_tag_filters(visual_topic_en, bg_query)
        core_keywords = {
            w for w in re.findall(r"[a-z]{3,}", f"{bg_query} {visual_topic_en}".lower())
            if w not in GENERIC_BROLL_ADJECTIVES
        }
        search_attempts = [
            (bg_query.strip(), "vertical"),
            (f"{visual_topic_en} {bg_query}".strip(), "vertical"),
            (bg_query.strip(), "all"),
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
                for h in hits:
                    u = h.get("largeImageURL") or h.get("webformatURL")
                    hit_key = f"pixabay_i_{h.get('id') or u or ''}"
                    if not u or not hit_key or hit_key in used_ids:
                        continue
                    htags = {t.strip().lower() for t in h.get("tags", "").split(",")}
                    htag_words = {w for tag in htags for w in re.findall(r"[a-z]{3,}", tag)}
                    if htags & banned_tags or htag_words & banned_tags or htags & human_tags:
                        continue
                    if any(b in t for t in htags for b in BANNED_BG_SUBSTRINGS):
                        continue
                    if core_keywords and not (core_keywords & htag_words):
                        continue
                    used_ids.add(hit_key)
                    img_bytes = requests.get(u, timeout=20).content
                    img = Image.open(io.BytesIO(img_bytes))
                    polish_bg_image(img, blur_radius=3.8).save(dest, "JPEG", quality=90)
                    return dest
            except Exception as exc:
                print(f"[PIXABAY PHOTO] Essai '{q_str}' ({orient}) échoué ({exc})")

    top_c, bot_c = THEME_PALETTES.get(theme_color, THEME_PALETTES["steel_blue"])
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
    Sélectionne le fond le plus pertinent à 0 € :
    - Le segment 0 (hook) privilégie toujours Cloudflare Flux si configuré pour éviter tout B-roll hors-sujet dès la 1re seconde.
    - En mode 'ai_mix', 2 segments sur 3 utilisent l'IA sur-mesure et 1 sur 3 un B-roll vidéo vérifié.
    """
    jpg_dest = TEMP_DIR / f"bg_{seg_idx:02d}.jpg"
    vid_dest = TEMP_DIR / f"bg_{seg_idx:02d}.mp4"
    has_cf = bool(os.getenv("CF_ACCOUNT_ID", "").strip() and os.getenv("CF_API_TOKEN", "").strip())

    if BG_MEDIA_MODE in {"image_only", "ai_only"}:
        want_video = False
    elif BG_MEDIA_MODE == "ai_mix":
        want_video = (not has_cf) or (seg_idx > 0 and seg_idx % 3 == 2)
    elif BG_MEDIA_MODE == "mix":
        want_video = (seg_idx > 0 or not has_cf) and (seg_idx % 3 != 2)
    else:  # "video_first"
        want_video = not (seg_idx == 0 and has_cf)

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
            if (
                len(chars) >= 2
                and chars[-2] != "\u200d"
                and cp not in (0x200D, 0xFE0F, 0x20E3)
                and not (0x1F3FB <= cp <= 0x1F3FF)
            ):
                if not (0x1F1E6 <= ord(chars[0]) <= 0x1F1FF and len(chars) == 2 and 0x1F1E6 <= cp <= 0x1F1FF):
                    chars.pop()
                    break
        elif started:
            break
    return "".join(chars)


def _fetch_noto_hd_emoji_png(emoji_str: str) -> Image.Image | None:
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


def render_stat_card_png(stat_card: dict, theme_color: str, out_png: Path) -> Path | None:
    """Génère en Pillow (0 €) une carte chiffrée haute lisibilité pour casser la monotonie du cadrage."""
    big_num = str(stat_card.get("big_number") or "").strip()
    label = str(stat_card.get("label") or "").strip().upper()
    sublabel = str(stat_card.get("sublabel") or "").strip()
    if not big_num or not label:
        return None

    accent_rgb, _ = THEME_PALETTES.get(theme_color, THEME_PALETTES["steel_blue"])
    border_rgb = (
        min(255, accent_rgb[0] + 55),
        min(255, accent_rgb[1] + 55),
        min(255, accent_rgb[2] + 55),
    )

    w, h = 860, (295 if sublabel else 250)
    canvas = Image.new("RGBA", (w + 24, h + 24), (0, 0, 0, 0))

    shadow = Image.new("RGBA", (w + 24, h + 24), (0, 0, 0, 0))
    sdraw = ImageDraw.Draw(shadow)
    sdraw.rounded_rectangle([(12, 16), (12 + w, 16 + h)], radius=36, fill=(0, 0, 0, 135))
    shadow = shadow.filter(ImageFilter.GaussianBlur(7))
    canvas.alpha_composite(shadow)

    draw = ImageDraw.Draw(canvas)
    draw.rounded_rectangle(
        [(12, 8), (12 + w, 8 + h)],
        radius=36,
        fill=(14, 18, 30, 224),
        outline=(*border_rgb, 240),
        width=5,
    )

    num_size = 118
    f_num = resolve_font(num_size)
    while num_size > 76:
        f_num = resolve_font(num_size)
        nb = draw.textbbox((0, 0), big_num, font=f_num)
        if (nb[2] - nb[0]) <= w - 70:
            break
        num_size -= 8

    lbl_size = 42
    f_lbl = resolve_font(lbl_size)
    while lbl_size > 28:
        f_lbl = resolve_font(lbl_size)
        lb = draw.textbbox((0, 0), label, font=f_lbl)
        if (lb[2] - lb[0]) <= w - 70:
            break
        lbl_size -= 3

    nb = draw.textbbox((0, 0), big_num, font=f_num)
    nx = 12 + (w - (nb[2] - nb[0])) // 2
    draw.text((nx, 24), big_num, font=f_num, fill=(255, 226, 0, 255))

    lb = draw.textbbox((0, 0), label, font=f_lbl)
    lx = 12 + (w - (lb[2] - lb[0])) // 2
    draw.text((lx, 164), label, font=f_lbl, fill=(255, 255, 255, 255))

    if sublabel:
        f_sub = resolve_font(31)
        sb = draw.textbbox((0, 0), sublabel, font=f_sub)
        sx = 12 + (w - (sb[2] - sb[0])) // 2
        draw.text((sx, 226), sublabel, font=f_sub, fill=(185, 220, 255, 255))

    canvas.save(out_png, "PNG")
    return out_png if out_png.exists() else None


def prepare_stat_cards(plan: dict) -> int:
    """Prépare les PNG des Big Stat Cards sur les segments marqués."""
    segments = plan.get("segments") or []
    theme_color = plan.get("theme_color", "steel_blue")
    count = 0
    for idx, seg in enumerate(segments):
        sc = seg.get("stat_card")
        if not isinstance(sc, dict):
            continue
        out_png = TEMP_DIR / f"stat_card_{idx:02d}.png"
        if render_stat_card_png(sc, theme_color, out_png):
            seg["stat_card_png"] = out_png
            count += 1
    if count:
        print(f"[STAT CARDS] {count} carte(s) chiffrée(s) générée(s) pour dynamiser le montage.")
    return count


def prepare_floating_emojis(plan: dict, chosen_news: dict | None = None) -> int:
    """Place 4 à 5 stickers émojis flottants hors segment 0 et hors segments ayant déjà une Big Stat Card."""
    segments = plan.get("segments") or []
    n_segs = len(segments)
    if n_segs <= 1:
        return 0

    seed_material = f"{time.time_ns()}_{(chosen_news or {}).get('title', '')}_{plan.get('cover_title', '')}"
    rng = random.Random(seed_material)

    eligible = [idx for idx in range(1, n_segs) if not segments[idx].get("stat_card_png")]
    if not eligible:
        return 0

    lo_cnt = max(1, min(EMOJI_TARGET_MIN, EMOJI_TARGET_MAX))
    hi_cnt = max(lo_cnt, EMOJI_TARGET_MAX)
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
        if not em or em in used_emojis or em.startswith(BANNED_EMOJIS):
            em = _pick_fallback_topic_emoji(f"{seg.get('text', '')} {global_ctx}", used_emojis)

        sticker_png = TEMP_DIR / f"emoji_seg_{seg_idx:02d}.png"
        if not render_emoji_sticker_png(em, side=side, out_png=sticker_png):
            em = _pick_fallback_topic_emoji(global_ctx, used_emojis | {em})
            if not render_emoji_sticker_png(em, side=side, out_png=sticker_png):
                continue

        used_emojis.add(em)
        side_history.append(side)
        seg["emoji_fx"] = {"path": sticker_png, "side": side, "emoji": em}
        created_count += 1

    if created_count:
        summary = ", ".join(
            f"seg#{idx + 1}:{segments[idx]['emoji_fx']['emoji']}({segments[idx]['emoji_fx']['side']})"
            for idx in chosen_indices if segments[idx].get("emoji_fx")
        )
        print(f"[EMOJI FX] {created_count} émojis contextuels ajoutés -> {summary}")
    return created_count

# === FIN DE LA PARTIE 1 / 2 ===


# === DÉBUT DE LA PARTIE 2 / 2 ===

LUT_SHADOW_ALPHA = [int(i * 0.38) for i in range(256)]


def add_fast_rgba_shadow(rgba_img: Image.Image, offset_y: int = 8) -> Image.Image:
    """Ajoute une ombre portée douce et rapide sous Poulpy (évite l'effet sticker plat sur fonds clairs)."""
    w, h = rgba_img.size
    sw, sh = max(32, w // 4), max(32, h // 4)
    a_small = rgba_img.getchannel("A").resize((sw, sh), Image.Resampling.BILINEAR)
    a_blur = a_small.filter(ImageFilter.BoxBlur(3)).point(LUT_SHADOW_ALPHA).resize((w, h), Image.Resampling.BILINEAR)
    shadow = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    shifted_a = Image.new("L", (w, h), 0)
    shifted_a.paste(a_blur, (0, min(max(0, offset_y), max(0, h - 1))))
    shadow.putalpha(shifted_a)
    return Image.alpha_composite(shadow, rgba_img)


def _fit_rgba_sprite(
    img: Image.Image,
    out_path: Path,
    box_size: int = 960,
    max_inner: int = 915,
    allow_upscale: bool = True,
    add_shadow: bool = True,
) -> Path:
    alpha_mask = img.getchannel("A").point(lambda a: 255 if a > 18 else 0)
    bbox = alpha_mask.getbbox() or img.getbbox()
    if bbox:
        img = img.crop(bbox)

    inner_limit = max_inner - 14 if add_shadow else max_inner
    if allow_upscale:
        scale = min(inner_limit / max(1, img.width), inner_limit / max(1, img.height))
        nw = max(2, int(round(img.width * scale)))
        nh = max(2, int(round(img.height * scale)))
        img = img.resize((nw, nh), Image.Resampling.LANCZOS)
    else:
        img.thumbnail((inner_limit, inner_limit), Image.Resampling.LANCZOS)

    canvas = Image.new("RGBA", (box_size, box_size), (0, 0, 0, 0))
    cx = (box_size - img.width) // 2
    cy = box_size - img.height - (18 if add_shadow else 10)
    canvas.alpha_composite(img, (cx, max(0, cy)))
    if add_shadow:
        canvas = add_fast_rgba_shadow(canvas, offset_y=9)
    canvas.save(out_path, "PNG")
    return out_path


def remove_outer_white_bg(
    src_path: Path,
    box_size: int = 960,
    max_inner: int = 915,
    add_shadow: bool = True,
) -> Path:
    sh_tag = "sh" if add_shadow else "raw"
    cached = TEMP_DIR / f"sprite_{sh_tag}_{box_size}_{max_inner}_{src_path.stem}.png"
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
                            elif (
                                white_corners >= 2
                                and a > 0
                                and r >= 232
                                and g >= 232
                                and b >= 232
                                and (max(r, g, b) - min(r, g, b)) <= 14
                            ):
                                soft_a = max(0, min(a, int((250 - min(r, g, b)) * 12)))
                                px[nx, ny] = (r, g, b, soft_a)
                            elif green_corners >= 2 and a > 0 and g > max(r, b):
                                px[nx, ny] = (r, max(r, b), b, a)

    return _fit_rgba_sprite(
        img,
        cached,
        box_size=box_size,
        max_inner=max_inner,
        allow_upscale=True,
        add_shadow=add_shadow,
    )


def extract_first_frame(video_path: Path, decoder_args: list[str] | None = None) -> Path:
    frame_png = TEMP_DIR / f"peak_frame_{video_path.stem}.png"
    if not frame_png.exists():
        dec = decoder_args or []
        for seek_s in ("1.2", "0.0"):
            subprocess.run(
                ["ffmpeg", "-y", "-v", "error", "-ss", seek_s, *dec, "-i", str(video_path), "-frames:v", "1", str(frame_png)],
                check=False,
            )
            if frame_png.exists() and frame_png.stat().st_size > 1024:
                break
    return frame_png


def extract_clean_video_sprite(
    video_path: Path,
    box_size: int = 960,
    max_inner: int = 915,
) -> Path:
    cached = TEMP_DIR / f"vsprite_sh_{box_size}_{max_inner}_{video_path.stem}.png"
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
        return _fit_rgba_sprite(rgba, cached, box_size=box_size, max_inner=max_inner, allow_upscale=True, add_shadow=True)

    return remove_outer_white_bg(frame_png, box_size=box_size, max_inner=max_inner, add_shadow=True)


def resolve_poulpy_png(
    pose: str,
    catalog: dict[str, dict[str, list[Path]]] | None = None,
    box_size: int = 960,
    max_inner: int = 915,
) -> Path:
    cat = catalog or discover_pose_catalog()
    matched = match_available_pose(pose, cat)
    entry = cat.get(matched, {"videos": [], "images": []})

    if entry["images"]:
        return remove_outer_white_bg(entry["images"][0], box_size=box_size, max_inner=max_inner, add_shadow=True)
    if entry["videos"]:
        return extract_clean_video_sprite(entry["videos"][0], box_size=box_size, max_inner=max_inner)

    for item in cat.values():
        if item["images"]:
            return remove_outer_white_bg(item["images"][0], box_size=box_size, max_inner=max_inner, add_shadow=True)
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
            clean_sprite = Image.open(remove_outer_white_bg(p, add_shadow=False)).convert("RGBA")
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
    """Pré-détoure les boucles vidéo fond vert/bleu de Poulpy et intègre une ombre portée douce."""
    cached_mov = TEMP_DIR / f"keyed_sh_{POULPY_VIDEO_SCALE}_{video_path.stem}.mov"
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
            rgba_img = add_fast_rgba_shadow(rgba_img, offset_y=8)
            enc_proc.stdin.write(rgba_img.tobytes())
            frames_done += 1

        enc_proc.stdin.close()
        dec_proc.wait(timeout=30)
        enc_proc.wait(timeout=60)

        if frames_done > 0 and enc_proc.returncode == 0 and cached_mov.exists():
            print(
                f"[POULPY KEYER] {video_path.name} pré-détouré + ombre portée "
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
        return {"mode": "greenscreen", "hex": hex_val, "decoder_args": decoder_args, "size": (w, h)}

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
        return remove_outer_white_bg(chosen_img, add_shadow=True), False, {}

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
    top_c, bot_c = THEME_PALETTES.get(theme_color, THEME_PALETTES["steel_blue"])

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


def build_caption(plan: dict, chosen: dict) -> str:
    """Description SEO structurée sans engagement-bait pénalisant ('Dis-le en commentaire')."""
    def clean(v) -> str:
        txt = french_words_to_digits(re.sub(r"^[#•\-\s🚨]+", "", str(v or "")).strip())
        return re.sub(r"\s*dis[- ]le\s+en\s+commentaire.*$", "", txt, flags=re.IGNORECASE).strip()

    segs = [s.get("text", "") for s in plan.get("segments", [])]
    raw_points = plan.get("caption_points")
    points = [clean(x) for x in raw_points if clean(x)] if isinstance(raw_points, list) else []
    for k in (1, 4, 8):
        if len(points) < 3 and k < len(segs):
            points.append(clean(re.split(r"(?<=[.!?])\s", segs[k])[0]))

    question = clean(plan.get("caption_question")) or (clean(segs[-1]) if segs else "Quel est ton avis sur cette mesure ?")
    if question and not question.endswith("?"):
        question = question.rstrip(" .!") + " ?"

    raw_tags = plan.get("hashtags") if isinstance(plan.get("hashtags"), list) else []
    if not raw_tags:
        raw_tags = [plan.get("cover_title", "").replace(" ", ""), "actufrance", "actualite"]
    tags: list[str] = []
    for t in [*raw_tags[:3], "actufrance", "poulpytexplique"]:
        norm_t = unicodedata.normalize("NFKD", str(t).lower())
        ascii_t = "".join(ch for ch in norm_t if not unicodedata.combining(ch))
        tag = "#" + re.sub(r"\W+", "", ascii_t)
        if len(tag) > 2 and tag not in tags:
            tags.append(tag)
        if len(tags) >= 5:
            break

    caption = (
        f"🚨 {clean(plan.get('hook_question') or chosen['title'])}\n\n"
        "📌 L'essentiel à retenir :\n"
        + "\n".join(f"• {x}" for x in points[:3])
        + f"\n\n📰 Source : {chosen['source']}\n"
        f"💬 {question}\n\n"
        + " ".join(tags)
    )
    return space_thousands(caption)


def sanitize_spoken_french(text: str) -> str:
    spoken = re.sub(r"\bpoulpy\b", "Poulpi", text, flags=re.IGNORECASE)
    spoken = re.sub(r"\bNiño\b", "Nigno", spoken)
    spoken = re.sub(r"\b([lLdD]['’])IA\b", r"\1I.A.", spoken)
    spoken = re.sub(r"\bIA\b", "I.A.", spoken)
    spoken = re.sub(r"\bAPI\b", "A.P.I.", spoken)
    return spoken


def _restore_display_punctuation(raw_words: list[dict], display_text: str) -> list[dict]:
    if not raw_words:
        return []

    merged: list[dict] = []
    for item in raw_words:
        w = item["word"].strip()
        if not w:
            continue
        if (
            merged
            and w.upper() in {"A", "A."}
            and re.sub(r"[^A-Za-zÀ-ÿ'’]", "", merged[-1]["word"]).upper() in {"I", "L'I", "L’I", "D'I", "D’I"}
        ):
            prefix = re.sub(r"[iI]\.?$", "", merged[-1]["word"])
            merged[-1]["word"] = f"{prefix}IA"
            merged[-1]["end"] = item["end"]
            continue
        w = re.sub(r"\bI\.?A\.?\b", "IA", w).replace("Nigno", "Niño")
        if w.lower().rstrip(".,!?;:") == "poulpi":
            w = "Poulpy"
        merged.append({"word": w, "start": item["start"], "end": item["end"]})

    normalized_display = re.sub(r"\s+([?!;:])", r"\1", display_text)
    orig_tokens = [t for t in normalized_display.split() if t.strip()]
    o_idx = 0
    for item in merged:
        clean_w = re.sub(r"\W+", "", item["word"].lower())
        if not clean_w:
            continue
        for look in range(o_idx, min(len(orig_tokens), o_idx + 4)):
            orig_tok = orig_tokens[look]
            clean_o = re.sub(r"\W+", "", orig_tok.lower())
            if clean_o == clean_w or (clean_w == "poulpy" and clean_o == "poulpy"):
                item["word"] = orig_tok
                o_idx = look + 1
                break

    return merged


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
    kwargs = {"text": spoken_input, "voice": VOICE_NAME, "rate": rate, "pitch": pitch}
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
                    dur_s = max(0.06, chunk["duration"] / 10_000_000.0)
                    w_txt = chunk["text"].strip()
                    if not w_txt:
                        continue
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


def _compute_stereo_window_peaks(samples: array.array, sr: int, win_sec: float = 0.010) -> tuple[list[int], int]:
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
    fade_f = min(220, n_frames // 8)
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


def _strip_carrier_prefix_pcm(
    carrier_wav: Path,
    stripped_wav: Path,
    carrier_end_sec: float = 0.0,
    expected_onset_sec: float = 0.0,
) -> float:
    """
    Coupe le mot-amorce français ('Écoute.') dans le creux de silence
    précédant la première syllabe réelle (préserve l'attaque des nombres composés comme '821').
    """
    with wave.open(str(carrier_wav), "rb") as wf:
        sr = wf.getframerate()
        raw = wf.readframes(wf.getnframes())

    samples = array.array("h")
    samples.frombytes(raw)
    total_frames = len(samples) // 2
    if total_frames == 0:
        shutil.copy2(carrier_wav, stripped_wav)
        return 0.0

    peaks, _ = _compute_stereo_window_peaks(samples, sr, win_sec=0.010)
    if expected_onset_sec > 0.12 and len(peaks) > 12:
        sorted_p = sorted(peaks)
        p95 = sorted_p[int(0.95 * (len(sorted_p) - 1))] if sorted_p else 1000
        quiet_thr = max(320, int(p95 * 0.045))

        lo_win = max(6, int(max(0.08, carrier_end_sec - 0.03) / 0.010))
        hi_win = min(len(peaks) - 2, int((expected_onset_sec + 0.03) / 0.010))

        if hi_win > lo_win:
            valley_win = min(range(lo_win, hi_win + 1), key=lambda idx: peaks[idx])
            onset_win = valley_win
            for w_idx in range(valley_win, hi_win + 1):
                if peaks[w_idx] > quiet_thr:
                    onset_win = w_idx
                    break
            else:
                onset_win = hi_win
            cut_win = max(valley_win, onset_win - 3)
            cut_sec = cut_win * 0.010
        else:
            cut_sec = max(0.08, expected_onset_sec - 0.040)

        start_frame = min(total_frames - 1, int(round(cut_sec * sr)))
        _write_sliced_stereo_wav(samples, sr, start_frame, total_frames, stripped_wav)
        return cut_sec

    shutil.copy2(carrier_wav, stripped_wav)
    return 0.0


def trim_and_align_wav(
    in_wav: Path,
    out_wav: Path,
    words: list[dict],
    display_text: str,
    pre_pad_s: float = 0.025,
    post_pad_s: float = 0.026,
) -> list[dict]:
    with wave.open(str(in_wav), "rb") as wf:
        sr = wf.getframerate()
        raw = wf.readframes(wf.getnframes())

    samples = array.array("h")
    samples.frombytes(raw)
    total_frames = len(samples) // 2
    if total_frames == 0:
        shutil.copy2(in_wav, out_wav)
        return _estimate_word_timings(display_text, 0.4)

    peaks, _ = _compute_stereo_window_peaks(samples, sr, win_sec=0.010)
    sorted_p = sorted(peaks)
    p95 = sorted_p[int(0.95 * (len(sorted_p) - 1))] if sorted_p else 0

    if p95 < 250:
        shutil.copy2(in_wav, out_wav)
        return _estimate_word_timings(display_text, total_frames / float(sr))

    onset_thr = max(280, int(p95 * 0.048))
    offset_thr = max(260, int(p95 * 0.040))
    n_w = len(peaks)

    first_win = 0
    for k in range(n_w):
        if peaks[k] >= onset_thr and max(peaks[k : min(n_w, k + 3)]) >= int(p95 * 0.03):
            first_win = k
            break

    last_win = n_w - 1
    for k in range(n_w - 1, first_win, -1):
        if peaks[k] >= offset_thr:
            last_win = k
            break

    speech_start_s = first_win * 0.010
    if words:
        speech_start_s = min(speech_start_s, max(0.0, words[0]["start"]))
    speech_end_s = (last_win + 1) * 0.010
    cut_start_s = max(0.0, speech_start_s - pre_pad_s)
    cut_end_s = min(total_frames / float(sr), speech_end_s + post_pad_s)

    start_frame = int(round(cut_start_s * sr))
    end_frame = int(round(cut_end_s * sr))
    trimmed_dur = _write_sliced_stereo_wav(samples, sr, start_frame, end_frame, out_wav)

    new_speech_start = max(0.0, speech_start_s - cut_start_s)
    new_speech_end = max(new_speech_start + 0.06, min(trimmed_dur, speech_end_s - cut_start_s))

    clean_words = _restore_display_punctuation(words, display_text)
    if not clean_words:
        return _estimate_word_timings(display_text, trimmed_dur, pre_pad=new_speech_start)

    wb_0 = clean_words[0]["start"]
    wb_1 = max(wb_0 + 0.06, clean_words[-1]["end"])
    scale = (new_speech_end - new_speech_start) / (wb_1 - wb_0)
    scale = max(0.80, min(1.25, scale))

    aligned: list[dict] = []
    for w in clean_words:
        s = new_speech_start + (w["start"] - wb_0) * scale
        e = new_speech_start + (w["end"] - wb_0) * scale
        s = max(0.0, min(trimmed_dur - 0.04, s))
        e = max(s + 0.045, min(trimmed_dur, e))
        aligned.append({"word": w["word"], "start": s, "end": e})

    trim_peaks = peaks[max(0, int(cut_start_s / 0.010)) : min(n_w, int(math.ceil(cut_end_s / 0.010)))]
    n_tp = len(trim_peaks)
    for k in range(1, len(aligned)):
        prev_w = aligned[k - 1]
        cur_w = aligned[k]
        has_punct = bool(re.search(r"[,.;:?!…]$", prev_w["word"]))
        if not has_punct and (cur_w["start"] - prev_w["end"]) < 0.075:
            continue

        center_win = int(round(cur_w["start"] / 0.010))
        lo = max(2, center_win - 18)
        hi = min(n_tp - 2, center_win + 18)

        best_onset_win = None
        sil_end_win = None
        sil_start_candidate = lo
        run_sil = 0
        for idx_w in range(lo, hi):
            if trim_peaks[idx_w] < offset_thr:
                if run_sil == 0:
                    sil_start_candidate = idx_w
                run_sil += 1
            else:
                if run_sil >= 4 and trim_peaks[idx_w] >= onset_thr:
                    best_onset_win = idx_w
                    sil_end_win = sil_start_candidate
                    break
                run_sil = 0

        if best_onset_win is not None:
            snapped_s = best_onset_win * 0.010
            if abs(snapped_s - cur_w["start"]) <= 0.20:
                delta = snapped_s - cur_w["start"]
                cur_w["start"] = snapped_s
                cur_w["end"] = max(snapped_s + 0.045, min(trimmed_dur, cur_w["end"] + delta * 0.5))
                if sil_end_win is not None:
                    prev_w["end"] = min(prev_w["end"], max(prev_w["start"] + 0.045, sil_end_win * 0.010))

    aligned[0]["start"] = new_speech_start
    aligned[-1]["end"] = max(aligned[-1]["start"] + 0.05, new_speech_end)
    return aligned


def _is_first_word_weak(wav_path: Path, words: list[dict]) -> bool:
    """
    Inspecte spécifiquement les 90 premières millisecondes d'attaque du 1er mot :
    détecte les débuts avalés sur les nombres composés ('821' -> '...vingt-et-un').
    """
    if not words:
        return False
    try:
        with wave.open(str(wav_path), "rb") as wf:
            sr = wf.getframerate()
            raw = wf.readframes(wf.getnframes())
        samples = array.array("h")
        samples.frombytes(raw)
        peaks, _ = _compute_stereo_window_peaks(samples, sr, win_sec=0.010)
        if len(peaks) < 12:
            return False
        p90 = sorted(peaks)[int(0.90 * (len(peaks) - 1))]
        if p90 < 500:
            return False
        start_win = max(0, int(words[0]["start"] / 0.010))
        attack_wins = peaks[start_win : min(len(peaks), start_win + 9)]
        if not attack_wins:
            return True
        return max(attack_wins) < int(p90 * 0.24)
    except Exception:
        return False


async def synthesize_clean_wav(
    display_text: str,
    out_wav: Path,
    rate: str,
    pitch: str = VOICE_PITCH,
    force_carrier: bool = False,
) -> list[dict]:
    """
    Synthétise en forçant une amorce phonétique française ('Écoute.') dès que la phrase débute
    par un chiffre ou présente une attaque faible, pour éviter que la 1re syllabe soit tronquée.
    """
    spoken_input = sanitize_spoken_french(display_text)
    raw_mp3 = out_wav.with_suffix(".raw.mp3")
    raw_wav = out_wav.with_suffix(".raw.wav")

    starts_with_digit = bool(re.match(r"^[\s«\"'(+\-]*\d", display_text))
    use_carrier = force_carrier or starts_with_digit
    words: list[dict] = []

    if not use_carrier:
        words = await _raw_edge_tts(spoken_input, raw_mp3, rate=rate, pitch=pitch)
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
            print(f"[TTS] Attaque faible détectée sur '{display_text[:34]}...', régénération avec amorce française...")
            use_carrier = True

    if use_carrier:
        carrier_mp3 = out_wav.with_suffix(".carrier.mp3")
        carrier_wav = out_wav.with_suffix(".carrier.wav")
        c_words = await _raw_edge_tts(f"Écoute. {spoken_input}", carrier_mp3, rate=rate, pitch=pitch)
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error", "-i", str(carrier_mp3),
                "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
                str(carrier_wav),
            ],
            check=True,
        )
        carrier_mp3.unlink(missing_ok=True)

        drop_idx = 1
        while drop_idx < len(c_words) and not re.sub(r"\W+", "", c_words[drop_idx]["word"]):
            drop_idx += 1
        carrier_end = c_words[0]["end"] if c_words else 0.0
        expected_onset = c_words[drop_idx]["start"] if drop_idx < len(c_words) else 0.0

        cut_sec = _strip_carrier_prefix_pcm(
            carrier_wav,
            raw_wav,
            carrier_end_sec=carrier_end,
            expected_onset_sec=expected_onset,
        )
        carrier_wav.unlink(missing_ok=True)

        if cut_sec > 0.05 and drop_idx < len(c_words):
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

    aligned_words = trim_and_align_wav(raw_wav, out_wav, words, display_text=display_text)
    raw_wav.unlink(missing_ok=True)
    return aligned_words


def _prosody_for_segment(seg_idx: int, total_segs: int) -> tuple[str, str]:
    """Module subtilement le débit et la hauteur par acte narratif pour casser l'effet monotone."""
    if seg_idx == 0:
        return VOICE_RATE_HOOK, "+1Hz"
    if seg_idx == total_segs - 1:
        return "+7%", "+1Hz"
    if seg_idx in (1, 2):
        return "+10%", "+0Hz"
    if seg_idx % 3 == 0:
        return "+8%", "-1Hz"
    return VOICE_RATE_BODY, VOICE_PITCH


async def prepare_segment_voice(
    seg_idx: int,
    text: str,
    wav_dest: Path,
    total_segs: int = 12,
) -> list[dict]:
    """
    Synthétise l'audio 44.1 kHz d'un segment avec attaque immédiate (0.018s),
    amorce forcée sur le hook et les chiffres initiaux, et micro-variations prosodiques.
    """
    if seg_idx == 0 and USE_INTRO_JINGLE:
        m = re.match(r"^(.*?)\s*(poulpy\s+t['’]explique\s*[!?.]*)\s*$", text.strip(), flags=re.IGNORECASE)
        if m and m.group(1).strip():
            hook_txt = m.group(1).strip()
            if hook_txt[-1] not in ".?!:…":
                hook_txt += " ?"

            hook_wav = TEMP_DIR / "seg0_hook.wav"
            sig_wav = TEMP_DIR / "seg0_sig.wav"

            w_hook = await synthesize_clean_wav(
                hook_txt,
                hook_wav,
                rate=VOICE_RATE_HOOK,
                pitch="+1Hz",
                force_carrier=True,
            )
            dur_hook = probe_duration(hook_wav)

            w_sig = await synthesize_clean_wav(
                "Poulpy t'explique !",
                sig_wav,
                rate=VOICE_RATE_SIG,
                pitch=VOICE_PITCH_SIG,
                force_carrier=False,
            )

            lead_s = 0.018
            pause_s = 0.06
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
            return combined

    lead_s = 0.018 if seg_idx == 0 else 0.020
    seg_rate, seg_pitch = _prosody_for_segment(seg_idx, total_segs)
    body_wav = TEMP_DIR / f"raw_body_{seg_idx:02d}.wav"
    words = await synthesize_clean_wav(
        text,
        body_wav,
        rate=seg_rate,
        pitch=seg_pitch,
        force_carrier=(seg_idx == 0),
    )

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
    return [{"word": w["word"], "start": w["start"] + lead_s, "end": w["end"] + lead_s} for w in words]


def stretch_segment_audio_and_timings(seg: dict, tempo: float) -> None:
    if abs(tempo - 1.0) < 0.004:
        return
    src_wav = seg["wav_path"]
    stretched_wav = src_wav.with_name(f"{src_wav.stem}_tempo.wav")
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error", "-i", str(src_wav),
            "-af", f"atempo={tempo:.5f}",
            "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
            str(stretched_wav),
        ],
        check=True,
    )
    shutil.move(str(stretched_wav), str(src_wav))
    seg["audio_dur"] = probe_duration(src_wav)
    for w in seg["word_timings"]:
        w["start"] = w["start"] / tempo
        w["end"] = w["end"] / tempo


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
    Découpe les mots en groupes courts (max 15 caractères, 1 à 2 mots ou 3 avec article court)
    pour tenir sur une seule ligne nette sans mordre sur les icônes TikTok à droite.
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
            max_words = 3 if (has_tiny and (cur_chars + 1 + clean_len) <= 14) else 2

            if prev_has_punct or gap >= 0.09 or len(cur) >= max_words or (cur_chars + 1 + clean_len) > 15:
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


def write_ass_subtitles(all_chunks: list[dict], ass_path: Path, banner: str = "") -> None:
    """
    Sous-titres ASS calibrés Safe Zones TikTok :
    - Bannière SEO abaissée à MarginV=240 (sous les onglets Suivis / Pour toi).
    - Sous-titres principaux à Fontsize=78, MarginR=175, MarginV=610.
    - Couleurs sémantiques fixes (mot actif jaune vif + pop dynamique, chiffres/mots-clés corail).
    """
    header = """[Script Info]
ScriptType: v4.00+
PlayResX: 1080
PlayResY: 1920
WrapStyle: 2

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: Poulpy,Montserrat,78,&H00FFFFFF,&H000000FF,&H000D0D0D,&H96000000,-1,0,0,0,100,100,1.2,0,1,10,5,2,90,175,610,1
Style: Titre,Montserrat,54,&H00FFFFFF,&H000000FF,&H00101010,&H00101010,-1,0,0,0,100,100,0.5,0,3,16,0,8,95,95,240,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    active_color = "\\c&H0000E5FF&"     # Jaune vif haute visibilité (BGR)
    special_color = "\\c&H004D9CFF&"    # Orange/corail chaud pour chiffres & highlight_word

    lines = [header.strip()]
    if banner:
        lines.append(
            f"Dialogue: 1,{format_ass_centiseconds(int(COVER_INTRO_SEC * 100))},{format_ass_centiseconds(310)},"
            f"Titre,,0,0,0,,{escape_ass(banner.upper())}"
        )

    for ch in all_chunks:
        hi_clean = re.sub(r"\W+", "", str(ch.get("highlight", "")).lower())
        w_items = ch["items"]
        chunk_start_cs = int(round(ch["start"] * 100))
        chunk_end_cs = max(chunk_start_cs + 6, int(round(ch["end"] * 100)))

        word_bounds_cs: list[tuple[int, int]] = []
        cur_cs = chunk_start_cs
        for j in range(len(w_items)):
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
                up_w = space_thousands(escape_ass(raw_w.upper()), "\\h")
                is_active = j == active_idx
                is_special = (hi_clean and clean_w == hi_clean) or any(c.isdigit() for c in raw_w)

                if is_active:
                    rendered_words.append(f"{{{active_color}}}{up_w}{{\\c&H00FFFFFF&}}")
                elif is_special:
                    rendered_words.append(f"{{{special_color}}}{up_w}{{\\c&H00FFFFFF&}}")
                else:
                    rendered_words.append(up_w)

            pop_anim = "{\\fscx106\\fscy106\\t(0,80,\\fscx100\\fscy100)}"
            text_payload = f"{pop_anim}{' '.join(rendered_words)}"
            lines.append(f"Dialogue: 0,{start_str},{end_str},Poulpy,,0,0,0,,{text_payload}")

    ass_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _resolve_local_sfx_file(kind: str) -> Path | None:
    """Utilise un fichier audio CC0 dans assets/sfx/<kind>.(wav|mp3) s'il est présent."""
    sfx_dir = get_asset_subdir("sfx", ("*.wav", "*.mp3", "*.m4a"))
    if not sfx_dir.exists():
        return None
    for ext in (".wav", ".mp3", ".m4a"):
        cand = sfx_dir / f"{kind}{ext}"
        if cand.exists() and cand.stat().st_size > 256:
            return cand
    return None


def build_sfx_track(events: list[tuple[float, str]], total_dur: float, dest: Path) -> None:
    """
    Assemble la piste SFX à 0 € : charge en priorité les bruitages réels CC0 de assets/sfx/
    (pop.wav, whoosh.wav, card.wav, chime.wav) ou génère des transitoires organiques doux via lavfi.
    """
    synth_sources = {
        "pop": (
            "aevalsrc='0.45*sin(2*PI*(420+260*exp(-28*t))*t)*exp(-24*t)':d=0.10",
            "lowpass=f=3200,volume=0.80",
        ),
        "whoosh": (
            "anoisesrc=color=pink:d=0.30:a=0.50",
            "highpass=f=220,lowpass=f=2100,afade=t=in:d=0.12,afade=t=out:st=0.12:d=0.18,volume=0.50",
        ),
        "card": (
            "aevalsrc='0.40*sin(2*PI*(180-65*t)*t)*exp(-14*t)+0.16*sin(2*PI*760*t)*exp(-26*t)':d=0.20",
            "lowpass=f=2800,volume=0.75",
        ),
        "chime": (
            "aevalsrc='0.26*sin(2*PI*1318*t)*exp(-5*t)+0.18*sin(2*PI*1976*t)*exp(-6*t)':d=0.55",
            "afade=t=out:st=0.08:d=0.47,volume=0.55",
        ),
    }

    cmd = ["ffmpeg", "-y", "-v", "error", "-f", "lavfi", "-t", f"{total_dur:.3f}", "-i", "anullsrc=r=44100:cl=stereo"]
    if not events:
        cmd += ["-c:a", "pcm_s16le", str(dest)]
        subprocess.run(cmd, check=True)
        return

    chains, labels = [], ["[0:a]"]
    for n, (t, kind) in enumerate(events, start=1):
        local_sfx = _resolve_local_sfx_file(kind)
        ms = int(max(0.0, t) * 1000)
        if local_sfx is not None:
            cmd += ["-i", str(local_sfx)]
            chains.append(f"[{n}:a]atrim=0:1.2,volume=0.75,aformat=sample_rates=44100:channel_layouts=stereo,adelay={ms}|{ms}[e{n}]")
        else:
            src_def, fx = synth_sources.get(kind, synth_sources["pop"])
            cmd += ["-f", "lavfi", "-i", src_def]
            chains.append(f"[{n}:a]{fx},aformat=sample_rates=44100:channel_layouts=stereo,adelay={ms}|{ms}[e{n}]")
        labels.append(f"[e{n}]")

    chains.append(f"{''.join(labels)}amix=inputs={len(labels)}:duration=first:normalize=0[out]")
    cmd += ["-filter_complex", ";".join(chains), "-map", "[out]", "-c:a", "pcm_s16le", str(dest)]
    subprocess.run(cmd, check=True)


def select_music_for_tone(tone: str, seed_text: str = "") -> Path | None:
    """
    Sélectionne une boucle musicale cohérente avec l'émotion du sujet :
    cherche d'abord dans assets/music/<grave|neutre|positif>/ puis replie sur assets/music/.
    """
    clean_tone = (tone or "neutre").strip().lower()
    valid_exts = {".mp3", ".wav", ".m4a"}

    tone_dir = get_asset_subdir(f"music/{clean_tone}", ("*.mp3", "*.wav", "*.m4a"))
    candidates = (
        sorted(p for p in tone_dir.iterdir() if p.is_file() and p.suffix.lower() in valid_exts)
        if tone_dir.exists()
        else []
    )
    if not candidates:
        base_music_dir = get_asset_subdir("music", ("*.mp3", "*.wav", "*.m4a"))
        if base_music_dir.exists():
            all_root = sorted(p for p in base_music_dir.iterdir() if p.is_file() and p.suffix.lower() in valid_exts)
            prefixed = [p for p in all_root if p.stem.lower().startswith(clean_tone)]
            candidates = prefixed or all_root

    if not candidates:
        return None
    seed_val = sum((i + 1) * ord(ch) for i, ch in enumerate(seed_text)) if seed_text else int(time.time())
    chosen = candidates[seed_val % len(candidates)]
    print(f"[MUSIC] Ambiance '{clean_tone}' -> {chosen.name}")
    return chosen


def render_video(
    plan: dict,
    ass_path: Path,
    out_mp4: Path,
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
            "-video_track_timescale", "30000", str(cover_clip),
        ],
        check=True,
    )

    cover_wav = TEMP_DIR / "cover_silence.wav"
    subprocess.run(
        [
            "ffmpeg", "-y", "-v", "error", "-f", "lavfi", "-i", "anullsrc=r=44100:cl=stereo",
            "-t", f"{COVER_INTRO_SEC:.6f}", "-c:a", "pcm_s16le", str(cover_wav),
        ],
        check=True,
    )

    vignette_png = ensure_bg_vignette_png()
    video_clips = [cover_clip]
    audio_wavs = [cover_wav]
    pose_usage_counts: dict[str, int] = {}

    for i, seg in enumerate(plan["segments"]):
        frames = seg["frames"]
        dur = seg["final_dur"]
        bg_path = seg["bg_path"]
        bg_is_video = bool(seg.get("bg_is_video", False))
        stat_card_png = seg.get("stat_card_png")
        sig_fx = seg.get("sig_fx")
        emoji_fx = seg.get("emoji_fx")

        media_path, is_video, vid_meta = resolve_poulpy_visual(
            seg.get("pose", "serieux"),
            catalog=catalog,
            usage_counts=pose_usage_counts,
        )
        seg_clip = TEMP_DIR / f"seg_{i:02d}.mp4"

        if stat_card_png:
            pscale = STAT_CARD_POULPY_SCALE
            py = STAT_CARD_POULPY_Y
        else:
            close_up = i == 0 or i == len(plan["segments"]) - 1 or (i % 3 == 1)
            pscale = int(POULPY_VIDEO_SCALE * (1.06 if close_up else 0.93))
            py = POULPY_VIDEO_Y - (pscale - POULPY_VIDEO_SCALE) // 2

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
                f"gblur=sigma=0.9,"
                f"eq=contrast=1.05:saturation=1.08:brightness=-0.01[bg_raw];"
                f"[bg_raw][{vig_idx}:v]overlay=0:0:eof_action=repeat:shortest=0[bg]"
            )
        else:
            bg_input_args = ["-i", str(bg_path)]
            cam_mode = i % 4
            if cam_mode == 0:
                z_expr = "if(lte(on,1),1.03,min(zoom+0.0021,1.19))"
                x_expr = "iw/2-(iw/zoom/2)"
                y_expr = "ih/2-(ih/zoom/2)"
            elif cam_mode == 1:
                z_expr = "if(lte(on,1),1.18,max(zoom-0.0018,1.02))"
                x_expr = f"(iw-iw/zoom)*(on/{frames})"
                y_expr = "ih/2-(ih/zoom/2)"
            elif cam_mode == 2:
                z_expr = "if(lte(on,1),1.02,min(zoom+0.0018,1.17))"
                x_expr = f"(iw-iw/zoom)*(1-on/{frames})"
                y_expr = "ih/2-(ih/zoom/2)"
            else:
                z_expr = "if(lte(on,1),1.17,max(zoom-0.0017,1.02))"
                x_expr = "iw/2-(iw/zoom/2)"
                y_expr = f"(ih-ih/zoom)*(on/{frames})"

            bg_chain = (
                f"[0:v]scale=1260:2240,"
                f"zoompan=z='{z_expr}':x='{x_expr}':y='{y_expr}':"
                f"d={frames}:s=1080x1920:fps=30,"
                f"eq=contrast=1.06:saturation=1.10:brightness=-0.01[bg]"
            )

        pending_overlays = [
            kind for kind, val in (("stat", stat_card_png), ("sig", sig_fx), ("emoji", emoji_fx)) if val
        ]
        has_extra_overlays = bool(pending_overlays)
        out_label = "[vp0]" if has_extra_overlays else ",format=yuv420p[v]"
        ov_fmt = ":format=rgb" if has_extra_overlays else ""

        slide_dir = 1 if i % 2 == 0 else -1
        if is_video:
            mode = vid_meta.get("mode", "alpha")
            hex_c = vid_meta.get("hex", "0x00FF00")
            dec_args = vid_meta.get("decoder_args", [])

            if mode == "greenscreen":
                p_chain = (
                    f"[1:v]setpts=N/(30*TB),fps=30,format=rgba,chromakey={hex_c}:0.14:0.04,"
                    f"despill=type=green,scale={pscale}:{pscale}:force_original_aspect_ratio=decrease[p]"
                )
            elif mode == "bluescreen":
                p_chain = (
                    f"[1:v]setpts=N/(30*TB),fps=30,format=rgba,chromakey={hex_c}:0.14:0.04,"
                    f"despill=type=blue,scale={pscale}:{pscale}:force_original_aspect_ratio=decrease[p]"
                )
            else:
                p_chain = (
                    "[1:v]setpts=N/(30*TB),fps=30,format=rgba,"
                    f"scale={pscale}:{pscale}:force_original_aspect_ratio=decrease[p]"
                )

            ov_chain = (
                f"[bg][p]overlay=x='(W-w)/2+if(lt(t,0.12),{slide_dir}*(0.12-t)*230,0)':"
                f"y='{py}+if(lt(t,0.12),(0.12-t)*220,0)':shortest=1{ov_fmt}{out_label}"
            )
            poulpy_input_args = ["-stream_loop", "-1", *dec_args, "-i", str(media_path)]
        else:
            img_inner = max(320, pscale - 50)
            img_ow = pscale + 24
            p_chain = (
                f"[1:v]format=rgba,scale={img_inner}:{img_inner},"
                f"rotate='0.050*sin(2*PI*t/1.25)':ow={img_ow}:oh={img_ow}:c=none[p]"
            )
            ov_chain = (
                f"[bg][p]overlay=x='(W-w)/2+18*sin(2*PI*t/1.9)+if(lt(t,0.13),{slide_dir}*(0.13-t)*240,0)':"
                f"y='{py}+15*sin(2*PI*t/0.95)+if(lt(t,0.13),(0.13-t)*240,0)':"
                f"shortest=1{ov_fmt}{out_label}"
            )
            poulpy_input_args = ["-loop", "1", "-r", "30", "-i", str(media_path)]

        chains = [bg_chain, p_chain, ov_chain]
        cur_v = "[vp0]"

        for ov_pos, ov_kind in enumerate(pending_overlays):
            is_last_ov = ov_pos == len(pending_overlays) - 1
            next_lbl = f"[vp{ov_pos + 1}]"
            tail_out = ",format=yuv420p[v]" if is_last_ov else next_lbl

            if ov_kind == "stat":
                sc_idx = next_input_idx
                next_input_idx += 1
                extra_input_args.extend(["-loop", "1", "-r", "30", "-i", str(stat_card_png)])
                fade_out_st = max(0.55, dur - 0.28)
                sc_chain = (
                    f"[{sc_idx}:v]format=rgba,"
                    f"fade=t=in:st=0.04:d=0.16:alpha=1,"
                    f"fade=t=out:st={fade_out_st:.3f}:d=0.20:alpha=1[sc];"
                    f"{cur_v}[sc]overlay="
                    f"x='(W-w)/2':"
                    f"y='{STAT_CARD_Y}-if(lt(t,0.20),(0.20-t)*130,0)':"
                    f"shortest=1:format=rgb{tail_out}"
                )
                chains.append(sc_chain)

            elif ov_kind == "sig":
                fx_path = sig_fx["path"]
                fx_start = sig_fx["start"]
                fx_win = sig_fx["win_dur"]
                fx_src_dur = max(0.20, sig_fx["active_dur"])
                scale_ratio = fx_win / fx_src_dur
                fx_idx = next_input_idx
                next_input_idx += 1
                extra_input_args.extend(["-i", str(fx_path)])
                fx_chain = (
                    f"[{fx_idx}:v]format=rgba,"
                    f"setpts='(PTS-STARTPTS)*{scale_ratio:.5f}+{fx_start:.4f}/TB',"
                    f"fps=30:start_time=0[sigfx];"
                    f"{cur_v}[sigfx]overlay=x='(W-w)/2':y='{SIG_FX_Y}':eof_action=pass:format=rgb{tail_out}"
                )
                chains.append(fx_chain)

            elif ov_kind == "emoji":
                em_path = emoji_fx["path"]
                em_side = emoji_fx.get("side", "left")
                em_x = EMOJI_LEFT_X if em_side == "left" else EMOJI_RIGHT_X
                em_idx = next_input_idx
                next_input_idx += 1
                extra_input_args.extend(["-loop", "1", "-r", "30", "-i", str(em_path)])
                fade_out_st = max(0.60, dur - 0.32)
                em_chain = (
                    f"[{em_idx}:v]format=rgba,"
                    f"fade=t=in:st=0.16:d=0.16:alpha=1,"
                    f"fade=t=out:st={fade_out_st:.3f}:d=0.20:alpha=1[em];"
                    f"{cur_v}[em]overlay="
                    f"x='{em_x}+8*sin(2*PI*t/2.1)':"
                    f"y='{EMOJI_TOP_Y}+13*sin(2*PI*t/1.45)-if(lt(t,0.34),(0.34-t)*110,0)':"
                    f"shortest=1:format=rgb{tail_out}"
                )
                chains.append(em_chain)

            cur_v = next_lbl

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
                "-video_track_timescale", "30000", str(seg_clip),
            ],
            check=True,
        )
        video_clips.append(seg_clip)

        seg_wav = TEMP_DIR / f"seg_{i:02d}_pad.wav"
        exact_samples = int(round(dur * 44100))
        subprocess.run(
            [
                "ffmpeg", "-y", "-v", "error", "-i", str(seg["wav_path"]),
                "-af", f"apad,atrim=end_sample={exact_samples}",
                "-ar", "44100", "-ac", "2", "-c:a", "pcm_s16le",
                str(seg_wav),
            ],
            check=True,
        )
        audio_wavs.append(seg_wav)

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

    chosen_music = select_music_for_tone(
        plan.get("tone", "neutre"),
        seed_text=plan.get("cover_title", "") + plan.get("hook_question", ""),
    )

    segs = plan["segments"]
    events: list[tuple[float, str]] = [(0.04, "whoosh")]
    cursor = COVER_INTRO_SEC
    turning = {3, max(4, len(segs) - 4), len(segs) - 1}
    for i, seg in enumerate(segs):
        if i == 0:
            sig_t = seg["sig_fx"]["start"] if seg.get("sig_fx") else next(
                (w["start"] for w in seg.get("word_timings", []) if w.get("is_sig")),
                None,
            )
            if sig_t is not None:
                events.append((cursor + sig_t, "chime"))
        if seg.get("stat_card_png"):
            events.append((cursor + 0.05, "card"))
        elif i in turning:
            events.append((max(0.0, cursor - 0.08), "whoosh"))
        if seg.get("emoji_fx"):
            events.append((cursor + 0.16, "pop"))
        cursor += seg["final_dur"]

    sfx_track = TEMP_DIR / "sfx_track.wav"
    build_sfx_track(events, cursor, sfx_track)
    sfx_input_args = ["-i", str(sfx_track)]
    sfx_filter_tpl = "[{idx}:a]volume=0.25,apad[sfx]"

    fonts_dir = get_asset_subdir("fonts", ("*.ttf", "*.otf"))
    rel_ass = ass_path.relative_to(BASE_DIR).as_posix()
    rel_fonts = fonts_dir.relative_to(BASE_DIR).as_posix()
    ass_filter = f"ass={rel_ass}:fontsdir={rel_fonts}"

    voice_fx = (
        "highpass=f=85,"
        "equalizer=f=210:width_type=o:width=1.2:g=2.0,"
        "equalizer=f=3500:width_type=o:width=1.4:g=2.4,"
        "acompressor=threshold=0.14:ratio=2.8:attack=12:release=110:makeup=1.55"
    )

    if chosen_music is not None:
        sfx_chain = sfx_filter_tpl.format(idx=3)
        music_vol = "0.14" if str(plan.get("tone", "")).lower() == "grave" else "0.16"
        music_chain = (
            f"[2:a]highpass=f=120,lowpass=f=7800,"
            f"volume={music_vol},aformat=sample_rates=44100:channel_layouts=stereo[m0]"
        )
        subprocess.run(
            [
                "ffmpeg", "-y",
                "-i", str(raw_video),
                "-i", str(full_voice),
                "-stream_loop", "-1", "-i", str(chosen_music),
                *sfx_input_args,
                "-filter_complex",
                f"[0:v]{ass_filter}[v];"
                f"[1:a]{voice_fx},aformat=sample_rates=44100:channel_layouts=stereo,asplit=2[va][key];"
                f"{music_chain};"
                f"[m0][key]sidechaincompress=threshold=0.03:ratio=5:attack=20:release=350[ma];"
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
    for attempt in range(1, retries + 1):
        try:
            r = requests.head(url, allow_redirects=True, timeout=15)
            if r.status_code == 200:
                print(f"[PUBLIC URL] Vidéo accessible (200 OK) : {url}")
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
                    print(f"[PUBLIC URL] Vidéo accessible via GET Range ({rg.status_code}) : {url}")
                    return
            print(f"[PUBLIC URL] Tentative {attempt}/{retries} -> HTTP {r.status_code}")
        except Exception as exc:
            print(f"[PUBLIC URL] Tentative {attempt}/{retries} -> {exc}")
        time.sleep(delay_sec)
    raise RuntimeError(
        f"L'URL publique {url} reste inaccessible après {retries * delay_sec}s. "
        "Vérifie que ton dépôt GitHub (ou bucket R2/Release) est bien en accès Public."
    )


def inspect_buffer_account(graphql_url: str, token: str, target_channel_id: str = "") -> str:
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
                    print(f"[BUFFER ACCOUNT] Canaux détectés -> {summary}")
                    if target_channel_id and not any(ch.get("id") == target_channel_id for _, ch in all_channels):
                        print(
                            f"[BUFFER WARNING] BUFFER_CHANNEL_ID='{target_channel_id}' absent de la liste ci-dessus !"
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
            print(f"[BUFFER UPLOAD] Traitement Buffer en cours (202, id={asset_id}), pause 12s...")
            time.sleep(12)
            return asset_id
    elif up_resp.status_code in (401, 403):
        print(
            f"[BUFFER UPLOAD] Code {up_resp.status_code} : régénère BUFFER_ACCESS_TOKEN avec scope 'assets:write'. "
            "Repli sur URL directe..."
        )
    else:
        print(f"[BUFFER UPLOAD] Réponse {up_resp.status_code}: {up_resp.text[:200]} -> repli URL directe...")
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
        raise RuntimeError("BUFFER_ACCESS_TOKEN ou BUFFER_CHANNEL_ID manquant dans les Secrets GitHub.")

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
                headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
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
                    f"[BUFFER GRAPHQL] Post envoyé avec succès sur ...{channel_id[-6:]} "
                    f"(mode={post_mode}) : {post_obj}"
                )
                return

            err_msg = result.get("message") or str(result)
            last_error = f"{typename}: {err_msg}"

            if attempt_ready == 0 and hosted_id and any(
                w in err_msg.lower() for w in ("processing", "ready", "pending", "download")
            ):
                print(f"[BUFFER GRAPHQL] Média en traitement chez Buffer ({err_msg}), nouvel essai dans 10s...")
                time.sleep(10)
                continue

            print(f"[BUFFER GRAPHQL] Essai #{idx} refusé ({last_error})")
            if typename in {"LimitReachedError", "UnauthorizedError"}:
                raise RuntimeError(f"[BUFFER GRAPHQL] Blocage compte Buffer -> {last_error}")
            break

    raise RuntimeError(f"[BUFFER GRAPHQL] Échec de création du post Buffer. Dernière erreur : {last_error}")


def step_check_buffer() -> None:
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
    PENDING_POST_PATH.unlink(missing_ok=True)
    export_greenscreen_kit()

    pose_catalog = discover_pose_catalog()
    summary_poses = {
        k: f"{len(v['videos'])} vidéo(s), {len(v['images'])} image(s)"
        for k, v in pose_catalog.items()
    }
    print(f"[POULPY] Expressions détectées ({len(pose_catalog)}) -> {summary_poses}")

    sig_fx_info = None
    if USE_INTRO_JINGLE:
        sig_video_src = resolve_sig_fx_video()
        if sig_video_src is not None:
            print(f"[SIG FX] Vidéo signature activée : {sig_video_src}")
            sig_fx_info = prepare_keyed_fx_overlay(sig_video_src, target_box=SIG_FX_SCALE)

    history = load_history()
    candidates = fetch_fresh_news(history)
    chosen, plan = select_and_script_news(candidates, pose_catalog, history=history)

    segments = [s for s in plan.get("segments", []) if s.get("text")]
    if not segments:
        raise RuntimeError("Le plan JSON généré ne contient aucun segment valide.")
    plan["segments"] = segments

    prepare_stat_cards(plan)
    prepare_floating_emojis(plan, chosen_news=chosen)

    used_bg_ids: set[str] = set()
    visual_topic_en = plan.get("visual_topic_en", "")
    n_segs = len(segments)

    video_bg_count = 0
    for i, seg in enumerate(segments):
        bg_info = acquire_segment_background(
            i,
            seg.get("bg_prompt", "wide photorealistic French news environment, no people, no text"),
            seg.get("bg_query", "news"),
            visual_topic_en,
            plan.get("theme_color", "steel_blue"),
            used_ids=used_bg_ids,
        )
        seg["bg_path"] = bg_info["path"]
        seg["bg_is_video"] = bg_info["is_video"]
        seg["bg_cover_path"] = bg_info["cover_path"]
        if bg_info["is_video"]:
            video_bg_count += 1

        wav_dest = TEMP_DIR / f"voice_{i:02d}.wav"
        word_timings = await prepare_segment_voice(i, seg["text"], wav_dest, total_segs=n_segs)
        word_timings = compact_subtitle_tokens(word_timings)
        seg["wav_path"] = wav_dest
        seg["word_timings"] = word_timings
        seg["audio_dur"] = probe_duration(wav_dest)

    print(f"[BG SUMMARY] {video_bg_count}/{n_segs} segments en B-roll vidéo animé (mode={BG_MEDIA_MODE}).")

    first_seg_has_sig = any(w.get("is_sig") for w in segments[0]["word_timings"])
    use_sig_fx_seg0 = bool(USE_INTRO_JINGLE and sig_fx_info and first_seg_has_sig)

    seg0_tail = 0.16 if use_sig_fx_seg0 else 0.05
    base_pauses = [seg0_tail if idx == 0 else (0.03 if idx == n_segs - 1 else 0.05) for idx in range(n_segs)]
    est_total = COVER_INTRO_SEC + sum(s["audio_dur"] for s in segments) + sum(base_pauses)

    if est_total < MIN_VIDEO_DURATION_SEC and n_segs > 1:
        body_voice_sum = sum(s["audio_dur"] for s in segments[1:])
        needed = MIN_VIDEO_DURATION_SEC - est_total
        if body_voice_sum > 1.0:
            ideal_tempo = body_voice_sum / (body_voice_sum + needed)
            applied_tempo = max(0.93, min(0.995, ideal_tempo))
            if applied_tempo < 0.995:
                print(f"[PACING] Ajustement doux du tempo corps ({applied_tempo:.3f}x) pour atteindre {MIN_VIDEO_DURATION_SEC}s.")
                for seg in segments[1:]:
                    stretch_segment_audio_and_timings(seg, applied_tempo)

    raw_voice_total = sum(s["audio_dur"] for s in segments)
    residual_needed = max(0.0, MIN_VIDEO_DURATION_SEC - (COVER_INTRO_SEC + raw_voice_total + sum(base_pauses)))
    extra_per_body_seg = residual_needed / max(1, n_segs - 1) if n_segs > 1 else residual_needed

    ass_chunks = []
    cursor = COVER_INTRO_SEC

    for idx_seg, seg in enumerate(segments):
        pad_extra = 0.0 if (idx_seg == 0 and n_segs > 1) else extra_per_body_seg
        target_dur = seg["audio_dur"] + base_pauses[idx_seg] + pad_extra
        seg["frames"] = max(15, math.ceil(target_dur * 30))
        seg["final_dur"] = seg["frames"] / 30.0

        wt = seg["word_timings"]
        if not wt:
            wt = compact_subtitle_tokens(_estimate_word_timings(seg["text"], seg["audio_dur"]))

        is_seg0_with_video_sig = idx_seg == 0 and use_sig_fx_seg0
        if is_seg0_with_video_sig:
            sig_words = [w for w in wt if w.get("is_sig")]
            fx_start = max(0.0, sig_words[0]["start"] - 0.03)
            fx_end = min(seg["final_dur"] - 0.02, sig_words[-1]["end"] + 0.18)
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
                if next_start - (cursor + grp[-1]["end"]) < 0.15:
                    c_end = next_start
                else:
                    c_end = min(raw_end, next_start)
            elif is_seg0_with_video_sig:
                c_end = min(raw_end, cursor + seg["sig_fx"]["start"])
            else:
                c_end = min(raw_end, cursor + seg["final_dur"] - 0.02)

            shifted_items = [
                {"word": x["word"], "start": cursor + x["start"], "end": cursor + x["end"]}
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
        plan.get("theme_color", "steel_blue"),
        plan.get("cover_pose", "enquete"),
        cover_out,
        catalog=pose_catalog,
    )

    ass_path = OUTPUT_DIR / "subtitles.ass"
    write_ass_subtitles(ass_chunks, ass_path, banner=plan.get("cover_title", ""))

    final_video = OUTPUT_DIR / "final_poulpy.mp4"
    render_video(plan, ass_path, final_video, catalog=pose_catalog)
    checked = probe_duration(final_video)
    if checked < HARD_MIN_DURATION_SEC:
        raise RuntimeError(f"Vidéo trop courte ({checked:.2f}s < {HARD_MIN_DURATION_SEC}s) : publication bloquée.")

    caption_text = format_tiktok_caption(build_caption(plan, chosen))
    (OUTPUT_DIR / "caption.txt").write_text(caption_text, encoding="utf-8")

    ts = int(time.time())
    seo_slug = slugify_seo(
        f"{chosen.get('topic_slug', '')}-{plan.get('cover_title', '')}"
        if chosen.get("topic_slug")
        else (plan.get("cover_title") or chosen["title"])
    )
    video_filename = f"{seo_slug}_{ts}.mp4"
    cover_filename = f"cover_{seo_slug}_{ts}.png"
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
                    "theme_color": plan.get("theme_color", ""),
                },
            },
            ensure_ascii=False,
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"[OK] Vidéo prête ({checked:.1f}s) -> videos_ia/{video_filename}")


def step_publish() -> None:
    if not PENDING_POST_PATH.exists():
        raise RuntimeError("Aucun fichier output/pending_post.json trouvé à publier.")

    meta = json.loads(PENDING_POST_PATH.read_text(encoding="utf-8"))

    custom_base_url = os.getenv("PUBLIC_MEDIA_BASE_URL", "").strip().rstrip("/")
    if custom_base_url:
        base_raw = custom_base_url
    else:
        repo = os.getenv("GITHUB_REPOSITORY", "").strip()
        branch = os.getenv("GITHUB_REF_NAME", "main").strip()
        if not repo:
            raise RuntimeError("Variable GITHUB_REPOSITORY (ou PUBLIC_MEDIA_BASE_URL) absente.")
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
