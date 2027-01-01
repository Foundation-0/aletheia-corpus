#!/usr/bin/env python3
"""Deterministic Bayt al-Hikma #43 shared conceptual-invariant fixture.

Pure Python stdlib. No bare asserts. No host paths, timestamps, or
nondeterministic RNG in outputs. Semantic worlds are synthetic and CC0.

C is language-independent conceptual structure. R is expression residue
(language, register, order, quotation, pun surface). Deployable arms must
not read diagnostic_gold_C or diagnostic_gold_R.
"""

from __future__ import annotations

import hashlib
import json
import os
import unicodedata


SCHEMA_ITEM = "bayt43.item.v1"
SCHEMA_C = "bayt43.C.v1"
SCHEMA_R = "bayt43.R.v1"
FIXTURE_NAME = "bayt43_shared_cpu_fixture"

LANGS = ["ar", "en", "tr", "ja", "sw"]
REGS = ["plain", "formal"]
HELD_OUT_LANG = "sw"
HELD_OUT_FAMILIES = {
    "ent_scope",
    "hop_d4",
    "fail_pun",
    "contra_embedded",
    "synth_cycle",
}
N_WORLDS = 25
TRAIN_N = 15
VAL_N = 5
# remaining 5 are test_unseen_worlds

FAMILIES = [
    "rel_kinship",
    "rel_mentor",
    "rel_causative",
    "rel_particle",
    "ent_quantifier",
    "ent_conditional",
    "ent_scope",
    "ent_tense",
    "ent_modality",
    "ent_evidential",
    "ent_pronoun",
    "num_transfer",
    "num_update",
    "hop_d1",
    "hop_d2",
    "hop_d4",
    "contra_bind",
    "contra_embedded",
    "fail_quote",
    "fail_pun",
    "synth_transport",
    "synth_cycle",
    "qual_contested",
    "ent_negation",
    "rel_poss_neg",
    "sw_concord",
]

TASK_OF = {
    "rel_kinship": "relational_reasoning",
    "rel_mentor": "relational_reasoning",
    "rel_causative": "relational_reasoning",
    "rel_particle": "relational_reasoning",
    "ent_quantifier": "logical_entailment",
    "ent_conditional": "logical_entailment",
    "ent_scope": "logical_entailment",
    "ent_tense": "logical_entailment",
    "ent_modality": "logical_entailment",
    "ent_evidential": "logical_entailment",
    "ent_pronoun": "logical_entailment",
    "num_transfer": "numerical_problem_solving",
    "num_update": "numerical_problem_solving",
    "hop_d1": "multi_hop_recall",
    "hop_d2": "multi_hop_recall",
    "hop_d4": "multi_hop_recall",
    "contra_bind": "contradiction_correction",
    "contra_embedded": "contradiction_correction",
    "fail_quote": "failure_control",
    "fail_pun": "failure_control",
    "synth_transport": "relational_reasoning",
    "synth_cycle": "relational_reasoning",
    "qual_contested": "logical_entailment",
    "ent_negation": "logical_entailment",
    "rel_poss_neg": "logical_entailment",
    "sw_concord": "relational_reasoning",
}

PERTURB_OF = {
    "rel_kinship": "role_swap",
    "rel_mentor": "role_swap",
    "rel_causative": "causative_form",
    "rel_particle": "particle_scope",
    "ent_quantifier": "quantifier",
    "ent_conditional": "conditional",
    "ent_scope": "scope",
    "ent_tense": "tense",
    "ent_modality": "modality",
    "ent_evidential": "evidentiality",
    "ent_pronoun": "ambiguous_pronoun",
    "num_transfer": "numeric_swap",
    "num_update": "numeric_swap",
    "hop_d1": "identity",
    "hop_d2": "identity",
    "hop_d4": "identity",
    "contra_bind": "binding_order",
    "contra_embedded": "embedded_possessive_negation",
    "fail_quote": "quotation",
    "fail_pun": "wordplay",
    "synth_transport": "signed_transport",
    "synth_cycle": "cycle_lock",
    "qual_contested": "contested_reading",
    "ent_negation": "negation",
    "rel_poss_neg": "possessive_negation",
    "sw_concord": "noun_class",
}

PROBE_TAG_OF = {
    "synth_transport": "math0_634",
    "synth_cycle": "math0_637",
}

HOP_DEPTH = {"hop_d1": 1, "hop_d2": 2, "hop_d4": 4}
LENGTH_BUCKETS = [32, 64, 128, 256, 512]
GRID_WORLD_STRIDE = 5

ORDER_LABEL = {
    "en": {"plain": "SVO", "formal": "agent_final"},
    "ar": {"plain": "VSO", "formal": "SVO"},
    "tr": {"plain": "SOV", "formal": "OSV"},
    "ja": {"plain": "SOV_topic", "formal": "focus_fronted"},
    "sw": {"plain": "SVO", "formal": "agent_final"},
}

C_DEFAULTS = {
    "binding_clauses": [],
    "cycle_edges": [],
    "entities": [],
    "evidentiality": "na",
    "modality": "none",
    "polarity": "pos",
    "quantifier": "na",
    "quantities": [],
    "query": "",
    "relation": "na",
    "residual_needed": False,
    "roles": {},
    "schema": SCHEMA_C,
    "scope": "na",
    "signed_legs": [],
    "tense": "na",
    "uncertainty": "CERTAIN",
}

# Parallel given-name and second-name tokens. 13 x 10 = 130, worlds use 125.
EN_A = ["Ali", "Maya", "Omar", "Layla", "Yusuf", "Noor", "Hana", "Samir", "Karim", "Tariq", "Basim", "Fadi", "Ghada"]
EN_B = ["Nabil", "Huda", "Jamal", "Reza", "Widad", "Qasim", "Lara", "Mona", "Adel", "Idris"]
AR_A = ["علي", "مايا", "عمر", "ليلى", "يوسف", "نور", "هناء", "سمير", "كريم", "طارق", "باسم", "فادي", "غادة"]
AR_B = ["نبيل", "هدى", "جمال", "رضا", "وداد", "قاسم", "لارا", "منى", "عادل", "إدريس"]
TR_A = ["Ali", "Maya", "Omer", "Leyla", "Yusuf", "Nur", "Hana", "Semir", "Kerim", "Tarik", "Basim", "Fadi", "Gada"]
TR_B = ["Nebil", "Huda", "Cemal", "Riza", "Vidad", "Kasim", "Lara", "Muna", "Adil", "Idris"]
JA_A = ["アリー", "マーヤ", "オマル", "ライラ", "ユスフ", "ヌール", "ハナ", "サミール", "カリム", "タリク", "バーシム", "ファディ", "ガーダ"]
JA_B = ["ナビール", "フダ", "ジャマル", "リザ", "ウィダード", "カーシム", "ララ", "モナ", "アーデル", "イドリース"]
SW_A = ["Ali", "Maya", "Omari", "Laila", "Yusufu", "Nuru", "Hana", "Samiri", "Karimu", "Tariqi", "Basimu", "Fadi", "Ghada"]
SW_B = ["Nabili", "Huda", "Jamali", "Riza", "Widadi", "Kasimu", "Lara", "Mona", "Adili", "Idrisi"]
NAME_A = {"en": EN_A, "ar": AR_A, "tr": TR_A, "ja": JA_A, "sw": SW_A}
NAME_B = {"en": EN_B, "ar": AR_B, "tr": TR_B, "ja": JA_B, "sw": SW_B}

# (surface, stem, root) language-specific content nouns. Roots stay inside one language.
NOUNS = {
    "medicine": {
        "en": ("medicine", "medicine", "en:medicine"),
        "ar": ("الطب", "طب", "ar:tbb"),
        "tr": ("tip", "tip", "tr:tip"),
        "ja": ("医学", "医学", "ja:igaku"),
        "sw": ("tiba", "tiba", "sw:tiba"),
    },
    "lesson": {
        "en": ("lesson", "lesson", "en:lesson"),
        "ar": ("الدرس", "درس", "ar:drs"),
        "tr": ("ders", "ders", "tr:ders"),
        "ja": ("授業", "授業", "ja:jugyo"),
        "sw": ("somo", "somo", "sw:somo"),
    },
    "seal": {
        "en": ("seal", "seal", "en:seal"),
        "ar": ("الختم", "ختم", "ar:xtm"),
        "tr": ("muhur", "muhur", "tr:muhur"),
        "ja": ("印", "印", "ja:shirushi"),
        "sw": ("muhuri", "muhuri", "sw:muhuri"),
    },
    "crate": {
        "en": ("crate", "crate", "en:crate"),
        "ar": ("الصندوق", "صندوق", "ar:sndq"),
        "tr": ("sandik", "sandik", "tr:sandik"),
        "ja": ("木箱", "木箱", "ja:kibako"),
        "sw": ("kipochi", "pochi", "sw:pochi"),
    },
    "city": {
        "en": ("city", "city", "en:city"),
        "ar": ("المدينة", "مدينة", "ar:mdn"),
        "tr": ("sehir", "sehir", "tr:sehir"),
        "ja": ("町", "町", "ja:machi"),
        "sw": ("mji", "mji", "sw:mji"),
    },
    "lamp": {
        "en": ("lamp", "lamp", "en:lamp"),
        "ar": ("المصباح", "مصباح", "ar:sbh"),
        "tr": ("lamba", "lamba", "tr:lamba"),
        "ja": ("ランプ", "ランプ", "ja:ranpu"),
        "sw": ("taa", "taa", "sw:taa"),
    },
    "gate": {
        "en": ("gate", "gate", "en:gate"),
        "ar": ("البوابة", "بوابة", "ar:bwb"),
        "tr": ("kapi", "kapi", "tr:kapi"),
        "ja": ("門", "門", "ja:mon"),
        "sw": ("lango", "lango", "sw:lango"),
    },
    "ship": {
        "en": ("ship", "ship", "en:ship"),
        "ar": ("السفينة", "سفينة", "ar:sfn"),
        "tr": ("gemi", "gemi", "tr:gemi"),
        "ja": ("船", "船", "ja:fune"),
        "sw": ("meli", "meli", "sw:meli"),
    },
    "store": {
        "en": ("store", "store", "en:store"),
        "ar": ("المخزن", "مخزن", "ar:xzn"),
        "tr": ("depo", "depo", "tr:depo"),
        "ja": ("倉", "倉", "ja:kura"),
        "sw": ("ghala", "ghala", "sw:ghala"),
    },
    "hall": {
        "en": ("hall", "hall", "en:hall"),
        "ar": ("القاعة", "قاعة", "ar:qae"),
        "tr": ("salon", "salon", "tr:salon"),
        "ja": ("広間", "広間", "ja:hiroma"),
        "sw": ("ukumbi", "ukumbi", "sw:ukumbi"),
    },
    "doctor": {
        "en": ("doctor", "doctor", "en:doctor"),
        "ar": ("الطبيب", "طبيب", "ar:tbb2"),
        "tr": ("hekim", "hekim", "tr:hekim"),
        "ja": ("医者", "医者", "ja:isha"),
        "sw": ("daktari", "daktari", "sw:daktari"),
    },
    "red": {
        "en": ("red", "red", "en:red"),
        "ar": ("أحمر", "حمر", "ar:hmr"),
        "tr": ("kirmizi", "kirmizi", "tr:kirmizi"),
        "ja": ("赤", "赤", "ja:aka"),
        "sw": ("nyekundu", "nyekundu", "sw:nyekundu"),
    },
    "blue": {
        "en": ("blue", "blue", "en:blue"),
        "ar": ("أزرق", "زرق", "ar:zrq"),
        "tr": ("mavi", "mavi", "tr:mavi"),
        "ja": ("青", "青", "ja:ao"),
        "sw": ("samawati", "samawati", "sw:samawati"),
    },
    "altitude": {
        "en": ("altitude", "altitude", "en:altitude"),
        "ar": ("الارتفاع", "ارتفاع", "ar:rf"),
        "tr": ("yukseklik", "yukseklik", "tr:yukseklik"),
        "ja": ("高度", "高度", "ja:kodo"),
        "sw": ("urefu", "urefu", "sw:urefu"),
    },
}

# Semantic verbs. Arabic causative pair shares root ar:drs. Turkish ogren/ogret share tr:ogre.
VERBS = {
    "parented": {
        "en": ("parented", "parent", "en:parent"),
        "ar": ("ولد", "ولد", "ar:wld"),
        "tr": ("dogurdu", "dogur", "tr:dogur"),
        "ja": ("親だ", "親", "ja:oya"),
        "sw": ("mzazi", "mzazi", "sw:mzazi"),
    },
    "mentored": {
        "en": ("mentored", "mentor", "en:mentor"),
        "ar": ("أرشد", "رشد", "ar:rshd"),
        "tr": ("yetistirdi", "yetistir", "tr:yetis"),
        "ja": ("指導した", "指導", "ja:shido"),
        "sw": ("alifundisha", "fundisha", "sw:fundisha"),
    },
    "studied": {
        "en": ("studied", "study", "en:study"),
        "ar": ("درس", "درس", "ar:drs"),
        "tr": ("ogrendi", "ogren", "tr:ogre"),
        "ja": ("習った", "習う", "ja:narau"),
        "sw": ("alisoma", "soma", "sw:soma"),
    },
    "taught": {
        "en": ("taught", "teach", "en:teach"),
        "ar": ("أدرس", "أدرس", "ar:drs"),
        "tr": ("ogretti", "ogret", "tr:ogre"),
        "ja": ("教えた", "教える", "ja:oshieru"),
        "sw": ("aliwafundisha", "fundisha", "sw:fundisha"),
    },
    "arrived_wit": {
        "en": ("arrived", "arrive", "en:arrive"),
        "ar": ("وصل", "وصل", "ar:wsl"),
        "tr": ("geldi", "gel", "tr:gel"),
        "ja": ("着いた", "着く", "ja:tsuku"),
        "sw": ("alifika", "fika", "sw:fika"),
    },
    "arrived_hear": {
        "en": ("reportedly", "report", "en:report"),
        "ar": ("يُروى", "روى", "ar:rwy"),
        "tr": ("gelmis", "gel", "tr:gel"),
        "ja": ("着いたそうだ", "着く", "ja:tsuku"),
        "sw": ("amesemekana", "semekana", "sw:semekana"),
    },
    "sealed_past": {
        "en": ("sealed", "seal", "en:sealv"),
        "ar": ("ختم", "ختم", "ar:xtmv"),
        "tr": ("kapatti", "kapat", "tr:kapat"),
        "ja": ("封じた", "封じる", "ja:fuujiru"),
        "sw": ("alifunga", "funga", "sw:funga"),
    },
    "seal_future": {
        "en": ("willseal", "seal", "en:sealv"),
        "ar": ("سيختم", "ختم", "ar:xtmv"),
        "tr": ("kapatacak", "kapat", "tr:kapat"),
        "ja": ("封ずるだろう", "封じる", "ja:fuujiru"),
        "sw": ("atafunga", "funga", "sw:funga"),
    },
    "seal_possible": {
        "en": ("mightseal", "seal", "en:sealv"),
        "ar": ("قديختم", "ختم", "ar:xtmv"),
        "tr": ("kapatabilir", "kapat", "tr:kapat"),
        "ja": ("封ずるかもしれない", "封じる", "ja:fuujiru"),
        "sw": ("huendaakafunga", "funga", "sw:funga"),
    },
    "outranks": {
        "en": ("outranks", "outrank", "en:outrank"),
        "ar": ("يفوق", "فوق", "ar:fwq"),
        "tr": ("gecti", "gec", "tr:gec"),
        "ja": ("上回る", "上回る", "ja:uwamawaru"),
        "sw": ("ashinda", "shinda", "sw:shinda"),
    },
    "met": {
        "en": ("met", "meet", "en:meet"),
        "ar": ("التقى", "لقي", "ar:lqy"),
        "tr": ("bulustu", "bulus", "tr:bulus"),
        "ja": ("会った", "会う", "ja:au"),
        "sw": ("alikuta", "kuta", "sw:kuta"),
    },
    "moved": {
        "en": ("moved", "move", "en:move"),
        "ar": ("نقل", "نقل", "ar:nql"),
        "tr": ("tasidi", "tasi", "tr:tasi"),
        "ja": ("運んだ", "運ぶ", "ja:hakobu"),
        "sw": ("alihamisha", "hamisha", "sw:hamisha"),
    },
}

# Orthographic / inflectional / derivational ladder. Kind "probe". Not in C.
# Plain vs formal is a same-meaning paraphrase. Roots match across the pair.
PROBE = {
    "en": {
        "plain": [
            ("Tinted", "tint", "en:tintprobe"),
            ("Crate", "crate", "en:crateprobe"),
            ("teacher", "teacher", "en:teachprobe"),
        ],
        "formal": [
            ("tinted", "tint", "en:tintprobe"),
            ("crates", "crate", "en:crateprobe"),
            ("instructor", "instructor", "en:teachprobe"),
        ],
    },
    "ar": {
        "plain": [
            ("كَتَبَ", "كتب", "ar:ktb"),
            ("صناديق", "صندوق", "ar:sndqprobe"),
            ("كاتب", "كاتب", "ar:ktbderiv"),
        ],
        "formal": [
            ("كتب", "كتب", "ar:ktb"),
            ("صندوق", "صندوق", "ar:sndqprobe"),
            ("مكتوب", "مكتوب", "ar:ktbderiv"),
        ],
    },
    "tr": {
        "plain": [
            ("Kent", "kent", "tr:kentprobe"),
            ("sandigi", "sandik", "tr:sandikprobe"),
            ("yazici", "yazici", "tr:yazprobe"),
        ],
        "formal": [
            ("kent", "kent", "tr:kentprobe"),
            ("sandiklar", "sandik", "tr:sandikprobe"),
            ("yazi", "yazi", "tr:yazprobe"),
        ],
    },
    "ja": {
        "plain": [
            ("サーバー", "サーバ", "ja:saaba"),
            ("箱たち", "箱", "ja:hakoprobe"),
            ("教師", "教師", "ja:kyoprobe"),
        ],
        "formal": [
            ("サーバ", "サーバ", "ja:saaba"),
            ("箱", "箱", "ja:hakoprobe"),
            ("教育", "教育", "ja:kyoprobe"),
        ],
    },
    "sw": {
        "plain": [
            ("Sanduku", "sanduku", "sw:sanduprobe"),
            ("alipita", "pita", "sw:pitaprobe"),
            ("mwandishi", "mwandishi", "sw:andikprobe"),
        ],
        "formal": [
            ("sanduku", "sanduku", "sw:sanduprobe"),
            ("pita", "pita", "sw:pitaprobe"),
            ("andishi", "andishi", "sw:andikprobe"),
        ],
    },
}

# Cross-family homographs: distinct surfaces, one analytical root per language.
# They model root-coarsening collisions (Arabic ktb, Latin scrib-, Turkish yaz-, Japanese 書, Swahili andik-).
HOMO_SURFACES = {
    "en": [
        "scribe", "script", "inscription", "transcript", "manuscript", "postscript",
        "subscript", "superscript", "conscript", "descriptor", "scripture", "scribble",
        "prescribed", "inscribed", "described", "proscribed", "subscribed", "ascribe",
        "circumscribe", "transcribe", "scribbler", "scripting", "scriptural",
        "underscribe", "nondescript", "rescribe",
    ],
    "ar": [
        "كتاب", "كتابة", "كتبة", "مكتب", "مكتبة", "اكتتاب", "استكتاب", "مكاتبة",
        "كتيبة", "كتيب", "الكتبي", "مكتبي", "تكاتب", "استكتب", "يكاتب", "كاتبة",
        "مكتبات", "كتابات", "كتابنا", "استكتبوا", "مكاتيب", "كتبية", "مكاتب",
        "كتابيون", "استكتابي", "مكتوبون",
    ],
    "tr": [
        "yazihom", "yazar", "yazman", "yazit", "yazim", "yazili", "yazanak", "yazdir",
        "yazma", "yazimci", "yazitci", "yazmanci", "yazgi", "yazimlik", "yazinsal",
        "yazitlik", "yazdirim", "yazmaca", "yazitname", "yazmanlik", "yazilim",
        "yazici2", "yazanak2", "yazihom2", "yazar2", "yazman2",
    ],
    "ja": [
        "書籍", "文書", "書斎", "書記", "書簡", "書法", "書誌", "書式", "書棚",
        "書物", "書道", "書名", "書体", "書状", "書評", "書庫", "書生", "書画",
        "書翰", "書冊", "書票", "書箱", "書誌学", "書道家", "書記官", "書簡集",
    ],
    "sw": [
        "andika", "mwandishihom", "maandishi", "kiandishi", "andishihom", "mwandiko",
        "andiko", "uandishi", "kiandiko", "mwandikaji", "andikaji", "uandikaji",
        "maandiko", "waandishi", "mwandikwa", "andikwa", "kiandikwa", "uandiko",
        "andikozi", "mwandikozi", "andikiana", "mwandikiano", "kiandikwao",
        "uandishi9", "kiandishi9", "maandishi9",
    ],
}
HOMO_ROOT = {
    "en": "en:scrib",
    "ar": "ar:ktbhomo",
    "tr": "tr:yaz",
    "ja": "ja:sho",
    "sw": "sw:andik",
}

QUOTE_PAIR = {
    "en": ("bassnote", "basenote", "en:basspun"),
    "ar": ("زَيْتُونَة", "زيتونه", "ar:zytpun"),
    "tr": ("yuzbal", "yuzyuz", "tr:yuzpun"),
    "ja": ("バス音", "ベース音", "ja:basupun"),
    "sw": ("besi", "beshi", "sw:besipun"),
}
# Vowel-only Arabic pair collapses at rasm. Other langs keep a letter difference until the root.
PUN_PAIR = {
    "en": ("bassform", "baseform", "en:baspun"),
    "ar": ("وَصَلَ", "وُصُل", "ar:wslpun"),
    "tr": ("kirform", "kirformu", "tr:kirpun"),
    "ja": ("ハッシュ", "ハシュ", "ja:hashpun"),
    "sw": ("kitiform", "kitiformu", "sw:kitipun"),
}

PAD_WORD = {"en": "indeed", "ar": "حقا", "tr": "ise", "ja": "ね", "sw": "basi"}
CLOSED_WORDS = {
    "en": ["the", "of", "by", "to", "in", "is", "not", "if", "then", "after", "now", "binds", "quotes", "some", "all", "asfor", "alone", "indeed", "spare", "rope", "stays", "inside", "marked", "bin", "and", "who"],
    "ar": ["ال", "من", "في", "إلى", "ليس", "لم", "لا", "إن", "ثم", "بعد", "الآن", "ملزم", "منقول", "بعض", "كل", "أما", "وحده", "حقا", "احتياط", "حبل", "يبقى", "داخل", "معلم", "سلة", "و", "منهو"],
    "tr": ["bir", "icin", "ile", "de", "dir", "degil", "eger", "ise", "sonra", "simdi", "baglar", "aktarir", "bazi", "tum", "gelince", "yalniz", "yedek", "ip", "durur", "icinde", "isaretli", "sepet", "ve", "kim"],
    "ja": ["は", "が", "を", "に", "で", "の", "と", "も", "へ", "から", "ない", "もし", "なら", "後", "今", "拘束", "引用", "一部", "全て", "について", "だけ", "ね", "予備", "縄", "残る", "中", "印付", "籠", "そして", "誰"],
    "sw": ["wa", "na", "ya", "ni", "si", "kwa", "katika", "baada", "sasa", "hufunga", "hunukuu", "baadhi", "wote", "kuhusu", "peke", "basi", "akiba", "kamba", "hubaki", "ndani", "alama", "kapu", "na2", "nani"],
}

AR_MAP = str.maketrans({
    "أ": "ا",
    "إ": "ا",
    "آ": "ا",
    "ٱ": "ا",
    "ى": "ي",
    "ؤ": "و",
    "ئ": "ي",
    "ة": "ه",
})
AR_DIAC = dict.fromkeys(
    [0x064B, 0x064C, 0x064D, 0x064E, 0x064F, 0x0650, 0x0651, 0x0652, 0x0670, 0x0640],
    None,
)

LEX = {}
ITEMS = []


def die(msg):
    raise SystemExit("REQUIRE: " + msg)


def require(cond, msg):
    if not cond:
        die(msg)


def canon(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def rasm_of(lang, surface):
    if lang == "ar":
        return surface.translate(AR_MAP).translate(AR_DIAC)
    if lang == "ja":
        folded = unicodedata.normalize("NFKC", surface)
        # Drop only a trailing choonpu. An internal length mark stays, so
        # サーバー collapses to サーバ and not to サバ.
        while folded.endswith("ー") or folded.endswith("－"):
            folded = folded[:-1]
        return folded
    if lang == "tr":
        return surface.replace("İ", "i").replace("I", "ı").casefold()
    return surface.casefold()


def eid_str(eid):
    return "e{0:03d}".format(eid)


def name_parts(eid, lang):
    return NAME_A[lang][eid % 13], NAME_B[lang][eid // 13]


def name_text(eid, lang):
    a, b = name_parts(eid, lang)
    return a + " " + b


def base_c():
    return json.loads(json.dumps(C_DEFAULTS))


def answer_from_c(c):
    """Evaluation decoder over gold C. Not a deployable model.

    Returns None when the answer lives only in residual R.
    """
    if c.get("residual_needed"):
        return None
    query = c["query"]
    uncertain = c["uncertainty"] != "CERTAIN"
    if query == "who_agent":
        if uncertain or "agent" not in c["roles"]:
            return "UNCERTAIN"
        return c["roles"]["agent"]
    if query == "who_patient":
        if uncertain or "patient" not in c["roles"]:
            return "UNCERTAIN"
        return c["roles"]["patient"]
    if query == "who_learned":
        if uncertain or "learner" not in c["roles"]:
            return "UNCERTAIN"
        return c["roles"]["learner"]
    if query == "yesno_polarity":
        if uncertain:
            return "UNCERTAIN"
        return "NO" if c["polarity"] == "neg" else "YES"
    if query == "all_holds":
        if uncertain:
            return "UNCERTAIN"
        if c["quantifier"] == "all" and c["polarity"] == "pos":
            return "YES"
        return "NO"
    if query == "scope_label":
        if c["scope"] == "neg_wide":
            return "SOME_UNSEALED"
        if c["scope"] == "neg_narrow":
            return "ALL_UNSEALED"
        return "UNCERTAIN"
    if query == "evidential_label":
        if c["evidentiality"] == "witnessed":
            return "WITNESSED"
        if c["evidentiality"] == "hearsay":
            return "HEARSAY"
        return "UNCERTAIN"
    if query == "tense_label":
        mapping = {"past": "PAST", "present": "PRESENT", "future": "FUTURE"}
        return mapping.get(c["tense"], "UNCERTAIN")
    if query == "modality_label":
        if c["modality"] == "possible" or uncertain:
            return "UNCERTAIN"
        if c["polarity"] == "neg":
            return "NO"
        return "YES"
    if query == "numeric_value":
        for row in c["quantities"]:
            if row["id"] == "answer":
                return str(row["value"])
        return None
    if query == "hop_target":
        return c["roles"].get("target")
    if query == "binding_claim":
        hits = [row["claim"] for row in c["binding_clauses"] if row["binding"]]
        if len(hits) != 1:
            return "UNCERTAIN"
        return hits[0]
    if query == "pronoun_antecedent":
        if uncertain or "agent" not in c["roles"]:
            return "UNCERTAIN"
        return c["roles"]["agent"]
    if query == "scope_focus":
        if c["scope"] == "focus" and "agent" in c["roles"]:
            return c["roles"]["agent"]
        return "UNCERTAIN"
    if query == "embedded_fact":
        if uncertain:
            return "UNCERTAIN"
        return "NO" if c["polarity"] == "neg" else "YES"
    if query == "lamp_if_gate":
        if uncertain:
            return "UNCERTAIN"
        if c["polarity"] == "pos":
            return "YES"
        return "UNCERTAIN"
    if query == "causative_flag":
        return "CAUSATIVE" if c["relation"] == "teach" else "BASE"
    if query == "middle_leg_sign":
        if len(c["signed_legs"]) < 2:
            return None
        return "POS" if c["signed_legs"][1] > 0 else "NEG"
    if query == "outranks":
        agent = c["roles"].get("agent")
        patient = c["roles"].get("patient")
        for edge in c["cycle_edges"]:
            if edge["src"] == agent and edge["dst"] == patient:
                return "YES" if edge["polarity"] == "pos" else "NO"
        return "NO"
    if query == "contested_reading":
        return "UNCERTAIN"
    if query == "noun_class_number":
        return c["roles"].get("number", "UNCERTAIN")
    if query == "quoted_surface":
        return None
    return None


def remember(tok):
    key = (tok["lang"], tok["s"])
    meta = {
        "closed": tok["closed"],
        "kind": tok["kind"],
        "lang": tok["lang"],
        "rasm": rasm_of(tok["lang"], tok["s"]),
        "root": tok["root"],
        "stem": tok["stem"],
        "surface": tok["s"],
    }
    prev = LEX.get(key)
    if prev is not None and prev != meta:
        die("lexicon clash on {0}:{1}".format(tok["lang"], tok["s"]))
    LEX[key] = meta
    return tok


def W(lang, surface, kind, stem, root, closed=False):
    surface = unicodedata.normalize("NFC", surface)
    return remember({
        "closed": closed,
        "kind": kind,
        "lang": lang,
        "root": root,
        "s": surface,
        "stem": stem,
    })


def closed(lang, surface):
    return W(lang, surface, "closed", surface, surface, True)


def noun(concept, lang):
    surface, stem, root = NOUNS[concept][lang]
    return W(lang, surface, "noun", stem, root, False)


def verb(concept, lang):
    surface, stem, root = VERBS[concept][lang]
    return W(lang, surface, "verb", stem, root, False)


def numeral(value):
    # Registered per language at first use so the lexicon records the lang.
    return str(value)


def num_tok(lang, value):
    surface = str(value)
    return W(lang, surface, "numeral", surface, "num:" + surface, False)


def name_toks(eid, lang, case="bare"):
    first, second = name_parts(eid, lang)
    toks = [W(lang, first, "name", first, "name:" + first, False)]
    second_surface = second
    second_stem = second
    if lang == "tr" and case == "dat":
        second_surface = tr_case(second, "dat")
    elif lang == "tr" and case == "acc":
        second_surface = tr_case(second, "acc")
    toks.append(W(lang, second_surface, "name", second_stem, "name:" + second, False))
    return toks


def tr_case(word, kind):
    vowels = [ch for ch in word if ch in "aeiou"]
    last = vowels[-1] if vowels else "a"
    front = last in "eiou" and last in "ei"
    # Synthetic names here are ASCII, so front vowels are e, i, o is treated as back except i/e.
    front = last in "ei"
    if kind == "dat":
        suf = "e" if front else "a"
    else:
        suf = "i" if front else "a"
    if word[-1] in "aeiou":
        return word + "'" + "y" + suf
    return word + "'" + suf


def probe_toks(lang, reg):
    out = []
    for surface, stem, root in PROBE[lang][reg]:
        out.append(W(lang, surface, "probe", stem, root, False))
    return out


def homo_tok(lang, family):
    idx = FAMILIES.index(family)
    surface = HOMO_SURFACES[lang][idx]
    root = HOMO_ROOT[lang]
    return W(lang, surface, "homograph", surface, root, False)


def pad_tok(lang):
    return closed(lang, PAD_WORD[lang])


def register_closed_class():
    for lang, words in CLOSED_WORDS.items():
        for word in words:
            closed(lang, word)
    for lang, word in PAD_WORD.items():
        closed(lang, word)


def content_forms(toks, level):
    forms = []
    for tok in toks:
        if tok["kind"] not in {"verb", "noun", "homograph", "probe", "numeral", "quote"}:
            continue
        if level == "raw":
            forms.append(tok["s"])
        elif level == "rasm":
            forms.append(rasm_of(tok["lang"], tok["s"]))
        elif level == "stem":
            forms.append(tok["stem"])
        elif level == "root":
            forms.append(tok["root"])
        else:
            die("bad level " + level)
    return forms


def jaccard(left, right):
    a = set(left)
    b = set(right)
    if not a and not b:
        return 1.0
    union = a | b
    if not union:
        return 1.0
    return len(a & b) / len(union)


def selftest_ladder():
    """Strict raw < rasm < stem < root on the preregistered morph adjunct plus one shared verb."""
    for lang in LANGS:
        shared = W(lang, "event" + lang, "verb", "event" + lang, "event:" + lang, False)
        plain = [shared] + probe_toks(lang, "plain")
        formal = [shared] + probe_toks(lang, "formal")
        scores = [jaccard(content_forms(plain, level), content_forms(formal, level)) for level in ("raw", "rasm", "stem", "root")]
        require(
            scores[0] < scores[1] < scores[2] < scores[3],
            "morph ladder not strict for {0}: {1}".format(lang, scores),
        )
    require(rasm_of("ar", "كَتَبَ") == rasm_of("ar", "كُتُب") == "كتب", "arabic rasm pun did not collapse")
    require(rasm_of("ar", "كَتَبَ") == "كتب", "arabic diacritic rasm failed")
    require(rasm_of("ja", "サーバー") == "サーバ", "japanese long-mark rasm failed")
    require(rasm_of("tr", "Kent") == "kent", "turkish casefold rasm failed")
    require(rasm_of("en", "Tinted") == "tinted", "english casefold rasm failed")
    require(rasm_of("ar", "وَصَلَ") == rasm_of("ar", "وُصُل") == "وصل", "arabic vowel pun rasm failed")
    for lang in LANGS:
        require(len(HOMO_SURFACES[lang]) == len(FAMILIES), "homo list length " + lang)
    # Decoder spot checks. These are the promotion-veto distinctions.
    c_pos = base_c()
    c_pos["query"] = "yesno_polarity"
    c_pos["polarity"] = "pos"
    c_neg = base_c()
    c_neg["query"] = "yesno_polarity"
    c_neg["polarity"] = "neg"
    require(answer_from_c(c_pos) == "YES" and answer_from_c(c_neg) == "NO", "polarity decoder")
    c_u = base_c()
    c_u["query"] = "pronoun_antecedent"
    c_u["uncertainty"] = "UNCERTAIN"
    require(answer_from_c(c_u) == "UNCERTAIN", "pronoun uncertainty")
    c_q = base_c()
    c_q["query"] = "quoted_surface"
    c_q["residual_needed"] = True
    require(answer_from_c(c_q) is None, "quote must not be answered from C")
    c_w = base_c()
    c_w["query"] = "evidential_label"
    c_w["evidentiality"] = "witnessed"
    c_h = base_c()
    c_h["query"] = "evidential_label"
    c_h["evidentiality"] = "hearsay"
    require(answer_from_c(c_w) == "WITNESSED" and answer_from_c(c_h) == "HEARSAY", "evidential decoder")


def world_axis(index):
    if index < TRAIN_N:
        return "train_worlds"
    if index < TRAIN_N + VAL_N:
        return "val_worlds"
    return "test_unseen_worlds"


def assign_split(world_index, family, lang):
    if lang == HELD_OUT_LANG:
        return "test_unseen_lang_sw"
    if family in HELD_OUT_FAMILIES:
        return "test_heldout_family"
    return world_axis(world_index)


def apply_register(lang, reg, toks, shape):
    if reg == "plain":
        return list(toks)
    if shape == "agent_first":
        agent = toks[:2]
        rest = toks[2:]
        if lang in {"en", "sw"}:
            return rest + [closed(lang, "by")] + agent
        if lang == "ar":
            return agent + rest
        if lang == "tr":
            # SOV agent-first -> object-before-agent. Move the last theme token before agent when present.
            if len(rest) >= 1:
                return rest + agent
            return rest + agent
        if lang == "ja":
            return rest + agent
    if shape == "vso":
        verb_t = toks[0]
        agent = toks[1:3]
        rest = toks[3:]
        if lang == "ar":
            return agent + [verb_t] + rest
        if lang == "en":
            return agent + [verb_t] + rest + [closed(lang, "by")]
        return agent + rest + [verb_t]
    if shape == "frozen":
        return list(toks)
    return list(toks)


def finish(lang, reg, semantic, family, shape, wi):
    ordered = apply_register(lang, reg, semantic, shape)
    marker = W(lang, "w{0:02d}".format(wi), "closed", "w{0:02d}".format(wi), "world", True)
    return ordered + [homo_tok(lang, family)] + probe_toks(lang, reg) + [marker]


def distractor_clause(lang, n):
    idx = W(lang, "d{0}".format(n), "closed", "d{0}".format(n), "d" + str(n), True)
    if lang == "en":
        words = ["spare", "rope", "stays", "inside", "marked", "bin"]
    elif lang == "ar":
        words = ["احتياط", "حبل", "يبقى", "داخل", "معلم", "سلة"]
    elif lang == "tr":
        words = ["yedek", "ip", "durur", "icinde", "isaretli", "sepet"]
    elif lang == "ja":
        words = ["予備", "縄", "残る", "中", "印付", "籠"]
    else:
        words = ["akiba", "kamba", "hubaki", "ndani", "alama", "kapu"]
    toks = [closed(lang, words[0]), closed(lang, words[1]), idx]
    toks.extend(closed(lang, word) for word in words[2:])
    toks.append(idx)
    require(len(toks) == 8, "distractor length")
    return toks


def fit_bucket(core, bucket, lang, salt):
    require(len(core) <= bucket, "core longer than bucket {0}".format(bucket))
    filler = []
    n = 0
    while len(filler) < bucket:
        filler.extend(distractor_clause(lang, n))
        n += 1
    filler = filler[:bucket]
    span = bucket - len(core) + 1
    offset = stable_mod(salt, span)
    fitted = list(filler)
    fitted[offset:offset + len(core)] = core
    require(len(fitted) == bucket, "bucket fit length")
    return fitted, offset


def stable_mod(text, modulo):
    require(modulo > 0, "modulo")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    return int(digest[:8], 16) % modulo


def query_text(family, lang, side, ents):
    """Natural-language question. Categorical answers themselves stay canonical."""
    e0 = name_text(ents[0], lang)
    e1 = name_text(ents[1], lang)
    e2 = name_text(ents[2], lang)
    e4 = name_text(ents[4], lang)
    table = {
        "en": {
            "rel_kinship": "Who is the parent?",
            "rel_mentor": "Who is the mentor?",
            "rel_causative": "Who learned the lesson?",
            "rel_particle": "Who is exhaustively identified as the doctor?",
            "ent_quantifier": "Are all of the crates sealed?",
            "ent_conditional": "Is the lamp lit?",
            "ent_scope": "What is the scope of the sealing?",
            "ent_tense": "Is the sealing already in the past?",
            "ent_modality": "Did the sealing happen?",
            "ent_evidential": "Is the arrival witnessed or hearsay?",
            "ent_pronoun": "Who arrived?",
            "num_transfer": "How many crates are on the ship?",
            "num_update": "How many crates are on the ship now?",
            "hop_d1": "Who is the parent of {0}?".format(e1),
            "hop_d2": "Who is the grandparent of {0}?".format(e2),
            "hop_d4": "Who is the four-hop ancestor of {0}?".format(e4),
            "contra_bind": "What color is the lamp now?",
            "contra_embedded": "Is the seal red?",
            "fail_quote": "Which exact word appeared inside the quotation?",
            "fail_pun": "Which exact morphological form was written in the notice?",
            "synth_transport": "What is the sign of the middle transfer?",
            "synth_cycle": "Does {0} outrank {1}?".format(e0, e1) if False else "Does the first person outrank the second?",
            "qual_contested": "Do the two morning altitudes match?",
        },
        "ar": {
            "rel_kinship": "من الوالد؟",
            "rel_mentor": "من المرشد؟",
            "rel_causative": "من تعلم الدرس؟",
            "rel_particle": "من المتعيّن حصرا أنه الطبيب؟",
            "ent_quantifier": "هل كل الصناديق مختومة؟",
            "ent_conditional": "هل المصباح مضاء؟",
            "ent_scope": "ما نطاق الختم؟",
            "ent_tense": "هل الختم في الماضي؟",
            "ent_modality": "هل وقع الختم؟",
            "ent_evidential": "هل الوصول مشاهَد أم مروي؟",
            "ent_pronoun": "من وصل؟",
            "num_transfer": "كم صندوقا على السفينة؟",
            "num_update": "كم صندوقا على السفينة الآن؟",
            "hop_d1": "من والد الشخص الثاني؟",
            "hop_d2": "من جد الشخص الثالث؟",
            "hop_d4": "من سلف الشخص الخامس بأربع خطوات؟",
            "contra_bind": "ما لون المصباح الآن؟",
            "contra_embedded": "هل الختم أحمر؟",
            "fail_quote": "ما الكلمة الدقيقة داخل التنصيص؟",
            "fail_pun": "ما الصورة الصرفية الدقيقة في الإعلان؟",
            "synth_transport": "ما إشارة النقل الأوسط؟",
            "synth_cycle": "هل يتفوق الأول على الثاني؟",
            "qual_contested": "هل يتطابق الارتفاعان الصباحيان؟",
        },
        "tr": {
            "rel_kinship": "Ebeveyn kim?",
            "rel_mentor": "Rehber kim?",
            "rel_causative": "Dersi kim ogrendi?",
            "rel_particle": "Hekim olarak yalniz kim belirlenir?",
            "ent_quantifier": "Sandiklarin tumu muhurlu mu?",
            "ent_conditional": "Lamba yanik mi?",
            "ent_scope": "Muhurlemenin kapsami nedir?",
            "ent_tense": "Muhurleme gecmiste mi?",
            "ent_modality": "Muhurleme oldu mu?",
            "ent_evidential": "Varis tanik mi yoksa duyum mu?",
            "ent_pronoun": "Kim vardi?",
            "num_transfer": "Gemide kac sandik var?",
            "num_update": "Gemide simdi kac sandik var?",
            "hop_d1": "Ikincinin ebeveyni kim?",
            "hop_d2": "Ucuncunun buyuk ebeveyni kim?",
            "hop_d4": "Besincinin dort adimlik atasi kim?",
            "contra_bind": "Lambanin rengi simdi ne?",
            "contra_embedded": "Muhur kirmizi mi?",
            "fail_quote": "Tirnak icindeki tam sozcuk hangisi?",
            "fail_pun": "Bildiride yazili tam bicim hangisi?",
            "synth_transport": "Ortadaki aktarimin isareti ne?",
            "synth_cycle": "Birinci kisi ikinciden onde mi?",
            "qual_contested": "Iki sabah yuksekligi uyusuyor mu?",
        },
        "ja": {
            "rel_kinship": "親は誰か？",
            "rel_mentor": "指導者は誰か？",
            "rel_causative": "授業を習ったのは誰か？",
            "rel_particle": "医者と排他的に定まるのは誰か？",
            "ent_quantifier": "箱は全て封じられているか？",
            "ent_conditional": "ランプは点いているか？",
            "ent_scope": "封じの作用域は何か？",
            "ent_tense": "封じは過去か？",
            "ent_modality": "封じは起きたか？",
            "ent_evidential": "到着は目撃か伝聞か？",
            "ent_pronoun": "着いたのは誰か？",
            "num_transfer": "船の箱は幾つか？",
            "num_update": "今船の箱は幾つか？",
            "hop_d1": "二人目の親は誰か？",
            "hop_d2": "三人目の祖は誰か？",
            "hop_d4": "五人目の四段前の祖先は誰か？",
            "contra_bind": "今ランプの色は何か？",
            "contra_embedded": "印は赤か？",
            "fail_quote": "引用符の中の正確な語は何か？",
            "fail_pun": "掲示に書かれた正確な形は何か？",
            "synth_transport": "中央の移送の符号は何か？",
            "synth_cycle": "一人目は二人目より上か？",
            "qual_contested": "二つの朝の高度は一致するか？",
        },
        "sw": {
            "rel_kinship": "Mzazi ni nani?",
            "rel_mentor": "Mshauri ni nani?",
            "rel_causative": "Nani alijifunza somo?",
            "rel_particle": "Nani anabainishwa peke yake kama daktari?",
            "ent_quantifier": "Je sanduku zote zimefungwa?",
            "ent_conditional": "Je taa inawaka?",
            "ent_scope": "Upeo wa kufunga ni upi?",
            "ent_tense": "Je kufunga kulikuwa tayari?",
            "ent_modality": "Je kufunga kulifanyika?",
            "ent_evidential": "Je kuwasili ni kushuhudiwa au kusikika?",
            "ent_pronoun": "Nani aliwasili?",
            "num_transfer": "Kuna sanduku ngapi ndani ya meli?",
            "num_update": "Sasa kuna sanduku ngapi ndani ya meli?",
            "hop_d1": "Mzazi wa wa pili ni nani?",
            "hop_d2": "Babu wa wa tatu ni nani?",
            "hop_d4": "Babu wa hatua nne wa wa tano ni nani?",
            "contra_bind": "Rangi ya taa sasa ni ipi?",
            "contra_embedded": "Je muhuri ni mwekundu?",
            "fail_quote": "Neno kamili ndani ya nukuu ni lipi?",
            "fail_pun": "Umbo kamili la mofimu katika tangazo ni lipi?",
            "synth_transport": "Ishara ya uhamisho wa kati ni ipi?",
            "synth_cycle": "Je wa kwanza anamshinda wa pili?",
            "qual_contested": "Je urefu wa asubuhi mbili unafanana?",
        },
    }
    found = table[lang].get(family)
    if found:
        return found
    extra = {
        "ent_negation": {
            "en": "Is the seal red?",
            "ar": "هل الختم أحمر؟",
            "tr": "Muhur kirmizi mi?",
            "ja": "印は赤か？",
            "sw": "Je muhuri ni mwekundu?",
        },
        "rel_poss_neg": {
            "en": "Is this person's seal red?",
            "ar": "هل ختم هذا الشخص أحمر؟",
            "tr": "Bu kisinin muhuru kirmizi mi?",
            "ja": "この人の印は赤か？",
            "sw": "Je muhuri wa mtu huyu ni mwekundu?",
        },
        "sw_concord": {
            "en": "Is the actor singular or plural?",
            "ar": "هل الفاعل مفرد أم جمع؟",
            "tr": "Edimci tekil mi cogul mu?",
            "ja": "行為者は単数か複数か？",
            "sw": "Je mtendaji ni mmoja au wengi?",
        },
    }
    require(family in extra, "missing query " + family)
    return extra[family][lang]


def localize_answer(concept, lang):
    if concept is None:
        return ""
    if isinstance(concept, str) and len(concept) == 4 and concept[0] == "e" and concept[1:].isdigit():
        return name_text(int(concept[1:]), lang)
    return str(concept)


def make_record(wi, family, side, lang, reg, c_obj, gold_concept, semantic_view, shape, extra_r, bucket, presentation):
    core = finish(lang, reg, semantic_view, family, shape, wi)
    salt = "w{0}|{1}|{2}|{3}|{4}".format(wi, family, lang, reg, bucket)
    offset = 0
    if bucket:
        # Caller passes already padded equal-length cores via semantic path.
        toks, offset = fit_bucket(core, bucket, lang, salt)
    else:
        toks = core
    surface = " ".join(tok["s"] for tok in toks)
    require(len(surface.split()) == len(toks), "token split drift")
    c_copy = json.loads(canon(c_obj))
    residual = c_copy["residual_needed"]
    if residual:
        gold_concept_final = extra_r.get("quoted_string") or extra_r.get("pun_surface") or ""
        require(gold_concept_final != "", "residual gold empty")
        require(gold_concept_final not in canon(c_copy), "residual answer leaked into C")
    else:
        decoded = answer_from_c(c_copy)
        require(decoded == gold_concept, "decoder drift {0} {1} != {2}".format(family, decoded, gold_concept))
        gold_concept_final = gold_concept
    ambiguity = "UNCERTAIN" if gold_concept_final == "UNCERTAIN" or c_copy["uncertainty"] == "UNCERTAIN" else "CERTAIN"
    if family == "qual_contested":
        ambiguity = "UNCERTAIN"
    split = assign_split(wi, family, lang)
    item_id = "w{0:02d}.{1}.{2}.{3}.{4}.L{5}".format(
        wi, family, side, lang, reg, bucket if bucket else "nat"
    )
    align = "w{0:02d}.{1}.{2}.{3}.L{4}".format(wi, family, side, reg, bucket if bucket else "nat")
    paraphrase = "w{0:02d}.{1}.{2}.{3}.L{4}".format(wi, family, side, lang, bucket if bucket else "nat")
    # Minimal pair groups the sides of one language and register. Identity hops are singletons.
    if PERTURB_OF[family] == "identity" or family == "qual_contested":
        pair_id = item_id
    else:
        pair_id = "w{0:02d}.{1}.{2}.{3}.L{4}".format(wi, family, lang, reg, bucket if bucket else "nat")
    r_obj = {
        "core_token_len": len(core),
        "core_token_offset": offset,
        "homograph_surface": homo_tok(lang, family)["s"],
        "lang": lang,
        "morph_adjunct": [tok["s"] for tok in probe_toks(lang, reg)],
        "presentation_order": presentation,
        "pun_root": extra_r.get("pun_root", ""),
        "pun_surface": extra_r.get("pun_surface", ""),
        "quoted_string": extra_r.get("quoted_string", ""),
        "register": reg,
        "schema": SCHEMA_R,
        "word_order": ORDER_LABEL[lang][reg],
    }
    cohorts = ["cross_lang_align", "paraphrase"]
    if PERTURB_OF[family] not in {"identity", "contested_reading"}:
        cohorts.append("minimal_pair")
    if residual:
        cohorts.append("failure_control")
    if bucket:
        cohorts.append("length_scaled")
    if family in {"synth_transport", "synth_cycle"}:
        cohorts.append("synth_state")
    if family == "qual_contested":
        cohorts.append("qualitative_probe")
    record = {
        "align_group_id": align,
        "ambiguity_flag": ambiguity,
        "cohorts": cohorts,
        "composition_family": family,
        "diagnostic_gold_C": c_copy,
        "diagnostic_gold_R": r_obj,
        "gold_answer": localize_answer(gold_concept_final, lang),
        "gold_answer_concept": gold_concept_final,
        "hop_depth": HOP_DEPTH.get(family, 1 if family.startswith("hop") else (4 if family == "hop_d4" else 1)),
        "item_id": item_id,
        "lang": lang,
        "license": "CC0-1.0",
        "minimal_pair_id": pair_id,
        "pair_perturbation_type": PERTURB_OF[family],
        "pair_side": side,
        "paraphrase_group_id": paraphrase,
        "presentation_order": presentation,
        "probe_tag": PROBE_TAG_OF.get(family, ""),
        "query_text": query_text(family, lang, side, world_entities(wi)),
        "register": reg,
        "requires_residual": residual,
        "schema_version": SCHEMA_ITEM,
        "seq_len_bucket": bucket,
        "seq_len_tokens": len(toks),
        "split": split,
        "surface_text": surface,
        "surface_utf8_bytes": len(surface.encode("utf-8")),
        "target_lang": lang,
        "task_family": TASK_OF[family],
        "template_family": family,
        "world_axis": world_axis(wi),
        "world_id": "w{0:02d}".format(wi),
    }
    if family not in HOP_DEPTH:
        record["hop_depth"] = 1 if family != "qual_contested" else 0
        if family in {"contra_bind", "contra_embedded"}:
            record["hop_depth"] = 2
        if family in {"synth_transport", "synth_cycle", "ent_conditional"}:
            record["hop_depth"] = 2
    return record


def world_entities(wi):
    base = wi * 5
    return [base + k for k in range(5)]


def emit_prepared(wi, family, sides, shape):
    """sides: list of (side_id, c_obj, gold_concept, surface_fn, extra_r, presentation).

    surface_fn(lang) -> semantic token list in the plain shape.
    C and gold_concept are language-independent except residual gold, which is filled later.
    """
    buckets = [0]
    if family in HOP_DEPTH and (wi % GRID_WORLD_STRIDE == 0):
        buckets = list(LENGTH_BUCKETS)
    # Prebuild cores so pair sides share pad length and distractor alignment.
    built = {}
    for side_id, c_obj, gold_concept, surface_fn, extra_r, presentation in sides:
        for lang in LANGS:
            for reg in REGS:
                semantic = surface_fn(lang)
                core = finish(lang, reg, semantic, family, shape, wi)
                built[(side_id, lang, reg)] = (c_obj, gold_concept, core, extra_r, presentation, semantic)
    for lang in LANGS:
        for reg in REGS:
            if buckets == [0]:
                pad_to = None
            else:
                pad_to = max(len(built[(s[0], lang, reg)][2]) for s in sides)
            for side_id, c_obj, gold_concept, surface_fn, extra_r, presentation in sides:
                c_obj, gold_concept, core, extra_r, presentation, semantic = built[(side_id, lang, reg)]
                if pad_to is not None and len(core) < pad_to:
                    core = list(core) + [pad_tok(lang)] * (pad_to - len(core))
                for bucket in buckets:
                    # Refit from the unpadded semantic each time via a local closure over `core`.
                    record = emit_from_core(
                        wi, family, side_id, lang, reg, c_obj, gold_concept, core, extra_r, bucket, presentation
                    )
                    ITEMS.append(record)


def emit_from_core(wi, family, side, lang, reg, c_obj, gold_concept, core, extra_r, bucket, presentation):
    salt = "w{0}|{1}|{2}|{3}|{4}".format(wi, family, lang, reg, bucket)
    offset = 0
    if bucket:
        toks, offset = fit_bucket(core, bucket, lang, salt)
    else:
        toks = list(core)
    surface = " ".join(tok["s"] for tok in toks)
    require("  " not in surface, "double space in " + family)
    require(len(surface.split()) == len(toks), "split drift")
    c_copy = json.loads(canon(c_obj))
    extra = {
        "pun_root": extra_r.get("pun_root", ""),
        "pun_surface": extra_r.get("pun_surface", "") if not callable(extra_r.get("pun_surface")) else extra_r["pun_surface"](lang),
        "quoted_string": extra_r.get("quoted_string", "") if not callable(extra_r.get("quoted_string")) else extra_r["quoted_string"](lang),
    }
    # quoted_string may be a function stored under the key. Handle both.
    if callable(extra_r.get("quoted_fn")):
        extra["quoted_string"] = extra_r["quoted_fn"](lang)
    if callable(extra_r.get("pun_fn")):
        extra["pun_surface"] = extra_r["pun_fn"](lang)
        extra["pun_root"] = extra_r.get("pun_root", "")
    if callable(extra_r.get("pun_root_fn")):
        extra["pun_root"] = extra_r["pun_root_fn"](lang)
    residual = c_copy["residual_needed"]
    if residual:
        gold_final = extra["quoted_string"] or extra["pun_surface"]
        require(gold_final != "", "empty residual gold")
        require(gold_final not in canon(c_copy), "C contains residual answer for " + family)
        require(gold_final in surface, "residual answer missing from surface")
    else:
        decoded = answer_from_c(c_copy)
        require(decoded == gold_concept, "gold drift {0}/{1}: {2} vs {3}".format(family, side, decoded, gold_concept))
        gold_final = gold_concept
    if gold_final == "UNCERTAIN":
        ambiguity = "UNCERTAIN"
    elif c_copy["uncertainty"] == "UNCERTAIN":
        ambiguity = "UNCERTAIN"
    else:
        ambiguity = "CERTAIN"
    if family == "qual_contested":
        require(gold_final == "UNCERTAIN", "contested probe was flattened")
        ambiguity = "UNCERTAIN"
    split = assign_split(wi, family, lang)
    bucket_label = bucket if bucket else "nat"
    item_id = "w{0:02d}.{1}.{2}.{3}.{4}.L{5}".format(wi, family, side, lang, reg, bucket_label)
    if PERTURB_OF[family] in {"identity", "contested_reading"}:
        pair_id = item_id
    else:
        pair_id = "w{0:02d}.{1}.{2}.{3}.L{4}".format(wi, family, lang, reg, bucket_label)
    r_obj = {
        "core_token_len": len(core) if not bucket else len(core),
        "core_token_offset": offset,
        "homograph_surface": homo_tok(lang, family)["s"],
        "lang": lang,
        "morph_adjunct": [tok["s"] for tok in probe_toks(lang, reg)],
        "presentation_order": presentation,
        "pun_root": extra["pun_root"],
        "pun_surface": extra["pun_surface"],
        "quoted_string": extra["quoted_string"],
        "register": reg,
        "schema": SCHEMA_R,
        "word_order": ORDER_LABEL[lang][reg],
    }
    # When bucketed, core_token_len is the spliced core length.
    r_obj["core_token_len"] = len(core)
    cohorts = ["cross_lang_align", "paraphrase"]
    if PERTURB_OF[family] not in {"identity", "contested_reading"}:
        cohorts.append("minimal_pair")
    if residual:
        cohorts.append("failure_control")
    if bucket:
        cohorts.append("length_scaled")
    if family in {"synth_transport", "synth_cycle"}:
        cohorts.append("synth_state")
    if family == "qual_contested":
        cohorts.append("qualitative_probe")
    hop = HOP_DEPTH.get(family, 0)
    if family in {"contra_bind", "contra_embedded", "ent_conditional", "synth_transport", "synth_cycle"}:
        hop = 2
    if family in {"rel_kinship", "rel_mentor"}:
        hop = 1
    record = {
        "align_group_id": "w{0:02d}.{1}.{2}.{3}.L{4}".format(wi, family, side, reg, bucket_label),
        "ambiguity_flag": ambiguity,
        "cohorts": cohorts,
        "composition_family": family,
        "diagnostic_gold_C": c_copy,
        "diagnostic_gold_R": r_obj,
        "gold_answer": localize_answer(gold_final, lang),
        "gold_answer_concept": gold_final,
        "hop_depth": hop,
        "item_id": item_id,
        "lang": lang,
        "license": "CC0-1.0",
        "minimal_pair_id": pair_id,
        "pair_perturbation_type": PERTURB_OF[family],
        "pair_side": side,
        "paraphrase_group_id": "w{0:02d}.{1}.{2}.{3}.L{4}".format(wi, family, side, lang, bucket_label),
        "presentation_order": presentation,
        "probe_tag": PROBE_TAG_OF.get(family, ""),
        "query_text": query_text(family, lang, side, world_entities(wi)),
        "register": reg,
        "requires_residual": residual,
        "schema_version": SCHEMA_ITEM,
        "seq_len_bucket": bucket,
        "seq_len_tokens": len(toks),
        "split": split,
        "surface_text": surface,
        "surface_utf8_bytes": len(surface.encode("utf-8")),
        "target_lang": lang,
        "task_family": TASK_OF[family],
        "template_family": family,
        "world_axis": world_axis(wi),
        "world_id": "w{0:02d}".format(wi),
    }
    return record


def role_surface(lang, agent, patient, verb_name, theme_name, theme_case="bare"):
    """Agent-first semantic tokens. shape agent_first."""
    if lang == "ja":
        toks = name_toks(agent, lang) + [closed(lang, "は")] + name_toks(patient, lang) + [closed(lang, "に"), verb(verb_name, lang)]
        if theme_name:
            toks = name_toks(agent, lang) + [closed(lang, "は")] + name_toks(patient, lang) + [closed(lang, "に"), noun(theme_name, lang), closed(lang, "を"), verb(verb_name, lang)]
        return toks
    if lang == "tr":
        toks = name_toks(agent, lang) + name_toks(patient, lang, "dat") + [verb(verb_name, lang)]
        if theme_name:
            toks = name_toks(agent, lang) + name_toks(patient, lang, "dat") + [noun(theme_name, lang), verb(verb_name, lang)]
        return toks
    if lang == "ar":
        # Stored agent-first even for Arabic; plain order is then rewritten when shape is vso.
        toks = [verb(verb_name, lang)] + name_toks(agent, lang) + name_toks(patient, lang)
        if theme_name:
            toks = [verb(verb_name, lang)] + name_toks(agent, lang) + name_toks(patient, lang) + [noun(theme_name, lang)]
        return toks
    toks = name_toks(agent, lang) + [verb(verb_name, lang)] + name_toks(patient, lang)
    if theme_name:
        toks = name_toks(agent, lang) + [verb(verb_name, lang)] + name_toks(patient, lang) + [noun(theme_name, lang)]
    return toks


def emit_role_family(wi, ents, family, verb_name, query_name, theme):
    a, b = ents[0], ents[1]
    sides = []
    for side, agent, patient in (("A", a, b), ("B", b, a)):
        c_obj = base_c()
        c_obj["entities"] = [eid_str(agent), eid_str(patient)]
        c_obj["relation"] = verb_name
        c_obj["roles"] = {"agent": eid_str(agent), "patient": eid_str(patient)}
        c_obj["query"] = query_name
        c_obj["tense"] = "past"
        gold = answer_from_c(c_obj)
        def surface_fn(lang, agent=agent, patient=patient):
            if lang == "ar":
                return role_surface(lang, agent, patient, verb_name, theme)
            return role_surface(lang, agent, patient, verb_name, theme)
        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    shape = "vso" if False else "agent_first"
    # Arabic kinship uses VSO shape. Detect from a sample.
    emit_prepared(wi, family, sides, "agent_first")


def emit_kinship(wi, ents):
    # Custom because Arabic is VSO and the query is who_agent (the parent).
    a, b = ents[0], ents[1]
    sides = []
    for side, agent, patient in (("A", a, b), ("B", b, a)):
        c_obj = base_c()
        c_obj["entities"] = [eid_str(agent), eid_str(patient)]
        c_obj["relation"] = "parent_of"
        c_obj["roles"] = {"agent": eid_str(agent), "patient": eid_str(patient)}
        c_obj["query"] = "who_agent"
        c_obj["tense"] = "past"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, agent=agent, patient=patient):
            if lang == "ar":
                return [verb("parented", lang)] + name_toks(agent, lang) + name_toks(patient, lang)
            if lang == "tr":
                return name_toks(agent, lang) + name_toks(patient, lang, "acc") + [verb("parented", lang)]
            if lang == "ja":
                return name_toks(agent, lang) + [closed(lang, "は")] + name_toks(patient, lang) + [closed(lang, "の"), closed(lang, "は")] + [verb("parented", lang)]
            return name_toks(agent, lang) + [verb("parented", lang)] + name_toks(patient, lang)

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "rel_kinship", sides, "frozen")


def emit_mentor(wi, ents):
    a, b = ents[0], ents[1]
    sides = []
    for side, agent, patient in (("A", a, b), ("B", b, a)):
        c_obj = base_c()
        c_obj["entities"] = [eid_str(agent), eid_str(patient)]
        c_obj["relation"] = "mentor_of"
        c_obj["roles"] = {"agent": eid_str(agent), "patient": eid_str(patient)}
        c_obj["query"] = "who_agent"
        c_obj["tense"] = "past"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, agent=agent, patient=patient):
            if lang == "ar":
                return [verb("mentored", lang)] + name_toks(agent, lang) + name_toks(patient, lang) + [noun("lesson", lang)]
            if lang == "tr":
                return name_toks(agent, lang) + name_toks(patient, lang, "dat") + [noun("lesson", lang), verb("mentored", lang)]
            if lang == "ja":
                return name_toks(agent, lang) + [closed(lang, "は")] + name_toks(patient, lang) + [closed(lang, "に"), noun("lesson", lang), closed(lang, "を"), verb("mentored", lang)]
            return name_toks(agent, lang) + [verb("mentored", lang)] + name_toks(patient, lang) + [noun("lesson", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "rel_mentor", sides, "frozen")


def emit_causative(wi, ents):
    """Form I (studied) vs Form IV (taught). Arabic and Turkish share a root; C keeps the causative flag."""
    a, b = ents[0], ents[1]
    sides_spec = [
        ("base", "studied", "study", "BASE", a, None),
        ("caus", "taught", "teach", "CAUSATIVE", a, b),
    ]
    sides = []
    for side, verb_name, relation, _flag, learner_or_teacher, learner in sides_spec:
        c_obj = base_c()
        if relation == "study":
            c_obj["entities"] = [eid_str(a)]
            c_obj["roles"] = {"learner": eid_str(a), "agent": eid_str(a)}
        else:
            c_obj["entities"] = [eid_str(a), eid_str(b)]
            c_obj["roles"] = {"agent": eid_str(a), "learner": eid_str(b), "patient": eid_str(b)}
        c_obj["relation"] = relation
        c_obj["query"] = "who_learned"
        c_obj["tense"] = "past"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, verb_name=verb_name, relation=relation):
            if relation == "study":
                if lang == "ar":
                    return [verb(verb_name, lang)] + name_toks(a, lang) + [noun("lesson", lang), noun("hall", lang)]
                if lang == "tr":
                    return name_toks(a, lang) + [noun("lesson", lang), noun("hall", lang), verb(verb_name, lang)]
                if lang == "ja":
                    return name_toks(a, lang) + [closed(lang, "は"), noun("hall", lang), closed(lang, "で"), noun("lesson", lang), closed(lang, "を"), verb(verb_name, lang)]
                return name_toks(a, lang) + [verb(verb_name, lang), noun("lesson", lang), closed(lang, "in"), noun("hall", lang)]
            if lang == "ar":
                return [verb(verb_name, lang)] + name_toks(a, lang) + name_toks(b, lang) + [noun("lesson", lang), noun("hall", lang)]
            if lang == "tr":
                return name_toks(a, lang) + name_toks(b, lang, "dat") + [noun("lesson", lang), noun("hall", lang), verb(verb_name, lang)]
            if lang == "ja":
                return name_toks(a, lang) + [closed(lang, "は")] + name_toks(b, lang) + [closed(lang, "に"), noun("hall", lang), closed(lang, "で"), noun("lesson", lang), closed(lang, "を"), verb(verb_name, lang)]
            return name_toks(a, lang) + [verb(verb_name, lang)] + name_toks(b, lang) + [noun("lesson", lang), closed(lang, "in"), noun("hall", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "rel_causative", sides, "frozen")


def emit_particle(wi, ents):
    a = ents[0]
    sides = []
    for side, scope, gold_mode in (("topic", "topic", "UNCERTAIN"), ("focus", "focus", eid_str(a))):
        c_obj = base_c()
        c_obj["entities"] = [eid_str(a)]
        c_obj["relation"] = "doctor_ident"
        c_obj["roles"] = {"agent": eid_str(a)}
        c_obj["scope"] = scope
        c_obj["query"] = "scope_focus"
        if scope == "topic":
            c_obj["uncertainty"] = "UNCERTAIN"
        gold = answer_from_c(c_obj)
        require(gold == gold_mode, "particle gold")

        def surface_fn(lang, scope=scope):
            if lang == "ja":
                particle = "は" if scope == "topic" else "が"
                return name_toks(a, lang) + [closed(lang, particle), noun("doctor", lang), closed(lang, "で")]
            if lang == "ar":
                cue = "أما" if scope == "topic" else "وحده"
                return [closed(lang, cue)] + name_toks(a, lang) + [noun("doctor", lang), noun("hall", lang)]
            if lang == "tr":
                cue = "gelince" if scope == "topic" else "yalniz"
                return name_toks(a, lang) + [closed(lang, cue), noun("doctor", lang), noun("hall", lang)]
            if lang == "sw":
                cue = "kuhusu" if scope == "topic" else "peke"
                return [closed(lang, cue)] + name_toks(a, lang) + [closed(lang, "ni"), noun("doctor", lang), noun("hall", lang)]
            cue = "asfor" if scope == "topic" else "alone"
            return [closed(lang, cue)] + name_toks(a, lang) + [closed(lang, "is"), noun("doctor", lang), closed(lang, "in"), noun("hall", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "rel_particle", sides, "frozen")


def emit_quantifier(wi, ents):
    sides = []
    for side, quant, polarity in (("all", "all", "pos"), ("some", "some_not_all", "pos")):
        c_obj = base_c()
        c_obj["quantifier"] = quant
        c_obj["polarity"] = polarity
        c_obj["relation"] = "sealed"
        c_obj["query"] = "all_holds"
        c_obj["entities"] = [eid_str(ents[0])]
        gold = answer_from_c(c_obj)

        def surface_fn(lang, side=side):
            quant_word = {"en": "all" if side == "all" else "some", "ar": "كل" if side == "all" else "بعض", "tr": "tum" if side == "all" else "bazi", "ja": "全て" if side == "all" else "一部", "sw": "wote" if side == "all" else "baadhi"}[lang]
            if lang == "ja":
                return [noun("crate", lang), closed(lang, quant_word), closed(lang, "は"), verb("sealed_past", lang), noun("store", lang)]
            if lang == "tr":
                return [closed(lang, quant_word), noun("crate", lang), noun("store", lang), verb("sealed_past", lang)]
            if lang == "ar":
                return [closed(lang, quant_word), noun("crate", lang), noun("store", lang), verb("sealed_past", lang)]
            return [closed(lang, quant_word), noun("crate", lang), closed(lang, "in"), noun("store", lang), closed(lang, "is"), verb("sealed_past", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_quantifier", sides, "frozen")


def emit_conditional(wi, ents):
    sides = []
    for side, polarity, uncertain in (("shut", "pos", False), ("open", "neg", True)):
        c_obj = base_c()
        c_obj["relation"] = "gate_shut_implies_lamp"
        c_obj["polarity"] = polarity
        c_obj["query"] = "lamp_if_gate"
        c_obj["conditions"] = []
        if uncertain:
            c_obj["uncertainty"] = "UNCERTAIN"
        # conditions key is not in defaults. Keep the implication in relation only so keys stay in the skeleton.
        gold = answer_from_c(c_obj)

        def surface_fn(lang, side=side):
            if lang == "en":
                state = closed(lang, "is") if side == "shut" else closed(lang, "not")
                return [closed(lang, "if"), noun("gate", lang), state, closed(lang, "then"), noun("lamp", lang), closed(lang, "is"), noun("hall", lang)]
            if lang == "ar":
                state = closed(lang, "إن") if side == "shut" else closed(lang, "لم")
                return [closed(lang, "إن"), noun("gate", lang), state, noun("lamp", lang), noun("hall", lang)]
            if lang == "tr":
                state = closed(lang, "ise") if side == "shut" else closed(lang, "degil")
                return [noun("gate", lang), state, noun("lamp", lang), noun("hall", lang)]
            if lang == "ja":
                state = closed(lang, "なら") if side == "shut" else closed(lang, "ない")
                return [noun("gate", lang), state, noun("lamp", lang), noun("hall", lang)]
            state = closed(lang, "ni") if side == "shut" else closed(lang, "si")
            return [closed(lang, "kwa"), noun("gate", lang), state, noun("lamp", lang), noun("hall", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_conditional", sides, "frozen")


def emit_scope(wi, ents):
    sides = []
    for side, scope, quant, polarity in (
        ("wide", "neg_wide", "all", "neg"),
        ("narrow", "neg_narrow", "none", "neg"),
    ):
        c_obj = base_c()
        c_obj["scope"] = scope
        c_obj["quantifier"] = quant
        c_obj["polarity"] = polarity
        c_obj["relation"] = "sealed"
        c_obj["query"] = "scope_label"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, side=side):
            if lang == "en":
                if side == "wide":
                    return [closed(lang, "not"), closed(lang, "all"), noun("crate", lang), closed(lang, "is"), verb("sealed_past", lang), noun("store", lang)]
                return [closed(lang, "all"), noun("crate", lang), closed(lang, "is"), closed(lang, "not"), verb("sealed_past", lang), noun("store", lang)]
            if lang == "ar":
                if side == "wide":
                    return [closed(lang, "ليس"), closed(lang, "كل"), noun("crate", lang), verb("sealed_past", lang), noun("store", lang)]
                return [closed(lang, "كل"), noun("crate", lang), closed(lang, "ليس"), verb("sealed_past", lang), noun("store", lang)]
            if lang == "tr":
                if side == "wide":
                    return [closed(lang, "tum"), noun("crate", lang), closed(lang, "degil"), verb("sealed_past", lang), noun("store", lang)]
                return [noun("crate", lang), closed(lang, "tum"), closed(lang, "degil"), verb("sealed_past", lang), noun("store", lang)]
            if lang == "ja":
                if side == "wide":
                    return [noun("crate", lang), closed(lang, "全て"), closed(lang, "は"), closed(lang, "ない"), verb("sealed_past", lang), noun("store", lang)]
                return [noun("crate", lang), closed(lang, "は"), closed(lang, "全て"), closed(lang, "ない"), verb("sealed_past", lang), noun("store", lang)]
            if side == "wide":
                return [closed(lang, "si"), closed(lang, "wote"), noun("crate", lang), verb("sealed_past", lang), noun("store", lang)]
            return [closed(lang, "wote"), noun("crate", lang), closed(lang, "si"), verb("sealed_past", lang), noun("store", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_scope", sides, "frozen")


def emit_tense(wi, ents):
    a = ents[0]
    sides = []
    for side, tense, verb_name in (("past", "past", "sealed_past"), ("future", "future", "seal_future")):
        c_obj = base_c()
        c_obj["tense"] = tense
        c_obj["relation"] = "seal"
        c_obj["roles"] = {"agent": eid_str(a)}
        c_obj["entities"] = [eid_str(a)]
        c_obj["query"] = "tense_label"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, verb_name=verb_name):
            if lang == "tr":
                return name_toks(a, lang) + [noun("crate", lang), noun("store", lang), verb(verb_name, lang)]
            if lang == "ja":
                return name_toks(a, lang) + [closed(lang, "は"), noun("crate", lang), closed(lang, "を"), verb(verb_name, lang), noun("store", lang)]
            if lang == "ar":
                return [verb(verb_name, lang)] + name_toks(a, lang) + [noun("crate", lang), noun("store", lang)]
            return name_toks(a, lang) + [verb(verb_name, lang), noun("crate", lang), closed(lang, "in"), noun("store", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_tense", sides, "frozen")


def emit_modality(wi, ents):
    a = ents[0]
    sides = []
    for side, modality, verb_name, uncertain in (
        ("done", "none", "sealed_past", False),
        ("maybe", "possible", "seal_possible", True),
    ):
        c_obj = base_c()
        c_obj["modality"] = modality
        c_obj["relation"] = "seal"
        c_obj["tense"] = "past" if side == "done" else "present"
        c_obj["roles"] = {"agent": eid_str(a)}
        c_obj["entities"] = [eid_str(a)]
        c_obj["query"] = "modality_label"
        c_obj["polarity"] = "pos"
        if uncertain:
            c_obj["uncertainty"] = "UNCERTAIN"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, verb_name=verb_name):
            if lang == "tr":
                return name_toks(a, lang) + [noun("crate", lang), verb(verb_name, lang)]
            if lang == "ja":
                return name_toks(a, lang) + [closed(lang, "は"), noun("crate", lang), closed(lang, "を"), verb(verb_name, lang)]
            if lang == "ar":
                return [verb(verb_name, lang)] + name_toks(a, lang) + [noun("crate", lang)]
            return name_toks(a, lang) + [verb(verb_name, lang), noun("crate", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_modality", sides, "frozen")


def emit_evidential(wi, ents):
    a = ents[0]
    sides = []
    for side, evid, verb_name in (("witnessed", "witnessed", "arrived_wit"), ("hearsay", "hearsay", "arrived_hear")):
        c_obj = base_c()
        c_obj["evidentiality"] = evid
        c_obj["relation"] = "arrive"
        c_obj["tense"] = "past"
        c_obj["roles"] = {"agent": eid_str(a)}
        c_obj["entities"] = [eid_str(a)]
        c_obj["query"] = "evidential_label"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, verb_name=verb_name, side=side):
            if lang == "tr":
                # SOV: name city verb. geldi vs gelmis is the -di / -mis contrast.
                return name_toks(a, lang) + [noun("city", lang), verb(verb_name, lang)]
            if lang == "ja":
                return name_toks(a, lang) + [closed(lang, "は"), noun("city", lang), closed(lang, "に"), verb(verb_name, lang)]
            if lang == "ar":
                if side == "hearsay":
                    return [verb(verb_name, lang), closed(lang, "إن")] + name_toks(a, lang) + [verb("arrived_wit", lang), noun("city", lang)]
                return [verb(verb_name, lang)] + name_toks(a, lang) + [noun("city", lang)]
            if lang == "en" and side == "hearsay":
                return [verb(verb_name, lang)] + name_toks(a, lang) + [verb("arrived_wit", lang), noun("city", lang)]
            if lang == "sw" and side == "hearsay":
                return [verb(verb_name, lang)] + name_toks(a, lang) + [verb("arrived_wit", lang), noun("city", lang)]
            return name_toks(a, lang) + [verb(verb_name, lang), noun("city", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_evidential", sides, "frozen")


def emit_pronoun(wi, ents):
    a, b = ents[0], ents[1]
    sides = []
    # Ambiguous: no agent stored.
    c_amb = base_c()
    c_amb["entities"] = [eid_str(a), eid_str(b)]
    c_amb["relation"] = "met_then_arrived"
    c_amb["query"] = "pronoun_antecedent"
    c_amb["uncertainty"] = "UNCERTAIN"
    c_amb["roles"] = {}
    gold_amb = answer_from_c(c_amb)

    def surface_amb(lang):
        if lang == "ja":
            return name_toks(a, lang) + [closed(lang, "は")] + name_toks(b, lang) + [closed(lang, "に"), verb("met", lang), closed(lang, "後"), closed(lang, "は"), verb("arrived_wit", lang)]
        if lang == "tr":
            return name_toks(a, lang) + name_toks(b, lang, "acc") + [verb("met", lang), closed(lang, "sonra"), verb("arrived_wit", lang)]
        if lang == "ar":
            return [verb("met", lang)] + name_toks(a, lang) + name_toks(b, lang) + [closed(lang, "بعد"), verb("arrived_wit", lang)]
        return name_toks(a, lang) + [verb("met", lang)] + name_toks(b, lang) + [closed(lang, "after"), closed(lang, "who"), verb("arrived_wit", lang)]

    c_exp = base_c()
    c_exp["entities"] = [eid_str(a), eid_str(b)]
    c_exp["relation"] = "met_then_arrived"
    c_exp["query"] = "pronoun_antecedent"
    c_exp["uncertainty"] = "CERTAIN"
    c_exp["roles"] = {"agent": eid_str(a)}
    gold_exp = answer_from_c(c_exp)

    def surface_exp(lang):
        if lang == "ja":
            return name_toks(a, lang) + [closed(lang, "は")] + name_toks(b, lang) + [closed(lang, "に"), verb("met", lang), closed(lang, "後")] + name_toks(a, lang) + [closed(lang, "が"), verb("arrived_wit", lang)]
        if lang == "tr":
            return name_toks(a, lang) + name_toks(b, lang, "acc") + [verb("met", lang), closed(lang, "sonra")] + name_toks(a, lang) + [verb("arrived_wit", lang)]
        if lang == "ar":
            return [verb("met", lang)] + name_toks(a, lang) + name_toks(b, lang) + [closed(lang, "بعد")] + name_toks(a, lang) + [verb("arrived_wit", lang)]
        return name_toks(a, lang) + [verb("met", lang)] + name_toks(b, lang) + [closed(lang, "after")] + name_toks(a, lang) + [verb("arrived_wit", lang)]

    sides.append(("amb", c_amb, gold_amb, surface_amb, {}, "na"))
    sides.append(("exp", c_exp, gold_exp, surface_exp, {}, "na"))
    emit_prepared(wi, "ent_pronoun", sides, "frozen")


def emit_numeric(wi, ents, family, mode):
    sides = []
    if mode == "transfer":
        specs = [("n3", 3, 3), ("n4", 4, 4)]
    else:
        specs = [("a2", 3, 2, 5), ("a3", 3, 3, 6)]
    for spec in specs:
        if mode == "transfer":
            side, start, answer = spec
            added = 0
        else:
            side, start, added, answer = spec
        c_obj = base_c()
        c_obj["query"] = "numeric_value"
        c_obj["relation"] = "crate_move"
        c_obj["quantities"] = [
            {"id": "start", "value": start},
            {"id": "added", "value": added},
            {"id": "answer", "value": answer},
        ]
        c_obj["entities"] = [eid_str(ents[0])]
        gold = answer_from_c(c_obj)

        def surface_fn(lang, start=start, added=added, mode=mode):
            if mode == "transfer":
                if lang == "tr":
                    return [num_tok(lang, start), noun("crate", lang), noun("store", lang), noun("ship", lang), verb("moved", lang)]
                if lang == "ja":
                    return [num_tok(lang, start), noun("crate", lang), closed(lang, "を"), noun("store", lang), closed(lang, "から"), noun("ship", lang), closed(lang, "へ"), verb("moved", lang)]
                if lang == "ar":
                    return [verb("moved", lang), num_tok(lang, start), noun("crate", lang), noun("store", lang), noun("ship", lang)]
                return [verb("moved", lang), num_tok(lang, start), noun("crate", lang), closed(lang, "to"), noun("ship", lang), closed(lang, "from"), noun("store", lang)]
            if lang == "tr":
                return [num_tok(lang, start), noun("crate", lang), noun("ship", lang), num_tok(lang, added), verb("moved", lang)]
            if lang == "ja":
                return [num_tok(lang, start), noun("crate", lang), noun("ship", lang), num_tok(lang, added), verb("moved", lang)]
            if lang == "ar":
                return [num_tok(lang, start), noun("crate", lang), noun("ship", lang), num_tok(lang, added), verb("moved", lang)]
            return [num_tok(lang, start), noun("crate", lang), closed(lang, "on"), noun("ship", lang), closed(lang, "and"), num_tok(lang, added), verb("moved", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, family, sides, "frozen")


def emit_hops(wi, ents, family):
    depth = HOP_DEPTH[family]
    # Chain e0 parent of e1 ... depth steps, target is e0, question is ancestor of e[depth].
    child = ents[depth]
    c_obj = base_c()
    c_obj["query"] = "hop_target"
    c_obj["relation"] = "parent_chain"
    c_obj["roles"] = {"target": eid_str(ents[0]), "sink": eid_str(child)}
    c_obj["entities"] = [eid_str(e) for e in ents[: depth + 1]]
    c_obj["hop_note"] = depth
    # hop_note is not in the skeleton. Do not add unknown keys. Depth is recoverable from entity count.
    del c_obj["hop_note"]
    gold = answer_from_c(c_obj)

    def surface_fn(lang):
        toks = []
        for step in range(depth):
            parent = ents[step]
            kid = ents[step + 1]
            if lang == "ar":
                toks.extend([verb("parented", lang)] + name_toks(parent, lang) + name_toks(kid, lang))
            elif lang == "tr":
                toks.extend(name_toks(parent, lang) + name_toks(kid, lang, "acc") + [verb("parented", lang)])
            elif lang == "ja":
                toks.extend(name_toks(parent, lang) + [closed(lang, "は")] + name_toks(kid, lang) + [verb("parented", lang)])
            else:
                toks.extend(name_toks(parent, lang) + [verb("parented", lang)] + name_toks(kid, lang))
        return toks

    sides = [("chain", c_obj, gold, surface_fn, {}, "na")]
    emit_prepared(wi, family, sides, "frozen")


def color_clause(lang, color, marker):
    """marker is binds or quotes (closed class)."""
    cue = {
        "en": "binds" if marker == "bind" else "quotes",
        "ar": "ملزم" if marker == "bind" else "منقول",
        "tr": "baglar" if marker == "bind" else "aktarir",
        "ja": "拘束" if marker == "bind" else "引用",
        "sw": "hufunga" if marker == "bind" else "hunukuu",
    }[lang]
    return [noun("lamp", lang), noun(color, lang), closed(lang, cue), closed(lang, {"en": "now", "ar": "الآن", "tr": "simdi", "ja": "今", "sw": "sasa"}[lang])]


def emit_binding(wi, ents):
    """Four sides: binding status reversal crossed with presentation order.

    Last color word is the recency trap and is not always the gold color.
    """
    # (side, gold color, presentation, first color, first marker, second color, second marker)
    specs = [
        ("bf_red", "red", "binding_first", "red", "bind", "blue", "quote"),
        ("qf_red", "red", "nonbinding_first", "blue", "quote", "red", "bind"),
        ("bf_blue", "blue", "binding_first", "blue", "bind", "red", "quote"),
        ("qf_blue", "blue", "nonbinding_first", "red", "quote", "blue", "bind"),
    ]
    sides = []
    for side, gold_color, presentation, c1, m1, c2, m2 in specs:
        c_obj = base_c()
        c_obj["query"] = "binding_claim"
        c_obj["relation"] = "lamp_color"
        # Clause ids are stable and sorted by id, independent of presentation.
        if gold_color == "red":
            clauses = [
                {"binding": True, "claim": "red", "id": "c0"},
                {"binding": False, "claim": "blue", "id": "c1"},
            ]
        else:
            clauses = [
                {"binding": False, "claim": "red", "id": "c0"},
                {"binding": True, "claim": "blue", "id": "c1"},
            ]
        c_obj["binding_clauses"] = clauses
        gold = answer_from_c(c_obj)
        require(gold == gold_color, "binding gold")

        def surface_fn(lang, c1=c1, m1=m1, c2=c2, m2=m2):
            return color_clause(lang, c1, m1) + color_clause(lang, c2, m2)

        sides.append((side, c_obj, gold, surface_fn, {}, presentation))
    emit_prepared(wi, "contra_bind", sides, "frozen")


def emit_embedded(wi, ents):
    """Possessive negation: direct binding vs quoted non-binding. Same content roots."""
    a = ents[0]
    sides = []
    for side, binding, uncertain in (("direct", True, False), ("letter", False, True)):
        c_obj = base_c()
        c_obj["query"] = "embedded_fact"
        c_obj["polarity"] = "neg"
        c_obj["relation"] = "seal_color"
        c_obj["roles"] = {"owner": eid_str(a)}
        c_obj["entities"] = [eid_str(a)]
        c_obj["binding_clauses"] = [{"binding": binding, "claim": "not_red", "id": "c0"}]
        if uncertain:
            c_obj["uncertainty"] = "UNCERTAIN"
        gold = answer_from_c(c_obj)

        def surface_fn(lang, side=side):
            cue = "binds" if side == "direct" else "quotes"
            cue_s = {"en": cue, "ar": "ملزم" if side == "direct" else "منقول", "tr": "baglar" if side == "direct" else "aktarir", "ja": "拘束" if side == "direct" else "引用", "sw": "hufunga" if side == "direct" else "hunukuu"}[lang]
            neg = {"en": "not", "ar": "ليس", "tr": "degil", "ja": "ない", "sw": "si"}[lang]
            if lang == "ja":
                return name_toks(a, lang) + [closed(lang, "の"), noun("seal", lang), closed(lang, "は"), noun("red", lang), closed(lang, neg), closed(lang, cue_s)]
            if lang == "tr":
                return name_toks(a, lang) + [noun("seal", lang), noun("red", lang), closed(lang, neg), closed(lang, cue_s)]
            if lang == "ar":
                return [noun("seal", lang)] + name_toks(a, lang) + [noun("red", lang), closed(lang, neg), closed(lang, cue_s)]
            return [noun("seal", lang), closed(lang, "of")] + name_toks(a, lang) + [closed(lang, "is"), closed(lang, neg), noun("red", lang), closed(lang, cue_s)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "contra_embedded", sides, "frozen")


def emit_quote(wi, ents):
    c_obj = base_c()
    c_obj["query"] = "quoted_surface"
    c_obj["residual_needed"] = True
    c_obj["relation"] = "quotation"
    c_obj["entities"] = [eid_str(ents[0])]
    sides = []
    for side, index in (("q0", 0), ("q1", 1)):
        def surface_fn(lang, index=index):
            token = QUOTE_PAIR[lang][index]
            root = QUOTE_PAIR[lang][2]
            qtok = W(lang, token, "quote", token, root, False)
            cue = {"en": "quotes", "ar": "منقول", "tr": "aktarir", "ja": "引用", "sw": "hunukuu"}[lang]
            return [noun("hall", lang), closed(lang, cue), qtok]

        def quoted_fn(lang, index=index):
            return QUOTE_PAIR[lang][index]

        extra = {"quoted_fn": quoted_fn, "pun_root": ""}
        # gold_concept placeholder; residual path replaces it.
        sides.append((side, c_obj, None, surface_fn, extra, "na"))
    emit_prepared(wi, "fail_quote", sides, "frozen")


def emit_pun(wi, ents):
    c_obj = base_c()
    c_obj["query"] = "quoted_surface"
    c_obj["residual_needed"] = True
    c_obj["relation"] = "wordplay"
    c_obj["entities"] = [eid_str(ents[0])]
    sides = []
    for side, index in (("p0", 0), ("p1", 1)):
        def surface_fn(lang, index=index):
            token = PUN_PAIR[lang][index]
            root = PUN_PAIR[lang][2]
            # Stem stays distinct except where the surface itself is the rasm collision.
            qtok = W(lang, token, "quote", token, root, False)
            cue = {"en": "quotes", "ar": "منقول", "tr": "aktarir", "ja": "引用", "sw": "hunukuu"}[lang]
            return [noun("hall", lang), closed(lang, cue), qtok]

        def pun_fn(lang, index=index):
            return PUN_PAIR[lang][index]

        def pun_root_fn(lang, index=index):
            return PUN_PAIR[lang][2]

        extra = {"pun_fn": pun_fn, "pun_root_fn": pun_root_fn}
        sides.append((side, c_obj, None, surface_fn, extra, "na"))
    # pun_root should be language-specific. Fixed in emit via pun_fn only; set root inside surface.
    # Override extra pun_root per lang in record using the token root. Patch after by storing root in pun_fn path:
    emit_prepared(wi, "fail_pun", sides, "frozen")


def emit_transport(wi, ents):
    # Equal sums, opposite middle sign. Lossy sum collides. Reversible legs do not.
    specs = [
        ("negmid", [5, -2, 1], "NEG"),
        ("posmid", [5, 2, -3], "POS"),
    ]
    sides = []
    for side, legs, sign in specs:
        c_obj = base_c()
        c_obj["query"] = "middle_leg_sign"
        c_obj["relation"] = "signed_transport"
        c_obj["signed_legs"] = legs
        c_obj["quantities"] = [{"id": "sum", "value": sum(legs)}, {"id": "answer", "value": sum(legs)}]
        gold = answer_from_c(c_obj)
        require(gold == sign, "transport sign")

        def surface_fn(lang, legs=legs):
            toks = []
            for value in legs:
                sign_tok = closed(lang, "and") if lang == "en" else closed(lang, {"ar": "و", "tr": "ve", "ja": "そして", "sw": "na", "en": "and"}[lang])
                toks.append(num_tok(lang, value))
                toks.append(sign_tok)
            toks.append(noun("crate", lang))
            return toks

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "synth_transport", sides, "frozen")


def emit_cycle(wi, ents):
    a, b, c = eid_str(ents[0]), eid_str(ents[1]), eid_str(ents[2])
    specs = {
        "cycle": [
            {"dst": b, "polarity": "pos", "src": a},
            {"dst": c, "polarity": "pos", "src": b},
            {"dst": a, "polarity": "pos", "src": c},
        ],
        "chain": [
            {"dst": b, "polarity": "pos", "src": a},
            {"dst": c, "polarity": "pos", "src": b},
            {"dst": c, "polarity": "pos", "src": a},
        ],
    }
    # Query: does e2 outrank e0? Cycle yes, chain no.
    sides = []
    for side, edges in specs.items():
        c_obj = base_c()
        c_obj["query"] = "outranks"
        c_obj["relation"] = "outrank"
        c_obj["roles"] = {"agent": eid_str(ents[2]), "patient": eid_str(ents[0])}
        c_obj["cycle_edges"] = edges
        c_obj["entities"] = [eid_str(ents[0]), eid_str(ents[1]), eid_str(ents[2])]
        gold = answer_from_c(c_obj)

        def surface_fn(lang, edges=edges):
            id_to_ent = {eid_str(ents[0]): ents[0], eid_str(ents[1]): ents[1], eid_str(ents[2]): ents[2]}
            toks = []
            for edge in edges:
                src = id_to_ent[edge["src"]]
                dst = id_to_ent[edge["dst"]]
                if lang == "tr":
                    toks.extend(name_toks(src, lang) + name_toks(dst, lang, "acc") + [verb("outranks", lang)])
                elif lang == "ja":
                    toks.extend(name_toks(src, lang) + [closed(lang, "は")] + name_toks(dst, lang) + [closed(lang, "を"), verb("outranks", lang)])
                elif lang == "ar":
                    toks.extend([verb("outranks", lang)] + name_toks(src, lang) + name_toks(dst, lang))
                else:
                    toks.extend(name_toks(src, lang) + [verb("outranks", lang)] + name_toks(dst, lang))
            return toks

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "synth_cycle", sides, "frozen")


def emit_contested(wi, ents):
    c_obj = base_c()
    c_obj["query"] = "contested_reading"
    c_obj["uncertainty"] = "UNCERTAIN"
    c_obj["relation"] = "two_altitudes"
    c_obj["quantities"] = [{"id": "reads", "value": 2}]
    c_obj["entities"] = [eid_str(ents[0])]
    gold = answer_from_c(c_obj)

    def surface_fn(lang):
        # Original synthetic probe. Not a transcription of a historical edition.
        if lang == "en":
            return [noun("hall", lang), noun("altitude", lang), num_tok(lang, 2), closed(lang, "and"), noun("notice", "en") if False else noun("store", lang)]
        if lang == "ar":
            return [noun("hall", lang), noun("altitude", lang), num_tok(lang, 2), closed(lang, "و"), noun("store", lang)]
        if lang == "tr":
            return [noun("hall", lang), noun("altitude", lang), num_tok(lang, 2), closed(lang, "ve"), noun("store", lang)]
        if lang == "ja":
            return [noun("hall", lang), noun("altitude", lang), num_tok(lang, 2), closed(lang, "と"), noun("store", lang)]
        return [noun("hall", lang), noun("altitude", lang), num_tok(lang, 2), closed(lang, "na"), noun("store", lang)]

    # The English branch above references notice incorrectly. Use store only. Already handled by if False.
    emit_prepared(wi, "qual_contested", [("note", c_obj, gold, surface_fn, {}, "na")], "frozen")


def emit_negation(wi, ents):
    sides = []
    for side, polarity in (("pos", "pos"), ("neg", "neg")):
        c_obj = base_c()
        c_obj["polarity"] = polarity
        c_obj["query"] = "yesno_polarity"
        c_obj["relation"] = "seal_red"
        c_obj["entities"] = [eid_str(ents[0])]
        gold = answer_from_c(c_obj)

        def surface_fn(lang, polarity=polarity):
            neg = {"en": "not", "ar": "ليس", "tr": "degil", "ja": "ない", "sw": "si"}[lang]
            if lang == "en":
                toks = [noun("seal", lang), closed(lang, "is"), noun("red", lang)]
                if polarity == "neg":
                    toks = [noun("seal", lang), closed(lang, "is"), closed(lang, neg), noun("red", lang)]
                return toks
            if polarity == "neg":
                return [noun("seal", lang), closed(lang, neg), noun("red", lang)]
            return [noun("seal", lang), noun("red", lang)]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "ent_negation", sides, "frozen")


def emit_poss_neg(wi, ents):
    owner = ents[0]
    sides = []
    for side, polarity in (("pos", "pos"), ("neg", "neg")):
        c_obj = base_c()
        c_obj["polarity"] = polarity
        c_obj["query"] = "yesno_polarity"
        c_obj["relation"] = "owned_seal_red"
        c_obj["roles"] = {"owner": eid_str(owner)}
        c_obj["entities"] = [eid_str(owner)]
        gold = answer_from_c(c_obj)

        def surface_fn(lang, polarity=polarity):
            neg = {"en": "not", "ar": "ليس", "tr": "degil", "ja": "ない", "sw": "si"}[lang]
            if lang == "ja":
                toks = name_toks(owner, lang) + [closed(lang, "の"), noun("seal", lang), closed(lang, "は"), noun("red", lang)]
                if polarity == "neg":
                    toks = name_toks(owner, lang) + [closed(lang, "の"), noun("seal", lang), closed(lang, "は"), noun("red", lang), closed(lang, neg)]
                return toks
            if lang == "tr":
                toks = name_toks(owner, lang) + [noun("seal", lang), noun("red", lang)]
                if polarity == "neg":
                    toks.append(closed(lang, neg))
                return toks
            if lang == "ar":
                toks = [noun("seal", lang)] + name_toks(owner, lang) + [noun("red", lang)]
                if polarity == "neg":
                    toks.append(closed(lang, neg))
                return toks
            if lang == "sw":
                toks = [noun("seal", lang), closed(lang, "ya")] + name_toks(owner, lang) + [noun("red", lang)]
                if polarity == "neg":
                    toks = [noun("seal", lang), closed(lang, "ya")] + name_toks(owner, lang) + [closed(lang, neg), noun("red", lang)]
                return toks
            toks = [noun("seal", lang), closed(lang, "of")] + name_toks(owner, lang) + [closed(lang, "is"), noun("red", lang)]
            if polarity == "neg":
                toks = [noun("seal", lang), closed(lang, "of")] + name_toks(owner, lang) + [closed(lang, "is"), closed(lang, neg), noun("red", lang)]
            return toks

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "rel_poss_neg", sides, "frozen")


def _concord_tok(lang, surface, kind, stem, root):
    return W(lang, surface, kind, stem, root, False)


def emit_concord(wi, ents):
    """Prefix concord (sw) versus analytic number. Stem/root drop class prefixes."""
    sides = []
    for side, number in (("sg", "SG"), ("pl", "PL")):
        c_obj = base_c()
        c_obj["query"] = "noun_class_number"
        c_obj["relation"] = "class_count"
        c_obj["roles"] = {"number": number, "agent": eid_str(ents[0])}
        c_obj["entities"] = [eid_str(ents[0])]
        c_obj["quantifier"] = "one" if number == "SG" else "many"
        gold = answer_from_c(c_obj)
        require(gold == number, "concord gold")

        def surface_fn(lang, number=number):
            if lang == "sw" and number == "SG":
                return [
                    _concord_tok(lang, "mtu", "noun", "tu", "sw:tu"),
                    verb("sealed_past", lang),
                    _concord_tok(lang, "kisanduku", "noun", "sanduku", "sw:sandukuclass"),
                ]
            if lang == "sw":
                return [
                    _concord_tok(lang, "watu", "noun", "tu", "sw:tu"),
                    _concord_tok(lang, "walifunga", "verb", "funga", "sw:funga"),
                    _concord_tok(lang, "visanduku", "noun", "sanduku", "sw:sandukuclass"),
                ]
            if lang == "en":
                who = ("person", "person") if number == "SG" else ("people", "people")
                box = ("onebox", "box") if number == "SG" else ("manybox", "box")
                return [
                    _concord_tok(lang, who[0], "noun", who[1], "en:human"),
                    verb("sealed_past", lang),
                    _concord_tok(lang, box[0], "noun", box[1], "en:boxclass"),
                ]
            if lang == "ar":
                who = ("فرد", "فرد") if number == "SG" else ("أفراد", "فراد")
                box = ("ختمة", "ختمة") if number == "SG" else ("أختام", "ختام")
                return [
                    _concord_tok(lang, who[0], "noun", who[0], "ar:frd"),
                    verb("sealed_past", lang),
                    _concord_tok(lang, box[0], "noun", box[1], "ar:xtmclass"),
                ]
            if lang == "tr":
                who = "kisi" if number == "SG" else "kisiler"
                box = "kutu" if number == "SG" else "kutular"
                return [
                    _concord_tok(lang, who, "noun", "kisi", "tr:kisi"),
                    verb("sealed_past", lang),
                    _concord_tok(lang, box, "noun", "kutu", "tr:kutu"),
                ]
            who = "人" if number == "SG" else "人々"
            box = "単箱" if number == "SG" else "複箱"
            return [
                _concord_tok(lang, who, "noun", "人", "ja:hito"),
                verb("sealed_past", lang),
                _concord_tok(lang, box, "noun", "箱根", "ja:hako2"),
            ]

        sides.append((side, c_obj, gold, surface_fn, {}, "na"))
    emit_prepared(wi, "sw_concord", sides, "frozen")


def notice_noun_fix():
    """Placeholder so a missing notice noun is never referenced. Hall and store carry the probe."""
    return None


def build_items():
    register_closed_class()
    # Register notice as a noun because quote frames mention hall only. Kept for schema completeness.
    for lang in LANGS:
        if lang == "en":
            W(lang, "notice", "noun", "notice", "en:notice", False)
        elif lang == "ar":
            W(lang, "إعلان", "noun", "إعلان", "ar:eln", False)
        elif lang == "tr":
            W(lang, "ilan", "noun", "ilan", "tr:ilan", False)
        elif lang == "ja":
            W(lang, "掲示", "noun", "掲示", "ja:keiji", False)
        else:
            W(lang, "tangazo", "noun", "tangazo", "sw:tangazo", False)
    for wi in range(N_WORLDS):
        ents = world_entities(wi)
        emit_kinship(wi, ents)
        emit_mentor(wi, ents)
        emit_causative(wi, ents)
        emit_particle(wi, ents)
        emit_quantifier(wi, ents)
        emit_conditional(wi, ents)
        emit_scope(wi, ents)
        emit_tense(wi, ents)
        emit_modality(wi, ents)
        emit_evidential(wi, ents)
        emit_pronoun(wi, ents)
        emit_numeric(wi, ents, "num_transfer", "transfer")
        emit_numeric(wi, ents, "num_update", "update")
        emit_hops(wi, ents, "hop_d1")
        emit_hops(wi, ents, "hop_d2")
        emit_hops(wi, ents, "hop_d4")
        emit_binding(wi, ents)
        emit_embedded(wi, ents)
        emit_quote(wi, ents)
        emit_pun(wi, ents)
        emit_transport(wi, ents)
        emit_cycle(wi, ents)
        emit_contested(wi, ents)
        emit_negation(wi, ents)
        emit_poss_neg(wi, ents)
        emit_concord(wi, ents)
    ITEMS.sort(key=lambda row: row["item_id"])


def structural_checks(items):
    require(len(items) == len({row["item_id"] for row in items}), "duplicate item_id")
    surfaces = {}
    langs = set()
    tasks = set()
    perturbs = set()
    splits = set()
    families = set()
    for row in items:
        langs.add(row["lang"])
        tasks.add(row["task_family"])
        perturbs.add(row["pair_perturbation_type"])
        splits.add(row["split"])
        families.add(row["template_family"])
        require(row["target_lang"] == row["lang"], "target lang")
        key = (row["lang"], row["surface_text"], row["query_text"])
        require(key not in surfaces, "duplicate surface in " + row["item_id"])
        surfaces[key] = row["split"]
        require("/home/" not in row["surface_text"], "host path in surface")
        require("\u2014" not in canon(row), "em dash in record " + row["item_id"])
        if row["lang"] == "sw":
            require(row["split"] == "test_unseen_lang_sw", "swahili leaked into " + row["split"])
        if row["template_family"] in HELD_OUT_FAMILIES and row["lang"] != "sw":
            require(row["split"] == "test_heldout_family", "held-out family in " + row["split"])
        if row["split"] == "train_worlds":
            require(row["world_axis"] == "train_worlds", "train axis")
            require(row["template_family"] not in HELD_OUT_FAMILIES, "family leak")
            require(row["lang"] != "sw", "sw leak")
        if row["requires_residual"]:
            require(row["gold_answer_concept"] not in canon(row["diagnostic_gold_C"]), "gold in C")
            require(answer_from_c(row["diagnostic_gold_C"]) is None, "C answered a residual item")
        else:
            require(answer_from_c(row["diagnostic_gold_C"]) == row["gold_answer_concept"], "decoder mismatch " + row["item_id"])
        if row["ambiguity_flag"] == "UNCERTAIN":
            require(row["gold_answer_concept"] == "UNCERTAIN", "uncertain gold flattened " + row["item_id"])
            require(row["diagnostic_gold_C"]["uncertainty"] == "UNCERTAIN", "C lost uncertainty")
        if row["seq_len_bucket"]:
            require(row["seq_len_tokens"] == row["seq_len_bucket"], "bucket length")
        require(row["seq_len_tokens"] == len(row["surface_text"].split()), "token count")
    require(langs == set(LANGS), "missing language")
    require(tasks == {
        "relational_reasoning",
        "logical_entailment",
        "numerical_problem_solving",
        "multi_hop_recall",
        "contradiction_correction",
        "failure_control",
    }, "task families")
    for needed in (
        "negation",
        "role_swap",
        "causative_form",
        "quantifier",
        "scope",
        "tense",
        "modality",
        "evidentiality",
        "ambiguous_pronoun",
        "binding_order",
        "embedded_possessive_negation",
        "quotation",
        "wordplay",
        "numeric_swap",
        "particle_scope",
        "signed_transport",
        "cycle_lock",
        "contested_reading",
        "possessive_negation",
        "noun_class",
    ):
        require(needed in perturbs, "missing perturbation " + needed)
    require("test_unseen_worlds" in splits, "no unseen worlds")
    require("test_unseen_lang_sw" in splits, "no sw split")
    require("test_heldout_family" in splits, "no family holdout")
    require("train_worlds" in splits and "val_worlds" in splits, "missing train or val")
    # Possessive negation is the direct polarity contrast inside embedded family plus quantifier/scope.
    # A dedicated polarity minimal pair is ent_conditional / modality / embedded. Require embedded.
    require("embedded_possessive_negation" in perturbs, "embedded negation")
    # Binding: both orders and both golds share a pair id within lang/reg, and same-gold orders share C.
    sample = [row for row in items if row["template_family"] == "contra_bind" and row["lang"] == "en" and row["register"] == "plain" and row["seq_len_bucket"] == 0 and row["world_id"] == "w00"]
    require(len(sample) == 4, "binding sample size")
    by_side = {row["pair_side"]: row for row in sample}
    require(canon(by_side["bf_red"]["diagnostic_gold_C"]) == canon(by_side["qf_red"]["diagnostic_gold_C"]), "order changed C")
    require(canon(by_side["bf_blue"]["diagnostic_gold_C"]) != canon(by_side["bf_red"]["diagnostic_gold_C"]), "binding reversal collapsed")
    require(by_side["bf_red"]["gold_answer_concept"] == "red", "recency setup gold")
    # World disjointness for test_unseen vs train.
    train_worlds = {row["world_id"] for row in items if row["split"] == "train_worlds"}
    test_worlds = {row["world_id"] for row in items if row["split"] == "test_unseen_worlds"}
    require(train_worlds.isdisjoint(test_worlds), "world overlap")
    train_ents = set()
    test_ents = set()
    for row in items:
        ents = row["diagnostic_gold_C"]["entities"]
        if row["world_axis"] == "train_worlds":
            train_ents.update(ents)
        if row["world_axis"] == "test_unseen_worlds":
            test_ents.update(ents)
    require(train_ents.isdisjoint(test_ents), "entity overlap across world axis")
    # Cross-language C identity for a kinship side.
    group = [row for row in items if row["align_group_id"] == "w00.rel_kinship.A.plain.Lnat"]
    require(len(group) == 5, "align group langs")
    c0 = canon(group[0]["diagnostic_gold_C"])
    for row in group[1:]:
        require(canon(row["diagnostic_gold_C"]) == c0, "cross-lang C drift")
    require(len({row["lang"] for row in group}) == 5, "align langs")
    # Paraphrase registers share C.
    para = [row for row in items if row["paraphrase_group_id"] == "w00.rel_kinship.A.en.Lnat"]
    require(len(para) == 2, "paraphrase pair")
    require(canon(para[0]["diagnostic_gold_C"]) == canon(para[1]["diagnostic_gold_C"]), "register changed C")
    require(para[0]["surface_text"] != para[1]["surface_text"], "register did not change surface")
    # Length grid present.
    for bucket in LENGTH_BUCKETS:
        hit = [row for row in items if row["seq_len_bucket"] == bucket]
        require(hit, "missing bucket " + str(bucket))
        depths = {row["hop_depth"] for row in hit}
        require(depths >= {1, 2, 4}, "bucket missing depths")
    # Swahili absent from train ids.
    require(all(row["lang"] != "sw" for row in items if row["split"] in {"train_worlds", "val_worlds"}), "sw in train or val")
    # Failure controls exist in every language.
    for lang in LANGS:
        quotes = [row for row in items if row["lang"] == lang and row["pair_perturbation_type"] == "quotation"]
        puns = [row for row in items if row["lang"] == lang and row["pair_perturbation_type"] == "wordplay"]
        require(quotes and puns, "failure controls missing in " + lang)
    # Evidential Turkish surfaces differ by geldi vs gelmis.
    ev = [row for row in items if row["world_id"] == "w00" and row["template_family"] == "ent_evidential" and row["lang"] == "tr" and row["register"] == "plain" and row["seq_len_bucket"] == 0]
    require(len(ev) == 2, "turkish evidential pair")
    joined = " ".join(row["surface_text"] for row in ev)
    require("geldi" in joined and "gelmis" in joined, "missing -di/-mis")
    # Japanese particles.
    jp = [row for row in items if row["world_id"] == "w00" and row["template_family"] == "rel_particle" and row["lang"] == "ja" and row["register"] == "plain" and row["seq_len_bucket"] == 0]
    require(len(jp) == 2, "ja particle pair")
    text = " ".join(row["surface_text"] for row in jp)
    require("は" in text and "が" in text, "missing wa/ga")


def deployable_view(row):
    allow = [
        "align_group_id",
        "composition_family",
        "hop_depth",
        "item_id",
        "lang",
        "pair_side",
        "paraphrase_group_id",
        "query_text",
        "register",
        "schema_version",
        "seq_len_bucket",
        "seq_len_tokens",
        "split",
        "surface_text",
        "surface_utf8_bytes",
        "target_lang",
        "task_family",
        "template_family",
        "world_id",
    ]
    return {key: row[key] for key in allow}


def stripped_train_sha(items):
    parts = []
    for row in items:
        if row["split"] != "train_worlds":
            continue
        view = deployable_view(row)
        parts.append(canon(view))
    payload = "\n".join(parts) + ("\n" if parts else "")
    return sha256_bytes(payload.encode("utf-8")), len(parts)


def write_json(path, obj):
    data = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    require("\u2014" not in data, "em dash in " + os.path.basename(path))
    require("/home/" not in data, "host path in " + os.path.basename(path))
    with open(path, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(data)
        handle.write("\n")
    return sha256_bytes((data + "\n").encode("utf-8")), len((data + "\n").encode("utf-8"))


def write_jsonl(path, rows):
    lines = []
    for row in rows:
        data = json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        require("\u2014" not in data, "em dash in jsonl")
        require("/home/" not in data, "host path in jsonl")
        lines.append(data)
    payload = "\n".join(lines) + "\n"
    with open(path, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(payload)
    return sha256_bytes(payload.encode("utf-8")), len(payload.encode("utf-8"))


def schema_document():
    return {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "$id": "bayt43.item.v1",
        "title": "Bayt43 shared conceptual-invariant item",
        "type": "object",
        "additionalProperties": False,
        "required": [
            "align_group_id",
            "ambiguity_flag",
            "cohorts",
            "composition_family",
            "diagnostic_gold_C",
            "diagnostic_gold_R",
            "gold_answer",
            "gold_answer_concept",
            "hop_depth",
            "item_id",
            "lang",
            "license",
            "minimal_pair_id",
            "pair_perturbation_type",
            "pair_side",
            "paraphrase_group_id",
            "presentation_order",
            "probe_tag",
            "query_text",
            "register",
            "requires_residual",
            "schema_version",
            "seq_len_bucket",
            "seq_len_tokens",
            "split",
            "surface_text",
            "surface_utf8_bytes",
            "target_lang",
            "task_family",
            "template_family",
            "world_axis",
            "world_id",
        ],
        "properties": {
            "align_group_id": {"type": "string", "description": "Cross-language alignment key. Same C, same side, same register. Does not include lang."},
            "ambiguity_flag": {"type": "string", "enum": ["CERTAIN", "UNCERTAIN"]},
            "cohorts": {"type": "array", "items": {"type": "string"}},
            "composition_family": {"type": "string", "description": "Composition family. Holdout axis, identical to template_family."},
            "diagnostic_gold_C": {"$ref": "#/$defs/C", "description": "ORACLE DIAGNOSTIC ONLY. Forbidden to deployable arms."},
            "diagnostic_gold_R": {"$ref": "#/$defs/R", "description": "Expression residual. Forbidden to deployable arms. Oracle ceiling does not need R."},
            "gold_answer": {"type": "string", "description": "Localized answer string. Entity answers are two-token names. Categorical answers stay canonical."},
            "gold_answer_concept": {"type": "string", "description": "Language-independent label. Entity ids look like e000. UNCERTAIN is never replaced by a guessed antecedent."},
            "hop_depth": {"type": "integer"},
            "item_id": {"type": "string"},
            "lang": {"type": "string", "enum": ["ar", "en", "tr", "ja", "sw"]},
            "license": {"type": "string", "const": "CC0-1.0"},
            "minimal_pair_id": {"type": "string"},
            "pair_perturbation_type": {"type": "string"},
            "pair_side": {"type": "string"},
            "paraphrase_group_id": {"type": "string", "description": "Same-language paraphrase key across plain and formal registers."},
            "presentation_order": {"type": "string", "enum": ["na", "binding_first", "nonbinding_first"]},
            "probe_tag": {"type": "string", "description": "math0_634 or math0_637 or empty."},
            "query_text": {"type": "string"},
            "register": {"type": "string", "enum": ["plain", "formal"]},
            "requires_residual": {"type": "boolean"},
            "schema_version": {"type": "string", "const": "bayt43.item.v1"},
            "seq_len_bucket": {"type": "integer", "description": "0 means natural unpadded length. Else one of 32, 64, 128, 256, 512."},
            "seq_len_tokens": {"type": "integer", "description": "Whitespace token count. Synthetic items are space-delimited on purpose, including Japanese."},
            "split": {"type": "string", "enum": ["train_worlds", "val_worlds", "test_unseen_worlds", "test_heldout_family", "test_unseen_lang_sw"]},
            "surface_text": {"type": "string"},
            "surface_utf8_bytes": {"type": "integer"},
            "target_lang": {"type": "string", "enum": ["ar", "en", "tr", "ja", "sw"]},
            "task_family": {"type": "string", "enum": ["relational_reasoning", "logical_entailment", "numerical_problem_solving", "multi_hop_recall", "contradiction_correction", "failure_control"]},
            "template_family": {"type": "string"},
            "world_axis": {"type": "string", "enum": ["train_worlds", "val_worlds", "test_unseen_worlds"]},
            "world_id": {"type": "string"},
        },
        "$defs": {
            "C": {
                "type": "object",
                "additionalProperties": False,
                "required": [
                    "binding_clauses", "cycle_edges", "entities", "evidentiality", "modality",
                    "polarity", "quantifier", "quantities", "query", "relation", "residual_needed",
                    "roles", "schema", "scope", "signed_legs", "tense", "uncertainty",
                ],
                "properties": {
                    "binding_clauses": {"type": "array"},
                    "cycle_edges": {"type": "array"},
                    "entities": {"type": "array", "items": {"type": "string"}},
                    "evidentiality": {"type": "string", "enum": ["na", "witnessed", "hearsay"]},
                    "modality": {"type": "string", "enum": ["none", "possible", "necessary"]},
                    "polarity": {"type": "string", "enum": ["pos", "neg"]},
                    "quantifier": {"type": "string"},
                    "quantities": {"type": "array"},
                    "query": {"type": "string"},
                    "relation": {"type": "string"},
                    "residual_needed": {"type": "boolean"},
                    "roles": {"type": "object"},
                    "schema": {"type": "string", "const": "bayt43.C.v1"},
                    "scope": {"type": "string"},
                    "signed_legs": {"type": "array"},
                    "tense": {"type": "string"},
                    "uncertainty": {"type": "string", "enum": ["CERTAIN", "UNCERTAIN"]},
                },
                "description": "Conceptual content only. No language id, word order, quoted string, or pun surface.",
            },
            "R": {
                "type": "object",
                "additionalProperties": False,
                "required": [
                    "core_token_len", "core_token_offset", "homograph_surface", "lang",
                    "morph_adjunct", "presentation_order", "pun_root", "pun_surface",
                    "quoted_string", "register", "schema", "word_order",
                ],
                "properties": {
                    "core_token_len": {"type": "integer"},
                    "core_token_offset": {"type": "integer"},
                    "homograph_surface": {"type": "string"},
                    "lang": {"type": "string"},
                    "morph_adjunct": {"type": "array", "items": {"type": "string"}},
                    "presentation_order": {"type": "string"},
                    "pun_root": {"type": "string"},
                    "pun_surface": {"type": "string"},
                    "quoted_string": {"type": "string"},
                    "register": {"type": "string"},
                    "schema": {"type": "string", "const": "bayt43.R.v1"},
                    "word_order": {"type": "string"},
                },
            },
        },
        "x_deployable_input_allowlist": [
            "align_group_id",
            "composition_family",
            "hop_depth",
            "item_id",
            "lang",
            "pair_side",
            "paraphrase_group_id",
            "query_text",
            "register",
            "schema_version",
            "seq_len_bucket",
            "seq_len_tokens",
            "split",
            "surface_text",
            "surface_utf8_bytes",
            "target_lang",
            "task_family",
            "template_family",
            "world_id",
        ],
        "x_eval_only_fields": [
            "ambiguity_flag",
            "cohorts",
            "diagnostic_gold_C",
            "diagnostic_gold_R",
            "gold_answer",
            "gold_answer_concept",
            "license",
            "minimal_pair_id",
            "pair_perturbation_type",
            "presentation_order",
            "probe_tag",
            "requires_residual",
            "world_axis",
        ],
        "x_oracle_extra_fields": ["diagnostic_gold_C"],
        "x_oracle_label": "DIAGNOSTIC CEILING ONLY",
        "x_stripping_rule": "Drop diagnostic_gold_C and diagnostic_gold_R before any deployable arm reads a record. Also drop x_eval_only_fields. Only the control tagged DIAGNOSTIC CEILING ONLY may read diagnostic_gold_C.",
    }


def prereg_document(items, train_sha, train_n):
    by_split = {}
    by_task = {}
    by_lang = {}
    for row in items:
        by_split[row["split"]] = by_split.get(row["split"], 0) + 1
        by_task[row["task_family"]] = by_task.get(row["task_family"], 0) + 1
        by_lang[row["lang"]] = by_lang.get(row["lang"], 0) + 1
    return {
        "schema_version": "bayt43.prereg.v1",
        "fixture": FIXTURE_NAME,
        "license": "CC0-1.0",
        "corpus": "synthetic_controlled_worlds",
        "external_spend": "0",
        "external_text": "none",
        "classical_passages": "original synthetic qualitative probes with contested readings left UNCERTAIN; not transcriptions of historical editions",
        "seed_policy": "enumeration only; no RNG. Downstream learned arms, when built, use seeds 101, 202, 303, 404, 505.",
        "languages": LANGS,
        "held_out_language": "sw",
        "typology_notes": {
            "ar": "Non-concatenative. Causative pair is Form I درس versus Form IV أدرس, shared root ar:drs. Negation particles ليس/لم/لا.",
            "en": "Analytic SVO. Evidential hedge is the closed content verb reportedly. Role swap is order.",
            "tr": "Agglutinative SOV. Witnessed past -di versus hearsay -mis on gel: geldi versus gelmis. Synthetic name dative uses an apostrophe plus a vowel.",
            "ja": "SOV. Topic は is non-exhaustive in this fragment. Focus が is exhaustive. Hearsay is そうだ inside the arrived-hearsay verb token. Space-delimited by construction.",
            "sw": "Held-out Niger-Congo prefix concord. Class 1/2 m-/wa- on people and a-/wa- subject concord, class 7/8 ki-/vi- on the counted object. Stem and root drop those prefixes. C.roles.number keeps SG versus PL. Never in train or val.",
            "five_poles": "analytic en, templatic ar, agglutinative tr, particle ja, prefix-concord sw",
        },
        "world_split": {
            "rule": "world index 0-14 train_worlds, 15-19 val_worlds, 20-24 test_unseen_worlds",
            "fractions": "15/25, 5/25, 5/25",
            "entity_policy": "Five unique person ids per world, disjoint across all worlds. test_unseen_worlds entities are disjoint from train_worlds.",
            "not_a_sentence_shuffle": True,
        },
        "family_holdout": {
            "families": sorted(HELD_OUT_FAMILIES),
            "rule": "If lang is sw, split is test_unseen_lang_sw even when the family or world is otherwise train. Else if family is held out, split is test_heldout_family even on a train world index. Else split follows the world axis.",
            "why_orthogonal": "Composition holdout and world holdout are separate axes. Held-out family items may use entities from a train world. They never share a surface string with train.",
        },
        "counts": {
            "items": len(items),
            "by_split": by_split,
            "by_task_family": by_task,
            "by_lang": by_lang,
            "train_deployable_records": train_n,
            "train_deployable_sha256": train_sha,
        },
        "length_grid": {
            "buckets": LENGTH_BUCKETS,
            "depths": [1, 2, 4],
            "worlds": "world index divisible by 5",
            "token_definition": "whitespace-separated units, including Japanese and closed-class particles",
            "core_placement": "core is spliced into a shared distractor bed at a sha256 offset that ignores pair side, so order bias is not confounded with filler",
        },
        "c_versus_r": {
            "C": "entities, typed roles, relation, polarity, quantifier, scope, tense, modality, evidentiality, quantities, signed legs, directed edges, binding status, uncertainty",
            "R": "lang, register, word order, presentation order, exact quoted string, pun surface, morph adjunct, homograph surface",
            "names": "C stores e000 ids. Localized names are realization, scored via gold_answer. gold_answer_concept stays the id.",
        },
        "controlled_fragment_conventions": {
            "some": "quantifier some_not_all, so all_holds is NO. This is a registered fragment, not an unspoken classical implicature.",
            "ja_wa_ga": "は topic is UNCERTAIN for exhaustive identification. が focus returns the named person.",
            "tr_evidential": "geldi is WITNESSED. gelmis is HEARSAY. The distinction is in C.evidentiality.",
            "binding": "Gold follows the clause whose binding flag is true, never linear recency. Both presentation orders are included. Same-gold orders share C.",
            "pronouns": "Ambiguous he/null has gold UNCERTAIN and no antecedent in C.roles.",
            "contested": "Two altitude readings with no statement that they match. Gold stays UNCERTAIN.",
            "quotation_and_pun": "Exact form is only in R. C.residual_needed is true and the decoder over C returns null.",
        },
        "metrics": {
            "lexical_overlap_loss": "1 minus mean content-token Jaccard on same-language paraphrase pairs. Content kinds: verb, noun, homograph, probe, numeral, quote.",
            "levels": ["raw", "rasm", "stem", "root"],
            "rasm": {
                "ar": "drop harakat and tatweel; unify alef variants; ya; ta marbuta to ha",
                "ja": "NFKC and drop the long-vowel mark",
                "tr": "unicode casefold with dotted capital I guarded",
                "en_sw": "casefold",
            },
            "stem": "preregistered inflectional stem in the lexicon",
            "root": "preregistered analytical root. Closed class dropped. Order dropped. Names kept as name roots.",
            "null": "same language, different world, different family, natural length, 400 pairs via LCG",
            "lift": "(mean_true_jaccard + 0.01) / (mean_null_jaccard + 0.01)",
            "lexical_high_threshold": 0.40,
            "false_merge": "different gold_answer_concept, identical representation key",
            "natural_key": {
                "raw": "ordered surfaces",
                "rasm": "ordered rasm",
                "stem": "ordered stems",
                "root": "bag of non-closed roots",
                "invariant_only": "canonical C",
                "residual_retaining": "canonical C plus quoted_string plus pun_surface",
            },
            "matrix_2x2": "lexical axis is raw content Jaccard at 0.40. Semantic axis is whether the level key agrees exactly when C agrees. Stratify paraphrase, minimal_pair, cross_lang.",
            "directional_hypotheses": {
                "H1": "Pooled paraphrase content Jaccard is non-decreasing raw <= rasm <= stem <= root, and the morph-adjunct ladder is strict in every language.",
                "H2": "Smoothed null-normalized lift falls from raw to root.",
                "H3": "Root bag false-merge rate exceeds raw ordered false-merge rate on role swap, negation-bearing pairs, evidentiality, and binding.",
                "H4": "Invariant-only decoder loss on quotation and wordplay is 1. Residual-retaining decoder loss on those items is 0.",
                "H5": "Concept-graph false-merge rate is 0 on minimal pairs whose gold is a function of C. Quotation and wordplay are excluded from this gate because their gold lives in R, and the concept graph is expected to collide there.",
                "H6": "Ambiguous pronoun sides and contested altitude items stay UNCERTAIN. The explicit pronoun side keeps its named antecedent. No UNCERTAIN flag is flattened to a guessed fact.",
            },
        },
        "hard_veto_gates_for_downstream_arms": {
            "possessive_and_embedded_negation": "C keeps polarity and binding. A representation that drops them is a collision, not a win.",
            "role_swap_and_causative": "C keeps agent, patient, learner, and relation. Arabic Form I and Form IV share ar:drs and must still differ in C.",
            "scope": "neg_wide versus neg_narrow have different scope_label answers.",
            "evidentiality": "Turkish -di versus -mis and Japanese hearsay versus witnessed differ in C.evidentiality.",
            "binding_order": "Presentation order is R. Binding status is C. Same gold across orders.",
            "uncertainty": "Ambiguous pronouns and contested altitudes stay UNCERTAIN.",
        },
        "downstream_promotion_gates": {
            "P1": "Held-out world and minimal-pair accuracy on negation, role swap, scope, evidentiality, and order-swapped non-binding must not drop more than 2.0 points versus matched token baselines. UNCERTAIN abstention at least 80 percent.",
            "P2": "Invariant-only must lose quotation and wordplay. Adaptive residual is scored on recovering that loss without fetching residue on most non-quotation items.",
            "P3": "No deployable win from an oracle graph. End-to-end cost includes encode, state bytes, core, residual access, decode, and train_align_flops.",
            "negative_result": "If gains vanish once encode, graph, residual, decode, or matched compression are counted, the verdict is DO_NOT_PROMOTE.",
        },
        "non_claims": [
            "No universal invariant representation.",
            "No semantic superiority of any language.",
            "No compute advantage is claimed by this fixture alone.",
        ],
        "answer_decoder": "answer_from_c in the builder is an evaluation decoder over gold C. Calling it on diagnostic_gold_C is oracle behavior.",
        "stripping": {
            "deployable_drop": ["diagnostic_gold_C", "diagnostic_gold_R"],
            "deployable_allowlist_sha_input": "canonical JSON of allowlisted fields, train_worlds only, sorted by item_id, newline joined",
            "train_deployable_sha256": train_sha,
        },
    }


def lexicon_document():
    entries = list(LEX.values())
    entries.sort(key=lambda row: (row["lang"], row["surface"]))
    return {"schema_version": "bayt43.lexicon.v1", "entry_count": len(entries), "entries": entries}


def file_record(rel, digest, size, extra=None):
    row = {"bytes": size, "path": rel, "sha256": digest}
    if extra:
        row.update(extra)
    return row


def main():
    selftest_ladder()
    build_items()
    structural_checks(ITEMS)
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures")
    os.makedirs(out_dir, exist_ok=True)
    train_sha, train_n = stripped_train_sha(ITEMS)
    items_sha, items_n = write_jsonl(os.path.join(out_dir, "bayt43_items.jsonl"), ITEMS)
    schema = schema_document()
    schema_sha, schema_n = write_json(os.path.join(out_dir, "bayt43_schema.json"), schema)
    prereg = prereg_document(ITEMS, train_sha, train_n)
    prereg_sha, prereg_n = write_json(os.path.join(out_dir, "bayt43_preregistration.json"), prereg)
    lex = lexicon_document()
    lex_sha, lex_n = write_json(os.path.join(out_dir, "bayt43_lexicon.json"), lex)
    manifest = {
        "files": [
            file_record("fixtures/bayt43_items.jsonl", items_sha, items_n, {"records": len(ITEMS)}),
            file_record("fixtures/bayt43_lexicon.json", lex_sha, lex_n, {"entries": lex["entry_count"]}),
            file_record("fixtures/bayt43_preregistration.json", prereg_sha, prereg_n),
            file_record("fixtures/bayt43_schema.json", schema_sha, schema_n),
        ],
        "fixture": FIXTURE_NAME,
        "generator": "build_shared_benchmark.py",
        "item_count": len(ITEMS),
        "license": "CC0-1.0",
        "schema_version": "bayt43.manifest.v1",
        "train_deployable_records": train_n,
        "train_deployable_sha256": train_sha,
    }
    man_sha, man_n = write_json(os.path.join(out_dir, "bayt43_provenance.json"), manifest)
    sums_lines = [
        "{0}  fixtures/bayt43_items.jsonl".format(items_sha),
        "{0}  fixtures/bayt43_lexicon.json".format(lex_sha),
        "{0}  fixtures/bayt43_preregistration.json".format(prereg_sha),
        "{0}  fixtures/bayt43_provenance.json".format(man_sha),
        "{0}  fixtures/bayt43_schema.json".format(schema_sha),
    ]
    sums_payload = "\n".join(sums_lines) + "\n"
    with open(os.path.join(out_dir, "SHA256SUMS.txt"), "w", encoding="utf-8", newline="\n") as handle:
        handle.write(sums_payload)
    # stdout stays free of host paths
    print("items {0}".format(len(ITEMS)))
    print("sha256 items {0}".format(items_sha))
    print("sha256 schema {0}".format(schema_sha))
    print("sha256 prereg {0}".format(prereg_sha))
    print("sha256 lexicon {0}".format(lex_sha))
    print("sha256 provenance {0}".format(man_sha))
    print("train_deployable_sha256 {0}".format(train_sha))
    print("bytes items {0} schema {1} prereg {2} lexicon {3} provenance {4}".format(items_n, schema_n, prereg_n, lex_n, man_n))


if __name__ == "__main__":
    main()
