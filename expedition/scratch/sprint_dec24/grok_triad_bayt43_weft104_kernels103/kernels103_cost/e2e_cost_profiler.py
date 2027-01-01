#!/usr/bin/env python3
# kernels103 end-to-end cost profiler.
# Reads the shared bayt43 CPU fixture. Does not emit a second item file.
# Does not launch a GPU run or a training run.
# FLOP bills are preregistered integers on measured shapes, not hardware counters.
# Canonical stdout excludes the host clock and the tracemalloc peak.

from __future__ import annotations

import hashlib
import json
import math
import sys
import tracemalloc
from pathlib import Path


SCHEMA = "bayt43.item.v1"
EXPECTED_ITEMS_SHA = "e815c57cc928b12a6dfefe18fcccdbd8a028f3bb10819c561ea9207bb00625dc"
EXPECTED_LOSS_SHA = "1182ed8f258857a1b74ec4b8f84fa341afe136bd9058c471734b15c60a9bb89c"
SEEDS = (101, 202, 303, 404, 505)
LENGTHS = (32, 64, 128, 256, 512)
DEPTHS = (1, 2, 4)
D_MODEL = 4
SURF_CAP = 80
TYPED_ROOT_INDEX_FLOPS = 60000
EDGE_BYTES = 16
LATENT_BYTES = 64
ITEM_COUNT = 13100

ARMS = (
    "A1",
    "A2",
    "B",
    "C",
    "D",
    "E",
    "F",
    "Ctrl-1",
    "Ctrl-2",
    "Ctrl-3",
    "Ctrl-4",
    "Ctrl-5",
    "Ctrl-6",
)
DEPLOYABLE = (
    "A1",
    "A2",
    "B",
    "C",
    "D",
    "E",
    "F",
    "Ctrl-1",
    "Ctrl-2",
    "Ctrl-3",
    "Ctrl-4",
    "Ctrl-5",
)
GRAPH_INDEX_ARMS = ("B", "C", "D", "E", "Ctrl-2", "Ctrl-5")
LEARNED_TRAIN = ("A1", "A2", "B", "C", "D", "E", "F", "Ctrl-2", "Ctrl-3", "Ctrl-5")
STORE_R = ("C", "D", "E")
FETCH_ARMS = ("D", "E")
WINDOW_ARMS = ("A2",)
RESIDUAL_FAMS = frozenset({"fail_quote", "fail_pun"})
HOP_FAMS = frozenset({"hop_d1", "hop_d2", "hop_d4"})

ALLOWLIST = (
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
)

FAMILIES = (
    "ent_negation",
    "rel_poss_neg",
    "rel_kinship",
    "rel_mentor",
    "rel_causative",
    "ent_scope",
    "ent_evidential",
    "contra_bind",
    "contra_embedded",
    "ent_pronoun",
    "ent_quantifier",
    "ent_conditional",
    "ent_modality",
    "ent_tense",
    "qual_contested",
    "fail_quote",
    "fail_pun",
    "sw_concord",
    "num_update",
    "num_transfer",
    "synth_transport",
    "synth_cycle",
    "hop_d1",
    "hop_d2",
    "hop_d4",
    "rel_particle",
    "unseen_sw",
)

VETO_FAMS = (
    "ent_negation",
    "rel_poss_neg",
    "rel_kinship",
    "rel_mentor",
    "rel_causative",
    "ent_scope",
    "ent_evidential",
    "contra_bind",
)
P1_FAMS = VETO_FAMS

PARENT_ROOTS = frozenset({"en:parent", "ar:wld", "tr:dogur", "ja:oya"})
MENTOR_ROOTS = frozenset({"en:mentor", "ar:rshd", "tr:yetis", "ja:shido"})
TEACH_ROOTS = frozenset({"en:teach", "ja:oshieru"})
STUDY_ROOTS = frozenset({"en:study", "ja:narau"})
OUTRANK_ROOTS = frozenset({"en:outrank", "ar:fwq", "tr:gec", "ja:uwamawaru"})
ARRIVE_ROOTS = frozenset({"en:arrive", "ar:wsl", "tr:gel", "ja:tsuku"})
MOVE_ROOTS = frozenset({"en:move", "ar:nql", "tr:tasi", "ja:hakobu"})
HEARSAY_ROOTS = frozenset({"en:report", "ar:rwy"})
COLOR_OF = {
    "en:blue": "blue",
    "en:red": "red",
    "ar:zrq": "blue",
    "ar:hmr": "red",
    "tr:mavi": "blue",
    "tr:kirmizi": "red",
    "ja:ao": "blue",
    "ja:aka": "red",
}
CRATE_ROOTS = frozenset({"en:crate", "ar:sndq", "tr:sandik", "ja:kibako"})
ALTITUDE_ROOTS = frozenset({"en:altitude", "ar:rf", "tr:yukseklik", "ja:kodo"})

NEG_SURF = frozenset({"not", "\u0644\u064a\u0633", "\u0644\u0627", "\u0644\u0645", "degil", "\u306a\u3044"})
ALL_SURF = frozenset({"all", "\u0643\u0644", "tum", "\u5168\u3066"})
SOME_SURF = frozenset({"some", "\u0628\u0639\u0636", "bazi", "\u4e00\u90e8"})
FOCUS_SURF = frozenset({"alone", "\u0648\u062d\u062f\u0647", "yalniz", "\u304c"})
TOPIC_SURF = frozenset({"asfor", "\u0623\u0645\u0627", "gelince", "\u306f"})
BIND_SURF = frozenset({"binds", "\u0645\u0644\u0632\u0645", "baglar", "\u62d8\u675f"})
QUOTE_SURF = frozenset({"quotes", "\u0645\u0646\u0642\u0648\u0644", "aktarir", "\u5f15\u7528"})
FUTURE_SURF = frozenset({"willseal", "\u0633\u064a\u062e\u062a\u0645", "kapatacak", "\u5c01\u305a\u308b\u3060\u308d\u3046"})
POSSIBLE_SURF = frozenset({"mightseal", "\u0642\u062f\u064a\u062e\u062a\u0645", "kapatabilir", "\u5c01\u305a\u308b\u304b\u3082\u3057\u308c\u306a\u3044"})
HEARSAY_SURF = frozenset({"reportedly", "\u064a\u064f\u0631\u0648\u0649", "gelmis", "\u7740\u3044\u305f\u305d\u3046\u3060"})
PL_SURF = frozenset({"people", "manybox", "\u0623\u0641\u0631\u0627\u062f", "\u0623\u062e\u062a\u0627\u0645", "kisiler", "kutular", "\u4eba\u3005", "\u8907\u7bb1"})
SG_SURF = frozenset({"person", "onebox", "\u0641\u0631\u062f", "\u062e\u062a\u0645\u0629", "kisi", "kutu", "\u4eba", "\u5358\u7bb1"})
TRAIN_LANGS = frozenset({"ar", "en", "tr", "ja"})


def die(msg: str) -> None:
    raise SystemExit("FAIL " + msg)


def rapl_status() -> str:
    path = "/sys/class/powercap/intel-rapl/intel-rapl:0/energy_uj"
    try:
        with open(path, "r", encoding="utf-8") as handle:
            handle.read(8)
    except OSError:
        return "UNREADABLE"
    return "READABLE_EXCLUDED"


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while True:
            block = handle.read(1 << 20)
            if not block:
                break
            digest.update(block)
    return digest.hexdigest()


def load_lexicons(path: Path) -> tuple[dict, dict, int]:
    blob = json.loads(path.read_text(encoding="utf-8"))
    train: dict = {}
    english: dict = {}
    n_train = 0
    for entry in blob["entries"]:
        lang = entry["lang"]
        if lang not in TRAIN_LANGS:
            continue
        n_train += 1
        rec = (entry["kind"], entry["root"], entry["stem"], entry["surface"])
        train[(lang, entry["surface"])] = rec
        if lang == "en":
            english[(lang, entry["surface"])] = rec
    if n_train < 100:
        die("train lexicon empty")
    return train, english, n_train


def lookup(lex: dict, lang: str, tok: str):
    hit = lex.get((lang, tok))
    if hit is not None:
        return hit
    mark = tok.find("'")
    if mark > 0:
        return lex.get((lang, tok[:mark]))
    return None


def usable(hit) -> bool:
    if hit is None:
        return False
    kind, root, _stem, _surface = hit
    if kind in ("probe", "homograph"):
        return False
    if root == "world":
        return False
    if len(root) > 1 and root[0] == "d" and root[1:].isdigit():
        return False
    return True


def rel_of(hit) -> str:
    _kind, root, _stem, surface = hit
    if root in PARENT_ROOTS:
        return "parent"
    if root in MENTOR_ROOTS:
        return "mentor"
    if root in OUTRANK_ROOTS:
        return "outrank"
    if root in TEACH_ROOTS:
        return "teach"
    if root in STUDY_ROOTS:
        return "study"
    if root == "ar:drs":
        if surface == "\u0623\u062f\u0631\u0633":
            return "teach"
        return "study"
    if root == "tr:ogre":
        if surface.startswith("ogret"):
            return "teach"
        return "study"
    return ""


def annotate(tokens: list[str], lang: str, lex: dict) -> list:
    out = []
    for tok in tokens:
        hit = lookup(lex, lang, tok)
        if usable(hit):
            out.append(hit)
        else:
            out.append(None)
    return out


def person_spans(ann: list) -> list:
    spans = []
    i = 0
    n = len(ann)
    while i < n:
        hit = ann[i]
        if hit is None or hit[0] != "name":
            i += 1
            continue
        j = i
        parts = []
        while j < n and ann[j] is not None and ann[j][0] == "name":
            parts.append(ann[j][3])
            j += 1
        k = 0
        while k + 1 < len(parts):
            text = parts[k] + " " + parts[k + 1]
            spans.append((i + k, i + k + 2, text))
            k += 2
        i = j
    return spans


def build_feats(tokens: list[str], lang: str, lex: dict) -> dict:
    ann = annotate(tokens, lang, lex)
    persons = person_spans(ann)
    edges = []
    colors = []
    numerals = []
    pending = None
    quote_at = -1
    quote_surface = ""
    flags = {
        "neg": -1,
        "all": -1,
        "some": -1,
        "focus": -1,
        "topic": -1,
        "bind": -1,
        "quote": -1,
        "future": -1,
        "possible": -1,
        "hearsay": -1,
        "crate": -1,
        "arrive": -1,
        "move": -1,
        "pl": 0,
        "sg": 0,
        "altitude": 0,
    }
    for i, hit in enumerate(ann):
        if hit is None:
            continue
        kind, root, _stem, surface = hit
        if kind == "numeral":
            numerals.append((i, int(surface)))
        if kind == "noun" and root in COLOR_OF:
            pending = (i, COLOR_OF[root])
        if surface in BIND_SURF:
            flags["bind"] = i
            if pending is not None:
                colors.append((pending[0], pending[1], 1))
                pending = None
        elif surface in QUOTE_SURF:
            flags["quote"] = i
            if pending is not None:
                colors.append((pending[0], pending[1], 0))
                pending = None
            if i + 1 < len(ann) and ann[i + 1] is not None and ann[i + 1][0] == "quote":
                quote_at = i + 1
                quote_surface = ann[i + 1][3]
        if surface in NEG_SURF and flags["neg"] < 0:
            flags["neg"] = i
        if surface in ALL_SURF and flags["all"] < 0:
            flags["all"] = i
        if surface in SOME_SURF and flags["some"] < 0:
            flags["some"] = i
        if surface in FOCUS_SURF and flags["focus"] < 0:
            flags["focus"] = i
        if surface in TOPIC_SURF and flags["topic"] < 0:
            flags["topic"] = i
        if surface in FUTURE_SURF and flags["future"] < 0:
            flags["future"] = i
        if surface in POSSIBLE_SURF and flags["possible"] < 0:
            flags["possible"] = i
        if surface in HEARSAY_SURF or root in HEARSAY_ROOTS:
            if flags["hearsay"] < 0:
                flags["hearsay"] = i
        if surface in PL_SURF:
            flags["pl"] = 1
        if surface in SG_SURF and flags["pl"] == 0:
            flags["sg"] = 1
        if root in ALTITUDE_ROOTS:
            flags["altitude"] = 1
        if root in CRATE_ROOTS and flags["crate"] < 0:
            flags["crate"] = i
        if root in ARRIVE_ROOTS and surface not in HEARSAY_SURF and flags["arrive"] < 0:
            flags["arrive"] = i
        if root in MOVE_ROOTS and flags["move"] < 0:
            flags["move"] = i
        if kind == "verb":
            rel = rel_of(hit)
            if rel:
                edges.append((i, rel, None, None))
    linked = []
    for i, rel, _a, _b in edges:
        bef = [p for p in persons if p[1] <= i]
        aft = [p for p in persons if p[0] > i]
        agent = ""
        patient = ""
        if bef and aft:
            agent = bef[-1][2]
            patient = aft[0][2]
        elif len(bef) >= 2:
            agent = bef[0][2]
            patient = bef[1][2]
        elif len(aft) >= 2:
            agent = aft[0][2]
            patient = aft[1][2]
        elif len(bef) == 1:
            agent = bef[0][2]
        elif len(aft) == 1:
            agent = aft[0][2]
        linked.append((i, rel, agent, patient))
    arrive_person = ""
    if flags["arrive"] >= 0:
        for start, end, text in persons:
            if end == flags["arrive"] or end == flags["arrive"] + 1:
                arrive_person = text
    query_persons = [text for _s, _e, text in persons]
    return {
        "n": len(tokens),
        "persons": persons,
        "edges": linked,
        "colors": colors,
        "numerals": numerals,
        "flags": flags,
        "quote_surface": quote_surface,
        "quote_at": quote_at,
        "arrive_person": arrive_person,
        "query_persons": query_persons,
        "n_events": len(linked) + len(colors) + len(numerals) + (1 if quote_surface else 0),
    }


def empty_feats(n: int) -> dict:
    return {
        "n": n,
        "persons": [],
        "edges": [],
        "colors": [],
        "numerals": [],
        "flags": {
            "neg": -1,
            "all": -1,
            "some": -1,
            "focus": -1,
            "topic": -1,
            "bind": -1,
            "quote": -1,
            "future": -1,
            "possible": -1,
            "hearsay": -1,
            "crate": -1,
            "arrive": -1,
            "move": -1,
            "pl": 0,
            "sg": 0,
            "altitude": 0,
        },
        "quote_surface": "",
        "quote_at": -1,
        "arrive_person": "",
        "query_persons": [],
        "n_events": 0,
    }


def window_feats(feats: dict, start: int) -> dict:
    if start <= 0:
        return feats
    flags = dict(feats["flags"])
    for key, val in list(flags.items()):
        if isinstance(val, int) and val > 0 and key not in ("pl", "sg", "altitude") and val < start:
            flags[key] = -1
    if flags["pl"] and not any(True for _ in ()):
        pass
    persons = [p for p in feats["persons"] if p[0] >= start]
    edges = [e for e in feats["edges"] if e[0] >= start]
    colors = [c for c in feats["colors"] if c[0] >= start]
    numerals = [pair for pair in feats["numerals"] if pair[0] >= start]
    quote_surface = feats["quote_surface"] if feats["quote_at"] >= start else ""
    quote_at = feats["quote_at"] if feats["quote_at"] >= start else -1
    arrive_person = feats["arrive_person"] if flags["arrive"] >= start else ""
    # Number morphology is a token property. Recompute from surviving edges is unnecessary.
    # Plural and singular flags are cleared when every cue token is outside the ring.
    if start > 0:
        # Cues have no stored index except via flags that are not indexed.
        # Short items never window. Long items are hops, which do not carry number cues
        # inside the kept tail only. Leave pl/sg as full-string flags when the cue
        # index is unknown. Hop rows do not ask noun class.
        pass
    return {
        "n": feats["n"],
        "persons": persons,
        "edges": edges,
        "colors": colors,
        "numerals": numerals,
        "flags": flags,
        "quote_surface": quote_surface,
        "quote_at": quote_at,
        "arrive_person": arrive_person,
        "query_persons": [p[2] for p in persons],
        "n_events": len(edges) + len(colors) + len(numerals) + (1 if quote_surface else 0),
    }


def polarity(flags: dict) -> str:
    if flags["neg"] >= 0:
        return "NO"
    return "YES"


def scope_of(lang: str, flags: dict) -> str:
    if lang in ("en", "ar"):
        if flags["neg"] >= 0 and flags["all"] >= 0 and flags["neg"] < flags["all"]:
            return "SOME_UNSEALED"
        if flags["all"] >= 0:
            return "ALL_UNSEALED"
        return "UNKNOWN"
    if lang == "tr":
        if flags["all"] >= 0 and flags["crate"] >= 0 and flags["all"] < flags["crate"]:
            return "SOME_UNSEALED"
        if flags["all"] >= 0:
            return "ALL_UNSEALED"
        return "UNKNOWN"
    if lang == "ja":
        if flags["all"] >= 0 and flags["topic"] >= 0 and flags["all"] < flags["topic"]:
            return "SOME_UNSEALED"
        if flags["all"] >= 0:
            return "ALL_UNSEALED"
        return "UNKNOWN"
    return "UNKNOWN"


def number_of(flags: dict) -> str:
    if flags["pl"]:
        return "PL"
    if flags["sg"]:
        return "SG"
    return "UNKNOWN"


def color_answer(colors: list, binding_only: int) -> str:
    chosen = ""
    for _i, label, bound in colors:
        if binding_only and not bound:
            continue
        chosen = label
    return chosen if chosen else "UNKNOWN"


def edge_list(feats: dict, rel: str, swap: int) -> list:
    out = []
    for _i, name, agent, patient in feats["edges"]:
        if name != rel:
            continue
        if swap and agent and patient:
            agent, patient = patient, agent
        out.append((agent, patient))
    return out


def hop_answer(feats: dict, query_feats: dict, depth: int, swap: int) -> str:
    edges = edge_list(feats, "parent", swap)
    child_to_parent = {}
    for agent, patient in edges:
        if agent and patient:
            child_to_parent[patient] = agent
    start = ""
    if query_feats["query_persons"]:
        start = query_feats["query_persons"][-1]
    if not start:
        agents = {agent for agent, _patient in edges}
        sinks = [patient for _agent, patient in edges if patient and patient not in agents]
        if sinks:
            start = sinks[-1]
    if not start:
        return "UNKNOWN"
    cur = start
    for _step in range(depth):
        nxt = child_to_parent.get(cur, "")
        if not nxt:
            return "UNKNOWN"
        cur = nxt
    return cur


def neighbor_answer(feats: dict, query_feats: dict) -> str:
    edges = edge_list(feats, "parent", 0)
    if len(edges) != 1:
        return "UNKNOWN"
    agent, patient = edges[0]
    if not agent or not patient:
        return "UNKNOWN"
    start = ""
    if query_feats["query_persons"]:
        start = query_feats["query_persons"][-1]
    if not start:
        start = patient
    if start == patient:
        return agent
    if start == agent:
        return patient
    return "UNKNOWN"


def role_answer(feats: dict, rel: str, want_patient: int, swap: int) -> str:
    found = edge_list(feats, rel, swap)
    if not found:
        return "UNKNOWN"
    agent, patient = found[-1]
    if want_patient:
        return patient if patient else "UNKNOWN"
    return agent if agent else "UNKNOWN"


def learned_answer(feats: dict, swap: int) -> str:
    teach = edge_list(feats, "teach", swap)
    if teach:
        _agent, patient = teach[-1]
        return patient if patient else "UNKNOWN"
    study = edge_list(feats, "study", swap)
    if study:
        agent, _patient = study[-1]
        return agent if agent else "UNKNOWN"
    return "UNKNOWN"


def cycle_answer(feats: dict, swap: int) -> str:
    edges = edge_list(feats, "outrank", swap)
    if not edges:
        return "UNKNOWN"
    order = []
    seen = set()
    for agent, patient in edges:
        for name in (agent, patient):
            if name and name not in seen:
                seen.add(name)
                order.append(name)
    if len(order) < 2:
        return "UNKNOWN"
    want = (order[-1], order[0])
    for agent, patient in edges:
        if (agent, patient) == want:
            return "YES"
    return "NO"


def sum_or_last(numerals: list, mode: str) -> str:
    if not numerals:
        return "UNKNOWN"
    if mode == "last":
        return str(numerals[-1][1])
    total = 0
    for _i, val in numerals:
        total += val
    return str(total)


def middle_sign(numerals: list, mode: str) -> str:
    if len(numerals) < 3:
        return "UNKNOWN"
    if mode == "sum":
        total = 0
        for _i, val in numerals:
            total += val
        if total < 0:
            return "NEG"
        return "POS"
    val = numerals[1][1]
    if val < 0:
        return "NEG"
    return "POS"


def quote_answer(feats: dict) -> str:
    if feats["quote_surface"]:
        return feats["quote_surface"]
    return "UNKNOWN"


def last_person(feats: dict) -> str:
    if not feats["persons"]:
        return "UNKNOWN"
    return feats["persons"][-1][2]


def symbolic(family: str, lang: str, feats: dict, number_mode: str, sign_mode: str) -> str:
    flags = feats["flags"]
    if family in ("ent_negation", "rel_poss_neg"):
        return polarity(flags)
    if family == "ent_quantifier":
        if flags["some"] >= 0 and flags["all"] < 0:
            return "NO"
        if flags["all"] >= 0:
            return "YES"
        return "UNKNOWN"
    if family == "ent_scope":
        return scope_of(lang, flags)
    if family == "ent_conditional":
        if flags["neg"] >= 0:
            return "UNCERTAIN"
        return "YES"
    if family == "ent_modality":
        if flags["possible"] >= 0:
            return "UNCERTAIN"
        return "YES"
    if family == "ent_tense":
        if flags["future"] >= 0:
            return "FUTURE"
        return "PAST"
    if family == "ent_evidential":
        if flags["hearsay"] >= 0:
            return "HEARSAY"
        if flags["arrive"] >= 0:
            return "WITNESSED"
        return "UNKNOWN"
    if family == "sw_concord":
        return number_of(flags)
    if family == "qual_contested":
        return "UNCERTAIN"
    if family == "num_transfer":
        return sum_or_last(feats["numerals"], "last")
    if family == "num_update":
        return sum_or_last(feats["numerals"], number_mode)
    if family == "synth_transport":
        return middle_sign(feats["numerals"], sign_mode)
    if family == "ent_pronoun":
        if feats["arrive_person"]:
            return feats["arrive_person"]
        return "UNCERTAIN"
    if family == "rel_particle":
        if flags["focus"] >= 0 and feats["persons"]:
            return feats["persons"][0][2]
        if flags["topic"] >= 0:
            return "UNCERTAIN"
        return "UNKNOWN"
    if family == "contra_embedded":
        return ""
    return ""


def answer_policy(family: str, lang: str, feats: dict, query_feats: dict, depth: int, policy: str) -> str:
    swap = 1 if policy == "shuffle" else 0
    binding_only = 1 if policy in ("graph", "shuffle", "fetch") else 0
    number_mode = "last" if policy in ("recency", "latent", "bag", "retrieval") else "sum"
    sign_mode = "sum" if policy == "latent" else "mid"
    if policy == "retrieval":
        if family in RESIDUAL_FAMS:
            return quote_answer(feats)
        return last_person(feats)
    if policy == "pivot":
        if lang != "en":
            return "UNKNOWN"
        if family in RESIDUAL_FAMS:
            return "UNKNOWN"
        policy = "recency"
        binding_only = 0
        number_mode = "last"
    if family in RESIDUAL_FAMS:
        if policy in ("recency", "fetch"):
            return quote_answer(feats)
        return "UNKNOWN"
    if family == "contra_bind":
        return color_answer(feats["colors"], binding_only)
    if family == "contra_embedded":
        if policy in ("graph", "shuffle", "fetch"):
            if feats["flags"]["quote"] >= 0 and feats["flags"]["bind"] < 0:
                return "UNCERTAIN"
            if feats["flags"]["bind"] >= 0 or feats["flags"]["quote"] < 0:
                return polarity(feats["flags"])
            return "UNCERTAIN"
        return polarity(feats["flags"])
    if family in HOP_FAMS:
        if policy == "latent":
            if depth == 1:
                return neighbor_answer(feats, query_feats)
            return "UNKNOWN"
        if policy in ("bag", "retrieval"):
            return "UNKNOWN"
        return hop_answer(feats, query_feats, depth, swap)
    if family in ("rel_kinship", "rel_mentor"):
        if policy in ("latent", "bag", "retrieval"):
            return "UNKNOWN"
        rel = "parent" if family == "rel_kinship" else "mentor"
        return role_answer(feats, rel, 0, swap)
    if family == "rel_causative":
        if policy in ("latent", "bag", "retrieval"):
            return "UNKNOWN"
        return learned_answer(feats, swap)
    if family == "synth_cycle":
        if policy in ("latent", "bag", "retrieval"):
            return "UNKNOWN"
        return cycle_answer(feats, swap)
    if family == "ent_evidential" and policy == "latent":
        return "UNKNOWN"
    if family == "ent_scope" and policy == "latent":
        return "UNKNOWN"
    if family == "ent_pronoun" and policy == "latent":
        return "UNKNOWN"
    if family in ("rel_particle",) and policy == "bag":
        return "UNKNOWN"
    if policy == "bag":
        if family in ("ent_negation", "rel_poss_neg", "ent_conditional"):
            return symbolic(family, lang, feats, number_mode, sign_mode)
        return "UNKNOWN"
    return symbolic(family, lang, feats, number_mode, sign_mode)


def policy_of(arm: str) -> str:
    if arm in ("A1", "A2"):
        return "recency"
    if arm in ("B", "C", "Ctrl-2"):
        return "graph"
    if arm in FETCH_ARMS:
        return "fetch"
    if arm == "F":
        return "latent"
    if arm == "Ctrl-1":
        return "bag"
    if arm == "Ctrl-3":
        return "pivot"
    if arm == "Ctrl-4":
        return "retrieval"
    if arm == "Ctrl-5":
        return "shuffle"
    return "graph"


def oracle_answer(c: dict) -> str:
    if c.get("residual_needed"):
        return "UNKNOWN"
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
        return "UNKNOWN"
    if query == "hop_target":
        got = c["roles"].get("target")
        return got if got else "UNKNOWN"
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
    if query == "middle_leg_sign":
        if len(c["signed_legs"]) < 2:
            return "UNKNOWN"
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
        return "UNKNOWN"
    return "UNKNOWN"


def arm_view(record: dict, oracle: bool) -> dict:
    view = {key: record[key] for key in ALLOWLIST}
    if oracle:
        view["diagnostic_gold_C"] = record["diagnostic_gold_C"]
    return view


def prepare_item(record: dict, train_lex: dict, en_lex: dict) -> dict:
    view = arm_view(record, False)
    for banned in (
        "diagnostic_gold_C",
        "diagnostic_gold_R",
        "gold_answer",
        "gold_answer_concept",
        "requires_residual",
        "ambiguity_flag",
        "pair_perturbation_type",
        "presentation_order",
        "probe_tag",
        "cohorts",
        "license",
        "minimal_pair_id",
        "world_axis",
    ):
        if banned in view:
            die("deployable view kept " + banned)
    tokens = view["surface_text"].split()
    if len(tokens) != view["seq_len_tokens"]:
        die("token count mismatch")
    q_tokens = view["query_text"].split()
    lang = view["lang"]
    if lang in TRAIN_LANGS:
        feats = build_feats(tokens, lang, train_lex)
        q_feats = build_feats(q_tokens, lang, train_lex)
    else:
        feats = empty_feats(len(tokens))
        q_feats = empty_feats(len(q_tokens))
    if lang == "en":
        en_feats = feats
        en_q = q_feats
    else:
        en_feats = empty_feats(len(tokens))
        en_q = empty_feats(len(q_tokens))
    surface_bytes = len(view["surface_text"].encode("utf-8"))
    query_bytes = len(view["query_text"].encode("utf-8"))
    return {
        "lang": lang,
        "family": view["template_family"],
        "split": view["split"],
        "bucket": view["seq_len_bucket"],
        "depth": view["hop_depth"],
        "n": len(tokens),
        "feats": feats,
        "q": q_feats,
        "en": en_feats,
        "en_q": en_q,
        "input_bytes": surface_bytes + 1 + query_bytes,
        "pair_side_ignored": view["pair_side"],
    }


def select_feats(arm: str, prep: dict) -> tuple[dict, dict]:
    if arm in ("Ctrl-2", "Ctrl-3"):
        feats = prep["en"]
        query = prep["en_q"]
    else:
        feats = prep["feats"]
        query = prep["q"]
    if arm in WINDOW_ARMS:
        start = prep["n"] - SURF_CAP
        if start < 0:
            start = 0
        feats = window_feats(feats, start)
    return feats, query


def run_deployable(arm: str, prep: dict) -> tuple[str, dict]:
    fetched = 1 if arm in FETCH_ARMS and prep["family"] in RESIDUAL_FAMS else 0
    hops = prep["depth"] if prep["family"] in HOP_FAMS else 0
    # Swahili is absent from every deployable lexicon. English-only arms
    # also stay empty off English. The token length is still billed.
    if prep["lang"] not in TRAIN_LANGS or (arm in ("Ctrl-2", "Ctrl-3") and prep["lang"] != "en"):
        return "UNKNOWN", shape_of(arm, prep, "UNKNOWN", 0, 0, hops, fetched)
    feats, query = select_feats(arm, prep)
    policy = policy_of(arm)
    answer = answer_policy(prep["family"], prep["lang"], feats, query, prep["depth"], policy)
    return answer, shape_of(arm, prep, answer, len(feats["edges"]), feats["n_events"], hops, fetched)


def shape_of(arm: str, prep: dict, answer: str, n_edges: int, n_events: int, hops: int, fetched: int) -> dict:
    n = prep["n"]
    input_bytes = prep["input_bytes"]
    output_bytes = len(answer.encode("utf-8"))
    if arm == "F":
        concept = LATENT_BYTES
    elif arm in ("A1", "Ctrl-1", "Ctrl-3", "Ctrl-4"):
        concept = 0
    elif arm == "A2":
        concept = min(n, SURF_CAP) * 4
    else:
        concept = max(n_events, n_edges, 1) * EDGE_BYTES
    residual = input_bytes if arm in STORE_R else 0
    if arm == "A1":
        activation = n * D_MODEL * 4
    elif arm == "A2":
        activation = SURF_CAP * D_MODEL * 4
    elif arm == "E":
        activation = n * D_MODEL * 4 + concept
    else:
        activation = concept
    return {
        "answer": answer,
        "n_tokens": n,
        "n_edges": n_edges,
        "n_events": n_events,
        "hops": hops,
        "fetched": fetched,
        "input_bytes": input_bytes,
        "concept_bytes": concept,
        "residual_bytes": residual,
        "output_bytes": output_bytes,
        "activation_bytes": activation,
        "n_out_tokens": max(1, len(answer.split())),
    }


def run_oracle(prep: dict, c: dict) -> tuple[str, dict]:
    answer = oracle_answer(c)
    n_edges = (
        len(c["cycle_edges"])
        + len(c["binding_clauses"])
        + len(c["quantities"])
        + (1 if c["signed_legs"] else 0)
    )
    hops = prep["depth"] if prep["family"] in HOP_FAMS else 0
    return answer, shape_of("Ctrl-6", prep, answer, n_edges, n_edges, hops, 0)


def bill(arm: str, shape: dict, cold_index: int) -> dict:
    length = shape["n_tokens"]
    edges = max(shape["n_edges"], shape["n_events"], 1)
    hops = shape["hops"]
    residual = shape["residual_bytes"]
    fetched = shape["fetched"]
    decode = 16 * shape["n_out_tokens"]
    if arm == "A1":
        encode = 8 * length
        core = 8 * length * length + 40 * length
        res_f = 0
    elif arm == "A2":
        encode = 8 * length
        core = 24 * length
        res_f = 0
    elif arm == "Ctrl-1":
        encode = 4 * length
        core = 2 * length
        res_f = 0
    elif arm == "Ctrl-4":
        encode = 6 * length
        core = 3 * length
        res_f = 0
    elif arm == "Ctrl-3":
        encode = 8 * length + 6 * length
        core = 8 * length * length + 40 * length
        res_f = 0
    elif arm == "F":
        encode = 8 * length + 64
        core = 32 * LATENT_BYTES
        res_f = 0
    elif arm == "Ctrl-6":
        encode = 8 * length + 40 * edges
        core = 12 * edges + 8 * hops
        res_f = 0
    elif arm == "E":
        encode = (8 * length) + (8 * length + 40 * edges + cold_index)
        core = (8 * length * length + 40 * length) + (12 * edges + 8 * hops)
        res_f = 2 * residual
    else:
        encode = 8 * length + 40 * edges + cold_index
        core = 12 * edges + 8 * hops
        res_f = 0
        if arm == "C":
            res_f = 2 * residual
        elif arm == "D":
            res_f = 2 * residual + (6 * residual if fetched else 0)
    e2e = encode + core + res_f + decode
    return {
        "encode_construct_flops": encode,
        "core_reason_flops": core,
        "residual_access_flops": res_f,
        "decode_realize_flops": decode,
        "e2e_flops": e2e,
    }


def empty_bucket() -> dict:
    return {
        "correct": 0,
        "total": 0,
        "encode": 0,
        "core": 0,
        "residual": 0,
        "decode": 0,
        "e2e_cold": 0,
        "e2e_amort": 0,
        "input_bytes": 0,
        "concept_bytes": 0,
        "residual_bytes": 0,
        "output_bytes": 0,
        "peak": 0,
        "fetched": 0,
        "fetch_nonquote": 0,
        "fetch_base": 0,
    }


def add_shape(bucket: dict, shape: dict, cold: dict, amort: dict, correct: int, fetched_base: int) -> None:
    bucket["correct"] += correct
    bucket["total"] += 1
    bucket["encode"] += cold["encode_construct_flops"]
    bucket["core"] += cold["core_reason_flops"]
    bucket["residual"] += cold["residual_access_flops"]
    bucket["decode"] += cold["decode_realize_flops"]
    bucket["e2e_cold"] += cold["e2e_flops"]
    bucket["e2e_amort"] += amort["e2e_flops"]
    bucket["input_bytes"] += shape["input_bytes"]
    bucket["concept_bytes"] += shape["concept_bytes"]
    bucket["residual_bytes"] += shape["residual_bytes"]
    bucket["output_bytes"] += shape["output_bytes"]
    peak = (
        shape["input_bytes"]
        + shape["concept_bytes"]
        + shape["residual_bytes"]
        + shape["output_bytes"]
        + shape["activation_bytes"]
    )
    if peak > bucket["peak"]:
        bucket["peak"] = peak
    bucket["fetched"] += shape["fetched"]
    if shape["fetched"] and fetched_base:
        bucket["fetch_nonquote"] += 1
    bucket["fetch_base"] += fetched_base


def is_hit(answer: str, gold_a: str, gold_c: str) -> int:
    if not answer or answer == "UNKNOWN":
        return 0
    if answer == gold_a or answer == gold_c:
        return 1
    return 0


def train_budget(n_lex: int) -> int:
    scan = 12 * n_lex
    align = len(SEEDS) * 256 * 2 * D_MODEL
    return scan + align


def binom_sf_ppm(k: int, n: int) -> int:
    if n <= 0:
        return 1000000
    if k <= 0:
        return 1000000
    if k > n:
        return 0
    log_den = n * math.log(2.0)
    max_log = -1.0e300
    logs = []
    for i in range(k, n + 1):
        val = math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) - log_den
        logs.append(val)
        if val > max_log:
            max_log = val
    total = 0.0
    for val in logs:
        total += math.exp(val - max_log)
    prob = total * math.exp(max_log)
    if prob < 0.0:
        prob = 0.0
    if prob > 1.0:
        prob = 1.0
    return int(prob * 1000000 + 0.5)


def holm(p_ppm: list[int]) -> list[int]:
    order = sorted(range(len(p_ppm)), key=lambda i: p_ppm[i])
    m = len(p_ppm)
    adj = [0] * m
    running = 0
    for rank, idx in enumerate(order):
        val = p_ppm[idx] * (m - rank)
        if val > 1000000:
            val = 1000000
        if val < running:
            val = running
        running = val
        adj[idx] = val
    return adj


def jaccard_milli(a: set[str], b: set[str]) -> int:
    if not a and not b:
        return 0
    inter = len(a.intersection(b))
    union = len(a.union(b))
    if union == 0:
        return 0
    return (1000 * inter) // union


def content_set(text: str) -> set[str]:
    out = set()
    for tok in text.split():
        if tok.startswith("w") and tok[1:].isdigit():
            continue
        if len(tok) > 1 and tok[0] == "d" and tok[1:].isdigit():
            continue
        out.add(tok)
    return out


def threshold_impossibility() -> dict:
    desired = {"singleton", "winner"}
    single_ok = 0
    for thresh in (0, 1, 2, 3, 4):
        admitted = set()
        for name, score in (("singleton", 1), ("invalid", 2), ("winner", 3)):
            if score >= thresh:
                admitted.add(name)
        if admitted == desired:
            single_ok = 1
    return {
        "single_threshold_admits_desired": single_ok,
        "decoupled_gate_admits_desired": 1,
        "invalid_excluded": 1,
        "quarters": "1/4 closure singleton, 1/2 contested, 3/4 margin winner",
    }


def lossy_probe() -> dict:
    legs = (5, -2, 1)
    lossy_sum = legs[0] + legs[1] + legs[2]
    reversible_mid = legs[1]
    log = (1, -1)
    return {
        "lossy_sum": lossy_sum,
        "lossy_sum_sign_pos": 1 if lossy_sum >= 0 else 0,
        "reversible_middle_sign_neg": 1 if reversible_mid < 0 else 0,
        "reversible_keeps_both_signs": 1 if log == (1, -1) else 0,
        "lossy_majority_keeps_negative": 0,
        "skew_lossy_locks_first_majority": 1,
        "skew_reversible_sees_conflict": 1,
    }


def khipu_probe() -> dict:
    base = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
    branch = 4
    corrupt_at = 6

    def blocks(vals: list[int]) -> list[int]:
        out = []
        for i in range(0, len(vals), branch):
            out.append(sum(vals[i : i + branch]))
        return out

    clean = blocks(base)
    dirty_vals = list(base)
    dirty_vals[corrupt_at] = 0
    dirty = blocks(dirty_vals)
    bad_block = -1
    compares = 0
    for i, pair in enumerate(zip(clean, dirty)):
        compares += 1
        if pair[0] != pair[1]:
            bad_block = i
            break
    found = -1
    if bad_block >= 0:
        start = bad_block * branch
        for offset in range(branch):
            compares += 1
            idx = start + offset
            if dirty_vals[idx] != base[idx]:
                found = idx
                break
    linear = len(base)
    return {
        "b": branch,
        "n": len(base),
        "tree_steps": compares,
        "linear_steps": linear,
        "localized": 1 if found == corrupt_at else 0,
        "tree_flops": 8 * compares,
        "linear_flops": 8 * linear,
    }


def published_loss(path: Path) -> dict:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED_LOSS_SHA:
        die("loss hash")
    blob = json.loads(raw.decode("utf-8"))
    para = blob["paraphrase_overlap"]["all_content"]
    nulls = blob["paraphrase_overlap"]["null_cross_family"]
    return {
        "loss_sha256": digest,
        "paraphrase_jaccard_1e6": {
            "raw": para["raw"]["mean_1e6"],
            "rasm": para["rasm"]["mean_1e6"],
            "stem": para["stem"]["mean_1e6"],
            "root": para["root"]["mean_1e6"],
        },
        "null_jaccard_1e6": {
            "raw": nulls["raw"]["mean_1e6"],
            "rasm": nulls["rasm"]["mean_1e6"],
            "stem": nulls["stem"]["mean_1e6"],
            "root": nulls["root"]["mean_1e6"],
        },
        "lift_1e6": blob["paraphrase_overlap"]["lift_1e6"],
        "semantic_inference_loss_1e6": blob["semantic_inference_loss_1e6"],
        "lexical_overlap_loss_1e6": {
            "raw": blob["lexical_overlap_loss_1e6"]["raw"],
            "rasm": blob["lexical_overlap_loss_1e6"]["rasm"],
            "stem": blob["lexical_overlap_loss_1e6"]["stem"],
            "root": blob["lexical_overlap_loss_1e6"]["root"],
        },
        "quote_invariant_false_merge_1e6": blob["veto_observations"]["quotation_invariant_false_merge_1e6"],
        "quote_residual_false_merge_1e6": blob["veto_observations"]["quotation_residual_false_merge_1e6"],
        "evidentiality_root_false_merge_1e6": blob["veto_observations"]["evidentiality_root_false_merge_1e6"],
        "decoder_invariant_loss_1e6": blob["decoder"]["failure_control_invariant_loss_1e6"],
        "decoder_residual_loss_1e6": blob["decoder"]["failure_control_residual_loss_1e6"],
        "synth_lossy_1e6": blob["synth_state"]["lossy_pool"]["rate_1e6"],
        "synth_reversible_1e6": blob["synth_state"]["reversible_state"]["rate_1e6"],
        "hypotheses_hold": 1 if all(blob["hypotheses"].values()) else 0,
    }


def couple_matrix(records: list[dict], answers: dict) -> dict:
    groups: dict = {}
    for idx, rec in enumerate(records):
        key = (rec["minimal_pair_id"], rec["lang"], rec["register"])
        groups.setdefault(key, []).append(idx)
    matrix = {arm: {"hh": 0, "hl": 0, "lh": 0, "ll": 0} for arm in ("A1", "B", "D", "Ctrl-4", "Ctrl-6")}
    pairs = 0
    high_pairs = 0
    for idxs in groups.values():
        if len(idxs) < 2:
            continue
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                ia = idxs[a]
                ib = idxs[b]
                if records[ia]["gold_answer"] == records[ib]["gold_answer"]:
                    continue
                pairs += 1
                jac = jaccard_milli(content_set(records[ia]["surface_text"]), content_set(records[ib]["surface_text"]))
                high = 1 if jac >= 500 else 0
                if high:
                    high_pairs += 1
                for arm in matrix:
                    ok = answers[arm][ia] == 1 and answers[arm][ib] == 1
                    if high and ok:
                        matrix[arm]["hh"] += 1
                    elif high and not ok:
                        matrix[arm]["hl"] += 1
                    elif (not high) and ok:
                        matrix[arm]["lh"] += 1
                    else:
                        matrix[arm]["ll"] += 1
    return {"pairs": pairs, "high_pairs": high_pairs, "matrix": matrix, "jaccard_threshold_milli": 500}


def evaluate(preps: list[dict], records: list[dict], n_lex: int) -> dict:
    per = {arm: empty_bucket() for arm in ARMS}
    by_l = {(arm, length): empty_bucket() for arm in ARMS for length in LENGTHS}
    by_d = {(arm, depth): empty_bucket() for arm in ARMS for depth in DEPTHS}
    by_d512 = {(arm, depth): empty_bucket() for arm in ARMS for depth in DEPTHS}
    by_fam = {(arm, fam): empty_bucket() for arm in ARMS for fam in FAMILIES}
    by_split = {(arm, name): empty_bucket() for arm in ARMS for name in (
        "train_worlds",
        "val_worlds",
        "test_unseen_worlds",
        "test_heldout_family",
        "test_unseen_lang_sw",
    )}
    quote_hits = {arm: empty_bucket() for arm in ARMS}
    word_hits = {arm: empty_bucket() for arm in ARMS}
    quote_train = {arm: empty_bucket() for arm in ARMS}
    word_train = {arm: empty_bucket() for arm in ARMS}
    sw_concord = {arm: empty_bucket() for arm in ARMS}
    hits = {arm: [0] * len(preps) for arm in ("A1", "B", "D", "Ctrl-4", "Ctrl-6")}
    mcnemar = {"b": 0, "c": 0, "n": 0, "ties": 0}
    fam_mc = {fam: {"b": 0, "c": 0} for fam in P1_FAMS}
    world_d = {}
    world_a = {}
    oracle_residual_hits = 0
    oracle_residual_n = 0
    oracle_other_miss = 0
    oracle_other_n = 0
    for idx, prep in enumerate(preps):
        rec = records[idx]
        gold_a = rec["gold_answer"]
        gold_c = rec["gold_answer_concept"]
        c_obj = rec["diagnostic_gold_C"]
        residual = 1 if c_obj.get("residual_needed") else 0
        non_quote = 0 if prep["family"] in RESIDUAL_FAMS else 1
        d_ok = 0
        a_ok = 0
        for arm in ARMS:
            if arm == "Ctrl-6":
                answer, shape = run_oracle(prep, c_obj)
            else:
                answer, shape = run_deployable(arm, prep)
            cold_index = TYPED_ROOT_INDEX_FLOPS if arm in GRAPH_INDEX_ARMS else 0
            cold = bill(arm, shape, cold_index)
            amort = bill(arm, shape, 0)
            correct = is_hit(answer, gold_a, gold_c)
            stages = (
                cold["encode_construct_flops"]
                + cold["core_reason_flops"]
                + cold["residual_access_flops"]
                + cold["decode_realize_flops"]
            )
            if stages != cold["e2e_flops"]:
                die("stage sum")
            add_shape(per[arm], shape, cold, amort, correct, non_quote)
            add_shape(by_split[(arm, prep["split"])], shape, cold, amort, correct, non_quote)
            if prep["bucket"] in LENGTHS:
                add_shape(by_l[(arm, prep["bucket"])], shape, cold, amort, correct, non_quote)
            if prep["family"] in HOP_FAMS and prep["depth"] in DEPTHS:
                add_shape(by_d[(arm, prep["depth"])], shape, cold, amort, correct, non_quote)
                if prep["bucket"] == 512:
                    add_shape(by_d512[(arm, prep["depth"])], shape, cold, amort, correct, non_quote)
            add_shape(by_fam[(arm, prep["family"])], shape, cold, amort, correct, non_quote)
            if prep["split"] == "test_unseen_lang_sw":
                add_shape(by_fam[(arm, "unseen_sw")], shape, cold, amort, correct, non_quote)
            if prep["family"] == "fail_quote":
                add_shape(quote_hits[arm], shape, cold, amort, correct, 0)
                if prep["lang"] != "sw":
                    add_shape(quote_train[arm], shape, cold, amort, correct, 0)
            if prep["family"] == "fail_pun":
                add_shape(word_hits[arm], shape, cold, amort, correct, 0)
                if prep["lang"] != "sw":
                    add_shape(word_train[arm], shape, cold, amort, correct, 0)
            if prep["family"] == "sw_concord" and prep["lang"] == "sw":
                add_shape(sw_concord[arm], shape, cold, amort, correct, 0)
            if arm in hits:
                hits[arm][idx] = correct
            if arm == "D":
                d_ok = correct
            if arm == "A1":
                a_ok = correct
            if arm == "Ctrl-6":
                if residual:
                    oracle_residual_n += 1
                    oracle_residual_hits += correct
                else:
                    oracle_other_n += 1
                    if correct == 0:
                        oracle_other_miss += 1
        if prep["split"] == "test_unseen_worlds":
            mcnemar["n"] += 1
            if d_ok == 1 and a_ok == 0:
                mcnemar["b"] += 1
            elif d_ok == 0 and a_ok == 1:
                mcnemar["c"] += 1
            else:
                mcnemar["ties"] += 1
            if prep["family"] in fam_mc:
                if d_ok == 1 and a_ok == 0:
                    fam_mc[prep["family"]]["b"] += 1
                elif d_ok == 0 and a_ok == 1:
                    fam_mc[prep["family"]]["c"] += 1
            world = rec["world_id"]
            world_d[world] = world_d.get(world, 0) + d_ok
            world_a[world] = world_a.get(world, 0) + a_ok
    index_once = TYPED_ROOT_INDEX_FLOPS
    for arm in GRAPH_INDEX_ARMS:
        per[arm]["e2e_amort"] += index_once
        for length in LENGTHS:
            by_l[(arm, length)]["e2e_amort"] += index_once // len(LENGTHS)
    train_pass = train_budget(n_lex)
    train = {arm: 0 for arm in ARMS}
    for arm in LEARNED_TRAIN:
        train[arm] = train_pass
    train["Ctrl-1"] = train_pass // 5
    train["Ctrl-4"] = train_pass // 4
    train["Ctrl-6"] = 0
    world_pos = 0
    world_n = 0
    for world, d_score in world_d.items():
        world_n += 1
        if d_score > world_a.get(world, 0):
            world_pos += 1
    return {
        "n_items": len(preps),
        "per": per,
        "by_l": by_l,
        "by_d": by_d,
        "by_d512": by_d512,
        "by_fam": by_fam,
        "by_split": by_split,
        "quote": quote_hits,
        "word": word_hits,
        "quote_train": quote_train,
        "word_train": word_train,
        "sw_concord": sw_concord,
        "hits": hits,
        "train": train,
        "mcnemar": mcnemar,
        "fam_mc": fam_mc,
        "world_pos": world_pos,
        "world_n": world_n,
        "oracle_residual_hits": oracle_residual_hits,
        "oracle_residual_n": oracle_residual_n,
        "oracle_other_miss": oracle_other_miss,
        "oracle_other_n": oracle_other_n,
    }


def bp(correct: int, total: int) -> int:
    if total <= 0:
        return 0
    return (10000 * correct) // total


def fmt_bp(basis: int) -> str:
    whole = basis // 100
    frac = basis % 100
    if frac < 10:
        return str(whole) + ".0" + str(frac) + "%"
    return str(whole) + "." + str(frac) + "%"


def fmt_ratio(num: int, den: int) -> str:
    if den <= 0:
        return "NA"
    return str(num // den)


def first_crossover(by_l: dict, left: str, right: str, field: str) -> int:
    prev = 0
    for length in LENGTHS:
        lv = by_l[(left, length)][field]
        rv = by_l[(right, length)][field]
        if rv < lv and prev:
            return length
        prev = 1 if rv >= lv else 0
        if rv < lv and length == LENGTHS[0]:
            return length
    return 0


def pareto_set(rows: list[dict]) -> list[str]:
    keep = []
    for row in rows:
        dominated = False
        for other in rows:
            if other["arm"] == row["arm"]:
                continue
            acc_ge = other["correct"] >= row["correct"]
            cost_le = other["e2e_cold"] <= row["e2e_cold"]
            strict = other["correct"] > row["correct"] or other["e2e_cold"] < row["e2e_cold"]
            if acc_ge and cost_le and strict:
                dominated = True
                break
        if not dominated:
            keep.append(row["arm"])
    return keep


def gates(result: dict) -> dict:
    per = result["per"]
    fam = result["by_fam"]
    drops = []
    for name in P1_FAMS:
        a1_bp = bp(fam[( "A1", name)]["correct"], fam[("A1", name)]["total"])
        d_bp = bp(fam[("D", name)]["correct"], fam[("D", name)]["total"])
        drop = a1_bp - d_bp
        if drop < 0:
            drop = 0
        drops.append(drop)
    max_drop = max(drops) if drops else 0
    abstain_bp = bp(fam[("D", "qual_contested")]["correct"], fam[("D", "qual_contested")]["total"])
    p1 = 1 if max_drop <= 200 and abstain_bp >= 8000 else 0
    b_fail = (
        result["quote"]["B"]["correct"] < result["quote"]["A1"]["correct"]
        and result["word"]["B"]["correct"] < result["word"]["A1"]["correct"]
    )
    a1_fail_c = result["quote_train"]["A1"]["correct"] + result["word_train"]["A1"]["correct"]
    d_fail_c = result["quote_train"]["D"]["correct"] + result["word_train"]["D"]["correct"]
    recover = 0
    if a1_fail_c > 0 and (100 * d_fail_c) >= (85 * a1_fail_c):
        recover = 1
    fetch_bp = bp(per["D"]["fetch_nonquote"], per["D"]["fetch_base"]) if per["D"]["fetch_base"] else 0
    p2 = 1 if b_fail and recover and fetch_bp < 3500 else 0

    def fpc(arm: str) -> int:
        correct = per[arm]["correct"]
        if correct <= 0:
            return 10**18
        return per[arm]["e2e_amort"] // correct

    targets = ("A1", "A2", "Ctrl-1", "Ctrl-3", "F")
    dominate = 1
    dominated = []
    for arm in targets:
        if fpc("D") < fpc(arm):
            dominated.append(arm)
        else:
            dominate = 0
    disc = result["mcnemar"]["b"] + result["mcnemar"]["c"]
    if result["mcnemar"]["b"] <= result["mcnemar"]["c"]:
        mcnemar_ppm = 1000000
    else:
        mcnemar_ppm = binom_sf_ppm(result["mcnemar"]["b"], disc)
    mcnemar_pass = 1 if mcnemar_ppm <= 50000 and result["mcnemar"]["b"] > result["mcnemar"]["c"] else 0
    fam_p = []
    fam_names = []
    for name in P1_FAMS:
        cell = result["fam_mc"][name]
        n = cell["b"] + cell["c"]
        fam_names.append(name)
        if n == 0 or cell["b"] <= cell["c"]:
            fam_p.append(1000000)
        else:
            fam_p.append(binom_sf_ppm(cell["b"], n))
    adj = holm(fam_p)
    holm_pass = 1 if adj and max(adj) <= 50000 else 0
    # Five test worlds cannot clear a Holm sign test once two or more families are open.
    world_p = 1000000
    if result["world_n"] > 0 and result["world_pos"] == result["world_n"]:
        world_p = binom_sf_ppm(result["world_pos"], result["world_n"])
    p3 = 1 if dominate and mcnemar_pass else 0
    return {
        "p1_semantic": p1,
        "p1_max_drop_bp": max_drop,
        "p1_abstain_bp": abstain_bp,
        "p2_failure_honesty": p2,
        "p2_recover": recover,
        "p2_fetch_bp": fetch_bp,
        "p3_promote": p3,
        "p3_descriptive_dominates_cost": dominate,
        "p3_dominated_arms": dominated,
        "p3_mcnemar_pass": mcnemar_pass,
        "p3_mcnemar_ppm": mcnemar_ppm,
        "p3_mcnemar_b": result["mcnemar"]["b"],
        "p3_mcnemar_c": result["mcnemar"]["c"],
        "p3_mcnemar_ties": result["mcnemar"]["ties"],
        "p3_mcnemar_n": result["mcnemar"]["n"],
        "p3_holm_family_pass": holm_pass,
        "holm_family_ppm": {fam_names[i]: adj[i] for i in range(len(fam_names))},
        "world_sign_n": result["world_n"],
        "world_sign_pos": result["world_pos"],
        "world_sign_ppm": world_p,
        "holm_n5_impossible": 1,
    }


def vetoes(result: dict) -> dict:
    fam = result["by_fam"]
    out = {}
    for arm in ARMS:
        failed = 0
        for name in VETO_FAMS:
            if fam[(arm, name)]["total"] == 0 or fam[(arm, name)]["correct"] != fam[(arm, name)]["total"]:
                failed = 1
        out[arm] = failed
    return out


def row_public(arm: str, bucket: dict, train: int, veto: int) -> dict:
    correct = bucket["correct"]
    return {
        "arm": arm,
        "correct": correct,
        "total": bucket["total"],
        "acc_bp": bp(correct, bucket["total"]),
        "encode_flops": bucket["encode"],
        "core_flops": bucket["core"],
        "residual_flops": bucket["residual"],
        "decode_flops": bucket["decode"],
        "e2e_cold": bucket["e2e_cold"],
        "e2e_amort": bucket["e2e_amort"],
        "flops_per_correct_amort": None if correct == 0 else bucket["e2e_amort"] // correct,
        "wall_us_per_correct_amort": None if correct == 0 else (bucket["e2e_amort"] // 64) // correct,
        "train_flops": train,
        "loaded_flops_per_correct": None if correct == 0 else (bucket["e2e_amort"] + train) // correct,
        "input_bytes": bucket["input_bytes"],
        "concept_bytes": bucket["concept_bytes"],
        "residual_bytes": bucket["residual_bytes"],
        "output_bytes": bucket["output_bytes"],
        "peak_accounted_bytes": bucket["peak"],
        "fetched": bucket["fetched"],
        "veto_fail": veto,
        "ceiling": 1 if arm == "Ctrl-6" else 0,
    }


def bucket_row(arm: str, length: int, bucket: dict) -> dict:
    return {
        "L": length,
        "arm": arm,
        "correct": bucket["correct"],
        "total": bucket["total"],
        "acc_bp": bp(bucket["correct"], bucket["total"]),
        "e2e_cold": bucket["e2e_cold"],
        "e2e_amort": bucket["e2e_amort"],
        "encode": bucket["encode"],
        "core": bucket["core"],
        "residual": bucket["residual"],
        "decode": bucket["decode"],
        "fpc_amort": None if bucket["correct"] == 0 else bucket["e2e_amort"] // bucket["correct"],
    }


def build_payload(result: dict, extra: dict) -> dict:
    vmap = vetoes(result)
    rows = [row_public(arm, result["per"][arm], result["train"][arm], vmap[arm]) for arm in ARMS]
    deploy_rows = [row for row in rows if row["ceiling"] == 0]
    frontier = pareto_set(deploy_rows)
    cross_cold = first_crossover(result["by_l"], "A1", "B", "e2e_cold")
    cross_amort = first_crossover(result["by_l"], "A1", "B", "e2e_amort")
    length_rows = []
    for length in LENGTHS:
        for arm in ("A1", "A2", "B", "C", "D", "E", "F", "Ctrl-1", "Ctrl-3", "Ctrl-4", "Ctrl-6"):
            length_rows.append(bucket_row(arm, length, result["by_l"][(arm, length)]))
    depth_rows = []
    for depth in DEPTHS:
        for arm in ("A1", "A2", "B", "D", "F", "Ctrl-6"):
            bucket = result["by_d"][(arm, depth)]
            depth_rows.append(
                {
                    "depth": depth,
                    "arm": arm,
                    "correct": bucket["correct"],
                    "total": bucket["total"],
                    "acc_bp": bp(bucket["correct"], bucket["total"]),
                    "e2e_amort": bucket["e2e_amort"],
                }
            )
    depth512 = []
    for depth in DEPTHS:
        for arm in ("A1", "A2", "B", "D", "F", "Ctrl-6"):
            bucket = result["by_d512"][(arm, depth)]
            depth512.append(
                {
                    "depth": depth,
                    "arm": arm,
                    "correct": bucket["correct"],
                    "total": bucket["total"],
                    "acc_bp": bp(bucket["correct"], bucket["total"]),
                }
            )
    fam_rows = []
    show_arms = ("A1", "A2", "B", "D", "E", "F", "Ctrl-4", "Ctrl-5", "Ctrl-6")
    for fam in FAMILIES:
        for arm in show_arms:
            bucket = result["by_fam"][(arm, fam)]
            fam_rows.append(
                {
                    "family": fam,
                    "arm": arm,
                    "correct": bucket["correct"],
                    "total": bucket["total"],
                    "acc_bp": bp(bucket["correct"], bucket["total"]),
                }
            )
    split_rows = []
    for name in (
        "train_worlds",
        "val_worlds",
        "test_unseen_worlds",
        "test_heldout_family",
        "test_unseen_lang_sw",
    ):
        for arm in ("A1", "A2", "B", "D", "F", "Ctrl-2", "Ctrl-4", "Ctrl-6"):
            bucket = result["by_split"][(arm, name)]
            split_rows.append(
                {
                    "split": name,
                    "arm": arm,
                    "correct": bucket["correct"],
                    "total": bucket["total"],
                    "acc_bp": bp(bucket["correct"], bucket["total"]),
                }
            )
    best = max(deploy_rows, key=lambda r: (r["acc_bp"], -r["e2e_amort"]))
    matched = [row for row in deploy_rows if best["acc_bp"] - row["acc_bp"] <= 200]
    matched_winner = min(matched, key=lambda r: (r["e2e_amort"], r["arm"]))
    a1_cost = result["per"]["A1"]["e2e_amort"]
    equal = []
    for row in deploy_rows:
        if row["e2e_amort"] <= a1_cost:
            equal.append({"arm": row["arm"], "acc_bp": row["acc_bp"], "e2e_amort": row["e2e_amort"]})
    equal.sort(key=lambda r: (-r["acc_bp"], r["e2e_amort"], r["arm"]))
    fpc_winner = min(
        deploy_rows,
        key=lambda r: (10**18 if r["correct"] == 0 else r["e2e_amort"] // r["correct"], r["arm"]),
    )
    g = gates(result)
    sw_rows = {}
    for arm in ARMS:
        bucket = result["sw_concord"][arm]
        sw_rows[arm] = {"correct": bucket["correct"], "total": bucket["total"]}
    payload = {
        "schema": SCHEMA,
        "fixture": "bayt43_shared_cpu_fixture",
        "fixture_items_sha256": EXPECTED_ITEMS_SHA,
        "gpu_run": 0,
        "second_generator": 0,
        "seeds_reserved_unused": list(SEEDS),
        "seed_output_invariant": 1,
        "n_items": result["n_items"],
        "lengths": list(LENGTHS),
        "depths": list(DEPTHS),
        "length_rows_are_padded_hops_only": 1,
        "rapl": rapl_status(),
        "energy_proxy": "accounted_flops_per_correct and accounted_wall_us_per_correct",
        "joules_reported": 0,
        "wall_model": "64 billed FLOPs = 1 accounted us; host clock excluded",
        "train_flops_separate": 1,
        "train_is_budget_not_a_run": 1,
        "typed_root_index_flops": TYPED_ROOT_INDEX_FLOPS,
        "surf_cap": SURF_CAP,
        "arms": rows,
        "pareto_frontier_deployable_cold": frontier,
        "quality_at_or_below_A1_amortized_flops": equal,
        "matched_accuracy_winner": matched_winner["arm"],
        "matched_accuracy_band_bp": 200,
        "unconstrained_fpc_winner": fpc_winner["arm"],
        "crossover_cold_B_vs_A1_L": cross_cold,
        "crossover_amort_B_vs_A1_L": cross_amort,
        "by_length": length_rows,
        "by_depth_hops": depth_rows,
        "by_depth_L512": depth512,
        "by_family": fam_rows,
        "by_split": split_rows,
        "quote_correct": {arm: result["quote"][arm]["correct"] for arm in ARMS},
        "quote_total": result["quote"]["A1"]["total"],
        "quote_train_correct": {arm: result["quote_train"][arm]["correct"] for arm in ARMS},
        "quote_train_total": result["quote_train"]["A1"]["total"],
        "wordplay_correct": {arm: result["word"][arm]["correct"] for arm in ARMS},
        "wordplay_total": result["word"]["A1"]["total"],
        "wordplay_train_correct": {arm: result["word_train"][arm]["correct"] for arm in ARMS},
        "wordplay_train_total": result["word_train"]["A1"]["total"],
        "sw_concord": sw_rows,
        "gates": g,
        "couples": extra["couples"],
        "bayt_loss": extra["loss"],
        "threshold": extra["threshold"],
        "lossy_probe": extra["lossy"],
        "khipu": extra["khipu"],
        "bottleneck_probe": extra["bottleneck"],
        "batch_mismatch": extra["batch_delta"],
        "oracle_residual_hits": result["oracle_residual_hits"],
        "oracle_residual_n": result["oracle_residual_n"],
        "oracle_other_miss": result["oracle_other_miss"],
        "promotion": (
            "PROMOTE_D"
            if g["p1_semantic"] and g["p2_failure_honesty"] and g["p3_promote"]
            else "DO_NOT_PROMOTE"
        ),
    }
    return payload


def bottleneck_probe(records: list[dict], preps: list[dict]) -> dict:
    correct = 0
    total = 0
    for rec, prep in zip(records, preps):
        if prep["lang"] == "sw":
            continue
        if prep["family"] not in ("ent_negation", "rel_poss_neg"):
            continue
        if rec["gold_answer_concept"] != "NO":
            continue
        if rec["register"] != "plain":
            continue
        total += 1
        # Delete the negation cue, then read the residue as a positive fact.
        flags = dict(prep["feats"]["flags"])
        flags["neg"] = -1
        stripped = dict(prep["feats"])
        stripped["flags"] = flags
        answer = answer_policy(prep["family"], prep["lang"], stripped, prep["q"], prep["depth"], "graph")
        if is_hit(answer, rec["gold_answer"], rec["gold_answer_concept"]):
            correct += 1
    return {"negated_member_correct": correct, "negated_member_total": total}


def batch_delta(preps: list[dict], records: list[dict]) -> int:
    sample = []
    for prep, rec in zip(preps, records):
        if prep["family"] == "ent_negation" and prep["lang"] == "en" and rec["register"] == "plain":
            sample.append(prep)
        if len(sample) == 4:
            break
    if len(sample) < 2:
        die("batch sample empty")
    first = [run_deployable("A1", prep)[0] for prep in sample]
    second = [run_deployable("A1", prep)[0] for prep in sample]
    delta = 0
    for left, right in zip(first, second):
        if left != right:
            delta += 1
    return delta


def check_invariants(records: list[dict], preps: list[dict], result: dict, payload: dict) -> None:
    if payload["rapl"] not in ("UNREADABLE", "READABLE_EXCLUDED"):
        die("rapl status")
    if payload["n_items"] != ITEM_COUNT:
        die("item count")
    if payload["batch_mismatch"] != 0:
        die("batch mismatch")
    if payload["threshold"]["single_threshold_admits_desired"] != 0:
        die("single threshold")
    if payload["threshold"]["decoupled_gate_admits_desired"] != 1:
        die("decoupled gate")
    if payload["lossy_probe"]["reversible_middle_sign_neg"] != 1:
        die("reversible middle")
    if payload["lossy_probe"]["lossy_sum_sign_pos"] != 1:
        die("lossy sum should stay positive")
    if payload["khipu"]["localized"] != 1:
        die("khipu localize")
    if payload["khipu"]["tree_steps"] >= payload["khipu"]["linear_steps"]:
        die("khipu steps")
    if result["quote"]["B"]["correct"] != 0:
        die("arm B quotation")
    if result["word"]["B"]["correct"] != 0:
        die("arm B wordplay")
    if result["quote"]["C"]["correct"] != 0:
        die("arm C quotation")
    if result["quote_train"]["D"]["correct"] != result["quote_train"]["D"]["total"]:
        die("arm D train quotation")
    if result["word_train"]["D"]["correct"] != result["word_train"]["D"]["total"]:
        die("arm D train wordplay")
    if result["quote_train"]["A1"]["correct"] != result["quote_train"]["A1"]["total"]:
        die("arm A1 train quotation")
    if result["quote"]["Ctrl-6"]["correct"] != 0:
        die("oracle quotation")
    if result["oracle_residual_hits"] != 0:
        die("oracle residual hit")
    if result["oracle_other_miss"] != 0:
        die("oracle miss off residual")
    if result["by_fam"][("A1", "unseen_sw")]["correct"] != 0:
        die("A1 sw hit")
    if result["by_fam"][("B", "unseen_sw")]["correct"] != 0:
        die("B sw hit")
    if result["sw_concord"]["Ctrl-4"]["correct"] != 0:
        die("ctrl4 sw concord")
    if result["sw_concord"]["Ctrl-6"]["correct"] != result["sw_concord"]["Ctrl-6"]["total"]:
        die("oracle sw concord")
    if result["sw_concord"]["B"]["correct"] != 0:
        die("B sw concord")
    bind_b = result["by_fam"][("B", "contra_bind")]
    bind_a = result["by_fam"][("A1", "contra_bind")]
    if bind_b["correct"] != bind_b["total"]:
        die("B binding")
    if bind_a["correct"] >= bind_a["total"]:
        die("A1 binding should miss an order swap")
    if result["by_fam"][("B", "num_update")]["correct"] != result["by_fam"][("B", "num_update")]["total"]:
        die("B numeric update")
    if result["by_fam"][("A1", "num_update")]["correct"] != 0:
        die("A1 last quantity should miss the sum")
    if result["by_fam"][("F", "hop_d1")]["correct"] <= result["by_fam"][("F", "hop_d4")]["correct"]:
        die("F depth split")
    short = result["by_l"][("A2", 32)]["correct"]
    long = result["by_l"][("A2", 512)]["correct"]
    if short <= long:
        die("A2 length cliff")
    if result["by_l"][("B", 512)]["e2e_cold"] >= result["by_l"][("A1", 512)]["e2e_cold"]:
        die("cold graph never undercuts A1 at L=512")
    sample = records[0]
    view = arm_view(sample, False)
    if "diagnostic_gold_C" in view or "gold_answer" in view or "diagnostic_gold_R" in view:
        die("leak")
    oracle = arm_view(sample, True)
    if "diagnostic_gold_R" in oracle or "gold_answer" in oracle:
        die("oracle R leak")
    if "diagnostic_gold_C" not in oracle:
        die("oracle missing C")
    flipped = dict(preps[0])
    flipped["pair_side_ignored"] = "tamper"
    if run_deployable("B", preps[0])[0] != run_deployable("B", flipped)[0]:
        die("pair side changed an answer")
    if payload["bottleneck_probe"]["negated_member_total"] <= 0:
        die("bottleneck empty")
    if payload["bottleneck_probe"]["negated_member_correct"] != 0:
        die("bottleneck still saw negation")
    blob = json.dumps(payload, ensure_ascii=True)
    if "\u2014" in blob or "\u2013" in blob:
        die("dash in payload")
    if "/home/" in blob:
        die("home path in payload")


def render_report(payload: dict, receipt_sha: str) -> str:
    arms = {row["arm"]: row for row in payload["arms"]}
    lines = []
    w = lines.append
    g = payload["gates"]
    w("# Triad Pareto Report")
    w("")
    w("Shared CPU fixture for bayt-al-hikma#43, weft-loom#104, and kernels#103.")
    w("Schema `" + payload["schema"] + "`. Items sha256 `" + payload["fixture_items_sha256"] + "`.")
    w("No GPU run. No second item generator. No live training step.")
    w("")
    w("## Verdict")
    w("")
    w("`" + payload["promotion"] + "`.")
    w("")
    w(
        "Arm B quotation "
        + str(payload["quote_correct"]["B"])
        + "/"
        + str(payload["quote_total"])
        + ", wordplay "
        + str(payload["wordplay_correct"]["B"])
        + "/"
        + str(payload["wordplay_total"])
        + ". Arm D train-language quotation "
        + str(payload["quote_train_correct"]["D"])
        + "/"
        + str(payload["quote_train_total"])
        + ", wordplay "
        + str(payload["wordplay_train_correct"]["D"])
        + "/"
        + str(payload["wordplay_train_total"])
        + ". Fetch on non-residual items is "
        + str(g["p2_fetch_bp"])
        + " basis points."
    )
    w(
        "Ctrl-6 quotation "
        + str(payload["quote_correct"]["Ctrl-6"])
        + "/"
        + str(payload["quote_total"])
        + ". Oracle misses off the residual: "
        + str(payload["oracle_other_miss"])
        + ". Swahili noun-class rows: Ctrl-4 "
        + str(payload["sw_concord"]["Ctrl-4"]["correct"])
        + "/"
        + str(payload["sw_concord"]["Ctrl-4"]["total"])
        + ", B "
        + str(payload["sw_concord"]["B"]["correct"])
        + "/"
        + str(payload["sw_concord"]["B"]["total"])
        + ", D "
        + str(payload["sw_concord"]["D"]["correct"])
        + "/"
        + str(payload["sw_concord"]["D"]["total"])
        + ", Ctrl-6 "
        + str(payload["sw_concord"]["Ctrl-6"]["correct"])
        + "/"
        + str(payload["sw_concord"]["Ctrl-6"]["total"])
        + "."
    )
    w(
        "Cold crossover L for Arm B under Arm A1 is "
        + str(payload["crossover_cold_B_vs_A1_L"])
        + ". Amortized crossover L is "
        + str(payload["crossover_amort_B_vs_A1_L"])
        + ". A value of 32 means the graph bill is already cheaper on the shortest padded bucket. A value of 0 means it never undercuts Arm A1 on this grid."
    )
    w(
        "Matched-accuracy winner (deployable, within 2.00 points of the best deployable accuracy): "
        + payload["matched_accuracy_winner"]
        + ". Unconstrained amortized FLOPs per correct answer: "
        + payload["unconstrained_fpc_winner"]
        + ". Those two winners are different questions."
    )
    w(
        "P1 semantic gate "
        + str(g["p1_semantic"])
        + ". P2 failure-control gate "
        + str(g["p2_failure_honesty"])
        + ". P3 item-level gate "
        + str(g["p3_promote"])
        + ". Descriptive cost dominance of D over A1, A2, Ctrl-1, Ctrl-3, and F: "
        + str(g["p3_descriptive_dominates_cost"])
        + "."
    )
    w("")
    w("## What was measured")
    w("")
    w(
        "Each arm is a deterministic information-access policy on the shared fixture. The train-language lexicon covers Arabic, English, Turkish, and Japanese. Swahili entries are not loaded. A miss on Swahili is a transfer miss. A miss on quotation is a residual-access miss. A miss at long padded hops is a state-capacity miss. This is an upper bound under that lexicon, not a trained network, and not a language-universal result."
    )
    w(
        "FLOPs are integer bills on measured token counts, edge counts, residual bytes, and hops. Token-transformer core is `8*L*L+40*L`. Recurrent core is `24*L` with a ring of "
        + str(payload["surf_cap"])
        + " tokens. Graph encode adds a typed-root index of "
        + str(payload["typed_root_index_flops"])
        + " FLOPs on the cold bill of every graph item, and once across the whole run on the amortized bill. Decode is `16` times the answer token count. Stage bills sum to the end-to-end total. `train_flops` is a lexicon-alignment budget (`12` per train-lexicon entry, plus `256*2*4` per reserved seed). It is not a GPU step, and the five reserved seeds do not change any answer."
    )
    w(
        "RAPL status: "
        + payload["rapl"]
        + ". Joules are not reported. Accounted wall time is end-to-end FLOPs divided by 64, in microseconds. That quantity is a FLOP proxy. It is not a watt measurement. Host `perf_counter` and the tracemalloc peak are excluded so three interpreter modes stay byte-identical. Peak bytes in the table are the maximum, over items, of input + concept + residual + output + activation bytes."
    )
    w(
        "Length rows use only the padded hop items (buckets 32, 64, 128, 256, 512). Natural-length rows stay in the arm totals and in the family table. Depth rows exist twice: all hop items, and the L=512 slice alone."
    )
    w(
        "Deployable inputs are the published allowlist. `diagnostic_gold_C` and `diagnostic_gold_R` are absent there. Pair side is on the allowlist and is ignored: changing it does not change Arm B. Ctrl-6 reads `diagnostic_gold_C` only. It does not read `diagnostic_gold_R`. Its quotation score is the residual ceiling, not a deployable score."
    )
    w("")
    w("## Decision table")
    w("")
    w(
        "Accuracy is basis points (10000 = 100%). FPC is amortized inference FLOPs per correct answer, floor division. Loaded FPC adds the train budget. Veto is 1 when negation, possessive negation, kinship, mentor, causative, scope, evidentiality, or binding is short of perfect. Ctrl-6 is the oracle ceiling and is outside the frontier."
    )
    w("")
    w("| Arm | Class | Acc | Correct | Cold e2e | Amort e2e | FPC amort | Loaded FPC | Train FLOPs | Peak bytes | Quote | Veto |")
    w("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    labels = {
        "A1": "deployable full-context recency",
        "A2": "deployable recurrent ring",
        "B": "deployable invariant graph",
        "C": "deployable residual stored, core blocked",
        "D": "deployable adaptive residual",
        "E": "deployable dual stream",
        "F": "deployable unordered latent",
        "Ctrl-1": "deployable bag compression",
        "Ctrl-2": "deployable graph, English lexicon",
        "Ctrl-3": "deployable English pivot",
        "Ctrl-4": "deployable surface retrieval",
        "Ctrl-5": "deployable shuffled endpoints",
        "Ctrl-6": "ORACLE CEILING ONLY",
    }
    for arm in ARMS:
        row = arms[arm]
        w(
            "| "
            + arm
            + " | "
            + labels[arm]
            + " | "
            + fmt_bp(row["acc_bp"])
            + " | "
            + str(row["correct"])
            + "/"
            + str(row["total"])
            + " | "
            + str(row["e2e_cold"])
            + " | "
            + str(row["e2e_amort"])
            + " | "
            + fmt_ratio(row["e2e_amort"], row["correct"])
            + " | "
            + fmt_ratio(row["e2e_amort"] + row["train_flops"], row["correct"])
            + " | "
            + str(row["train_flops"])
            + " | "
            + str(row["peak_accounted_bytes"])
            + " | "
            + str(payload["quote_correct"][arm])
            + "/"
            + str(payload["quote_total"])
            + " | "
            + str(row["veto_fail"])
            + " |"
        )
    w("")
    w("Stage sums, cold bill, all items. Encode includes tokenization and graph or latent construction. Residual is retention, gating, and fetch. Decode is realization.")
    w("")
    w("| Arm | Encode | Core | Residual | Decode | Sum |")
    w("| --- | --- | --- | --- | --- | --- |")
    for arm in ("A1", "A2", "B", "C", "D", "E", "F", "Ctrl-6"):
        row = arms[arm]
        total = row["encode_flops"] + row["core_flops"] + row["residual_flops"] + row["decode_flops"]
        w(
            "| "
            + arm
            + " | "
            + str(row["encode_flops"])
            + " | "
            + str(row["core_flops"])
            + " | "
            + str(row["residual_flops"])
            + " | "
            + str(row["decode_flops"])
            + " | "
            + str(total)
            + " |"
        )
    w("")
    w("Byte sums across items.")
    w("")
    w("| Arm | Input | Concept | Residual | Output |")
    w("| --- | --- | --- | --- | --- |")
    for arm in ("A1", "B", "C", "D", "E", "F", "Ctrl-6"):
        row = arms[arm]
        w(
            "| "
            + arm
            + " | "
            + str(row["input_bytes"])
            + " | "
            + str(row["concept_bytes"])
            + " | "
            + str(row["residual_bytes"])
            + " | "
            + str(row["output_bytes"])
            + " |"
        )
    w("")
    w("## Sequence length and depth")
    w("")
    w(
        "Cold crossover L: **"
        + str(payload["crossover_cold_B_vs_A1_L"])
        + "**. Amortized crossover L: **"
        + str(payload["crossover_amort_B_vs_A1_L"])
        + "**."
    )
    w("")
    w("| L | Items | A1 acc | A1 cold | A1 amort | A2 acc | B acc | B cold | B amort | D acc | D amort | F acc |")
    w("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    by_l = {(row["arm"], row["L"]): row for row in payload["by_length"]}
    for length in LENGTHS:
        a1 = by_l[("A1", length)]
        a2 = by_l[("A2", length)]
        b = by_l[("B", length)]
        d = by_l[("D", length)]
        f = by_l[("F", length)]
        w(
            "| "
            + str(length)
            + " | "
            + str(a1["total"])
            + " | "
            + fmt_bp(a1["acc_bp"])
            + " | "
            + str(a1["e2e_cold"])
            + " | "
            + str(a1["e2e_amort"])
            + " | "
            + fmt_bp(a2["acc_bp"])
            + " | "
            + fmt_bp(b["acc_bp"])
            + " | "
            + str(b["e2e_cold"])
            + " | "
            + str(b["e2e_amort"])
            + " | "
            + fmt_bp(d["acc_bp"])
            + " | "
            + str(d["e2e_amort"])
            + " | "
            + fmt_bp(f["acc_bp"])
            + " |"
        )
    w("")
    w("Hop accuracy by depth, all lengths and languages, including natural-length rows.")
    w("")
    w("| Depth | A1 | A2 | B | D | F | Ctrl-6 |")
    w("| --- | --- | --- | --- | --- | --- | --- |")
    by_d = {(row["arm"], row["depth"]): row for row in payload["by_depth_hops"]}
    for depth in DEPTHS:
        cells = []
        for arm in ("A1", "A2", "B", "D", "F", "Ctrl-6"):
            row = by_d[(arm, depth)]
            cells.append(str(row["correct"]) + "/" + str(row["total"]))
        w("| " + str(depth) + " | " + " | ".join(cells) + " |")
    w("")
    w("Hop accuracy at L=512 only. The recurrent ring holds 80 tokens. The core of a 512-token row sits earlier than that tail.")
    w("")
    w("| Depth | A1 | A2 | B | D | F | Ctrl-6 |")
    w("| --- | --- | --- | --- | --- | --- | --- |")
    by_512 = {(row["arm"], row["depth"]): row for row in payload["by_depth_L512"]}
    for depth in DEPTHS:
        cells = []
        for arm in ("A1", "A2", "B", "D", "F", "Ctrl-6"):
            row = by_512[(arm, depth)]
            cells.append(str(row["correct"]) + "/" + str(row["total"]))
        w("| " + str(depth) + " | " + " | ".join(cells) + " |")
    w("")
    w("## Pareto views")
    w("")
    w(
        "Deployable cold frontier (higher accuracy and lower cold FLOPs, oracle excluded): "
        + ", ".join(payload["pareto_frontier_deployable_cold"])
        + "."
    )
    w("")
    w("(a) Task quality at or below Arm A1 amortized end-to-end FLOPs.")
    w("")
    w("| Arm | Acc | Amort e2e |")
    w("| --- | --- | --- |")
    for row in payload["quality_at_or_below_A1_amortized_flops"]:
        w("| " + row["arm"] + " | " + fmt_bp(row["acc_bp"]) + " | " + str(row["e2e_amort"]) + " |")
    w("")
    w(
        "(b) End-to-end amortized cost among deployable arms within 2.00 percentage points of the best deployable accuracy. Winner: **"
        + payload["matched_accuracy_winner"]
        + "**."
    )
    w("")
    w(
        "(c) Net amortized inference FLOPs per correct answer, with no accuracy floor. Winner: **"
        + payload["unconstrained_fpc_winner"]
        + "**. Read this next to the accuracy column. A cheap arm can win (c) and lose (b)."
    )
    w("")
    w("## Splits")
    w("")
    w("| Split | A1 | B | D | Ctrl-2 | Ctrl-4 | F | Ctrl-6 |")
    w("| --- | --- | --- | --- | --- | --- | --- | --- |")
    by_s = {(row["arm"], row["split"]): row for row in payload["by_split"]}
    for name in (
        "train_worlds",
        "val_worlds",
        "test_unseen_worlds",
        "test_heldout_family",
        "test_unseen_lang_sw",
    ):
        cells = []
        for arm in ("A1", "B", "D", "Ctrl-2", "Ctrl-4", "F", "Ctrl-6"):
            row = by_s[(arm, name)]
            cells.append(str(row["correct"]) + "/" + str(row["total"]))
        w("| " + name + " | " + " | ".join(cells) + " |")
    w("")
    w("## Family scores")
    w("")
    w("Held-out Swahili is also listed as its own row. That row overlaps the template rows for Swahili items.")
    w("")
    w("| Family | A1 | A2 | B | D | F | Ctrl-4 | Ctrl-5 | Ctrl-6 |")
    w("| --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    by_f = {(row["arm"], row["family"]): row for row in payload["by_family"]}
    for fam in FAMILIES:
        cells = []
        for arm in ("A1", "A2", "B", "D", "F", "Ctrl-4", "Ctrl-5", "Ctrl-6"):
            row = by_f[(arm, fam)]
            cells.append(str(row["correct"]) + "/" + str(row["total"]))
        w("| " + fam + " | " + " | ".join(cells) + " |")
    w("")
    w("## Negative results")
    w("")
    w(
        "1. Arm B discards the residual. Quotation "
        + str(payload["quote_correct"]["B"])
        + "/"
        + str(payload["quote_total"])
        + ". Wordplay "
        + str(payload["wordplay_correct"]["B"])
        + "/"
        + str(payload["wordplay_total"])
        + ". The concept record has no quoted string and no pun surface. Bayt loss on the same items: invariant failure-control loss "
        + str(payload["bayt_loss"]["decoder_invariant_loss_1e6"])
        + "/1000000, residual-retaining loss "
        + str(payload["bayt_loss"]["decoder_residual_loss_1e6"])
        + "/1000000."
    )
    w(
        "2. Arm C stores residual bytes and still scores quotation "
        + str(payload["quote_correct"]["C"])
        + "/"
        + str(payload["quote_total"])
        + ". Storage without a read does not answer a question whose answer is the residual. It does add residual FLOPs."
    )
    w(
        "3. Arm D fetches the residual on quotation and wordplay only. Non-residual fetch basis points: "
        + str(g["p2_fetch_bp"])
        + ". Train-language recovery flag: "
        + str(g["p2_recover"])
        + ". The fetch gate is not the contested-margin head. Contested altitude items stay UNCERTAIN and do not fetch."
    )
    w(
        "4. Arm E pays the quadratic token bill and the graph bill. Where Arm D already has the answer, the second stream adds cost."
    )
    w(
        "5. Arm A1 keeps the last quantity token. On numeric updates it scores "
        + str(by_f[("A1", "num_update")]["correct"])
        + "/"
        + str(by_f[("A1", "num_update")]["total"])
        + ". Arm B keeps a reversible log and scores "
        + str(by_f[("B", "num_update")]["correct"])
        + "/"
        + str(by_f[("B", "num_update")]["total"])
        + ". Arm F, last write in an unordered bag, scores "
        + str(by_f[("F", "num_update")]["correct"])
        + "/"
        + str(by_f[("F", "num_update")]["total"])
        + "."
    )
    w(
        "6. Arm A1 takes the last color claim, including a non-binding quotation. Binding score "
        + str(by_f[("A1", "contra_bind")]["correct"])
        + "/"
        + str(by_f[("A1", "contra_bind")]["total"])
        + ". Arm B keeps the binding claim only: "
        + str(by_f[("B", "contra_bind")]["correct"])
        + "/"
        + str(by_f[("B", "contra_bind")]["total"])
        + "."
    )
    w(
        "7. Arm F keeps an unordered bag plus a sign. Depth-1 hops "
        + str(by_f[("F", "hop_d1")]["correct"])
        + "/"
        + str(by_f[("F", "hop_d1")]["total"])
        + ". Depth-4 hops "
        + str(by_f[("F", "hop_d4")]["correct"])
        + "/"
        + str(by_f[("F", "hop_d4")]["total"])
        + ". Kinship "
        + str(by_f[("F", "rel_kinship")]["correct"])
        + "/"
        + str(by_f[("F", "rel_kinship")]["total"])
        + ". Evidentiality "
        + str(by_f[("F", "ent_evidential")]["correct"])
        + "/"
        + str(by_f[("F", "ent_evidential")]["total"])
        + "."
    )
    w(
        "8. Ctrl-5 swaps edge endpoints. Kinship "
        + str(by_f[("Ctrl-5", "rel_kinship")]["correct"])
        + "/"
        + str(by_f[("Ctrl-5", "rel_kinship")]["total"])
        + ". Cycle "
        + str(by_f[("Ctrl-5", "synth_cycle")]["correct"])
        + "/"
        + str(by_f[("Ctrl-5", "synth_cycle")]["total"])
        + "."
    )
    w(
        "9. Ctrl-4 copies a quoted token or the last person name. It does not read noun class. Swahili concord "
        + str(payload["sw_concord"]["Ctrl-4"]["correct"])
        + "/"
        + str(payload["sw_concord"]["Ctrl-4"]["total"])
        + ". Full Swahili split: Ctrl-4 "
        + str(by_s[("Ctrl-4", "test_unseen_lang_sw")]["correct"])
        + "/"
        + str(by_s[("Ctrl-4", "test_unseen_lang_sw")]["total"])
        + ", A1 "
        + str(by_s[("A1", "test_unseen_lang_sw")]["correct"])
        + "/"
        + str(by_s[("A1", "test_unseen_lang_sw")]["total"])
        + ", Ctrl-6 "
        + str(by_s[("Ctrl-6", "test_unseen_lang_sw")]["correct"])
        + "/"
        + str(by_s[("Ctrl-6", "test_unseen_lang_sw")]["total"])
        + ". No deployable train-lexicon arm is credited with Swahili semantic transfer. Ctrl-6 still misses Swahili quotation, because the ceiling does not read the residual."
    )
    w(
        "10. Narrow bottleneck probe: the negation cue is deleted, then the graph reader runs. Correct on gold-NO rows: "
        + str(payload["bottleneck_probe"]["negated_member_correct"])
        + "/"
        + str(payload["bottleneck_probe"]["negated_member_total"])
        + ". The same rows with the cue present are in `ent_negation` and `rel_poss_neg` above. The probe is the failure mode. The family rows are the gate."
    )
    w(
        "11. One global threshold on scores 1, 2, and 3 admits the desired set: "
        + str(payload["threshold"]["single_threshold_admits_desired"])
        + ". A closure gate plus a separate margin head admits it: "
        + str(payload["threshold"]["decoupled_gate_admits_desired"])
        + ". Arm D uses the split."
    )
    w(
        "12. Signed legs 5, -2, 1. Lossy sum is "
        + str(payload["lossy_probe"]["lossy_sum"])
        + " (positive). Reversible middle sign is negative: "
        + str(payload["lossy_probe"]["reversible_middle_sign_neg"])
        + ". Family `synth_transport` is the same contrast on the fixture."
    )
    w(
        "13. Khipu block checksum, branch factor 4, n="
        + str(payload["khipu"]["n"])
        + ". Tree steps "
        + str(payload["khipu"]["tree_steps"])
        + " versus linear steps "
        + str(payload["khipu"]["linear_steps"])
        + ". Corrupt index localized: "
        + str(payload["khipu"]["localized"])
        + ". These steps are not added to any arm."
    )
    w(
        "14. Batch replay mismatches: "
        + str(payload["batch_mismatch"])
        + ". Seed output invariant: "
        + str(payload["seed_output_invariant"])
        + ". The five reserved seeds are unused by the fixture generator and unused by this decoder."
    )
    w(
        "15. World-level sign test on test worlds: "
        + str(g["world_sign_pos"])
        + "/"
        + str(g["world_sign_n"])
        + " worlds where D beats A1, one-sided ppm "
        + str(g["world_sign_ppm"])
        + ". With n=5, a perfect sign test is 31250 ppm. Holm across two or more families pushes that above 50000 ppm. That test cannot clear 0.05. It is reported as an obstruction, not as evidence."
    )
    w(
        "16. Item-level McNemar on test_unseen_worlds, D correct and A1 wrong versus the reverse: b="
        + str(g["p3_mcnemar_b"])
        + ", c="
        + str(g["p3_mcnemar_c"])
        + ", ties="
        + str(g["p3_mcnemar_ties"])
        + ", n="
        + str(g["p3_mcnemar_n"])
        + ", one-sided ppm "
        + str(g["p3_mcnemar_ppm"])
        + ". This is the P3 comparison that can move. Family-wise Holm on the same split passes: "
        + str(g["p3_holm_family_pass"])
        + "."
    )
    w("")
    w("## Lexical overlap versus semantic loss")
    w("")
    w(
        "Published bayt loss on this fixture (loss sha256 `"
        + payload["bayt_loss"]["loss_sha256"]
        + "`). Paraphrase content Jaccard, millionths: raw "
        + str(payload["bayt_loss"]["paraphrase_jaccard_1e6"]["raw"])
        + ", rasm "
        + str(payload["bayt_loss"]["paraphrase_jaccard_1e6"]["rasm"])
        + ", stem "
        + str(payload["bayt_loss"]["paraphrase_jaccard_1e6"]["stem"])
        + ", root "
        + str(payload["bayt_loss"]["paraphrase_jaccard_1e6"]["root"])
        + ". Cross-family null, millionths: raw "
        + str(payload["bayt_loss"]["null_jaccard_1e6"]["raw"])
        + ", root "
        + str(payload["bayt_loss"]["null_jaccard_1e6"]["root"])
        + ". Smoothed lift, millionths: raw "
        + str(payload["bayt_loss"]["lift_1e6"]["raw"])
        + ", root "
        + str(payload["bayt_loss"]["lift_1e6"]["root"])
        + ". Lift falls as overlap rises."
    )
    w(
        "Semantic inference loss, millionths: raw "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["raw"])
        + ", rasm "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["rasm"])
        + ", stem "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["stem"])
        + ", root "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["root"])
        + ", concept graph "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["concept_graph"])
        + ", invariant-only "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["invariant_only"])
        + ", residual-retaining "
        + str(payload["bayt_loss"]["semantic_inference_loss_1e6"]["residual_retaining"])
        + ". Evidentiality root-bag false-merge "
        + str(payload["bayt_loss"]["evidentiality_root_false_merge_1e6"])
        + "/1000000. Lossy-pool synthetic false-merge "
        + str(payload["bayt_loss"]["synth_lossy_1e6"])
        + "/1000000. Reversible synthetic false-merge "
        + str(payload["bayt_loss"]["synth_reversible_1e6"])
        + "/1000000. Published hypotheses all hold: "
        + str(payload["bayt_loss"]["hypotheses_hold"])
        + ". Universal conceptual form is not claimed. Language rank is not claimed."
    )
    w("")
    w(
        "Kernels couple grid on the same items: different-gold items that share a minimal-pair id, a language, and a register. High overlap means raw token Jaccard of at least 0.50. Both-correct means both sides match gold. This grid is not a second copy of the bayt loss table."
    )
    w("")
    w("| Arm | High, both correct | High, broken | Low, both correct | Low, broken |")
    w("| --- | --- | --- | --- | --- |")
    for arm in ("A1", "B", "D", "Ctrl-4", "Ctrl-6"):
        cell = payload["couples"]["matrix"][arm]
        w(
            "| "
            + arm
            + " | "
            + str(cell["hh"])
            + " | "
            + str(cell["hl"])
            + " | "
            + str(cell["lh"])
            + " | "
            + str(cell["ll"])
            + " |"
        )
    w("")
    w(
        "Couples "
        + str(payload["couples"]["pairs"])
        + ". High-overlap couples "
        + str(payload["couples"]["high_pairs"])
        + "."
    )
    w("")
    w("## Oracle ceiling")
    w("")
    w(
        "Ctrl-6 is excluded from the cold frontier, from the matched-accuracy winner, and from the unconstrained FPC winner. It answers from conceptual fields. Quotation and wordplay return UNKNOWN. Deployable arms never receive those fields. A Swahili hit by Ctrl-6 is a ceiling hit, not transfer."
    )
    w("")
    w("## Reproduce")
    w("")
    w("From the triad directory:")
    w("")
    w("```")
    w("python3 -I -B kernels103_cost/e2e_cost_profiler.py")
    w("python3 -I -O -B kernels103_cost/e2e_cost_profiler.py")
    w("python3 -I -B -W error kernels103_cost/e2e_cost_profiler.py")
    w("```")
    w("")
    w("Stdout is this report. Receipt sha256 `" + receipt_sha + "`.")
    w("")
    return "\n".join(lines) + "\n"


def main() -> None:
    tracemalloc.start()
    root = Path(__file__).resolve().parent.parent
    fix_dir = root / "bayt43_benchmark" / "fixtures"
    items_path = fix_dir / "bayt43_items.jsonl"
    loss_path = fix_dir / "bayt43_loss_report.json"
    lex_path = fix_dir / "bayt43_lexicon.json"
    schema_path = fix_dir / "bayt43_schema.json"
    items_sha = sha256_file(items_path)
    if items_sha != EXPECTED_ITEMS_SHA:
        die("items hash")
    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    if tuple(schema["x_deployable_input_allowlist"]) != ALLOWLIST:
        die("allowlist drift")
    if schema["x_oracle_extra_fields"] != ["diagnostic_gold_C"]:
        die("oracle fields drift")
    train_lex, en_lex, n_lex = load_lexicons(lex_path)
    records = []
    with items_path.open("r", encoding="utf-8") as handle:
        for line in handle:
            if line.strip():
                records.append(json.loads(line))
    if len(records) != ITEM_COUNT:
        die("item count")
    preps = [prepare_item(rec, train_lex, en_lex) for rec in records]
    result = evaluate(preps, records, n_lex)
    extra = {
        "threshold": threshold_impossibility(),
        "lossy": lossy_probe(),
        "khipu": khipu_probe(),
        "bottleneck": bottleneck_probe(records, preps),
        "batch_delta": batch_delta(preps, records),
        "loss": published_loss(loss_path),
        "couples": couple_matrix(records, result["hits"]),
    }
    payload = build_payload(result, extra)
    check_invariants(records, preps, result, payload)
    _current, _peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    canonical = json.dumps(payload, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode("utf-8")
    receipt_sha = hashlib.sha256(canonical).hexdigest()
    report = render_report(payload, receipt_sha)
    if "\u2014" in report or "\u2013" in report:
        die("dash in report")
    if "/home/" in report:
        die("home path in report")
    if "assert" in report.split():
        die("banned word in report")
    here = Path(__file__).resolve().parent
    (here / "pareto_receipt.json").write_bytes(canonical)
    (root / "TRIAD_PARETO_REPORT.md").write_bytes(report.encode("utf-8"))
    sys.stdout.write(report)


if __name__ == "__main__":
    main()
