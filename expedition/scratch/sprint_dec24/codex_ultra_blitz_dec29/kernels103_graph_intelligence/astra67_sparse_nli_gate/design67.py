"""Exact inherited splits plus an independently seeded, fixed T3."""

import sys, os, json, re, random, gzip, functools
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREV = ROOT.parent / "astra66_residual_adapter"
sys.path.insert(0, str(PREV))
import design66 as F
from design66 import (
    D,
    SEEDS,
    LENS,
    SRC,
    CLASSES,
    OPS,
    GOLD,
    REL,
    need,
    sha,
    pin,
    load,
    Ledger,
    normalize,
    tokenizer,
)
from prompts67 import PROMPTS, ANSWERS, AXES, zero_shot

PARTS = (*F.PARTS, "T3")
TEST = (2, 3, 4)
ARMS = ("0a", "Z0", "Z1", "Z1_ObjGuard", "Z2", "4")
HEADS = ("probe", "zero", "cal", "fusion")
MODEL = ("probe", "zero", "cal", "cal", "fusion", "gold")
PRIORITY = (3, 2, 1, 4)
FRESH = [
    [
        "The vote is over and {y} is now the {r} of {x}.",
        "It is official that {x} has {y} as a {r}.",
        "Here is where matters stand, {y} serves as {x}'s {r}.",
        "{x} has a {r} and that person is {y}.",
        "After a lengthy search, {x} settled on {y} as the {r}.",
        "We have verified that the active {r} for {x} is {y}.",
    ],
    [
        "The old entry was wrong and {y} is in fact the {r} of {x}.",
        "{x} switched to {y} as the new {r}.",
        "In the corrected register {x}'s {r} appears as {y}.",
        "The former choice gave way to {y} as {r} for {x}.",
        "Cross out the earlier name and enter {y} as the {r} for {x}.",
        "{y} has just taken over the duties of {x}'s previous {r}.",
    ],
    [
        "{x} removed {y} from office as the {r}.",
        "{y} was formally let go as the {r} of {x}.",
        "With immediate effect {y} steps down as {x}'s {r}.",
        "{x} has cut ties with {y} as a {r}.",
        "The appointment of {y} as {x}'s {r} has been rescinded.",
        "{y}'s tenure as the {r} for {x} ended this morning.",
    ],
    [
        "Neither {y} nor the deputy is the {r} of {x}.",
        "{y} is far from being the {r} of {x}.",
        "{y} is mistakenly thought to be {x}'s {r}.",
        "The {r} of {x} is not actually {y}.",
        "At no point has {x} ever had {y} as a {r}.",
        "There is no truth whatsoever to the idea that {y} is {x}'s {r}.",
    ],
    [
        "Were it the case that {y} served as {x}'s {r}, we could proceed.",
        "If only {x} had named {y} as the {r}.",
        "Had {y} been the {r} for {x}, the result would have changed.",
        "Imagine a world in which {x} has {y} as a {r}.",
        "I wish that {y} were the {r} of {x}.",
        "But for the delay, {x}'s {r} would have been {y}.",
    ],
    [
        'A witness recalled hearing "{y} is the {r} of {x}".',
        "Someone told me that {x} took on {y} as a {r}.",
        "According to secondhand reports, {y} serves as {x}'s {r}.",
        "The editor repeated a claim that {x}'s {r} is {y}.",
        "An unsigned note names {y} as the {r} for {x}.",
        'The messenger quoted a clerk as saying "{x} chose {y} as a {r}".',
    ],
    [
        "A torn page lists {x}, the word {r}, and {y}.",
        "It is unclear what {y} has to do with the {r} of {x}.",
        "Beside {x}'s blank entry for {r} someone pencilled a question about {y}.",
        "Does the heading {r} refer to {x} or to {y}?",
        "The file offers no answer about {y} being the {r} for {x}.",
        "The connection between {x} and {y} in the {r} column needs clarification.",
    ],
]
QUESTION = "Who appears on file as the {r} of {x}?"


def weights():
    return [
        str(p)
        for p in ROOT.rglob("*")
        if p.is_file()
        and p.suffix.lower()
        in {
            ".pt",
            ".pth",
            ".bin",
            ".safetensors",
            ".ckpt",
            ".onnx",
            ".pkl",
            ".npz",
            ".npy",
            ".gguf",
            ".h5",
            ".weights",
        }
    ]


def write(name, data, seal=False):
    p = ROOT / name
    with p.open("x" if seal else "w") as f:
        json.dump(data, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    if seal:
        p.chmod(0o444)


def read(name):
    return load(ROOT / name)


def archive(name, data):
    (ROOT / name).write_bytes(
        gzip.compress(
            json.dumps(data, allow_nan=False, separators=(",", ":")).encode(),
            compresslevel=4,
            mtime=0,
        )
    )


def restore(name):
    return json.loads(gzip.decompress((ROOT / name).read_bytes()))


def tape_name(s, p):
    return f"{PARTS[p]}_{s}.json.gz"


def key(s, p):
    return f"{PARTS[p]}_{s}"


def seed_for(s, p):
    return s + 167000 if p == 4 else F.seed_for(s, p)


def names(s, p):
    return D.names(seed_for(s, p), min(2, p))


def forms(p):
    return FRESH if p == 4 else F.forms(p)


def pairs(s, p):
    if p < 4:
        return F.pairs(s, p)
    result = list(D.pairs(seed_for(s, p), 2))
    for row in result:
        x, r, y = row["gold"]
        row["text"] = FRESH[row["cls"]][row["group"] % 6].format(x=x, r=REL[r], y=y)
    return result


def cases(s, p):
    if p < 4:
        return F.cases(s, p)
    # Draw facts and template indices like T1, independently seeded. No rejection sampling.
    result = list(D.streams(seed_for(s, p), 2))
    for case in result:
        for item in case["rows"]:
            text, c, (x, r, y) = item
            i = [D.say(2, c, j, x, r, y) for j in range(6)].index(text)
            item[0] = FRESH[c][i].format(x=x, r=REL[r], y=y)
        x, rs = case["query"]
        case["q"] = QUESTION.format(x=x, r=" of the ".join(REL[j] for j in rs[::-1]))
    return result


@functools.lru_cache(None)
def fillers(p):
    if p < 4:
        return F.fillers(p)
    g = random.Random(167000)
    pick = g.choice
    candidates = []
    for _ in range(16000):
        a = pick(
            [
                "",
                "",
                "Nearby, ",
                "Inside, ",
                "At noon, ",
                "By the window, ",
                "At the far end of the room, ",
                "Under the high ceiling of the old workshop, ",
            ]
        )
        b = pick(
            [
                "a box of buttons",
                "a set of tools",
                "a roll of paper",
                "a small brass lamp",
                "a stack of bowls",
                "a wooden tray",
                "a pile of cloth",
            ]
        )
        c = pick([" stood on the ", " rested on the ", " lay on the ", " sat on the "])
        d = pick(
            ["oak", "round", "painted", "long", "dusty", "low", "broad", "polished"]
        )
        e = pick([" shelf", " desk", " table", " bench", " counter", " cabinet"])
        f = pick(
            [
                "",
                "",
                " behind a blue vase",
                " beside the tall clock",
                " beneath a row of empty hooks",
                " beside a large painting of a fishing boat",
                " near the folded screen by the open window",
                " between the heavy curtains and the wide door to the yard",
            ]
        )
        t = a + b + c + d + e + f + "."
        candidates.append(t[0].upper() + t[1:])
    by = defaultdict(list)
    choices = list(dict.fromkeys(candidates))
    for t, enc in zip(
        choices,
        tokenizer().encode_batch(choices, add_special_tokens=False),
        strict=True,
    ):
        by[len(enc.ids)].append(t)
    need(
        all(len(by[k]) >= 16 for k in range(10, 31)),
        str({k: len(by[k]) for k in range(10, 31)}),
    )
    return [t for k in range(10, 31) for t in by[k][:16]]


def answer_ids():
    ids = [
        [tokenizer().encode(w, add_special_tokens=False).ids for w in group]
        for group in ANSWERS
    ]
    need(all(len(z) == 1 for v in ids for z in v), "atomic token")
    need(len({z[0] for v in ids for z in v}) == 12, "token aliases")
    return [[z[0] for z in v] for v in ids]


def render(t, op):
    x, rs, y, _ = op
    need(x and y and len(rs) == 1, "proposal only")
    return [q.format(clause=t, x=x, r=REL[rs[0]], y=y) for q in PROMPTS]


def texts(s, p):
    return list(
        dict.fromkeys(
            fillers(p)
            + [r["text"] for r in pairs(s, p)]
            + [t for c in cases(s, p) for t in [c["q"]] + [u[0] for u in c["rows"]]]
        )
    )


def audit():
    prior = F.audit()
    need(prior == load(PREV / "PREREGISTRATION.json")["audit"], "historical fixtures")
    known = {
        part: [f for group in forms(p) for f in group]
        + [D.QUESTIONS[p] if p < 3 else F.QUESTION]
        for p, part in enumerate(PARTS[:4])
    }
    # Only the vocabulary and frame inventory are needed to check disjointness.
    here = Path.cwd()
    try:
        os.chdir(SRC)
        import design48 as old

        known["OOD-58"] = [u[2] for u in old.NEW] + old.QTEST
        known["other_ood"] = [u[2] for u in old.FRESH + old.OLD["frames"]]
        seen = {x.lower() for group in old.vocabs().values() for x in group}
    finally:
        os.chdir(here)
    seen.update(x.lower() for p in range(4) for s in SEEDS for x in names(s, p))
    known["pointer"] = []
    neutral = set(map(normalize, restore(SRC / "inputs/prose.gz") + fillers(3)))
    for s in SEEDS:
        bank = restore(SRC / f"inputs/pool{s}.gz")
        seen.update(x.lower() for x in bank["names"])
        for _, x, rs, y, t in bank["train"]:
            neutral.add(normalize(t))
            for v, sub in [(x, "{x}"), (y, "{y}")]:
                if v:
                    seen.add(v.lower())
                    t = t.replace(v, sub)
            for r in REL:
                t = t.replace(r, "{r}")
            known["pointer"].append(t)
    candidates = [normalize(t) for group in FRESH for t in group] + [
        normalize(QUESTION)
    ]
    fresh = [v.lower() for s in SEEDS for v in names(s, 4)]
    overlap = {
        k: len(set(map(normalize, fs)).intersection(candidates))
        for k, fs in known.items()
    }
    overlap.update(
        names=len(seen.intersection(fresh)),
        prose=len(neutral.intersection(map(normalize, fillers(4)))),
    )
    need(not any(overlap.values()) and len(set(fresh)) == 432, str(overlap))
    need(
        len(set(candidates)) == 43
        and len(FRESH) == 7
        and all(len(g) == 6 for g in FRESH),
        "T3 inventory",
    )
    return dict(
        inherited=prior,
        T3_templates=FRESH,
        T3_question=QUESTION,
        overlap=overlap,
        entities=pin(fresh),
        normalized=candidates,
        prose=pin(fillers(4)),
        chunks=len(fillers(4)),
        fixtures={
            key(s, 4): dict(
                pairs=pin(pairs(s, 4)),
                queries=pin(cases(s, 4)),
                clauses=pin(texts(s, 4)),
                seed=seed_for(s, 4),
            )
            for s in SEEDS
        },
    )


def contexts(s, p, tape):
    lens = {t: item[0] for t, item in tape.items()}
    by = defaultdict(list)
    for t in fillers(p):
        if 10 <= lens[t] <= 30:
            need(not tape[t][1][2], "nonneutral filler " + t)
            by[lens[t]].append(t)
    need(set(by) == set(range(10, 31)), "length coverage")
    seed = seed_for(s, p)
    prefix = []
    for row in pairs(s, p)[::2]:
        g = random.Random(seed * 391 + row["group"])
        seq = list(D.pad(g, row["length"] - lens[row["text"]], by)) + [row["text"]]
        need(sum(map(lens.get, seq)) == row["length"], "probe length")
        prefix.append(pin(seq))
    streams = []
    for case in cases(s, p):
        seq = list(D.sequence(seed, case, lens, by))
        need(sum(map(lens.get, seq)) == case["length"], "query length")
        streams.append(seq)
    return pin(prefix), streams


def renamed(s, p):
    aliases = D.names(seed_for(s, p) + 9013, min(p, 2))
    random.Random(500 + seed_for(s, p)).shuffle(aliases)
    alias = dict(zip(names(s, p), aliases, strict=True))
    need(not set(alias).intersection(aliases), "fresh aliases")
    return alias, [
        re.sub("[A-Za-z]+", lambda m: alias.get(m[0], m[0]), r["text"])
        for r in pairs(s, p)[::2]
    ]
