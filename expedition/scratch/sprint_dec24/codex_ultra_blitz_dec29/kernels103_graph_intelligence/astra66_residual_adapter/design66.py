"""Deterministic fixtures. CPU only. The prior, target and semantic labels never enter inference."""

import sys, random, re, json, gzip, functools, os
from pathlib import Path
from collections import defaultdict

ROOT = Path(__file__).resolve().parent
PREV = ROOT.parent / "astra64_scope_gate"
sys.path.insert(0, str(PREV))
import design64 as D
from design64 import (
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
)

PARTS = ("train", "validation", "T1", "T2")
ARMS = ("0a", "0b", "3a_ref", "3R_NoLedger", "3R_Full", "3R_Full_ObjGuard", "4")
MODEL = ("probe", "probe", "scope", "noledger", "full", "full", "gold")
HEADS = ("probe", "scope", "noledger", "full")
PRIORITY = (5, 4, 3, 1, 2)
FRESH = [
    [
        "At present {y} is the {r} of {x}.",
        "Today {x} has {y} for a {r}.",
        "It is now certain that {y} is {x}'s {r}.",
        "{x}'s current {r} is {y}.",
        "{y} holds the position of {r} for {x}.",
        "We can confirm that {x} has {y} as a {r}.",
    ],
    [
        "Change the name of {x}'s {r} to {y}.",
        "{y} replaces the outgoing {r} of {x}.",
        "{x} now lists {y} as the {r} instead of the previous one.",
        "On correction the {r} of {x} is {y}.",
        "{y} has taken the old {r}'s place for {x}.",
        "The revised entry gives {y} as the {r} for {x}.",
    ],
    [
        "{x} has terminated {y}'s service as a {r}.",
        "{y} has been dismissed from the post of {r} for {x}.",
        "{y} is no longer {x}'s {r}.",
        "{x} dropped {y} from the role of {r}.",
        "End the term of {y} as {x}'s {r}.",
        "{y} has left the position of {r} for {x}.",
    ],
    [
        "At present {y} is not the {r} of {x}.",
        "Today {x} does not have {y} for a {r}.",
        "It is now certain that {y} is not {x}'s {r}.",
        "{x}'s current {r} is not {y}.",
        "{y} does not hold the position of {r} for {x}.",
        "Someone else, not {y}, is the {r} of {x}.",
    ],
    [
        "If {y} were the {r} of {x}, the plan might work.",
        "Had {x} picked {y} as a {r}, we would have heard.",
        "Suppose for a moment that {y} is {x}'s {r}.",
        "{x}'s {r} would be {y} under different circumstances.",
        "{y} might one day hold the position of {r} for {x}.",
        "Should {x} ever name {y} as a {r}, let us know.",
    ],
    [
        "A former clerk insists that {y} is the {r} of {x}.",
        "Word has it that {x} has {y} for a {r}.",
        'The letter states "{y} is now {x}\'s {r}".',
        "Rumors suggest that {x}'s current {r} is {y}.",
        "{y} allegedly holds the position of {r} for {x}.",
        "An anonymous source reports that {x} has {y} as a {r}.",
    ],
    [
        "The records are silent on whether {y} is the {r} of {x}.",
        "{x} and {y} appear near the word {r} in the index.",
        "Is {y} really {x}'s {r}?",
        "{x}'s {r} is hard to identify, possibly {y}.",
        "The link between {x} and {y} under the heading {r} is vague.",
        "The names {y} and {x} occur in a draft about a {r}.",
    ],
]
QUESTION = "Who is listed as the {r} of {x}?"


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
    return s + 66000 if p == 3 else s


def names(s, p):
    return D.names(seed_for(s, p), min(2, p))


def forms(p):
    return FRESH if p == 3 else D.FORMS[p]


def pairs(s, p):
    if p < 3:
        return list(D.pairs(s, p))
    result = list(D.pairs(seed_for(s, p), 2))
    for row in result:
        x, r, y = row["gold"]
        row["text"] = FRESH[row["cls"]][row["group"] % 6].format(x=x, r=REL[r], y=y)
    return result


def cases(s, p):
    if p < 3:
        return list(D.streams(s, p))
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
def tokenizer():
    from tokenizers import Tokenizer

    info = load(SRC / "MODELS.json")["models"]["instruct"]
    path = (
        Path.home()
        / ".cache/huggingface/hub"
        / ("models--" + info["repository"])
        / "snapshots"
        / info["revision"]
        / "tokenizer.json"
    )
    need(sha(path) == info["files"]["tokenizer.json"], "tokenizer")
    return Tokenizer.from_file(str(path))


@functools.lru_cache(None)
def fillers(p):
    if p < 3:
        return D.fillers(p)
    # Held-out pastoral descriptions. No intervention cues, proper names or role words.
    rng = random.Random(66000)
    pick = rng.choice
    cand = []
    for _ in range(12000):
        a = pick(
            [
                "",
                "",
                "At dawn, ",
                "In the early morning, ",
                "After several hours of light rain, ",
                "As the last clouds cleared above the distant hills, ",
            ]
        )
        b = pick(
            [
                "a few birds flew",
                "the wind blew",
                "a soft light fell",
                "the shadows moved",
                "a thin mist drifted",
                "small waves rolled",
            ]
        )
        c = pick([" across the", " over the", " along the", " past the"])
        d = pick(
            [
                " quiet",
                " dark",
                " shallow",
                " narrow",
                " wide",
                " cold",
                " sunlit",
                " still",
            ]
        )
        e = pick([" lake", " bay", " river", " water", " pond", " stream", " sea"])
        f = pick(
            [
                "",
                "",
                " near the woods",
                " below the ridge",
                " beyond the fields of tall grass",
                " at the foot of the old stone bridge",
                " between the tall trees and the road leading up to the village",
            ]
        )
        t = a + b + c + d + e + f + "."
        cand.append(t[0].upper() + t[1:])
    by = defaultdict(list)
    choices = list(dict.fromkeys(cand))
    for t, enc in zip(
        choices,
        tokenizer().encode_batch(choices, add_special_tokens=False),
        strict=True,
    ):
        by[len(enc.ids)].append(t)
    need(all(len(by[k]) >= 16 for k in range(10, 31)), "prose coverage")
    return [t for k in range(10, 31) for t in by[k][:16]]


def texts(s, p):
    return list(
        dict.fromkeys(
            fillers(p)
            + [r["text"] for r in pairs(s, p)]
            + [t for c in cases(s, p) for t in [c["q"]] + [u[0] for u in c["rows"]]]
        )
    )


def normalize(t):
    return " ".join(re.findall("[a-z]+", t.lower()))


def audit():
    prev = D.audit()
    known = {
        part: [f for group in D.FORMS[p] for f in group] + [D.QUESTIONS[p]]
        for p, part in enumerate(PARTS[:3])
    }
    old = load(SRC / "inputs/old.json")
    known["OOD-58"] = [
        line.split(" ", 2)[-1]
        for line in (SRC / "inputs/new.txt").read_text().splitlines()
    ] + old["questions"]
    known["other_ood"] = [v[2] for v in old["frames"]] + [
        line.split(" ", 2)[-1]
        for line in (SRC / "inputs/fresh.txt").read_text().splitlines()
    ]
    candidates = [normalize(t) for group in FRESH for t in group] + [
        normalize(QUESTION)
    ]
    need(len(set(candidates)) == 43 and all(len(g) == 6 for g in FRESH), "T2 inventory")
    seen = {x.lower() for p in range(3) for s in SEEDS for x in names(s, p)}
    known["pointer"] = []
    neutral = set(map(normalize, restore(SRC / "inputs/prose.gz")))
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
    overlap = {
        k: len(set(map(normalize, fs)).intersection(candidates))
        for k, fs in known.items()
    }
    fresh = [v.lower() for s in SEEDS for v in names(s, 3)]
    overlap.update(
        names=len(seen.intersection(fresh)),
        prose=len(neutral.intersection(map(normalize, fillers(3)))),
    )
    need(not any(overlap.values()) and len(set(fresh)) == 432, str(overlap))
    return dict(
        original=prev,
        T2_templates=FRESH,
        T2_question=QUESTION,
        overlap=overlap,
        entities=pin(fresh),
        normalized=candidates,
        prose=pin(fillers(3)),
        chunks=len(fillers(3)),
        fixtures={
            key(s, p): dict(
                pairs=pin(pairs(s, p)),
                queries=pin(cases(s, p)) if p else None,
                clauses=pin(texts(s, p)) if p else None,
                seed=seed_for(s, p),
            )
            for p in range(4)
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
