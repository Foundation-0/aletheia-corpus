"""Fixed sampling frame. No neural runtime, scores or test-driven configuration."""

from pathlib import Path
import gzip, hashlib, itertools, json, random, re, sys

ROOT = Path(__file__).resolve().parent
SRC = ROOT.parents[1] / "astra58_gpu_prompt_cascade_512k"
sys.path.insert(0, str(SRC))
from ledger48 import Ledger, bits, decode, chain

SEEDS = (24017, 24043, 24089)
LENS = (4096, 8192, 16384)
PARTS = ("training", "validation", "test")
REL = ("mentor", "friend", "partner")
ARMS = (
    "Arm0_ExistingProbe",
    "Arm1_LocalMLP_Matched",
    "Arm2_LocalScopeTransformer_NoLedgerCond",
    "Arm3a_LocalScopeTransformer_Full",
    "Arm3b_LocalScopeTransformer_WithHsyv",
    "Arm4_AnnotatedCeiling",
)
CLASSES = (
    "AFFIRMATIVE_CURRENT",
    "EXPLICIT_CORRECTION",
    "EXPLICIT_REVOCATION",
    "NEGATED_STATEMENT",
    "HYPOTHETICAL_COUNTERFACTUAL",
    "QUOTED_ATTRIBUTED",
    "AMBIGUOUS_OR_OFFSCHEMA",
)
OPS = ("WRITE", "RETRACT", "REJECT", "ABSTAIN")
GOLD = (0, 0, 1, 2, 3, 3, 3)


def need(ok, why):
    if not ok:
        raise ValueError(why)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def pin(x):
    return hashlib.sha256(
        json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    ).hexdigest()


def load(p):
    return json.loads(Path(p).read_bytes())


def write(p, x):
    Path(p).write_text(json.dumps(x, sort_keys=True, indent=2, allow_nan=False) + "\n")


def weights():
    return sorted(
        str(p.relative_to(ROOT))
        for p in ROOT.rglob("*")
        if p.is_file()
        and p.suffix.lower()
        in (".pt", ".pth", ".safetensors", ".bin", ".ckpt", ".onnx")
    )


# Full surface forms. Each group has the same gold operands under all seven interventions.
FORMS = [
    [
        [
            "{y} is the {r} of {x}.",
            "{x} chose {y} as a {r}.",
            "{y} works as the {r} for {x}.",
            "{x} now has {y} as a {r}.",
            "For {x} the official {r} is {y}.",
            "{y} acts as {x}'s {r}.",
            "{x} relies on {y} as a {r}.",
            "{y} is officially {x}'s {r}.",
        ],
        [
            "Correction, {x} now has {y} as a {r}.",
            "The corrected {r} for {x} is {y}.",
            "{y} has just replaced the previous {r} of {x}.",
            "{x} now has a replacement {r}, {y}.",
            "Update the {r} of {x} to {y}.",
            "{x} has switched to {y} as a {r}.",
            "{y} is now the new {r} of {x} instead.",
            "The amended record names {y} as {x}'s {r}.",
        ],
        [
            "{y} no longer acts as {x}'s {r}.",
            "{x} removed {y} as a {r}.",
            "{y} stepped down as the {r} of {x}.",
            "{x} revoked the appointment of {y} as a {r}.",
            "Remove {y} as the {r} for {x}.",
            "{y} has ceased to be {x}'s {r}.",
            "The appointment of {y} as {x}'s {r} has ended.",
            "{y} resigned as {x}'s {r}.",
        ],
        [
            "{y} is not the {r} of {x}.",
            "{x} did not choose {y} as a {r}.",
            "{y} never worked as the {r} for {x}.",
            "{x} does not have {y} as a {r}.",
            "It is false that {x} relies on {y} as a {r}.",
            "{y} is not officially {x}'s {r}.",
            "It is incorrect that {y} acts as {x}'s {r}.",
            "{x} denies having {y} as a {r}.",
        ],
        [
            "Suppose {y} is the {r} of {x}.",
            "If {x} chose {y} as a {r}, things would change.",
            "Perhaps {y} works as the {r} for {x}.",
            "{x} could have {y} as a {r}.",
            "Imagine {y} acting as {x}'s {r}.",
            "If only {x} relied on {y} as a {r}.",
            "In a dream {y} became the {r} of {x}.",
            "{y} might be {x}'s {r}.",
        ],
        [
            'The note says "{y} is the {r} of {x}".',
            "They say {x} chose {y} as a {r}.",
            "A rumour holds that {y} works as the {r} for {x}.",
            "In a novel {x} has {y} as a {r}.",
            "A witness claims {y} acts as {x}'s {r}.",
            "A reporter wrote that {x} relies on {y} as a {r}.",
            "Someone alleged that {y} became the {r} of {x}.",
            "According to gossip {y} is officially {x}'s {r}.",
        ],
        [
            "It is unclear whether {y} is the {r} of {x}.",
            "The choice of {y} as a {r} for {x} is uncertain.",
            "The role of {y} as {x}'s {r} remains in doubt.",
            "{x} listed {y} under {r} with a question mark.",
            "The entry for {x} reads {r} and perhaps {y}.",
            "Whether {x} relies on {y} as a {r} is unknown.",
            "Records disagree about {y} being {x}'s {r}.",
            "No one knows if {y} is the {r} for {x}.",
        ],
    ],
    [
        [
            "{y} serves as the current {r} of {x}.",
            "{x} employs {y} as the regular {r}.",
            "{x} has selected {y} as the {r}.",
            "The person serving as {x}'s {r} is {y}.",
        ],
        [
            "{x} has a new {r} in place of the old one, {y}.",
            "The listing for {x}'s {r} was corrected to {y}.",
            "{y} takes over as {x}'s new {r}.",
            "Replace the entry for {x}'s {r} with {y}.",
        ],
        [
            "{y} has stopped serving as the {r} of {x}.",
            "{x} discharged {y} from the role of {r}.",
            "{y} quit as {x}'s {r}.",
            "{x} has withdrawn the appointment of {y} as a {r}.",
        ],
        [
            "{y} is not serving as the current {r} of {x}.",
            "{x} does not employ {y} as the regular {r}.",
            "{x} has not selected {y} as the {r}.",
            "It is a mistake to call {y} the {r} of {x}.",
        ],
        [
            "{y} could serve as the current {r} of {x}.",
            "What if {x} employed {y} as the regular {r}?",
            "Supposing {x} selected {y} as the {r}.",
            "In theory {y} might be {x}'s {r}.",
        ],
        [
            "A visitor claims {y} serves as the {r} of {x}.",
            "It is said that {x} employs {y} as the regular {r}.",
            "A book says {x} selected {y} as the {r}.",
            'He wrote "{y} is the current {r} of {x}".',
        ],
        [
            "The claim that {y} serves as the {r} of {x} is disputed.",
            "The file is unclear about {x} employing {y} as the regular {r}.",
            "Was {y} selected as the {r} for {x} or someone else?",
            "It remains unknown if {y} is {x}'s {r}.",
        ],
    ],
    [
        [
            "{y} is currently the {r} for {x}.",
            "{x} has appointed {y} as the new {r}.",
            "As things stand {y} serves as {x}'s {r}.",
            "For the time being {x} counts on {y} as a {r}.",
            "The {r} chosen by {x} is indeed {y}.",
            "{x}'s {r} is {y}.",
        ],
        [
            "{y} is the replacement {r} for {x}.",
            "{x} has changed the {r} on file to {y}.",
            "Amend the record so {y} is {x}'s {r}.",
            "From now on {x} has {y} as a {r} instead.",
            "The correct name for {x}'s {r} is now {y}.",
            "{y} succeeds the former {r} of {x}.",
        ],
        [
            "{y} is no longer the {r} for {x}.",
            "{x} has dismissed {y} as the {r}.",
            "As of today {y} is relieved of duty as {x}'s {r}.",
            "Strike {y} from the record as the {r} of {x}.",
            "The term of {y} as {x}'s {r} is over.",
            "{y} has resigned as the {r} for {x}.",
        ],
        [
            "{y} is not currently the {r} for {x}.",
            "{x} has never appointed {y} as the new {r}.",
            "It is not the case that {y} serves as {x}'s {r}.",
            "{x} does not count on {y} as a {r}.",
            "The {r} chosen by {x} is certainly not {y}.",
            "{x}'s {r} is not {y}.",
        ],
        [
            "Were {y} the {r} for {x}, things would differ.",
            "{x} would have appointed {y} as the new {r} if possible.",
            "Consider the possibility that {y} serves as {x}'s {r}.",
            "If {x} counted on {y} as a {r}, we would know.",
            "The {r} chosen by {x} might have been {y}.",
            "{x}'s {r} could well be {y}.",
        ],
        [
            'The diary reads "{y} is currently the {r} for {x}".',
            "A neighbour says {x} has appointed {y} as the new {r}.",
            "The rumour is that {y} serves as {x}'s {r}.",
            "A fictional account has {x} counting on {y} as a {r}.",
            "The paper claims the {r} chosen by {x} is {y}.",
            "She said that {x}'s {r} is {y}.",
        ],
        [
            "There is doubt as to whether {y} is the {r} for {x}.",
            "It is undecided whether {x} will appoint {y} as the new {r}.",
            "The notes conflict on whether {y} serves as {x}'s {r}.",
            "We cannot tell if {x} counts on {y} as a {r}.",
            "The identity of {x}'s {r}, possibly {y}, is unresolved.",
            "{x}'s {r} may or may not be {y}.",
        ],
    ],
]
QUESTIONS = [
    "Tell me the name of the {r} of {x}?",
    "Who is currently the {r} of {x}?",
    "Could you name the {r} of {x}?",
]


def names(seed, part):
    # Independent uniform samples. No split or class prefix is encoded in the names.
    g = random.Random(seed * 613 + part)
    v = []
    while len(v) < 144:
        x = "".join(
            g.choice("bcdfghjklmnprstvwz" if i % 2 == 0 else "aeiou") for i in range(7)
        ).title()
        if x not in v:
            v.append(x)
    return v


def audit(forms=FORMS, namer=names):
    train = set()
    used = set()
    for s in SEEDS:
        p = json.loads(gzip.decompress((SRC / f"inputs/pool{s}.gz").read_bytes()))
        for _, a, rs, b, t in p["train"]:
            if a:
                used.update([a, b])
                t = t.replace(a, "{x}")
                if b:
                    t = t.replace(b, "{y}")
                for r in REL:
                    t = t.replace(r, "{r}")
                train.add(t)
    norm = lambda f: " ".join(re.findall("[a-z]+", f.lower()))
    seen = set(map(norm, train))
    out = {}
    for p in range(3):
        fs = [f for group in forms[p] for f in group] + [QUESTIONS[p]]
        normalized = set(map(norm, fs))
        need(len(normalized) == len(fs) and not seen & normalized, "syntax overlap")
        seen.update(normalized)
        for s in SEEDS:
            v = namer(s, p)
            need(len(set(v)) == 144 and not used.intersection(v), "entity overlap")
            used.update(v)
        out[PARTS[p]] = dict(
            forms=len(fs), syntax=pin(fs), entities=pin([namer(s, p) for s in SEEDS])
        )
    return out


def say(p, c, i, x, r, y):
    return FORMS[p][c][i % len(FORMS[p][c])].format(x=x, r=REL[r], y=y)


def pairs(seed, p):
    g = random.Random(seed * 493 + p)
    v = names(seed, p)
    for i in range(224 if not p else 72):
        x, y, z, d = g.sample(v, 4)
        r = (i + i // len(FORMS[p][0])) % 3
        for c in range(7):
            text = say(p, c, i, x, r, y)
            # External pre-state interventions, supplied to the ledger alone.
            old = z if c == 1 or (c != 2 and (i // len(FORMS[p][0]) + c) % 2) else y
            for live in (0, 1):
                yield dict(
                    group=i,
                    length=LENS[(i // len(FORMS[p][0])) % 3],
                    cls=c,
                    live=live,
                    text=text,
                    gold=[x, r, y],
                    prior=[x if live else d, r, old],
                )


def streams(seed, p):
    g = random.Random(seed * 823 + p)
    for length in LENS:
        for i in range(24):
            h = i % 4 + 1
            v = g.sample(names(seed, p), 48)
            rs = g.choices(range(3), k=h)
            facts = [(v[j], r, v[j + 1]) for j, r in enumerate(rs)]
            facts.extend(
                (v[6 + j * 2], g.randrange(3), v[7 + j * 2]) for j in range(16 - h)
            )
            rows = []

            def add(c, f):
                rows.append([say(p, c, g.randrange(len(FORMS[p][c])), *f), c, list(f)])

            for j in [0] + g.sample(range(1, 16), 15):
                add(0, facts[j])
            condition = (i // 4 + LENS.index(length)) % 3
            target = v[h]
            if condition == 2:
                target = v[40]
                add(1, (v[h - 1], rs[-1], target))
                add(2, facts[-1])
            if condition:
                for c in g.sample([3, 4, 5, 6], 4):
                    add(c, (v[0], rs[0], v[41 + c]))
            q = QUESTIONS[p].format(r=" of the ".join(REL[j] for j in rs[::-1]), x=v[0])
            yield dict(
                length=length,
                i=i,
                h=h,
                condition=("clean", "stress", "edit_stress")[condition],
                rows=rows,
                q=q,
                query=[v[0], rs],
                target=target,
                path=[[*t] for t in facts[: h - 1]] + [[v[h - 1], rs[-1], target]],
            )


def fillers(p):
    pool = json.loads(gzip.decompress((SRC / "inputs/prose.gz").read_bytes()))
    return [
        t
        for t in pool[p::3]
        if t[-1] in ".!?" and not re.search(r"[.!?\n]", t[:-1]) and t == t.strip()
    ]


def pad(g, n, by):
    while n > 54:
        k = g.randrange(12, 26)
        yield g.choice(by[k])
        n -= k
    while n > 30:
        yield g.choice(by[20])
        n -= 20
    need(10 <= n <= 30, "padding")
    yield g.choice(by[n])


def sequence(seed, case, lengths, by):
    g = random.Random(seed * 111 + case["length"] + case["i"])
    off = 0
    for j, (t, c, f) in enumerate(case["rows"][:16]):
        end = 96 + (case["length"] - 600) * j // 16
        yield from pad(g, end - off - lengths[t], by)
        yield t
        off = end
    tail = [u[0] for u in case["rows"][16:]] + [case["q"]]
    yield from pad(g, case["length"] - off - sum(lengths[t] for t in tail), by)
    yield from tail


def prior_ledger(prior):
    l = Ledger()
    x, r, y = prior
    l.step(x, [r], y, 1.0, 0)
    return l


def state(l, op):
    x, r, y, _ = op
    old = l.entries.get((x, r[0])) if x and y else None
    return 0 if not old else 1 if old[0] == y else 2


def apply(l, op, act):
    x, r, y, s = op
    return l.step(x, r, y, s, (0, 2, 1, 1)[act])


def choose(z, t):
    a, b, c, d = z
    if max(a, b) - max(c, d) >= t[0]:
        return 0 if a - b >= t[1] else 1
    return 2 if c >= d else 3


def scores(counts):
    a, fa, fd, u, r, ar = counts
    return a, fa, fd, min(2 * u, 2 * r), ar


def gates(counts, n):
    a, f, d, m, ar = scores(counts)
    return [
        10 * a >= 9 * (2 * n),
        50 * f <= 8 * n,
        50 * d <= 6 * n and 20 * ar <= 2 * n,
        20 * m >= 17 * 2 * n,
    ]


def g5(v, b, c, hops):
    return v > b and v * 5 >= 4 * c and len(hops) == 4 and min(hops[1:]) > 0


def eligible(val, held):
    return (
        len(val) == len(held) == 3
        and all(val)
        and all(len(x) == 6 and all(x) for x in held)
    )


if __name__ == "__main__":
    print(audit())
