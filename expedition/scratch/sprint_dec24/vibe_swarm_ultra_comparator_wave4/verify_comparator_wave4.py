"""Exact Snaky proofs and finite diagnostics for the other two arguments."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
import json
import re


HERE = Path(__file__).resolve().parent
REF = HERE / "refs" / "ComparatorChallenges"
NAMES = {
    "SnakyCertificate": ("SnakyCertificate.certificate_correct",),
    "SnakyConditional": ("SnakyConditional.snaky_winning_strategy_with_legal_states",),
    "SnakyTwentyOne": ("SnakyPrototype.snaky_winning_strategy_21_with_legal_states",),
    "ThreeStateTreeClauses": ("ThreeState.TreeClauses.Tree.regular_reconstructs_above_KS",
                              "ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS"),
    "ThreeStateSupercritical": ("ThreeState.regular_supercritical", "ThreeState.poisson_supercritical"),
    "HadamardCubeFiber": ("HadamardSix.rowRatio_cubeFiber_sum_zero",),
}
QUOTES = ((1387, 1393), (44, 53), (45, 54), (92, 93), (96, 97),
          (98, 99), (102, 103), (28, 32))
DIGESTS = (
    "591087a6b083d2b610bd863e0b5e7424f83d8ca8c3587cf77785570d06e8bedf",
    "3ab27d66779b557d0efcc3cfcf8317c40511e3cc655da29e61e95ba3f34d45ea",
    "6b26e6b265ec08aaf044c3564cb346d6a989cfbf92f0e102af741c6962c988f5",
    "70eabccad9babe51e425cbdceef6be93c00b12771ea6eb6102296c15a64353f5",
    "ba58eb22214f0b654fd1d5b4ca26b69b395c61409084e63c486f593c7e5330f8",
    "9f412781be8b38c88a6efb3a4528d4c990071a233cd931612d4710213d6366a1",
)


class Failure(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Failure(reason)


def rejects(action, reason):
    try:
        action()
    except Failure as err:
        need(str(err) == reason, ("unexpected control failure", err))
    else:
        raise Failure(("negative control escaped", reason))


def sources():
    paper = (HERE / "COMPARATOR_WAVE4_FULL_SOLVES.md").read_text(encoding="utf-8")
    spans = iter(QUOTES)
    for key, digest in zip(NAMES, DIGESTS, strict=True):
        raw = (REF / (key + ".lean")).read_bytes()
        need(sha256(raw).hexdigest() == digest, key)
        meta = json.loads((REF / (key + ".json")).read_bytes())
        need(meta["challenge_module"] == "ComparatorChallenges." + key, "module")
        need(meta["theorem_names"] == ["OAI." + name for name in NAMES[key]], "theorem list")
        for name in NAMES[key]:
            a, b = next(spans)
            quote = "\n".join(raw.decode().splitlines()[a-1:b])
            fence = chr(96) * 3
            need(name.split(".")[-1] in quote and key + f".lean:{a}–{b}" in paper and
                 "\n" + fence + "lean\n" + quote + "\n" + fence in paper, ("verbatim", name))
    need(next(spans, None) is None, "spans")
    print("Sources: 6 pinned Lean files, 6 metadata contracts, 8 verbatim statements")


O = (0, 0)
SHAPE = (O, (1, 0), (2, 0), (3, 0), (3, 1), (4, 1))
LEAN = tuple(range(8))
PAPER = (0, 1, 4, 5, 2, 3, 6, 7)


def orient(r, p):
    x, y = p
    return ((x, y), (y, x), (x, -y), (-y, x), (-x, y), (y, -x), (-x, -y), (-y, -x))[r]


def move(p, r, shift):
    x, y = orient(r, p)
    return x + shift[0], y + shift[1]


@dataclass(frozen=True)
class Card:
    a: frozenset
    h: frozenset
    height: int

    def place(self, r, shift):
        def image(cells):
            return frozenset(move(p, r, shift) for p in cells)
        return Card(image(self.a), image(self.h), self.height)


def bases(center):
    result = []
    for x, y in SHAPE:
        card = Card(frozenset(SHAPE) - {(x, y)}, frozenset(SHAPE), 1)
        result.append(card.place(0, (-x, -y)) if center else card)
    return result


def fingerprint(rows):
    data = "".join(f"{i} {c.height} {sorted(c.a)} {sorted(c.h)}\n" for i, c in enumerate(rows))
    return sha256(data.encode()).hexdigest()


class Replay:
    def __init__(self, centered):
        self.rows = bases(centered)
        self.counts = Counter()
        self.deck = [(row, O if centered else SHAPE[i]) for i, row in enumerate(self.rows)]

    def fork(self, pivot, children):
        need(children, "empty fork")
        a = frozenset().union(*(c.a for c in children))
        envelopes = [c.h for c in children]
        common = frozenset.intersection(*envelopes)
        hull = frozenset({pivot}).union(*envelopes)
        req = (a | common) - {pivot}
        height = 1 + max(c.height for c in children)
        have = req | {pivot}
        need(req < hull and pivot not in req, "fork invariant")
        need(all(c.a <= have and c.h <= hull and c.height < height for c in children),
             "child preconditions")
        for reply in hull - have:
            need(any(reply not in h for h in envelopes), "uncovered reply")
        self.counts.update(forks=1, edges=len(children), classes=1+len(hull-have))
        result = Card(req, hull, height)
        self.deck.append((result, pivot))
        return result


def parse35(source):
    lines = source.splitlines()
    entries = {}
    for line in lines[52:1271:2]:
        match = re.fullmatch(r"def entry_(\d+) : Entry := ⟨(\d+), \[(.*)\]⟩", line)
        need(match, "row grammar")
        label, index, body = match.groups()
        terms = re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", body)
        need(body == ", ".join("⟨" + ", ".join(t) + "⟩" for t in terms), "term grammar")
        need(label not in entries, "duplicate row")
        entries[label] = (int(index), [tuple(map(int, t)) for t in terms])
    chunks = {}
    for line in lines[1272:1333:2]:
        match = re.fullmatch(r"def tableChunk_(\d+) : Array Entry := #\[(entry_\d+(?:, entry_\d+)*)\]", line)
        need(match, "chunk grammar")
        number, names = match.groups()
        need(number not in chunks, "duplicate chunk")
        chunks[number] = [entries[name[6:]] for name in names.split(", ")]
    concat = lines[1334].removeprefix("def table : Array Entry := ")
    need(re.sub(r"tableChunk_\d+|\+\+|[() ]", "", concat) == "", "table grammar")
    order = re.findall(r"tableChunk_(\d+)", concat)
    need(len(chunks) == 31 and Counter(order) == Counter(chunks.keys()), "chunk coverage")
    return [entry for chunk in order for entry in chunks[chunk]]


def run35(entries):
    out = Replay(True)
    need(len(entries) == 610, "table size")
    for k, (index, terms) in enumerate(entries):
        need(index == k + 6 and terms, "index or empty")
        children = []
        for child, r, u, v in terms:
            need(0 <= child < index, "child order")
            need(0 <= r < 8 and 0 <= u < 10 and 0 <= v < 10, "Fin range")
            children.append(out.rows[child].place(r, (u - 4, v - 4)))
        out.rows.append(out.fork(O, children))
    return out


def check35():
    raw = (REF / "SnakyCertificate.lean").read_text(encoding="utf-8")
    entries = parse35(raw)
    need(Counter(len(ts) for _, ts in entries) == {
        1: 1, 2: 338, 3: 96, 4: 92, 5: 44, 6: 19, 7: 9, 8: 4, 9: 2, 10: 2, 12: 2, 13: 1
    }, "arities")
    run = run35(entries)
    rows = run.rows
    need(run.counts == Counter(forks=610, edges=1837, classes=26703), "35 counts")
    need(len(rows) == 616 and all(c.a <= c.h and O in c.h-c.a and 1 <= c.height <= 34
                                  for c in rows), "AllRows")
    need((sum(len(c.a) for c in rows), sum(len(c.h) for c in rows),
          sum(c.height for c in rows)) == (2869, 29578, 6438), "35 totals")
    outputs = [
        (557, (-1, 0), 118, 19, lambda x, y: x <= -3 and y <= -2, [(-2, -2), (-3, -1)]),
        (595, (-1, 0), 222, 27, lambda x, y: x == -2 and y <= -2, [(-2, -1)]),
        (603, (-1, 0), 275, 27, lambda x, y: x <= -3 and y == 0, [(-2, 0)]),
        (615, (1, 0), 686, 34, lambda x, y: (x, y) == (1, -1), [(0, -1)]),
    ]
    direct = []
    for i, p, size, height, omitted, boundary in outputs:
        c = rows[i]
        need((c.a, len(c.h), c.height) == ({p}, size, height), ("Output", i))
        need(not any(omitted(x, y) for x, y in c.h), ("disjoint", i))
        need(set(boundary) <= c.h, ("strengthening fails", i))
        direct.append(frozenset.intersection(*(c.place(r, orient(r, (-p[0], -p[1]))).h for r in LEAN)))
    diag = set(product((-1, 1), repeat=2))
    need([len(frozenset.intersection(*direct[:k])) for k in range(1, 5)] == [57, 25, 9, 5],
         "direct intersections")
    need(frozenset.intersection(*direct) == diag | {O}, "opening gap")
    for b in diag:
        need(any(b not in rows[615].place(r, O).h for r in LEAN), "reversed opening")
    first = Card(frozenset({(-4, -1), (-3, -1), (-2, -1), (-1, -1), (-1, 0)}),
                 rows[0].place(0, (-4, -1)).h, 2)
    need(rows[6] == first, "35 negative shift")
    need(rows[0].place(0, (-4, -1)).a - {O} == first.a - {(-4, -1)}, "common omission")
    rejects(lambda: run35([(6, [(6, 0, 0, 3)])] + entries[1:]), "child order")
    rejects(lambda: run35([(6, [(0, 8, 0, 3)])] + entries[1:]), "Fin range")
    need(run35([(6, [(0, 1, 0, 3)])] + entries[1:]).rows[6] != first, "rotation control")
    print("35: 616 rows, 1837 terms, 26703 reply classes, 4 outputs, 4 diagonal reversals")
    print("35 negatives: self-reference, range, rotation, common, five omission witnesses, 557 gap=56")
    digest = fingerprint(rows)
    need(digest == "a3fbd4d4ac58b69a377ea458d579f0b79fd157d5dd06806ee7042fea6169a8a2", "35 digest")
    print("35 rows", digest)
    reverse = Card(frozenset({O}), rows[615].h, 34)
    run.deck.append((reverse, (1, 0)))
    children = [rows[i].place(r, orient(r, (-p[0], -p[1])))
                for i, p, *_ in outputs for r in LEAN]
    children.extend(reverse.place(r, O) for r in LEAN)
    root = run.fork(O, children)
    need(not root.a and root.height == 35, "synthetic opening")
    return run.deck


def point(word):
    need(re.fullmatch(r"[0-9A-G]{2}", word), "point syntax")
    return tuple(int(c, 17) for c in word)


def run21(data, codes=PAPER):
    run = Replay(False)
    for number, line in enumerate(data.splitlines(), 6):
        fields = line.replace("(", " ( ").replace(")", " ) ").split()
        need(fields and fields[0] == str(number), "21 numbering")
        stack = []
        tokens = iter(fields[1:])
        stack.append((point(next(tokens, "")), []))
        for token in tokens:
            if token == "(":
                stack.append((point(next(tokens, "")), []))
            elif token == ")":
                need(len(stack) > 1, "unbalanced")
                inline = run.fork(*stack.pop())
                stack[-1][1].append(inline)
            else:
                ref = re.fullmatch(r"(0|[1-9][0-9]*)(?::([0-7])([0-9A-G]{2}))?", token)
                need(ref, "21 term")
                idx, code, shift = ref.groups()
                need(int(idx) < number, "21 child order")
                child = run.rows[int(idx)].place(codes[int(code or "0")], point(shift or "00"))
                stack[-1][1].append(child)
        need(len(stack) == 1, "unbalanced")
        run.rows.append(run.fork(*stack.pop()))
    return run

def check21():
    raw = (HERE / "snaky21.txt").read_bytes()
    need(sha256(raw).hexdigest() == "3fa12d36a6d4dbb185e3f2808c8dfde13d85ee309afbca030d6ad17ae9fe3d04",
         "21 input")
    data = raw.decode("ascii")
    run = run21(data)
    rows = run.rows
    need(len(rows) == 728 and run.counts == Counter(forks=1620, edges=4987, classes=37042),
         "21 counts")
    need(all(c.a < c.h and 1 <= c.height <= 21 for c in rows), "21 invariants")
    need((sum(len(c.a) for c in rows), sum(len(c.h) for c in rows),
          sum(c.height for c in rows)) == (3256, 20921, 5050), "21 totals")
    a = frozenset((0, y) for y in range(5))
    need(rows[6] == Card(a, a | {(1, 3), (1, 4), (1, 5)}, 2), "21 initial fork")
    root = rows[727]
    need(not root.a and len(root.h) == 251 and root.height == 21, "21 conclusion")
    need(all(0 <= x <= 16 and 0 <= y <= 16 for x, y in root.h), "21 box")
    digest = fingerprint(rows)
    need(digest == "1d7a93f8cc222b5b8d3a5200cd13563c4f2d1bb4762486c5669a67f22bbeed94", "21 digest")
    rejects(lambda: run21(data.replace("4:100", "6:100", 1)), "21 child order")
    rejects(lambda: run21(data.replace("4:100", "4:800", 1)), "21 term")
    rejects(lambda: run21(data.replace(")", "", 1)), "unbalanced")
    need(run21(data.replace("727 88 648:043 ", "727 88 ")).rows[-1].a == {(5, 11), (6, 10)},
         "lost branch")
    need(run21(data.replace("727 88 ", "727 87 ")).rows[-1].a == {(8, 8)}, "changed pivot")
    need(len(run21(data, LEAN).rows[-1].a) == 8274, "dialect control")
    print("21: 728 numbered, 898 inline, 4987 edges, 37042 reply classes, root=(0,251,21)")
    print("21 negatives: self-reference, rotation 8, parenthesis, lost branch, pivot, wrong codebook")
    print("21 rows", digest)
    return run.deck


def has_snaky(m):
    return any(all(move(p, r, t) in m for p in SHAPE) for r in LEAN for t in m)


def policy(deck, remaining, m, b):
    """The scan is deterministic even on a state without an applicable card."""
    used = m | b
    spare = next((i, 0) for i in range(len(used)+1) if (i, 0) not in used)
    if has_snaky(m):
        return spare
    for card, pivot in deck:
        if card.height > remaining or len(card.a) > len(m):
            continue
        if not card.a:
            # The two roots are used only from the empty board in the test plays.
            # For arbitrary B, the first id translation missing B always exists.
            shifts = ((0, (i, 0)) for i in range(len(b)*len(card.h)+1))
        else:
            anchor = min(card.a)
            shifts = ((r, (x-u, y-v)) for r in LEAN for u, v in [orient(r, anchor)]
                      for x, y in sorted(m))
        for r, t in shifts:
            if all(move(q, r, t) in m for q in card.a) and all(move(q, r, t) not in b for q in card.h):
                p = move(pivot, r, t)
                return p if p not in used else spare
    return spare


def play(deck, n, offset):
    m, b = set(), set()
    for k in range(n):
        need(len(m) == len(b) == k and m.isdisjoint(b), "pre-state")
        p = policy(deck, n-k, m, b)
        need(p not in m | b, "policy legality")
        m.add(p)
        if k+1 == n:
            need(len(m) == n and has_snaky(m) and m.isdisjoint(b), "final")
            b.add(p)  # the unregulated simultaneous insertion
            need(not m.isdisjoint(b), "unjustified final disjointness")
        else:
            near = [(p[0]+x, p[1]+y) for x, y in product((-1, 0, 1), repeat=2)]
            free = [q for q in near if q not in m | b]
            b.add(free[offset % len(free)] if free else (1000+k, 1000))
    need(policy(deck, 0, m, b) not in m | b, "off path")
    print(f"Game N={n}: legal prefix and Maker win, last reply collides as allowed")


SPINS = range(3)
U = Q(1, 3)


def kernel(lam, i, j):
    return U + lam * (int(i == j)-U)


def iid(p, b):
    out = defaultdict(Q)
    for xs in product(p, repeat=b):
        mass = Q(1)
        for x in xs:
            mass *= p[x]
        if mass:
            out[tuple(sorted(xs))] += mass
    return dict(out)


def next_law(law, lam, b):
    result = []
    for i in SPINS:
        mix = defaultdict(Q)
        for j in SPINS:
            for x, w in law[j].items():
                mix[x] += kernel(lam, i, j)*w
        result.append(iid(mix, b))
    return result


def expand(x, one):
    if isinstance(x, int):
        return one[x]
    out = defaultdict(Q)
    for choices in product(*(expand(y, one).items() for y in x)):
        w = Q(1)
        for _, q in choices:
            w *= q
        out[tuple(sorted(y for y, _ in choices))] += w
    return dict(out)


def leaf_sum(x, j):
    if isinstance(x, int):
        return int(x == j)-U
    return sum((leaf_sum(y, j) for y in x), Q(0))


def advantage(law):
    value = Q(0)
    for x in set().union(*law):
        joint = [U*p.get(x, 0) for p in law]
        marginal = sum(joint)
        value += sum(abs(w-marginal*U) for w in joint)*Q(1, 2)
    return value


def regular(b, lam, depth):
    need(-Q(1, 2) <= lam <= 1, "admissible")
    lam = Q(lam)
    law = [{i: Q(1)} for i in SPINS]
    one = next_law(law, lam, b)
    previous = 2*U
    r = Q(1)
    ks = b*lam**2
    for n in range(1, depth+1):
        new = next_law(law, lam, b)
        if ks:
            r = r/ks + Q(b-1, b)
        for i in SPINS:
            via = defaultdict(Q)
            for x, w in law[i].items():
                for y, v in expand(x, one).items():
                    via[y] += w*v
            need(dict(via) == new[i] and sum(via.values()) == 1, "garbling")
            if ks:
                means = [Q(0)]*3
                moment = Q(0)
                for y, v in via.items():
                    for j in SPINS:
                        f = leaf_sum(y, j)/(b*lam)**n
                        means[j] += v*f
                        moment += v*f*f
                need(means == [int(i == j)-U for j in SPINS], "signed mean")
                need(moment == 2*U*r, "cross term")
        value = advantage(new)
        need(0 <= value <= previous, "monotonicity")
        if ks:
            need(value*r >= 2*U, "posterior bound")
        if ks > 1:
            need(r <= max(1, Q(b-1, b)*ks/(ks-1)), "uniform second moment")
        previous, law = value, new
    return previous


def trees():
    for lam in (Q(-1, 2), Q(0), Q(3, 4), Q(1)):
        for i in SPINS:
            weights = [kernel(lam, i, j) for j in SPINS]
            need(sum(weights) == 1 and min(weights) >= 0, "channel probabilities")
    need(kernel(Q(-3, 5), 0, 0) < 0 and kernel(Q(6, 5), 0, 1) < 0, "endpoint controls")
    need(regular(2, 0, 2) == regular(0, 1, 2) == 0, "no information")
    need(regular(1, 1, 2) == regular(2, 1, 2) == 2*U, "noiseless")
    binary = regular(2, Q(3, 4), 2)
    critical = regular(4, Q(-1, 2), 1)
    negative = regular(5, Q(-1, 2), 1)
    need(4*Q(-1, 2)**2 == 1 and 5*Q(-1, 2)**2 > 1, "KS boundary")
    need((binary, critical, negative) == (Q(3025, 6144), Q(5, 8), Q(31, 48)), "boundary values")
    critical_r = Q(1)
    for n in range(1, 17):
        critical_r = critical_r/(4*Q(-1, 2)**2) + Q(4*3, 16)
        need(critical_r == 1 + Q(3*n, 4), "critical R growth")
    wrong = sum(kernel(Q(-1, 2), 0, j)*(int(j == 0)-U) for j in SPINS)/abs(Q(-1, 2))
    need(wrong == -2*U, "unsigned normalization")
    need(iid({0: U, 1: 2*U}, 2)[(0, 1)] == 4*U*U, "multiplicity")
    need(iid({0: Q(1)}, 0) == {(): 1} and () not in iid({0: Q(1)}, 2), "support")
    need(sum(0*abs(p-U) for p in [0]*3) == sum(0*abs(p-U) for p in [U]*3) == 0,
         "off support")
    for d in (Q(0), Q(2), Q(9, 2), Q(5)):
        w = [d**k / factorial(k) for k in range(15)]
        for k in range(2, len(w)):
            need(k*w[k] == d*w[k-1] and k*(k-1)*w[k] == d*d*w[k-2], "Poisson shift")
        need(sum(k*v for k, v in enumerate(w)) == d*sum(w[:-1]), "Poisson mean prefix")
        need(sum(k*(k-1)*v for k, v in enumerate(w)) == d*d*sum(w[:-2]), "factorial prefix")
    need(Q(5*4, 25) != Q(5*5, 25), "regular versus Poisson")
    print(f"Tree: regular advantage b2 depth2 3/4={binary}, b4,b5 depth1 -1/2={critical},{negative}")
    print("Tree: expansion, signed means, second moments, shifted Poisson prefixes")
    print("Tree controls: empty, zero, critical, noiseless, off-support, sign, multiplicity")


# Exponents of zeta=exp(pi*i/3), represented on basis 1, zeta.
UNITS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def unit_sum(exps):
    a = b = 0
    for k in exps:
        x, y = UNITS[k % 6]
        a += x
        b += y
    return a, b


def gram(matrix, power):
    columns = list(zip(*matrix))
    return all(unit_sum(power*(x-y) for x, y in zip(a, b)) == (6*int(i == j), 0)
               for i, a in enumerate(columns) for j, b in enumerate(columns))


def ratio(matrix, i, j):
    return [(x-y) % 6 for x, y in zip(matrix[i], matrix[j])]


def fiber(z, a):
    return unit_sum(k for k in z if 3*k % 6 == a)


def design():
    tao = [[2*int(c) for c in row] for row in ("000000", "001122", "010221",
                                               "012012", "022101", "021210")]
    need(gram(tao, 1) and gram(tao, 2), "Tao Grams")
    for i, j in product(range(6), repeat=2):
        if i != j:
            z = ratio(tao, i, j)
            need(Counter(z) == {0: 2, 2: 2, 4: 2} and fiber(z, 0) == fiber(z, 3) == O,
                 "Tao fibres")
    need(fiber(ratio(tao, 0, 0), 0) == (6, 0), "equal rows")
    fourier = [[i*j % 6 for j in range(6)] for i in range(6)]
    need(gram(fourier, 1) and not gram(fourier, 2), "Fourier")
    need(fiber(ratio(fourier, 0, 3), 0) == (3, 0), "missing square")
    tao[0][0] = 3
    need(not gram(tao, 1) and gram(tao, 2), "entry flip")
    need(fiber(ratio(tao, 0, 1), 3) == (-1, 0), "missing first Gram")
    num = mixed = 0
    for z in product(range(6), repeat=6):
        if unit_sum(z) == O and unit_sum(2*k for k in z) == O:
            need(fiber(z, 0) == fiber(z, 3) == O, "sixth-root lemma")
            num += 1
            mixed += int(len({3*k % 6 for k in z}) == 2)
    need((num, mixed) == (900, 720), "word counts")
    print(f"Design: 30 Tao pairs, 46656 scalar words, {num} admissible, {mixed} mixed")
    print("Design negatives: equal rows, Fourier loses square, single flip loses first Gram")


def main():
    sources()
    play(check35(), 35, 0)
    play(check21(), 21, 3)
    trees()
    design()
    print("PASS")


if __name__ == "__main__":
    main()

