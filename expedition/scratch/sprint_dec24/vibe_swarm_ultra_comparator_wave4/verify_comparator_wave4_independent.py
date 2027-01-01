"""Exact independent checks from upstream declarations, metadata and literal cards."""
from ast import literal_eval
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, groupby, product
from json import loads
from math import factorial
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "refs" / "ComparatorChallenges"


class Rejected(ValueError):
    pass


def check(condition, message):
    if not condition:
        raise Rejected(message)


def reject(call, reason):
    try:
        call()
    except Rejected as exc:
        check(str(exc) == reason, ("wrong rejection", str(exc), reason))
        return
    raise Rejected(("accepted mutation", reason))


def inputs():
    files = {
        "SnakyCertificate": ("SnakyCertificate", "certificate_correct"),
        "SnakyConditional": ("SnakyConditional", "snaky_winning_strategy_with_legal_states"),
        "SnakyTwentyOne": ("SnakyPrototype", "snaky_winning_strategy_21_with_legal_states"),
        "ThreeStateTreeClauses": ("ThreeState.TreeClauses.Tree", "regular_reconstructs_above_KS",
                                  "poisson_reconstructs_above_KS"),
        "ThreeStateSupercritical": ("ThreeState", "regular_supercritical", "poisson_supercritical"),
        "HadamardCubeFiber": ("HadamardSix", "rowRatio_cubeFiber_sum_zero"),
    }
    digest = sha256()
    for name, (scope, *theorems) in files.items():
        statement = (SOURCE / (name + ".lean")).read_bytes()
        payload = (SOURCE / (name + ".json")).read_bytes()
        digest.update(sha256(statement).digest() + sha256(payload).digest())
        data = loads(payload)
        check(data["challenge_module"] == "ComparatorChallenges." + name, name)
        check(data["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
              and data["enable_nanoda"] is False and data["definition_names"] == [], name)
        check(data["theorem_names"] == ["OAI." + scope + "." + t for t in theorems], scope)
        for t in theorems:
            check(re.search(r"^(?:theorem|lemma) " + t + r"\b", statement.decode(), re.M), t)
    check(digest.hexdigest() == "4e576c066ab1db4f01344ada75d881b3f8749778ceddde90a5a74021d2df3781", "statement or metadata change")
    raw = (HERE / "snaky21.txt").read_bytes()
    check(sha256(raw).hexdigest() == "3fa12d36a6d4dbb185e3f2808c8dfde13d85ee309afbca030d6ad17ae9fe3d04",
          "21 literal")
    print("Sources | 6 Lean files, 6 JSON files, 8 declarations, 1 literal certificate")
    return (SOURCE / "SnakyCertificate.lean").read_text(encoding="utf-8"), raw.decode("ascii")


# In a signed pair ±1 denotes the x coordinate and ±2 the y coordinate.
LEAN = ((1, 2), (2, 1), (1, -2), (-2, 1), (-1, 2), (2, -1), (-1, -2), (-2, -1))
LITERAL = tuple(((-1 if k & 2 else 1), (-2 if k & 4 else 2))[::-1 if k & 1 else 1]
                for k in range(8))
S = ((0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1))
O = S[0]
IDENTITY = LEAN[0], O


def act(axes, p):
    return tuple(p[k-1] if k > 0 else -p[-k-1] for k in axes)


def point(frame, p):
    (x, y), (dx, dy) = act(frame[0], p), frame[1]
    return x + dx, y + dy


def image(frame, points):
    return frozenset(point(frame, p) for p in points)


def compose(outer, inner):
    return act(outer[0], inner[0]), point(outer, inner[1])


@dataclass(frozen=True, eq=False)
class Card:
    need: frozenset
    area: frozenset
    pivot: tuple
    height: int
    children: tuple = ()


def bases(centered):
    for x, y in S:
        frame = LEAN[0], ((-x, -y) if centered else O)
        area, p = image(frame, S), point(frame, (x, y))
        yield Card(area - {p}, area, p, 1)


def combine(pivot, children, counts):
    """Build a column of child incidence bits for each cell, then test all replies."""
    check(children, "empty fork")
    counts["forks"] += 1
    used, blocked, height = set(), defaultdict(int), 0
    blocked[pivot] = 0
    for j, (frame, card) in enumerate(children):
        active = image(frame, card.area)
        check(len(active) == len(card.area), "collapsed placement")
        used.update(image(frame, card.need))
        for cell in active:
            blocked[cell] |= 1 << j
        height = max(height, card.height)
    mask = (1 << len(children)) - 1
    must_have = used | {p for p, bits in blocked.items() if bits == mask}
    parent = Card(frozenset(must_have - {pivot}), frozenset(blocked), pivot,
                  height + 1, tuple(children))
    check(parent.need < parent.area and pivot in parent.area - parent.need, "bad ownership")
    owned = parent.need | {pivot}
    areas = []
    for frame, child in children:
        check(image(frame, child.need) <= owned and child.height < parent.height, "unprepared child")
        areas.append(image(frame, child.area))
        check(areas[-1] <= parent.area, "old breaker enters child")
    for reply in (parent.area - owned) | {None}:  # None denotes any exterior reply.
        available = sum(1 << j for j, area in enumerate(areas) if reply not in area)
        check(available and (available ^ blocked.get(reply, 0)) == mask, "reply has no survivor")
        counts["replies"] += 1
    return parent


def fingerprint(rows):
    digest = sha256()
    for i, row in enumerate(rows):
        digest.update(f"{i} {row.height} {sorted(row.need)} {sorted(row.area)}\n".encode())
    return digest.hexdigest()


def table(text):
    """Decode concatenation as written, independently of declaration order."""
    definitions, chunks, stack = {}, {}, []
    for line in text.splitlines():
        if line.startswith("def entry_"):
            key, rhs = line[10:].split(" : Entry := ")
            check(re.fullmatch(r"⟨[0-9]+, \[⟨[0-9]+, [0-9]+, [0-9]+, [0-9]+⟩"
                               r"(?:, ⟨[0-9]+, [0-9]+, [0-9]+, [0-9]+⟩)*\]⟩", rhs), "term grammar")
            check(key not in definitions, "duplicate entry")
            definitions[key] = literal_eval(rhs.replace("⟨", "(").replace("⟩", ")"))
        elif line.startswith("def tableChunk_"):
            key, rhs = line[4:].split(" : Array Entry := #[")
            check(key not in chunks and rhs.endswith("]"), "chunk grammar")
            refs = rhs[:-1].split(", ")
            check(all(re.fullmatch("entry_[0-9]+", ref) for ref in refs), "chunk element")
            chunks[key] = [ref[6:] for ref in refs]
        elif line.startswith("def table : Array Entry := "):
            for token in line.split(" := ")[1].replace("(", "( ").replace(")", " )").split():
                if token == ")":
                    check(len(stack) >= 4, "short append")
                    left, a, op, b = stack[-4:]
                    check(left == "(" and op == "++" and type(a) is list and type(b) is list, "append")
                    stack[-4:] = [a+b]
                else:
                    check(token in ("(", "++") or token in chunks, "array token")
                    stack.append(chunks.get(token, token))
    check(len(stack) == 1 and len(stack[0]) == 610 and len(chunks) == 31, "array shape")
    check(Counter(stack[0]) == Counter(definitions.keys()), "array coverage")
    return [definitions[k] for k in stack[0]]


def lean_cards(entries):
    rows, count = list(bases(True)), Counter()
    for index, terms in entries:
        check(index == len(rows), "wrong row")
        children = []
        for child, r, a, b in terms:
            check(0 <= child < index, "forward edge")
            check(0 <= r < 8 and 0 <= a < 10 and 0 <= b < 10, "invalid raw Fin digit")
            children.append(((LEAN[r], (a-4, b-4)), rows[child]))
            count["refs"] += 1
        rows.append(combine(O, children, count))
    return rows, count


def check35(text):
    entries = table(text)
    histogram = Counter(len(terms) for index, terms in entries)
    check([histogram[i] for i in range(1, 14)] == [1, 338, 96, 92, 44, 19, 9, 4, 2, 2, 0, 2, 1],
          "arity counts")
    rows, stats = lean_cards(entries)
    check(stats == {"refs": 1837, "forks": 610, "replies": 26703}, stats)
    check(len(rows) == 616 and all(c.need <= c.area and O in c.area - c.need
                                   and 1 <= c.height <= 34 for c in rows), "AllRows")
    check((sum(len(c.need) for c in rows), sum(len(c.area) for c in rows)) == (2869, 29578), "totals")
    outputs = {
        557: (-1, 118, 19, lambda x, y: x <= -3 and y <= -2, {(-2, -2), (-3, -1)}),
        595: (-1, 222, 27, lambda x, y: x == -2 and y <= -2, {(-2, -1)}),
        603: (-1, 275, 27, lambda x, y: x <= -3 and y == 0, {(-2, 0)}),
        615: (1, 686, 34, lambda x, y: (x, y) == (1, -1), {(0, -1)}),
    }
    old, reverse = [], []
    for i, (x, size, h, omitted, witnesses) in outputs.items():
        c = rows[i]
        check(c.need == {(x, 0)} and len(c.area) == size and c.height == h, ("Output", i))
        check(not any(omitted(*p) for p in c.area) and witnesses <= c.area, ("boundary", i))
        for axes in LEAN:
            u, v = act(axes, (x, 0))
            for frame, cases in [((axes, (-u, -v)), old), ((axes, O), reverse)]:
                after = image(frame, c.need | {O})
                check(len(after) == 2 and O in after and c.height+1 <= 35, "opening")
                cases.append(image(frame, c.area))
        check(len(frozenset.intersection(*old)) == {557: 57, 595: 25, 603: 9, 615: 5}[i], "old openings")
    check([i for i, c in enumerate(rows) if len(c.need) == 1] == list(outputs), "singleton completeness")
    check(frozenset.intersection(*old) == {O, *product((-1, 1), repeat=2)}, "diagonals")
    check(frozenset.intersection(*old, *reverse[-8:]) == {O}, "reversed opening")
    check(rows[6].need == {(-1, 0), *((a, -1) for a in range(-4, 0))}, "negative shift")
    frame, base = rows[6].children[0]
    check(point(frame, base.pivot) == (-4, -1) and (-4, -1) not in image(frame, base.need), "common H")
    reject(lambda: lean_cards([(6, [(6, 0, 0, 3)])]), "forward edge")
    reject(lambda: lean_cards([(6, [(0, 8, 0, 3)])]), "invalid raw Fin digit")
    reject(lambda: lean_cards([(6, [])]), "empty fork")
    reject(lambda: lean_cards(entries[1:2]), "wrong row")
    altered, _ = lean_cards([(6, [(0, 1, 0, 3)])])
    check(altered[6].need != rows[6].need, "orientation mutation")
    check(sum(c.height for c in rows) == 6438, "35 total height")
    print("Snaky 35 | 616 rows, 1837 references, 26703 reply classes, 4 boundaries, reversed opening")
    print("35 digest", fingerprint(rows))
    return rows


def coord(word):
    check(re.fullmatch("[0-9A-G]{2}", word), "coordinate")
    return tuple(int(ch, 17) for ch in word)


def literal_line(line, rows, count, dialect=LITERAL):
    """Reduce from right to left so each pivot is encountered after its whole subtree."""
    label, pivot, *words = line.split(" ")
    check(label == str(len(rows)), "card numbering")
    pending = []
    for word in reversed(words):
        atom = word.rstrip(")")
        pending.extend([None]*(len(word)-len(atom)))
        if atom.startswith("("):
            descendants = []
            while pending and pending[-1] is not None:
                descendants.append(pending.pop())
            check(pending, "unclosed")
            pending.pop()
            pending.append((IDENTITY, combine(coord(atom[1:]), descendants, count)))
            continue
        number, separator, code = atom.partition(":")
        check(number.isascii() and number.isdecimal() and number == str(int(number)), "reference syntax")
        check(int(number) < len(rows), "forward reference")
        f = IDENTITY
        if separator:
            check(len(code) == 3 and code[0] in "01234567" and
                  set(code[1:]) <= set("0123456789ABCDEFG"), "reference syntax")
            f = dialect[int(code[0])], coord(code[1:])
        count["refs"] += 1
        pending.append((f, rows[int(number)]))
    check(None not in pending, "extra close")
    return combine(coord(pivot), pending[::-1], count)


def check21(data):
    rows, stats = list(bases(False)), Counter()
    for line in data.splitlines():
        rows.append(literal_line(line, rows, stats))
    check(stats == {"forks": 1620, "refs": 4089, "replies": 37042}, stats)
    check(len(rows) == 728 and max(c.height for c in rows) == 21, "21 count")
    check((sum(len(c.need) for c in rows), sum(len(c.area) for c in rows),
           sum(c.height for c in rows)) == (3256, 20921, 5050), "21 totals")
    last = rows[727]
    check(last.pivot == (8, 8) and not last.need and last.height == 21
          and len(last.area) == 251 and last.area <= set(product(range(17), repeat=2)), "21 endpoint")
    check(rows[6].need == {(0, y) for y in range(5)}
          and rows[6].area - rows[6].need == {(1, 3), (1, 4), (1, 5)}, "card 6")
    check(rows[7].need == {(0, y) for y in range(1, 5)} and rows[7].height == 3
          and len(rows[7].area) == 11, "card 7")
    common, groups = last.area, []
    for c, group in groupby(last.children, key=lambda edge: edge[1]):
        members = list(group)
        for frame, child in members:
            common &= image(frame, child.area)
            check(image(frame, child.need) == {last.pivot}, "21 root placement")
        groups.append((rows.index(c), len(c.area), c.height, len(members), len(common - {last.pivot})))
    check(groups == [(648, 87, 15, 4, 35), (708, 225, 20, 4, 31), (712, 96, 15, 8, 21),
                     (713, 98, 15, 4, 12), (725, 167, 20, 8, 4), (726, 169, 20, 4, 0)], groups)
    check(common == {last.pivot}, "21 intersection")
    drop = combine(last.pivot, last.children[1:], Counter())
    wrong = combine((8, 7), last.children, Counter())
    check(drop.need == {(5, 11), (6, 10)} and wrong.need == {last.pivot}, "root mutation")
    for row, reason in [("6 14 6", "forward reference"), ("6 14 4:800", "reference syntax"),
                        ("6 14 (12 0", "unclosed"), ("6 14 (12)", "empty fork"),
                        ("6 14 4:0H0", "reference syntax"), ("7 14 4", "card numbering")]:
        reject(lambda: literal_line(row, rows[:6], Counter()), reason)
    damaged = data.splitlines()[311-6].rstrip(")")
    reject(lambda: literal_line(damaged, rows[:311], Counter()), "unclosed")
    mismatch = list(bases(False))
    for line in data.splitlines():
        mismatch.append(literal_line(line, mismatch, Counter(), LEAN))
    check(len(mismatch[-1].need) == 8274, "wrong rotation language")
    print("Snaky 21 | 728 numbered cards, 898 inline forks, 4089 references, 37042 reply classes")
    print("21 digest", fingerprint(rows))
    return rows


def exercise_plays(cards35, cards21):
    for s, t in product(LEAN, repeat=2):
        a, b = (s, (-2, 3)), (t, (1, -4))
        check(compose(a, b)[0] in LEAN and image(a, image(b, S)) == image(compose(a, b), S), "D4")
    check(tuple(LEAN.index(axes) for axes in LITERAL) == (0, 1, 4, 5, 2, 3, 6, 7), "dialect")
    # Follow one legal play per horizon. Test late padding and the unconstrained beta[N-1].
    for horizon, card in [(21, cards21[727]), (35, cards35[615])]:
        m, b = set(), set()
        frame = IDENTITY
        for k in range(horizon):
            check(len(m) == len(b) == k and not m & b, "prefix")
            move = (-100-k, 0)
            if horizon == 35 and k == 0:
                move = O
                frame = LEAN[2], O
            elif horizon == 35 and k == 1:
                move = (1, 0)  # Root pivot was claimed before this prerequisite.
                check(image(frame, card.need) == {move} and not b & image(frame, card.area), "reverse")
            elif card is not None:
                check(card.height <= horizon-k and image(frame, card.need) <= m
                      and not b & image(frame, card.area), "active claim")
                p = point(frame, card.pivot)
                if p not in m:
                    move = p
            check(move not in m | b, "fresh")
            m.add(move)
            if k+1 == horizon:
                check(len(m) == horizon and not m & b, "last Maker state")
                b.add(move)
                check(m & b == {move}, "unconstrained reply")
                continue
            reply = (100+k, 0)
            if horizon == 35 and k == 0:
                b.add((1, 1))
                continue
            if horizon == 21 and k < 2:
                reply = [(7, 8), (8, 6)][k]
            check(reply not in m | b, "legal reply")
            b.add(reply)
            if card is not None and card.children:
                choices = [(compose(frame, f), c) for f, c in card.children]
                if horizon == 21 and k < 2:
                    dest = [708, 684][k]
                    choices = [(f, c) for f, c in choices if c is cards21[dest]
                               and point(f, c.pivot) == [(8, 7), (11, 8)][k]]
                frame, card = next((f, c) for f, c in choices if not b & image(f, c.area))
            else:
                card = None
        check(any(image((axes, shift), S) <= m for axes in LEAN for shift in m), "HasSnaky")
    print("Plays | 64 compositions, nonlocal 21, diagonal 35, last reply collision at both horizons")


# Keep complete nested bags, including empty subtrees. Ordered draws are
# accumulated into sorted tuples after every draw, preserving multiplicities.
SPINS = range(3)
U = Q(1, 3)
SCORE = (2, -1, -1)


def append_bag(distributions):
    result = {(): Q(1)}
    for distribution in distributions:
        extension = defaultdict(Q)
        for prefix, old in result.items():
            for child, mass in distribution.items():
                if mass:
                    extension[tuple(sorted((*prefix, child)))] += old * mass
        result = dict(extension)
    return result


def blend(pairs):
    law = defaultdict(Q)
    for weight, row in pairs:
        for y, p in row.items():
            if p * weight:
                law[y] += p * weight
    check(sum(law.values()) == 1 and min(law.values()) > 0, "PMF")
    return dict(law)


def descend(law, offspring, channel):
    new = []
    for i in SPINS:
        one_child = blend((channel[i][j], law[j]) for j in SPINS)
        new.append(blend((mass, append_bag([one_child]*k)) for k, mass in offspring.items()))
    return new


def expand(y, one):
    if type(y) is int:
        return one[y]
    parts = [expand(o, one) for o in y]
    result = append_bag(parts)
    check(result == append_bag(reversed(parts)), "order-dependent expansion")
    return result


def score(y):
    return SCORE[y] if type(y) is int else sum(score(child) for child in y)


def posteriors(joint):
    marginal = sum(joint)
    clauses = tuple(w/marginal if marginal else Q(0) for w in joint)
    other = tuple((3*w)/(3*marginal) if marginal else U for w in joint)
    check(marginal == 0 or clauses == other, "posterior mismatch")
    return clauses, other


def tree(offspring, lam, depth):
    channel = [[(1-lam)*U + lam*(i == j) for j in SPINS] for i in SPINS]
    for i, row in enumerate(channel):
        check(min(row) >= 0 and sum(row) == 1, "admissible channel")
        check(sum(p*f for p, f in zip(row, SCORE)) == lam*SCORE[i], "channel eigenvalue")
    mu = sum((k*p for k, p in offspring.items()), Q(0))
    nu = sum((k*(k-1)*p for k, p in offspring.items()), Q(0))
    rho = mu * lam**2
    law = [{i: Q(1)} for i in SPINS]
    one = descend(law, offspring, channel)
    meansq, advantages = Q(2), []
    for n in range(depth+1):
        if n:
            new = descend(law, offspring, channel)
            kernel = {y: expand(y, one) for row in law for y in row}
            check(new == [blend((p, kernel[y]) for y, p in row.items()) for row in law],
                  "failure of multiset garbling")
            law = new
            meansq = mu*meansq + 2*nu*lam**2*(mu*lam)**(2*n-2)
        alpha = (mu*lam)**n
        tv = centered = square = covariance = projected = Q(0)
        conditional = [Q(0)] * 3
        for y in set().union(*law):
            joint = [U * row.get(y, 0) for row in law]
            weight = sum(joint)
            post, _ = posteriors(joint)
            delta = [p-U for p in post]
            distance = sum(map(abs, delta))/2
            norm = sum(z*z for z in delta)
            check(norm <= distance <= 2*U, "posterior TV bound")
            x = score(y)
            for i in SPINS:
                conditional[i] += 3*joint[i]*x
            tv += weight*distance
            centered += weight*norm
            square += weight*x*x
            covariance += weight*x*3*delta[0]
            projected += weight*(3*delta[0])**2
        check(conditional == [alpha*f for f in SCORE], "conditioned score sign")
        if lam < 0 and n % 2 and alpha != 0:
            unsigned = conditional[0]/(3*abs(alpha))
            check(unsigned == -2*U and unsigned != 2*U, "wrong normalization sign")
        check(square == meansq and covariance == 2*alpha, "moments")
        check(covariance**2 <= square * projected and projected == 3*centered, "projection")
        check(not advantages or tv <= advantages[-1], "monotonicity")
        if rho > 1:
            cap = max(Q(1), (nu/mu**2)*rho/(rho-1))
            ratio = square/(2*alpha**2)
            check(0 < ratio <= cap and tv >= 2*U/ratio, "positive floor")
        advantages.append(tv)
    return advantages, meansq


def moments():
    off1, off2 = posteriors([Q(0)]*3)
    check(off1 == (0,)*3 and off2 == (U,)*3, "off-support conventions")
    draws = append_bag([{0: U, 1: 2*U}]*2)
    check(draws[(0, 1)] == 4*U**2 and () not in draws and append_bag([]) == {(): 1}, "multiplicity")
    for lam in (Q(-1, 2), Q(0), Q(1)):
        values, second = tree({0: Q(1)}, lam, 2)
        check(values == [2*U, 0, 0] and second == 0, "childless")
    for bad in (Q(-3, 5), Q(6, 5)):
        reject(lambda: tree({2: Q(1)}, bad, 1), "admissible channel")
    for b, lam, n in [(2, Q(3, 4), 3), (2, Q(0), 2), (2, Q(1), 2),
                      (4, Q(-1, 2), 1), (5, Q(-1, 2), 1), (1, Q(1), 2)]:
        values, _ = tree({b: Q(1)}, lam, n)
        if lam == 0:
            check(values == [2*U, 0, 0], "zero channel")
        if lam == 1:
            check(set(values) == {2*U}, "identity")
        if lam < 0:
            check((b*lam**2 > 1) == (b == 5), "KS endpoint")
        if lam == Q(3, 4):
            check(values == [2*U, Q(13, 24), Q(3025, 6144), Q(14695696033, 32614907904)],
                  "binary values")
        if lam == Q(-1, 2):
            check(values[-1] == {4: Q(5, 8), 5: Q(31, 48)}[b], "negative values")
        print(f"Regular b={b} lambda={lam} |", " ".join(map(str, values)))
    # Check the Poisson shifts as coefficient identities with exp(-d) factored out.
    for k in range(41):
        for order in range(3):
            falling = (1, k, k*(k-1))[order]
            rhs = Q(1, factorial(k-order)) if k >= order else Q(0)
            check(Q(falling, factorial(k)) == rhs, "Poisson reindex")
    for d in (Q(0), Q(2), Q(9, 2), Q(5)):
        for order in [1, 2]:
            lhs = sum((k if order == 1 else k*(k-1))*d**k/factorial(k) for k in range(15))
            rhs = sum(d**(k+order)/factorial(k) for k in range(15-order))
            check(lhs == rhs, "Poisson prefix")
    critical = Q(1)
    for step in range(1, 41):
        critical = critical/(4*Q(-1, 2)**2) + Q(3, 4)
        check(critical == 1 + Q(3*step, 4), "critical linear growth")
        if step == 6:
            check(critical == Q(11, 2), "no geometric bound at equality")
    for d, lam in [(Q(2), Q(3, 4)), (Q(5), Q(-1, 2)), (Q(3, 2), Q(1))]:
        for nu in (d*d, d*(d-1)):
            rho = d*lam**2
            limit = nu*rho/(d**2*(rho-1))
            ratio = Q(1)
            for n in range(19):
                check(ratio == limit + (1-limit)/rho**n and 0 < ratio <= max(limit, Q(1)),
                      "geometric recurrence")
                ratio = ratio/rho + nu/d**2
        check(d*d != d*(d-1), "missing factorial distinction")
    # A bounded law has the same first two factorial moments as Poisson(2).
    # Its complete PMFs test extinction and multiplicities without a Poisson truncation.
    values, second = tree({0: U, 3: 2*U}, Q(3, 4), 2)
    regular, other = tree({2: Q(1)}, Q(3, 4), 2)
    check(values[0] == regular[0] and second > other and values[1] != regular[1], "offspring swap")
    print("Poisson | factorial shifts 0..40, 3 supercritical recurrences, bounded-law control",
          " ".join(map(str, values)))


# Encode unit sixth roots as exponents and add in Z[w] with w^2+w+1=0.
# exp(pi*i/3)=1+w, so even exponents are exactly 1, w and w^2.
UNITS = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
ZERO = (0, 0)
SIX = range(6)


def cyclotomic_sum(exponents):
    counts = Counter(k % 6 for k in exponents)
    return tuple(sum(counts[i]*UNITS[i][j] for i in SIX) for j in (0, 1))


def ratios(matrix, i, j):
    return tuple((x-y) % 6 for x, y in zip(matrix[i], matrix[j]))


def orthogonal(matrix, power):
    return all(cyclotomic_sum(power*k for k in ratios(matrix, i, j)) ==
               ((6, 0) if i == j else ZERO) for i, j in product(SIX, repeat=2))


def gram(matrix, power):
    check(len(matrix) == 6 and all(len(row) == 6 for row in matrix), "order")
    columns = tuple(zip(*matrix))
    result = orthogonal(columns, power)
    check(result == orthogonal(matrix, power), "transposition")
    return result


def fiber(z, cube):
    return cyclotomic_sum(t for t in z if (3*t) % 6 == cube)


def hadamard():
    check(all(a*a-a*b+b*b == 1 for a, b in UNITS), "unimodular")
    tao = [[2*int(ch) for ch in word] for word in
           ("000000", "001122", "010221", "012012", "022101", "021210")]
    check(gram(tao, 1) and gram(tao, 2), "Tao Gram")
    for i, j in product(SIX, repeat=2):
        z = ratios(tao, i, j)
        if i != j:
            check(sorted(z) == [0, 0, 2, 2, 4, 4], "Tao ratios")
        check(fiber(z, 3) == ZERO and fiber(z, 0) == ((6, 0) if i == j else ZERO), "Tao fiber")
    flipped = [row[:] for row in tao]
    flipped[0][0] += 3
    check(not gram(flipped, 1) and gram(flipped, 2)
          and fiber(ratios(flipped, 0, 1), 3) == (-1, 0), "H hypothesis")
    fourier = [[i*j % 6 for j in SIX] for i in SIX]
    z = ratios(fourier, 0, 3)
    check(gram(fourier, 1) and not gram(fourier, 2) and fiber(z, 0) == (3, 0)
          and fiber(z, 3) == (-3, 0), "square hypothesis")
    count = Counter()
    ordered = Counter()
    for z in combinations_with_replacement(SIX, 6):
        ways = factorial(6)
        for n in Counter(z).values():
            ways //= factorial(n)
        ordered["all"] += ways
        count["bags"] += 1
        first = cyclotomic_sum(z)
        inverse_square = cyclotomic_sum(-2*t for t in z)
        plus, minus = fiber(z, 0), fiber(z, 3)
        check(tuple(a+b for a, b in zip(plus, minus)) == first and
              tuple(a-b for a, b in zip(plus, minus)) == inverse_square, "fiber identity")
        if first == inverse_square == ZERO:
            check(plus == minus == ZERO, "two moment implication")
            for size in [1, 2, 4, 5]:
                check(cyclotomic_sum(sum(subset) for subset in combinations(z, size)) == ZERO,
                      "complementary elementary coefficients")
            count["valid"] += 1
            ordered["valid"] += ways
            if len({k % 2 for k in z}) == 2:
                check(z == tuple(SIX), "mixed fibers")
                count["mixed"] += 1
                ordered["mixed"] += ways
    check(count == {"bags": 462, "valid": 3, "mixed": 1}, count)
    check(ordered == {"all": 46656, "valid": 900, "mixed": 720}, ordered)
    print("Hadamard | 462 scalar bags, 3 satisfying both moments, 1 mixed, Tao and 3 hypothesis controls")


def catalogue(cards):
    """Enumerate base, inline and numbered witnesses in postorder."""
    full = set(cards)
    def inline(node):
        for _, child in node.children:
            if child not in full:
                yield from inline(child)
        yield node
    return [c for root in cards for c in inline(root)]


def free(board):
    x = 0
    while (x, 0) in board:
        x += 1
    return x, 0


def select(witnesses, turns, mine, theirs):
    spare = free(mine | theirs)
    if any(image((rotation, u), S) <= mine for u in mine for rotation in LEAN):
        return spare
    for node in witnesses:
        if node.height > turns or len(node.need) > len(mine):
            continue
        if not node.need:
            forbidden = {(x-u, y-v) for x, y in theirs for u, v in node.area}
            f = LEAN[0], free(forbidden)
        else:
            for rotation in LEAN:
                # Intersect all displacement sets, then remove placements covering an old blocker.
                candidate = None
                for u, v in image((rotation, O), node.need):
                    shifts = {(x-u, y-v) for x, y in mine}
                    candidate = shifts if candidate is None else candidate & shifts
                    if not candidate:
                        break
                valid = [d for d in sorted(candidate) if image((rotation, d), node.area).isdisjoint(theirs)]
                if valid:
                    f = rotation, valid[0]
                    break
            else:
                continue
        p = point(f, node.pivot)
        return spare if p in mine else p
    return spare


def policy_tests(long_cards, short_cards):
    extra = Counter()
    other = combine((1, 0), long_cards[615].children, extra)
    check(other.need == {O} and other.area == long_cards[615].area and other.height == 34,
          "reversed card")
    opening = []
    for card in [long_cards[i] for i in (557, 595, 603, 615)] + [other]:
        for r in LEAN:
            x, y = act(r, next(iter(card.need)))
            opening.append(((r, (-x, -y)), card))
    start = combine(O, opening, extra)
    check(not start.need and start.height == 35 and len(start.area) == 837, "35 opening")
    check(extra == {"forks": 2, "replies": 1522}, "additional reply classes")
    decks = [catalogue(long_cards) + [other, start], catalogue(short_cards)]
    check(list(map(len, decks)) == [618, 1626], "deck lengths")
    for deck, n, index in zip(decks, (35, 21), (0, 3)):
        mine, theirs = set(), set()
        for k in range(n):
            check(len(mine) == len(theirs) == k and mine.isdisjoint(theirs), "legal prefix")
            x, y = select(deck, n-k, mine, theirs)
            check((x, y) not in mine | theirs, "policy repeats")
            mine.add((x, y))
            if k == n-1:
                check(mine.isdisjoint(theirs) and len(mine) == n, "terminal legality")
                theirs.add((x, y))
                break
            neighbors = sorted(set(product(range(x-1, x+2), range(y-1, y+2))) - mine - theirs)
            reply = neighbors[index % len(neighbors)] if neighbors else (1000+k, 1000)
            check(reply not in mine | theirs, "reply repeats")
            theirs.add(reply)
        check(any(image((r, p), S) <= mine for p in mine for r in LEAN), "terminal shape")
        check(mine & theirs and select(deck, 0, mine, theirs) not in mine | theirs, "overlapping state")
    # A pivot can already be owned. Its replacement consumes a move.
    held = short_cards[6].need | {short_cards[6].pivot}
    check(select([short_cards[6]], 2, held, set()) == free(held), "replacement move")
    print("Deterministic policies | synthetic 35, 21, near replies, owned pivot, overlapping histories")


def main():
    text, raw = inputs()
    long_cards = check35(text)
    short_cards = check21(raw)
    check(fingerprint(long_cards) == "a3fbd4d4ac58b69a377ea458d579f0b79fd157d5dd06806ee7042fea6169a8a2",
          "35 numbered rows")
    check(fingerprint(short_cards) == "1d7a93f8cc222b5b8d3a5200cd13563c4f2d1bb4762486c5669a67f22bbeed94",
          "21 numbered rows")
    exercise_plays(long_cards, short_cards)
    policy_tests(long_cards, short_cards)
    moments()
    hadamard()
    print("Independent finite checks PASS | uncompiled_source")


if __name__ == "__main__":
    main()
