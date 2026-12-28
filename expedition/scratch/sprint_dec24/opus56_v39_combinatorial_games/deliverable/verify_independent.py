#!/usr/bin/env python3
"""Independent exact verifier for the combinatorial games package.

Standard library only, integers and fractions only. Run it with

    python3 -I -B verify_independent.py

The program does four things.

1. It checks the stored certificates in certificates.json.
2. It rebuilds the random corruptions from a fixed seed, checks them, and compares every verdict
   and every fault code with the verdicts printed by Lean in mutation_parity.json.
3. It confirms that the Lean data module contains the same rows, in the same order.
4. It recomputes small cases of the theorems by brute force from the definitions.

With "--emit DIR" it writes the certificate files and the Lean data module instead.
"""

import json
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

KINDS = (
    "nim_position",
    "nimber_field_op",
    "non_fermat_obstruction",
    "subtraction_period",
    "wythoff_beatty",
    "dyadic_order",
    "infinitesimal_gap",
    "switch_fuzziness",
)

FAULTS = {
    0: "accepted",
    1: "unknownKind",
    2: "badArity",
    3: "badShape",
    4: "outOfRange",
    10: "xorMismatch",
    11: "moveMissing",
    12: "moveForbidden",
    13: "moveIllegal",
    14: "moveNotWinning",
    20: "sumMismatch",
    21: "productMismatch",
    22: "inverseMismatch",
    30: "factorOutsideBlock",
    31: "noEscape",
    40: "valueMismatch",
    41: "periodNotLeast",
    42: "preperiodNotLeast",
    50: "beattyMismatch",
    51: "partnerMismatch",
    52: "notCold",
    53: "targetNotCold",
    60: "orderMismatch",
    61: "dyadicSumMismatch",
    70: "gapMismatch",
    80: "switchNotPositive",
    81: "switchMismatch",
}
CODE = {name: code for code, name in FAULTS.items()}

MUTANTS_PER_KIND = 90
SEED = 20261227


class CheckFailed(Exception):
    """A check of this program did not hold."""


def require(condition, message):
    if not condition:
        raise CheckFailed(message)


# ---------------------------------------------------------------- arithmetic


def mex(values):
    present = set(values)
    candidate = 0
    while candidate in present:
        candidate += 1
    return candidate


def xor_all(values):
    total = 0
    for value in values:
        total ^= value
    return total


POWER_CACHE = {}


def nim_powers(i, j):
    """Nim product of 2**i and 2**j, by the top Fermat 2-power that occurs."""
    if i < j:
        i, j = j, i
    if j == 0:
        return 1 << i
    key = (i, j)
    if key not in POWER_CACHE:
        top = 1 << (i.bit_length() - 1)
        if j < top:
            # i = top + r and the other factor lies in the block below
            result = nim_mul(1 << (i - top), 1 << j) << top
        else:
            low = nim_powers(i - top, j - top)
            fermat = 1 << top
            result = nim_mul(low, fermat ^ (fermat >> 1)) if low >= fermat else (
                (low << top) ^ nim_mul(low, fermat >> 1))
        POWER_CACHE[key] = result
    return POWER_CACHE[key]


def bits(value):
    return [i for i in range(value.bit_length()) if value >> i & 1]


def nim_mul(a, b):
    """Nim product from the products of powers of two."""
    result = 0
    right = bits(b)
    for i in bits(a):
        for j in right:
            result ^= nim_powers(i, j)
    return result


def grundy_table(amounts, length):
    table = []
    for n in range(length):
        table.append(mex(table[n - s] for s in amounts if 0 < s <= n))
    return table


def beatty(n):
    """Integer part of n times the golden ratio."""
    return (n + math.isqrt(5 * n * n)) // 2


def is_cold(x, y):
    low, high = min(x, y), max(x, y)
    return low == beatty(high - low)


# ---------------------------------------------------------------- certificates


def in_range(bound, values):
    return all(0 <= value < bound for value in values)


def lengths_ok(fields, pattern):
    return all(want is None or len(field) == want for field, want in zip(fields, pattern))


SHAPES = {
    1: (None, 1, None),
    2: (1, 2, 3),
    3: (1, 3),
    4: (None, 2, None),
    5: (3, 2, None),
    6: (2, 2, 1, 2),
    7: (1, 2, 1),
    8: (2, 2, 1),
}


def judge_nim(fields):
    heaps, (claimed,), move = fields
    if not in_range(2 ** 64, [claimed] + heaps + move) or len(heaps) > 64:
        return "outOfRange"
    if len(move) not in (0, 2):
        return "badShape"
    if xor_all(heaps) != claimed:
        return "xorMismatch"
    if not move:
        return "moveMissing" if claimed else "accepted"
    if claimed == 0:
        return "moveForbidden"
    index, size = move
    if index >= len(heaps) or size >= heaps[index]:
        return "moveIllegal"
    after = heaps[:index] + [size] + heaps[index + 1:]
    return "moveNotWinning" if xor_all(after) else "accepted"


def judge_field(fields):
    (level,), (a, b), (total, product, inverse) = fields
    if not in_range(5, [level]) or not in_range(2 ** 64, [a, b, total, product, inverse]):
        return "outOfRange"
    size = 1 << (1 << level)
    if a >= size or b >= size:
        return "outOfRange"
    if a ^ b != total:
        return "sumMismatch"
    if nim_mul(a, b) != product:
        return "productMismatch"
    if a == 0:
        good = inverse == 0
    else:
        good = inverse < size and nim_mul(a, inverse) == 1
    return "accepted" if good else "inverseMismatch"


def judge_escape(fields):
    (exponent,), (x, y, product) = fields
    if not in_range(33, [exponent]) or not in_range(2 ** 64, [x, y, product]):
        return "outOfRange"
    size = 1 << exponent
    if x >= size or y >= size:
        return "factorOutsideBlock"
    if nim_mul(x, y) != product:
        return "productMismatch"
    return "noEscape" if product < size else "accepted"


def judge_period(fields):
    amounts, (pre, period), table = fields
    if not (in_range(25, amounts) and in_range(65, [pre, period]) and in_range(65, table)):
        return "outOfRange"
    if period == 0 or len(table) != pre + period:
        return "badShape"

    def claimed(n):
        return table[n] if n < pre else table[pre + (n - pre) % period]

    window = pre + max(amounts, default=0) + period
    if grundy_table(amounts, window) != [claimed(n) for n in range(window)]:
        return "valueMismatch"
    cycle = table[pre:]
    if any(cycle == cycle[q:] + cycle[:q] for q in range(1, period)):
        return "periodNotLeast"
    if pre and claimed(pre - 1 + period) == claimed(pre - 1):
        return "preperiodNotLeast"
    return "accepted"


def judge_wythoff(fields):
    (n, a, b), (x, y), move = fields
    if not in_range(2 ** 256, [n, a, b, x, y] + move):
        return "outOfRange"
    if len(move) not in (0, 2):
        return "badShape"
    if a != beatty(n):
        return "beattyMismatch"
    if b != a + n:
        return "partnerMismatch"
    if not move:
        return "accepted" if is_cold(x, y) else "notCold"
    down, across = x - move[0], y - move[1]
    if (down, across) == (0, 0) or min(down, across) < 0 or (down and across and down != across):
        return "moveIllegal"
    return "accepted" if is_cold(*move) else "targetNotCold"


def judge_dyadic(fields):
    (k1, n1), (k2, n2), (sign,), (ks, ns) = fields
    if not in_range(129, [n1, n2, ns]):
        return "outOfRange"
    first, second = Fraction(k1, 2 ** n1), Fraction(k2, 2 ** n2)
    if (first > second) - (first < second) != sign:
        return "orderMismatch"
    return "accepted" if first + second == Fraction(ks, 2 ** ns) else "dyadicSumMismatch"


def judge_gap(fields):
    (copies,), (k, n), (sign,) = fields
    if not in_range(2 ** 64, [copies]) or not in_range(129, [n]):
        return "outOfRange"
    # compare (0, copies) with (k / 2**n, 0): ordinary part first, then the infinitesimal part
    left, right = (Fraction(0), copies), (Fraction(k, 2 ** n), 0)
    return "accepted" if (left > right) - (left < right) == sign else "gapMismatch"


def judge_switch(fields):
    (k, n), (num, exp), (sign,) = fields
    if not in_range(129, [n, exp]):
        return "outOfRange"
    if k <= 0:
        return "switchNotPositive"
    size, other = Fraction(k, 2 ** n), Fraction(num, 2 ** exp)
    truth = 0 if abs(other) <= size else (-1 if other > 0 else 1)
    return "accepted" if truth == sign else "switchMismatch"


JUDGES = {
    1: judge_nim,
    2: judge_field,
    3: judge_escape,
    4: judge_period,
    5: judge_wythoff,
    6: judge_dyadic,
    7: judge_gap,
    8: judge_switch,
}


def judge(tag, fields):
    """Fault code of a certificate, zero when it is accepted."""
    if tag not in JUDGES:
        return CODE["unknownKind"]
    pattern = SHAPES[tag]
    if len(fields) != len(pattern):
        return CODE["badArity"]
    if not lengths_ok(fields, pattern):
        return CODE["badShape"]
    return CODE[JUDGES[tag](fields)]


# ---------------------------------------------------------------- stored certificates


def nim_certificate(heaps):
    total = xor_all(heaps)
    move = []
    if total:
        index = next(i for i, heap in enumerate(heaps) if heap ^ total < heap)
        move = [index, heaps[index] ^ total]
    return [heaps, [total], move]


def nim_inverse(a, size):
    """Inverse in a block of the given size, as the power size - 2."""
    result, base, exponent = 1, a, size - 2
    while exponent:
        if exponent & 1:
            result = nim_mul(result, base)
        base = nim_mul(base, base)
        exponent >>= 1
    return result if a else 0


def field_certificate(level, a, b):
    size = 1 << (1 << level)
    return [[level], [a, b], [a ^ b, nim_mul(a, b), nim_inverse(a, size)]]


def escape_certificate(exponent):
    top = 1 << (exponent.bit_length() - 1)
    x, y = 1 << (exponent - top), 1 << top
    return [[exponent], [x, y, nim_mul(x, y)]]


def period_certificate(amounts, pre, period):
    return [amounts, [pre, period], grundy_table(amounts, pre + period)]


def wythoff_reply(x, y):
    """A move to a cold pair, or nothing when the pair is cold."""
    if is_cold(x, y):
        return []
    if x > y:
        return wythoff_reply(y, x)[::-1]
    base = beatty(y - x)
    if base < x:
        return [base, base + y - x]
    jump = beatty(x + 1) - beatty(x)
    if jump == 2:
        return [x, beatty(x) + 1]
    return [x, beatty(2 * x - beatty(x))]


def wythoff_certificate(n, x, y):
    return [[n, beatty(n), beatty(n) + n], [x, y], wythoff_reply(x, y)]


def dyadic_certificate(k1, n1, k2, n2):
    first, second = Fraction(k1, 2 ** n1), Fraction(k2, 2 ** n2)
    total = first + second
    return [[k1, n1], [k2, n2], [(first > second) - (first < second)],
            [total.numerator, total.denominator.bit_length() - 1]]


def switch_certificate(k, n, num, exp):
    size, other = Fraction(k, 2 ** n), Fraction(num, 2 ** exp)
    return [[k, n], [num, exp], [0 if abs(other) <= size else (-1 if other > 0 else 1)]]


def stored_certificates():
    """All stored certificates as (class, tag, fields)."""
    good = []
    for heaps in ([3, 5, 6], [3, 5, 7], [1, 2, 3, 4, 5], [2 ** 40 + 9, 2 ** 33, 77], [],
                  [8, 8, 21, 21], [2 ** 63, 2 ** 63 - 1, 12345]):
        good.append((1, nim_certificate(heaps)))
    for level, a, b in ((0, 1, 1), (1, 2, 3), (2, 4, 4), (2, 13, 7), (3, 16, 16), (3, 200, 131),
                        (4, 256, 256), (4, 51234, 60001)):
        good.append((2, field_certificate(level, a, b)))
    for exponent in (3, 5, 6, 7, 9, 12, 15, 17, 24, 31):
        good.append((3, escape_certificate(exponent)))
    for amounts, pre, period in (([1, 2, 3], 0, 4), ([1, 3, 4], 0, 7), ([2, 5], 0, 7),
                                 ([1, 3, 6], 0, 9), ([2, 4, 7], 8, 3), ([3, 5, 9], 14, 2),
                                 ([4, 7, 12], 19, 19), ([1, 2, 5, 9], 0, 10)):
        good.append((4, period_certificate(amounts, pre, period)))
    for n, x, y in ((0, 0, 0), (1, 1, 2), (7, 11, 18), (12, 10, 10), (40, 50, 33), (100, 6, 25),
                    (10 ** 6, 5, 9), (10 ** 30, beatty(10 ** 20), beatty(10 ** 20) + 10 ** 20),
                    (12345678901234567890, 10 ** 25, 10 ** 25 + 7)):
        good.append((5, wythoff_certificate(n, x, y)))
    for args in ((1, 1, 1, 2), (-3, 2, 5, 3), (6, 3, 3, 2), (7, 0, -7, 0), (1, 100, 1, 99),
                 (-255, 8, -1, 0), (12345, 13, -54321, 17)):
        good.append((6, dyadic_certificate(*args)))
    for copies, k, n, sign in ((1, 1, 0, -1), (1, 1, 64, -1), (10 ** 9, 1, 128, -1),
                               (5, 0, 3, 1), (0, 0, 2, 0), (3, -1, 128, 1), (0, 5, 5, -1)):
        good.append((7, [[copies], [k, n], [sign]]))
    for args in ((1, 0, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0), (1, 0, 5, 2), (3, 1, -7, 2),
                 (1, 6, 1, 7), (9, 3, -9, 3)):
        good.append((8, switch_certificate(*args)))
    tampered = [
        (1, [[3, 5, 6], [1], []]),
        (1, [[3, 5, 7], [1], []]),
        (1, [[3, 5, 6], [0], [0, 1]]),
        (1, [[3, 5, 7], [1], [0, 3]]),
        (1, [[3, 5, 7], [1], [0, 1]]),
        (2, [[2], [4, 4], [1, 6, 15]]),
        (2, [[2], [4, 4], [0, 16, 15]]),
        (2, [[2], [4, 4], [0, 6, 14]]),
        (2, [[2], [16, 4], [20, 64, 1]]),
        (3, [[3], [2, 8, 11]]),
        (3, [[3], [2, 4, 9]]),
        (3, [[4], [2, 4, 8]]),
        (3, [[8], [16, 16, 24]]),
        (4, [[1, 3, 4], [0, 7], [0, 1, 0, 1, 2, 3, 3]]),
        (4, [[1, 2], [0, 6], [0, 1, 2, 0, 1, 2]]),
        (4, [[1, 2], [1, 3], [0, 1, 2, 0]]),
        (5, [[7, 12, 19], [11, 18], []]),
        (5, [[7, 11, 19], [11, 18], []]),
        (5, [[7, 11, 18], [11, 17], []]),
        (5, [[7, 11, 18], [10, 10], [9, 8]]),
        (5, [[7, 11, 18], [10, 10], [9, 9]]),
        (6, [[1, 1], [1, 2], [-1], [3, 2]]),
        (6, [[1, 1], [1, 2], [1], [1, 1]]),
        (7, [[1], [1, 64], [1]]),
        (7, [[1], [0, 3], [0]]),
        (8, [[1, 0], [1, 0], [-1]]),
        (8, [[1, 0], [-1, 0], [1]]),
        (8, [[-1, 0], [0, 0], [0]]),
    ]
    malformed = [
        (0, [[1], [2]]),
        (9, [[1, 0], [0, 0], [0]]),
        (1, [[3, 5, 6], [0]]),
        (1, [[3, 5, 6], [0, 0], []]),
        (1, [[3, -5, 6], [0], []]),
        (2, [[2], [4], [0, 6, 15]]),
        (2, [[9], [4, 4], [0, 6, 15]]),
        (3, [[3], [2, 4, 8], []]),
        (4, [[1, 2], [0, 0], []]),
        (5, [[7, 11, 18], [10, 10], [9]]),
        (6, [[1, -1], [1, 2], [1], [3, 2]]),
        (7, [[], [1, 2], [-1]]),
        (8, [[1, 0], [1, 0], []]),
    ]
    rows = [("accepted", tag, fields) for tag, fields in good]
    rows += [("tampered", tag, fields) for tag, fields in tampered]
    rows += [("malformed", tag, fields) for tag, fields in malformed]
    return rows


# ---------------------------------------------------------------- random corruptions


class Generator:
    """A small xorshift generator, so the sequence does not depend on the Python version."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        mask = (1 << 64) - 1
        self.state ^= (self.state << 13) & mask
        self.state ^= self.state >> 7
        self.state ^= (self.state << 17) & mask
        return self.state % bound


def corrupt_number(gen, value):
    choice = gen.below(8)
    if choice < 3:
        return value + 1
    if choice < 5:
        return value - 1
    if choice == 5:
        return -value - 1
    if choice == 6:
        return gen.below(20)
    return value ^ (1 << gen.below(6)) if value >= 0 else value - 2


def corrupt(gen, tag, fields):
    """One or two random edits of a certificate."""
    fields = [list(field) for field in fields]
    for _ in range(1 + gen.below(2)):
        action = gen.below(28)
        filled = [i for i, field in enumerate(fields) if field]
        if action == 0:
            tag = gen.below(12)
        elif action == 1 and fields:
            fields.pop(gen.below(len(fields)))
        elif action == 2:
            fields.append([gen.below(9)])
        elif action == 3 and filled:
            target = fields[filled[gen.below(len(filled))]]
            target.pop(gen.below(len(target)))
        elif action == 4 and fields:
            fields[gen.below(len(fields))].append(gen.below(9))
        elif action == 5 and filled:
            target = fields[filled[gen.below(len(filled))]]
            i, j = gen.below(len(target)), gen.below(len(target))
            target[i], target[j] = target[j], target[i]
        elif action == 6 and len(fields[-1]) == 2 and tag in (1, 5):
            fields[-1] = []
        elif filled:
            target = fields[filled[gen.below(len(filled))]]
            i = gen.below(len(target))
            target[i] = corrupt_number(gen, target[i])
    return tag, fields


def mutants():
    """The random corruptions, without repetitions, as (tag of the source, tag, fields)."""
    gen = Generator(SEED)
    sources = [(tag, fields) for label, tag, fields in stored_certificates()
               if label == "accepted"]
    seen = {json.dumps([tag, fields]) for tag, fields in sources}
    rows = []
    for kind in range(1, 9):
        pool = [fields for tag, fields in sources if tag == kind]
        made = 0
        while made < MUTANTS_PER_KIND:
            tag, fields = corrupt(gen, kind, pool[gen.below(len(pool))])
            key = json.dumps([tag, fields])
            if key not in seen:
                seen.add(key)
                rows.append((kind, tag, fields))
                made += 1
    return rows


# ---------------------------------------------------------------- files


def kind_name(tag):
    return KINDS[tag - 1] if 1 <= tag <= 8 else "unregistered_%d" % tag


def certificate_document():
    rows = []
    for index, (label, tag, fields) in enumerate(stored_certificates(), 1):
        code = judge(tag, fields)
        rows.append({"id": "C%03d" % index, "class": label, "kind": kind_name(tag), "tag": tag,
                     "fields": fields, "code": code, "fault": FAULTS[code]})
    return {"kinds": list(KINDS), "certificates": rows}


def mutation_document(lean_codes):
    rows = []
    for index, (source, tag, fields) in enumerate(mutants(), 1):
        code = judge(tag, fields)
        rows.append({"id": "M%03d" % index, "source_kind": kind_name(source), "tag": tag,
                     "fields": fields, "python": code, "lean": lean_codes[index - 1]
                     if lean_codes else None})
    return {"seed": SEED, "count": len(rows), "mutants": rows}


def dump(document, list_key):
    """JSON with one row per line."""
    head = {key: value for key, value in document.items() if key != list_key}
    text = json.dumps(head, sort_keys=True)[:-1]
    body = ",\n  ".join(json.dumps(row) for row in document[list_key])
    return "%s,\n \"%s\": [\n  %s\n ]}\n" % (text, list_key, body)


def all_rows():
    """Stored certificates followed by corruptions, as (tag, fields, code)."""
    rows = [(tag, fields) for _, tag, fields in stored_certificates()]
    rows += [(tag, fields) for _, tag, fields in mutants()]
    return [(tag, fields, judge(tag, fields)) for tag, fields in rows]


CHUNK = 100


def lean_module():
    rows = all_rows()
    out = ["import CombinatorialGames.Checker", "", "/-!", "# Verdict parity with the Python verifier",
           "", "Each row is a tag, the payload, and the code that the Python verifier returned. The kernel",
           "evaluates `check` on every row. The rows are the stored certificates, then the random",
           "corruptions. The file is written by `verify_independent.py --emit`.", "-/", "",
           "namespace CombinatorialGames", "",
           "/-- A row: tag, payload, expected code. -/",
           "abbrev Row := Nat × List (List Int) × Nat", "",
           "/-- The verdict code of a row, computed by the Lean checker. -/",
           "def rowCode (r : Row) : Nat := verdictCode (check ⟨r.1, r.2.1⟩)", "",
           "/-- The Lean verdict agrees with the recorded one. -/",
           "def rowOk (r : Row) : Bool := rowCode r == r.2.2", ""]
    names = []
    for start in range(0, len(rows), CHUNK):
        name = "rows%d" % (start // CHUNK)
        names.append(name)
        out.append("/-- Rows from number %d on. -/" % (start + 1))
        out.append("def %s : List Row := [" % name)
        out.append(",\n".join("  (%d, %s, %d)" % (tag, json.dumps(fields), code)
                              for tag, fields, code in rows[start:start + CHUNK]) + "]")
        out.append("")
        out.append("theorem %s_ok : %s.all rowOk = true := by decide +kernel" % (name, name))
        out.append("")
    out.append("/-- All rows. -/")
    out.append("def allRows : List Row :=\n  %s" % " ++ ".join(names))
    out.append("")
    out.append("theorem allRows_length : allRows.length = %d := by decide +kernel" % len(rows))
    out.append("")
    out.append("/-- **Parity.** On every row the Lean verdict and fault code equal the Python ones. -/")
    out.append("theorem parity : ∀ r ∈ allRows, verdictCode (check ⟨r.1, r.2.1⟩) = r.2.2 := by")
    out.append("  have h : allRows.all rowOk = true := by")
    out.append("    simp only [allRows, List.all_append, Bool.and_eq_true]")
    out.append("    exact %s" % nest(["%s_ok" % name for name in names]))
    out.append("  exact fun r hr => eq_of_beq (List.all_eq_true.mp h r hr)")
    out += ["", "end CombinatorialGames", ""]
    return "\n".join(out)


def nest(names):
    text = names[0]
    for name in names[1:]:
        text = "⟨%s, %s⟩" % (text, name)
    return text


def read_text(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as handle:
        return handle.read()


def write_text(path, text):
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def emit(target):
    """Write the generated files. Lean verdicts are taken from lean_verdicts.txt if present."""
    verdict_path = os.path.join(target, "lean_verdicts.txt")
    codes = None
    if os.path.exists(verdict_path):
        with open(verdict_path, encoding="utf-8") as handle:
            codes = [int(line) for line in handle.read().split()]
        require(len(codes) == len(all_rows()), "Lean verdict count")
        codes = codes[len(stored_certificates()):]
    write_text(os.path.join(target, "certificates.json"),
               dump(certificate_document(), "certificates"))
    write_text(os.path.join(target, "mutation_parity.json"),
               dump(mutation_document(codes), "mutants"))
    write_text(os.path.join(target, "CombinatorialGames", "ParityData.lean"), lean_module())


# ---------------------------------------------------------------- brute force: pillar 1


def random_impartial(gen, count):
    """Random impartial games; a game is a frozenset of earlier games."""
    games = [frozenset()]
    while len(games) < count:
        size = 1 + gen.below(4)
        games.append(frozenset(games[gen.below(len(games))] for _ in range(size)))
    return games


def check_impartial():
    gen = Generator(7)
    games = random_impartial(gen, 40)
    grundy, lost = {}, {}

    def value(game):
        if game not in grundy:
            grundy[game] = mex([value(option) for option in game])
        return grundy[game]

    def second_player_wins(first, second):
        key = (first, second)
        if key not in lost:
            lost[key] = (not any(second_player_wins(option, second) for option in first)
                         and not any(second_player_wins(first, option) for option in second))
        return lost[key]

    pairs = 0
    for first in games:
        for second in games:
            require(second_player_wins(first, second) == (value(first) == value(second)),
                    "Sprague-Grundy on a random pair")
            pairs += 1
    heap_positions = 0
    outcome = {}
    for a in range(9):
        for b in range(9):
            for c in range(9):
                options = ([(i, b, c) for i in range(a)] + [(a, i, c) for i in range(b)]
                           + [(a, b, i) for i in range(c)])
                outcome[a, b, c] = not any(outcome[option] for option in options)
                require(outcome[a, b, c] == (a ^ b ^ c == 0), "Bouton")
                heap_positions += 1
    return "%d sums of random games, %d three-heap positions" % (pairs, heap_positions)


# ---------------------------------------------------------------- brute force: pillar 2


def lean_inverse_table():
    text = read_text(os.path.join("CombinatorialGames", "NimberField.lean"))
    body = text.split("def invTable : List Nat := [", 1)[1].split("]", 1)[0]
    return [int(entry) for entry in body.replace("\n", " ").split(",")]


def check_nimbers():
    size = 36
    table = [[0] * size for _ in range(size)]
    for a in range(size):
        for b in range(size):
            table[a][b] = mex(table[x][b] ^ table[a][y] ^ table[x][y]
                              for x in range(a) for y in range(b))
            require(table[a][b] == nim_mul(a, b), "mex definition of the nim product")
    inverses = lean_inverse_table()
    for order in (2, 4, 16, 256):
        for a in range(order):
            row = [nim_mul(a, b) for b in range(order)]
            require(max(row) < order, "closure")
            if a:
                require(sorted(row) == list(range(order)), "each row is a permutation")
                require(row.index(1) == inverses[a], "inverse table in the Lean source")
    for i in range(16):
        for j in range(16):
            for k in range(16):
                x, y, z = 1 << i, 1 << j, 1 << k
                require(nim_mul(nim_mul(x, y), z) == nim_mul(x, nim_mul(y, z)), "associativity")
    for level in range(7):
        fermat = 1 << (1 << level)
        require(2 * nim_mul(fermat, fermat) == 3 * fermat, "square of a Fermat 2-power")
    closed = [m for m in range(65)
              if all(nim_powers(i, j) < 1 << m for i in range(m) for j in range(m))]
    require(closed == [0, 1, 2, 4, 8, 16, 32, 64], "closed blocks")
    for level in range(4):
        order = 1 << (1 << level)
        image = {nim_mul(x, x) ^ x for x in range(order)}
        require(image == set(range(order // 2)), "image of x*x + x")
    return "%d products from the mex rule, fields 2, 4, 16, 256, closed exponents up to 64: %s" % (
        size * size, ", ".join(map(str, closed)))


# ---------------------------------------------------------------- brute force: pillar 3


def exact_period(table, bound):
    """Least period and then least preperiod that fit a long table."""
    for period in range(1, bound):
        pre = len(table) - period
        while pre and table[pre - 1] == table[pre - 1 + period]:
            pre -= 1
        if pre < len(table) // 2:
            return pre, period
    raise CheckFailed("no period found")


def check_subtraction():
    for k in range(1, 13):
        require(grundy_table(range(1, k + 1), 300) == [n % (k + 1) for n in range(300)],
                "amounts 1 to k")
    found = []
    for amounts in ([1, 3, 4], [2, 5], [1, 3, 6], [2, 4, 7]):
        pre, period = exact_period(grundy_table(amounts, 2000), 100)
        found.append("%s: %d+%d" % (amounts, pre, period))
    require(found == ["[1, 3, 4]: 0+7", "[2, 5]: 0+7", "[1, 3, 6]: 0+9", "[2, 4, 7]: 8+3"],
            "exact periods")
    return "preperiod+period " + ", ".join(found)


def check_wythoff():
    size = 70
    lost = {}
    for x in range(size):
        for y in range(size):
            lost[x, y] = not (any(lost[i, y] for i in range(x)) or any(lost[x, j] for j in range(y))
                              or any(lost[x - d, y - d] for d in range(1, min(x, y) + 1)))
            require(lost[x, y] == is_cold(x, y), "Wythoff's theorem")
            reply = wythoff_reply(x, y)
            require(bool(reply) != lost[x, y] and (not reply or is_cold(*reply)), "explicit reply")
    used, least = set(), 0
    terms = 20000
    for n in range(terms):
        while least in used:
            least += 1
        require(least == beatty(n), "greedy sequence")
        form = least * least - least * n - n * n
        above = (least + 1) ** 2 - (least + 1) * n - n * n
        require((form < 0 if n else form == 0) and above > 0, "golden form")
        require(n == 0 or least + n not in used, "no overlap")
        used.update((least, least + n))
    require(set(range(least)) <= used, "covering")
    return "%d positions, %d greedy terms" % (size * size, terms)


# ---------------------------------------------------------------- brute force: pillar 4


GAME_INDEX = {}
GAME_LIST = []


def make(left, right):
    """Intern a partizan game given by indices of its options."""
    key = (frozenset(left), frozenset(right))
    if key not in GAME_INDEX:
        GAME_INDEX[key] = len(GAME_LIST)
        GAME_LIST.append(key)
    return GAME_INDEX[key]


ORDER_CACHE = {}
SUM_CACHE = {}


def at_most(g, h):
    key = (g, h)
    if key not in ORDER_CACHE:
        ORDER_CACHE[key] = (not any(at_most(h, option) for option in GAME_LIST[g][0])
                            and not any(at_most(option, g) for option in GAME_LIST[h][1]))
    return ORDER_CACHE[key]


def plus(g, h):
    key = (g, h)
    if key not in SUM_CACHE:
        (gl, gr), (hl, hr) = GAME_LIST[g], GAME_LIST[h]
        SUM_CACHE[key] = make([plus(x, h) for x in gl] + [plus(g, x) for x in hl],
                              [plus(x, h) for x in gr] + [plus(g, x) for x in hr])
    return SUM_CACHE[key]


def minus(g):
    left, right = GAME_LIST[g]
    return make([minus(x) for x in right], [minus(x) for x in left])


def relation(g, h):
    below, above = at_most(g, h), at_most(h, g)
    if below and above:
        return "="
    if below:
        return "<"
    return ">" if above else "|"


def dyadic_game(value):
    """Canonical game of a dyadic fraction."""
    if value.denominator == 1:
        if value == 0:
            return make([], [])
        if value > 0:
            return make([dyadic_game(value - 1)], [])
        return make([], [dyadic_game(value + 1)])
    step = Fraction(1, value.denominator)
    return make([dyadic_game(value - step)], [dyadic_game(value + step)])


def compare(x, y):
    return "=" if x == y else ("<" if x < y else ">")


def check_partizan():
    zero = make([], [])
    star = make([zero], [zero])
    up = make([zero], [star])
    values = sorted({Fraction(k, 2 ** n) for n in range(4) for k in range(-2 * 2 ** n, 2 * 2 ** n + 1)})
    games = {value: dyadic_game(value) for value in values}
    pairs = 0
    for x in values:
        for y in values:
            require(relation(games[x], games[y]) == compare(x, y), "dyadic order")
            pairs += 1
    small = [value for value in values if value.denominator <= 4]
    for x in small:
        for y in small:
            require(relation(plus(games[x], games[y]), dyadic_game(x + y)) == "=", "dyadic sum")
    require(relation(star, zero) == "|" and relation(plus(star, star), zero) == "=", "star")
    require(relation(up, zero) == ">" and relation(up, star) == "|", "up")
    require(relation(plus(up, up), star) == ">", "two ups and star")
    multiple = zero
    for _ in range(4):
        multiple = plus(multiple, up)
        for n in range(7):
            require(relation(multiple, dyadic_game(Fraction(1, 2 ** n))) == "<", "multiples of up")
        require(relation(multiple, zero) == ">", "multiples of up are positive")
        require(all(relation(multiple, games[value]) != "=" for value in values), "up is no number")
    switches = 0
    for x in small:
        if x <= 0:
            continue
        switch = make([games[x]], [games[-x]])
        require(minus(switch) == switch and relation(plus(switch, switch), zero) == "=",
                "switch is its own negative")
        for y in values:
            expected = "|" if abs(y) <= x else ("<" if y > 0 else ">")
            require(relation(switch, games[y]) == expected, "switch against a dyadic")
            switches += 1
    sample = [zero, star, up, minus(up), plus(up, star), make([games[Fraction(1)]], [games[Fraction(-1)]]),
              games[Fraction(1, 2)], games[Fraction(-3, 4)], make([star], [zero]), make([up], [star])]
    for g in sample:
        require(relation(plus(g, minus(g)), zero) == "=", "inverse")
        for h in sample:
            require(relation(plus(g, h), plus(h, g)) == "=", "commutativity")
            for k in sample:
                require(plus(plus(g, h), k) == plus(g, plus(h, k)), "associativity")
                require(at_most(g, h) == at_most(plus(g, k), plus(h, k)), "monotone sums")
                require(not (at_most(g, h) and at_most(h, k)) or at_most(g, k), "transitivity")
    return "%d ordered pairs of dyadics, %d switch comparisons, %d games in the law sample" % (
        pairs, switches, len(sample))


# ---------------------------------------------------------------- certificates and parity


def check_stored():
    document = json.loads(read_text("certificates.json"))
    require(document == certificate_document(), "certificates.json matches the generator")
    rows = document["certificates"]
    require(len(rows) >= 60, "at least 60 certificates")
    counts = {"accepted": 0, "tampered": 0, "malformed": 0}
    for row in rows:
        code = judge(row["tag"], row["fields"])
        require(code == row["code"], "stored verdict of " + row["id"])
        require((code == 0) == (row["class"] == "accepted"), "class of " + row["id"])
        require((row["class"] == "malformed") == (code in (1, 2, 3, 4)) or code == 4,
                "kind of fault of " + row["id"])
        counts[row["class"]] += 1
    return "%d certificates: %d accepted, %d tampered, %d malformed" % (
        len(rows), counts["accepted"], counts["tampered"], counts["malformed"])


def check_mutants():
    document = json.loads(read_text("mutation_parity.json"))
    rows = document["mutants"]
    fresh = mutants()
    require(len(rows) == len(fresh) == document["count"] >= 600, "at least 600 corruptions")
    seen = {row["code"] for row in json.loads(read_text("certificates.json"))["certificates"]}
    accepted, agree = 0, 0
    for row, (source, tag, fields) in zip(rows, fresh):
        require((row["source_kind"], row["tag"], row["fields"]) == (kind_name(source), tag, fields),
                "corruption " + row["id"])
        code = judge(tag, fields)
        require(code == row["python"] and code == row["lean"], "parity of " + row["id"])
        agree += 1
        accepted += code == 0
        seen.add(code)
    require(seen == set(FAULTS), "every fault code occurs")
    return "%d of %d verdicts and codes agree with Lean, %d refused, %d still true, %d codes seen" % (
        agree, len(rows), len(rows) - accepted, accepted, len(seen) - 1)


def check_lean_rows():
    text = read_text(os.path.join("CombinatorialGames", "ParityData.lean"))
    require(text == lean_module(), "Lean data module matches the generator")
    codes = [int(line) for line in read_text("lean_verdicts.txt").split()]
    require(codes == [code for _, _, code in all_rows()], "verdicts printed by Lean")
    return "%d rows are identical in the Lean module, and Lean printed the same codes" % len(codes)


CHECKS = (
    ("impartial games", check_impartial),
    ("nimbers", check_nimbers),
    ("subtraction games", check_subtraction),
    ("Wythoff and Beatty", check_wythoff),
    ("partizan games", check_partizan),
    ("stored certificates", check_stored),
    ("random corruptions", check_mutants),
    ("Lean data module", check_lean_rows),
)


def main(arguments):
    sys.setrecursionlimit(10000)
    if len(arguments) == 2 and arguments[0] == "--emit":
        emit(arguments[1])
        print("files written")
        return 0
    if arguments:
        print("usage: verify_independent.py [--emit DIR]")
        return 2
    failures = 0
    for name, function in CHECKS:
        try:
            print("PASS  %s: %s" % (name, function()))
        except CheckFailed as error:
            failures += 1
            print("FAIL  %s: %s" % (name, error))
    print("RESULT %s" % ("FAIL" if failures else "PASS"))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
