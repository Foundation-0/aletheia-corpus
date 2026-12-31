"""Verify the rank proof and construct strong edge colourings."""
import argparse
from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import stat
import sys


FILES = (
    "README.md", "MANUSCRIPT.md", "verify_ore_double_covers.py",
    "independent_oracle.py", "mutate_ore_double_covers.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)
FAMILIES = ((1, 1), (1, 4), (4, 1), (2, 2), (2, 3), (3, 2),
            (3, 3), (3, 4), (4, 3), (4, 4))


class MathReject(Exception):
    pass


class CertReject(Exception):
    pass


class GuardReject(Exception):
    pass


def guard_path(path, directory):
    absolute = Path.cwd().joinpath(path)
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        current = current.joinpath(part)
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise GuardReject("symlink in input path")
        if current != absolute or directory:
            if not stat.S_ISDIR(mode):
                raise GuardReject("input ancestor is not a directory")
        elif not stat.S_ISREG(mode):
            raise GuardReject("input is not a regular file")
    return absolute


def guarded_root(argument):
    try:
        root = guard_path(Path(argument), True)
        canonical = root.resolve(strict=True)
        for variable in ("TMPDIR", "TEMP", "TMP"):
            value = os.environ.get(variable)
            if value and Path(value).resolve().is_relative_to(canonical):
                raise GuardReject("temporary directory points inside bundle")
        for name in FILES:
            guard_path(root.joinpath(name), False)
        if {entry.name for entry in root.iterdir()} != set(FILES):
            raise GuardReject("bundle inventory differs")
        return root
    except (OSError, RuntimeError) as issue:
        raise GuardReject("inaccessible bundle path") from issue


def require(condition, message):
    if not condition:
        raise MathReject(message)


def anchor(signs):
    return tuple(tuple(bit ^ row[0] ^ signs[0][j] ^ signs[0][0]
                       for j, bit in enumerate(row)) for row in signs)


def binary_rank(matrix):
    pivots = {}
    for row in matrix:
        active = sum(bit << j for j, bit in enumerate(row))
        while active:
            leading = active.bit_length() - 1
            if leading in pivots:
                active ^= pivots[leading]
            else:
                pivots[leading] = active
                break
    return len(pivots)


def equality_rank(rank):
    return rank <= 1


def switch(signs, mask):
    p = len(signs)
    return tuple(tuple(bit ^ (mask >> i & 1) ^ (mask >> (p + j) & 1)
                       for j, bit in enumerate(row)) for i, row in enumerate(signs))


def masks(p, q, seed):
    if p + q <= 6:
        return range(1 << (p + q - 1))
    full = (1 << (p + q - 1)) - 1
    return sorted({0, 1, 1 << (p - 1), 1 << p, full,
                   (seed * 73 + 19) & full, (seed * 151 + 61) & full})


def gauge_checks(signs, normalized, rank, seed):
    p, q = len(signs), len(signs[0])
    require(anchor(normalized) == normalized, "anchoring is not idempotent")
    samples = masks(p, q, seed)
    for mask in samples:
        gauged = anchor(switch(signs, mask))
        require(gauged == normalized and binary_rank(gauged) == rank,
                "switching changed the anchored matrix or rank")
    return len(samples)


def edges(p, q):
    return [(i, j, x) for i in range(p) for j in range(q) for x in range(2)]


def conflict(signs, first, second):
    i, j, x = first
    h, k, z = second
    y, w = x ^ signs[i][j], z ^ signs[h][k]
    shared = (i == h and x == z) or (j == k and y == w)
    cross = not shared and ((x ^ signs[i][k] == w) or (z ^ signs[h][j] == y))
    return shared or cross


def strong(signs, colours, bound):
    p, q = len(signs), len(signs[0])
    if len(colours) != 2 * p * q or set(colours) != set(range(bound)):
        return False
    classes = {}
    for edge, colour in zip(edges(p, q), colours):
        classes.setdefault(colour, []).append(edge)
    return all(not conflict(signs, a, b) for group in classes.values()
               for a, b in combinations(group, 2))


def lift_pairs(p, q):
    return [i * q + j for i, j, x in edges(p, q)]


def projection(signs, rank):
    """Verify the exact zero-rank split or the complete C8 blow-up."""
    p, q = len(signs), len(signs[0])
    if rank == 0:
        return all(signs[i][j] == 0 for i in range(p) for j in range(q))
    i, j = next((i, j) for i in range(p) for j in range(q) if signs[i][j])
    left = [row[j] for row in signs]
    right = list(signs[i])
    if set(left) != {0, 1} or set(right) != {0, 1}:
        return False
    left_slot = {(0, 0): 0, (1, 1): 2, (0, 1): 4, (1, 0): 6}
    right_slot = {(1, 0): 1, (0, 1): 3, (1, 1): 5, (0, 0): 7}
    return all((signs[i][j] == x ^ y) ==
               ((left_slot[u, x] - right_slot[v, y]) % 8 in (1, 7))
               for i, u in enumerate(left) for j, v in enumerate(right)
               for x in range(2) for y in range(2))


def no_induced_triple(signs):
    """Exhaust all edge triples, pruning each conflicting pair."""
    es = edges(len(signs), len(signs[0]))
    compatible = [{b for b in range(a + 1, len(es))
                   if not conflict(signs, es[a], es[b])} for a in range(len(es))]
    return all(not (compatible[a] & compatible[b])
               for a, options in enumerate(compatible) for b in options)


def minor_witness(matrix):
    """Turn a nonsingular minor and the zero anchors into a diagonal triple."""
    p, q = len(matrix), len(matrix[0])
    for a, b in combinations(range(1, p), 2):
        for c, d in combinations(range(1, q), 2):
            determinant = matrix[a][c] * matrix[b][d] ^ matrix[a][d] * matrix[b][c]
            if determinant:
                rows = (0, a, b)
                columns = (0, c, d)
                patterns = {j: 2 * matrix[a][j] + 4 * matrix[b][j] for j in columns}
                missing = ({0, 2, 4, 6} - set(patterns.values())).pop()
                diagonal = []
                for column, bits in patterns.items():
                    pattern = bits ^ missing
                    if pattern.bit_count() == 2:
                        pattern ^= 7
                    diagonal.append((rows[pattern.bit_length() - 1], column))
                return tuple(sorted(diagonal))
    return ()


def phases(signs, triple):
    i, j = triple[0]
    return tuple(1 ^ signs[i][k] ^ signs[h][k] if t else 0
                 for t, (h, k) in enumerate(triple))


def triple_classes(signs, triple):
    if len(triple) != 3 or any(len({cell[side] for cell in triple}) != 3
                               for side in (0, 1)):
        return ()
    lifts = tuple(tuple((i, j, x ^ sheet) for (i, j), x in zip(triple, phases(signs, triple)))
                  for sheet in range(2))
    if any(conflict(signs, a, b) for group in lifts for a, b in combinations(group, 2)):
        return ()
    return lifts


def disjoint_triples(triples):
    return len({cell for triple in triples for cell in triple}) == 3 * len(triples)


def saving_bound(p, q, count):
    return p * q - count


def packed_colours(signs, triples):
    p, q = len(signs), len(signs[0])
    if not disjoint_triples(triples):
        return []
    colours = {}
    for number, triple in enumerate(triples):
        groups = triple_classes(signs, triple)
        if not groups:
            return []
        for side, group in enumerate(groups):
            for edge in group:
                colours[edge] = 2 * number + side
    next_colour = 2 * len(triples)
    for i, j, x in edges(p, q):
        if (i, j, x) not in colours:
            colours[i, j, 0] = colours[i, j, 1] = next_colour
            next_colour += 1
    return [colours[edge] for edge in edges(p, q)]


def mathematical_probes():
    switched = ((1, 0), (0, 0))
    require(anchor(switched) == ((0, 0), (0, 1)), "four-corner parity")
    require(switch(((0, 0), (0, 0)), 1) == ((1, 1), (0, 0)), "left sheet switch")
    require(switch(((0, 0), (0, 0)), 4) == ((1, 0), (1, 0)), "right sheet switch")
    for r in range(4):
        diagonal = tuple(tuple(int(i == j and i < r) for j in range(3)) for i in range(3))
        require(binary_rank(diagonal) == r, "independent diagonal rank")
        require(equality_rank(r) == (r in (0, 1)), "equality threshold")
    require(binary_rank(((1, 1), (1, 1))) == 1, "dependent rows")
    flat = ((0, 0), (0, 0))
    require(edges(2, 2) == list(combinations_of_lifts()), "two lifts per base edge")
    require(conflict(flat, (0, 0, 0), (0, 1, 0)), "shared endpoint")
    require(conflict(flat, (0, 0, 0), (1, 1, 0)), "joining edge")
    require(not conflict(flat, (0, 0, 0), (0, 0, 1)), "two lifts are free")
    require(lift_pairs(2, 2) == [0, 0, 1, 1, 2, 2, 3, 3], "lift-pair palette")
    require(no_induced_triple(flat), "balanced cover has no induced triple")
    twisted = ((0, 1, 1), (1, 0, 1), (1, 1, 0))
    triple = ((0, 0), (1, 1), (2, 2))
    require(triple_classes(twisted, triple) == (
        ((0, 0, 0), (1, 1, 0), (2, 2, 0)), ((0, 0, 1), (1, 1, 1), (2, 2, 1))),
        "diagonal triple and its sheet mate")
    require(not no_induced_triple(twisted), "rank-two cover has an induced triple")
    require(not disjoint_triples((triple, triple)), "packing reuses a base edge")
    require(saving_bound(5, 6, 2) == 28, "saving charges one colour per triple")
    block = tuple(tuple(int(i % 3 != j) for j in range(3)) for i in range(6))
    packing = (triple, ((3, 0), (4, 1), (5, 2)))
    require(strong(block, packed_colours(block, packing), 16), "distinct palettes")
    require(projection(((0, 0), (0, 1)), 1), "rank-one cycle projection")


def combinations_of_lifts():
    return ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1),
            (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1))


def run_math():
    mathematical_probes()
    families = []
    for p, q in sorted(FAMILIES):
        histogram = Counter()
        gauges = 0
        saved = 0
        for word in range(1 << ((p - 1) * (q - 1))):
            signs = ((0,) * q,) + tuple(
                (0,) + tuple(word >> (i * (q - 1) + j) & 1 for j in range(q - 1))
                for i in range(p - 1))
            rank = binary_rank(signs)
            histogram[rank] += 1
            gauges += gauge_checks(signs, signs, rank, word)
            require(strong(signs, lift_pairs(p, q), p * q), "lift-pair colouring")
            if equality_rank(rank):
                require(projection(signs, rank) and no_induced_triple(signs),
                        "rank-zero or rank-one lower bound")
            else:
                triple = minor_witness(signs)
                require(strong(signs, packed_colours(signs, (triple,)), p * q - 1),
                        "rank-two saving construction")
                saved += 1
        families.append({"shape": [p, q], "ranks": sorted([r, n] for r, n in histogram.items()),
                         "gauges": gauges, "strict": saved})
    return families


def cert(condition, message):
    if not condition:
        raise CertReject(message)


def reject_float(token):
    raise CertReject("noninteger JSON number")


def unique_keys(entries):
    out = {}
    for key, value in entries:
        cert(key not in out, "duplicate JSON member")
        out[key] = value
    return out


def read_certificate(path):
    try:
        contents = path.read_bytes().decode("utf-8", errors="strict")
        return json.loads(contents, parse_float=reject_float, parse_constant=reject_float,
                          object_pairs_hook=unique_keys)
    except (UnicodeError, json.JSONDecodeError, OSError, ValueError, RecursionError) as issue:
        raise CertReject("certificate read or JSON decoding failed") from issue


def check_case(entry):
    cert(type(entry) is dict and set(entry) ==
         {"shape", "signs", "rank", "triples", "colours", "bound"}, "case members")
    shape = entry["shape"]
    cert(type(shape) is list and len(shape) == 2 and
         all(type(x) is int and 1 <= x <= 8 for x in shape), "case shape")
    p, q = shape
    signs = entry["signs"]
    cert(type(signs) is list and len(signs) == p and
         all(type(row) is list and len(row) == q and
             all(type(x) is int and x in (0, 1) for x in row) for row in signs),
         "binary matrix")
    signs = tuple(map(tuple, signs))
    rank = entry["rank"]
    normalized = anchor(signs)
    cert(type(rank) is int and rank == binary_rank(normalized), "anchored rank claim")
    gauge_count = gauge_checks(signs, normalized, rank, p * q)
    triples = entry["triples"]
    cert(type(triples) is list and all(type(t) is list and len(t) == 3 and
         all(type(cell) is list and len(cell) == 2 and type(cell[0]) is int and
             type(cell[1]) is int and 0 <= cell[0] < p and 0 <= cell[1] < q
             for cell in t) for t in triples), "triple coordinates")
    triples = tuple(tuple(map(tuple, t)) for t in triples)
    cert(disjoint_triples(triples), "overlapping base edges")
    cert(bool(triples) == (not equality_rank(rank)), "missing or unexpected packing")
    bound, colours = entry["bound"], entry["colours"]
    cert(type(bound) is int and bound == saving_bound(p, q, len(triples)), "colour bound")
    cert(type(colours) is list and all(type(c) is int for c in colours), "colour table")
    cert(strong(signs, lift_pairs(p, q), p * q), "lift-pair bound")
    cert(strong(signs, colours, bound), "non-strong colour table")
    cert(colours == packed_colours(signs, triples), "table differs from certified packing")
    if equality_rank(rank):
        cert(projection(normalized, rank) and no_induced_triple(signs), "equality lower bound")
    return {"shape": shape, "rank": rank, "saving": len(triples),
            "bound": bound, "gauges": gauge_count}


def run_certificate(path):
    document = read_certificate(path)
    cert(type(document) is dict and set(document) == {"format", "cases"} and
         type(document["format"]) is int and document["format"] == 1 and
         type(document["cases"]) is list, "certificate schema")
    checked = [check_case(case) for case in document["cases"]]
    scope = {(tuple(case["shape"]), case["saving"]) for case in checked}
    cert(len(checked) == len(scope) and
         {((2, 3), 0), ((3, 4), 0), ((3, 3), 1), ((5, 6), 2),
          ((6, 7), 3), ((8, 8), 4)} <= scope, "witness coverage")
    cert({0, 1} <= {case["rank"] for case in checked}, "both equality ranks required")
    return {"cases": checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--math-only", action="store_true")
    modes.add_argument("--certificate-only", action="store_true")
    parser.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    try:
        try:
            guard_path(Path(__file__), False)
        except OSError as issue:
            raise GuardReject("inaccessible verifier path") from issue
        root = guarded_root(args.root)
        path = root.joinpath("CERTIFICATES.json") if args.certificate is None else args.certificate
        if args.certificate is not None:
            try:
                path = guard_path(path, False)
            except OSError as issue:
                raise GuardReject("inaccessible certificate path") from issue
        report = {}
        if not args.certificate_only:
            report["families"] = run_math()
        if not args.math_only:
            report.update(run_certificate(path))
        print(json.dumps(report, sort_keys=True, separators=(",", ":")))
        return 0
    except MathReject as issue:
        print(f"MATH-REJECT {issue}", file=sys.stderr)
        return 10
    except CertReject as issue:
        print(f"CERT-REJECT {issue}", file=sys.stderr)
        return 11
    except GuardReject as issue:
        print(f"GUARD-REJECT {issue}", file=sys.stderr)
        return 12


if __name__ == "__main__":
    sys.exit(main())
