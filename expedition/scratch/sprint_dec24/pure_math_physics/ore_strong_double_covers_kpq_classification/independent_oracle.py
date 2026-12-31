"""Check the covers by explicit graphs, nullspaces, and independent sets."""
import argparse
from itertools import combinations, product
import json
import os
from pathlib import Path
import stat
import sys


INVENTORY = frozenset({
    "README.md", "MANUSCRIPT.md", "verify_ore_double_covers.py",
    "independent_oracle.py", "mutate_ore_double_covers.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
})
SHAPES = [(p, q) for p, q in product(range(1, 5), repeat=2)
          if (p > 1 and q > 1 and (p, q) not in ((2, 4), (4, 2)))
          or (p, q) in ((1, 1), (1, 4), (4, 1))]


class MathReject(Exception):
    pass


class CertReject(Exception):
    pass


class GuardReject(Exception):
    pass


def walk(path, expected_directory):
    full = Path.cwd().joinpath(path)
    pieces = full.parts
    prefix = Path(pieces[0])
    for position, component in enumerate(pieces[1:], 2):
        prefix = prefix.joinpath(component)
        mode = os.lstat(prefix).st_mode
        check_type = stat.S_ISDIR if position != len(pieces) or expected_directory else stat.S_ISREG
        if stat.S_ISLNK(mode) or not check_type(mode):
            raise GuardReject("invalid path component")
    return full


def verify_paths(root):
    root = walk(root, True)
    for variable in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(variable)
        if value and Path(value).resolve().is_relative_to(root.resolve(strict=True)):
            raise GuardReject("temporary directory points inside bundle")
    for name in sorted(INVENTORY):
        walk(root.joinpath(name), False)
    if frozenset(child.name for child in root.iterdir()) != INVENTORY:
        raise GuardReject("unexpected directory contents")
    return root


def prove(test, detail):
    if not test:
        raise MathReject(detail)


def normalize(table):
    first = [entry ^ table[0][0] for entry in table[0]]
    left_relabelled = [[entry ^ row[0] for entry in row] for row in table]
    return tuple(tuple(a ^ b for a, b in zip(row, first)) for row in left_relabelled)


def nullity_rank(table):
    width = len(table[0])
    row_masks = [sum(entry << j for j, entry in enumerate(row)) for row in table]
    kernel_size = sum(all((mask & x).bit_count() % 2 == 0 for mask in row_masks)
                      for x in range(1 << width))
    return width - (kernel_size.bit_length() - 1)


def extremal(rank):
    return rank < 2


def relabel(table, setting):
    n = len(table)
    m = len(table[0])
    left = [(setting >> i) & 1 for i in range(n)]
    right = [(setting >> (n + j)) & 1 for j in range(m)]
    return tuple(tuple((entry + left[i] + right[j]) % 2 for j, entry in enumerate(row))
                 for i, row in enumerate(table))


def check_gauges(table, rank, index):
    n, m = len(table), len(table[0])
    reference = normalize(table)
    if n + m <= 6:
        settings = range(1 << (n + m - 1))
    else:
        limit = (1 << (n + m - 1)) - 1
        settings = {0, 1, 1 << (n - 1), 1 << n, limit,
                    (73 * index + 19) & limit, (151 * index + 61) & limit}
    for setting in settings:
        transformed = normalize(relabel(table, setting))
        prove(transformed == reference and nullity_rank(transformed) == rank, "gauge invariance")
    return len(settings)


def cover_graph(table):
    """Build vertex adjacency first, then the line graph and its square."""
    p, q = len(table), len(table[0])
    rows = 2 * p
    adjacency = [set() for vertex in range(2 * (p + q))]
    for (i, x), (j, y) in product(product(range(p), range(2)), product(range(q), range(2))):
        if (x + y) % 2 == table[i][j]:
            u, v = 2 * i + x, rows + 2 * j + y
            adjacency[u].add(v)
            adjacency[v].add(u)
    order = sorted(((u, v) for u in range(rows) for v in adjacency[u]),
                   key=lambda edge: (edge[0] // 2, (edge[1] - rows) // 2, edge[0] % 2))
    prove(len(order) == 2 * p * q and
          [len(group) for group in adjacency] == [q] * rows + [p] * (2 * q),
          "cover edge count and degrees")
    incident = [set() for vertex in adjacency]
    for k, (u, v) in enumerate(order):
        incident[u].add(k)
        incident[v].add(k)
    line = [(incident[u] | incident[v]) - {k} for k, (u, v) in enumerate(order)]
    square = []
    for k, neighbours in enumerate(line):
        second = {end for middle in neighbours for end in line[middle]} - neighbours
        closed = (neighbours | second) - {k}
        square.append(sum(1 << end for end in closed))
    return square


def same_colour_safe(square, table, bound):
    if len(table) != len(square) or sorted(set(table)) != list(range(bound)):
        return False
    return all(not (square[a] >> b & 1)
               for (a, u), (b, v) in combinations(enumerate(table), 2) if u == v)


def base_pair_table(p, q):
    return [edge // 2 for edge in range(2 * p * q)]


def maximum_independent(square):
    """Expand cliques in the complement with an integer cardinality bound."""
    universe = (1 << len(square)) - 1
    neighbours = [universe & ~(row | (1 << j)) for j, row in enumerate(square)]
    best = ()

    def search(available, chosen):
        nonlocal best
        while available and len(chosen) + available.bit_count() > len(best):
            bit = available & -available
            available ^= bit
            edge = bit.bit_length() - 1
            search(available & neighbours[edge], chosen + (edge,))
        if len(chosen) > len(best):
            best = chosen

    search(universe, ())
    return best


def paired_triple(square, match):
    if len(match) != 3 or len({i // 2 for i in match}) != 3:
        return ()
    other = tuple(i ^ 1 for i in match)
    if any(square[a] >> b & 1 for a, b in combinations(other, 2)):
        return ()
    return tuple(match), other


def packing_is_disjoint(triples):
    taken = set()
    for group in triples:
        if len(set(group)) != 3 or taken.intersection(group):
            return False
        taken.update(group)
    return True


def palette_size(p, q, packing):
    return p * q - len(packing)


def replace_palette(p, q, packing):
    replaced = {index // 2 for pair in packing for group in pair for index in group}
    table = [-1] * (2 * p * q)
    colour = 0
    for pair in packing:
        for group in pair:
            for index in group:
                table[index] = colour
            colour += 1
    colour = 2 * len(packing)
    for base in range(p * q):
        if base not in replaced:
            table[2 * base:2 * base + 2] = [colour, colour]
            colour += 1
    return table


def oracle_probes():
    raw = ((1, 0), (0, 0))
    prove(normalize(raw) == ((0, 0), (0, 1)), "four-corner parity")
    zero = ((0, 0), (0, 0))
    prove(relabel(zero, 1) == ((1, 1), (0, 0)), "left sheet switch")
    prove(relabel(zero, 4) == ((1, 0), (1, 0)), "right sheet switch")
    for r in range(4):
        diagonal = [[int(i == j and i < r) for i in range(3)] for j in range(3)]
        prove(nullity_rank(diagonal) == r, "independent diagonal rank")
        prove(extremal(r) == (r in (0, 1)), "equality threshold")
    prove(nullity_rank(((1, 1), (1, 1))) == 1, "dependent rows")
    square = cover_graph(zero)
    prove(len(square) == 8, "two lifts per base edge")
    prove(square[0] & (1 << 2), "shared endpoint")
    prove(square[0] & (1 << 6), "joining edge")
    prove(not (square[0] & (1 << 1)), "two lifts are free")
    prove(base_pair_table(2, 2) == [0, 0, 1, 1, 2, 2, 3, 3], "lift-pair palette")
    prove(len(maximum_independent(square)) == 2, "balanced induced matching number")
    twisted = ((0, 1, 1), (1, 0, 1), (1, 1, 0))
    square = cover_graph(twisted)
    first = (0, 8, 16)
    mate = paired_triple(square, first)
    prove(mate == (first, (1, 9, 17)), "diagonal triple and its sheet mate")
    prove(len(maximum_independent(square)) == 3, "rank-two induced matching number")
    prove(not packing_is_disjoint(((0, 4, 8), (0, 4, 8))), "packing reuses a base edge")
    prove(palette_size(5, 6, ((), ())) == 28, "saving charges one colour per triple")
    block = [[int(i % 3 != j) for j in range(3)] for i in range(6)]
    square = cover_graph(block)
    two = tuple(paired_triple(square, chosen) for chosen in (first, (18, 26, 34)))
    prove(same_colour_safe(square, replace_palette(6, 3, two), 16), "distinct palettes")


def run_math():
    oracle_probes()
    report = []
    for p, q in sorted(SHAPES):
        ranks = [0] * min(p, q)
        maxima = {}
        gauges = 0
        strict = 0
        locations = list(product(range(1, p), range(1, q)))
        for index in range(1 << len(locations)):
            table = [[0] * q for row in range(p)]
            for position, (i, j) in enumerate(locations):
                table[i][j] = index >> position & 1
            rank = nullity_rank(table)
            ranks[rank] += 1
            gauges += check_gauges(table, rank, index)
            square = cover_graph(table)
            prove(same_colour_safe(square, base_pair_table(p, q), p * q), "base lift-pair colouring")
            matching = maximum_independent(square)
            size = len(matching)
            maxima[size] = maxima.get(size, 0) + 1
            if extremal(rank):
                prove(len(matching) == 2, "equality induced matching number")
            else:
                prove(len(matching) >= 3, "strict case has an induced triple")
                witness = paired_triple(square, matching[:3])
                prove(bool(witness), "cannot pair independent triple with its mate")
                prove(same_colour_safe(square, replace_palette(p, q, (witness,)), p * q - 1),
                      "independent saving construction")
                strict += 1
        report.append({"shape": [p, q], "ranks": [[r, n] for r, n in enumerate(ranks) if n],
                       "gauges": gauges, "strict": strict,
                       "matching_numbers": sorted([k, n] for k, n in maxima.items())})
    return report


def accept(condition, detail):
    if not condition:
        raise CertReject(detail)


def reject_float(token):
    raise CertReject("JSON numbers must be integers")


def dict_from_pairs(entries):
    result = dict(entries)
    accept(len(result) == len(entries), "repeated JSON key")
    return result


def read_certificate(path):
    try:
        raw = path.read_bytes()
        return json.loads(raw.decode("utf-8", "strict"), parse_float=reject_float,
                          parse_constant=reject_float, object_pairs_hook=dict_from_pairs)
    except (UnicodeError, json.JSONDecodeError, OSError, ValueError, RecursionError) as issue:
        raise CertReject("bad certificate bytes or syntax") from issue


def is_integer(value, low, high):
    return type(value) is int and low <= value <= high


def check_example(case):
    keys = set(("shape", "signs", "rank", "bound", "colours", "triples"))
    accept(type(case) is dict and case.keys() == keys, "example fields")
    shape = case["shape"]
    accept(type(shape) is list and len(shape) == 2 and
           all(is_integer(n, 1, 8) for n in shape), "example dimensions")
    p, q = shape
    signs = case["signs"]
    accept(type(signs) is list and len(signs) == p, "left dimension")
    for row in signs:
        accept(type(row) is list and len(row) == q and
               all(is_integer(bit, 0, 1) for bit in row), "row contents")
    rank = nullity_rank(normalize(signs))
    accept(is_integer(case["rank"], rank, rank), "incorrect nullspace rank")
    gauges = check_gauges(signs, rank, p * q)
    square = cover_graph(signs)
    accept(same_colour_safe(square, base_pair_table(p, q), p * q), "baseline colouring")
    maximum = len(maximum_independent(square))
    accept((maximum == 2) if extremal(rank) else (maximum >= 3), "induced matching number")
    triples = case["triples"]
    accept(type(triples) is list and bool(triples) != extremal(rank), "packing size")
    base_triples = []
    for triple in triples:
        accept(type(triple) is list and len(triple) == 3, "triple size")
        for cell in triple:
            accept(type(cell) is list and len(cell) == 2 and is_integer(cell[0], 0, p - 1)
                   and is_integer(cell[1], 0, q - 1), "base edge coordinate")
        accept(len({i for i, j in triple}) == len({j for i, j in triple}) == 3,
               "three distinct rows and columns")
        base_triples.append([i * q + j for i, j in triple])
    accept(packing_is_disjoint(base_triples), "reused base edge")
    bound = palette_size(p, q, base_triples)
    accept(is_integer(case["bound"], bound, bound), "wrong palette size")
    table = case["colours"]
    accept(type(table) is list and all(is_integer(c, 0, bound - 1) for c in table)
           and same_colour_safe(square, table, bound), "invalid strong colouring")
    classes = [set() for colour in range(bound)]
    for index, colour in enumerate(table):
        classes[colour].add(index)
    used = set()
    for group in base_triples:
        six = {2 * base + sheet for base in group for sheet in (0, 1)}
        palettes = [members for members in classes if members <= six]
        accept(len(palettes) == 2 and all(len(members) == 3 for members in palettes),
               "triple must have two dedicated classes")
        first, second = palettes
        accept({edge ^ 1 for edge in first} == second, "classes are sheet mates")
        used.update(group)
    for base in set(range(p * q)) - used:
        accept({2 * base, 2 * base + 1} in classes, "unmodified base edge palette")
    return {"shape": shape, "rank": rank, "saving": len(triples), "bound": bound,
            "gauges": gauges, "matching_number": maximum}


def run_certificate(file):
    data = read_certificate(file)
    accept(type(data) is dict and data.keys() == {"format", "cases"} and
           is_integer(data["format"], 1, 1) and type(data["cases"]) is list, "top-level format")
    result = [check_example(example) for example in data["cases"]]
    scope = {(*r["shape"], r["saving"]) for r in result}
    accept(len(scope) == len(result) and
           all(key in scope for key in ((2, 3, 0), (3, 4, 0), (3, 3, 1),
                                        (5, 6, 2), (6, 7, 3), (8, 8, 4))),
           "missing or duplicate examples")
    accept({0, 1}.issubset({r["rank"] for r in result}), "both equality ranks required")
    return {"cases": result}


def main():
    parse = argparse.ArgumentParser(description=__doc__)
    parse.add_argument("--root", type=Path, default=Path("."))
    mode = parse.add_mutually_exclusive_group()
    mode.add_argument("--math-only", action="store_true")
    mode.add_argument("--certificate-only", action="store_true")
    parse.add_argument("--certificate", type=Path)
    args = parse.parse_args()
    try:
        try:
            walk(Path(__file__), False)
            root = verify_paths(args.root)
            certificate = (walk(args.certificate, False) if args.certificate is not None
                           else root.joinpath("CERTIFICATES.json"))
        except (OSError, RuntimeError) as issue:
            raise GuardReject("inaccessible input component") from issue
        result = {}
        if not args.certificate_only:
            result["families"] = run_math()
        if not args.math_only:
            result.update(run_certificate(certificate))
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
        return 0
    except MathReject as issue:
        print("MATH-REJECT", issue, file=sys.stderr)
        return 10
    except CertReject as issue:
        print("CERT-REJECT", issue, file=sys.stderr)
        return 11
    except GuardReject as issue:
        print("GUARD-REJECT", issue, file=sys.stderr)
        return 12


if __name__ == "__main__":
    sys.exit(main())
