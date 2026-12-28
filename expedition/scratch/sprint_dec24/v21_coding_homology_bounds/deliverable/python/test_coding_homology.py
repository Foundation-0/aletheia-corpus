"""Tests for the certificates on codes, complexes, Tanner graphs and matroids.

The script builds genuine, tampered and malformed certificates with its own code, compares every answer of the checker
with the expected one written here, and tests the theorems on many small cases. All numbers are integers.

  python3 -I -B test_coding_homology.py              run, and compare with the stored files
  python3 -I -B test_coding_homology.py --write      run, and write certificates.json, the Lean suite and mode_checks.json
  python3 -I -B test_coding_homology.py --summary    one run without the other modes, prints only the summary
  python3 -I -B test_coding_homology.py --mutants K  print a Lean file with 300 of 1200 random changes (K from 1 to 4)
"""
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import random
import re
import subprocess
import sys
from collections import Counter, deque
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "CodingHomology"
CHECKER = HERE / "check_coding_homology.py"
CERTIFICATES = HERE / "certificates.json"
RECEIPT = HERE / "mode_checks.json"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
MUTANTS, PARTS, SEED = 1200, 4, 2026
FAMILIES = {
    "Codes": ("code", "dual", "selfDual", "weights", "decode", "perfect"),
    "Sizes": ("optimal", "excluded", "maximal"),
    "Complexes": ("complex", "distance", "nontrivial", "filling", "basis", "clash", "product"),
    "Graphs": ("fourCycle", "oneRound", "stall", "uniform", "plane", "regular", "minor"),
}


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_checker():
    spec = importlib.util.spec_from_file_location("check_coding_homology", CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load_checker()


# ---------------------------------------------------------------- vectors as numbers, separate from the checker
def ones(x):
    return bin(x).count("1")


def digits(n, x):
    return [x >> i & 1 for i in range(n)]


def grid(n, numbers):
    return [digits(n, x) for x in numbers]


def number(v):
    return sum(a << i for i, a in enumerate(v))


def span(rows):
    """All combinations of the rows, as a set."""
    out = {0}
    for r in rows:
        if r not in out:
            out |= {x ^ r for x in out}
    return out


def dim(rows):
    return len(span(rows)).bit_length() - 1


def rank(rows):
    """Rank by elimination on leading bits, for rows with many combinations."""
    pivots = {}
    for r in rows:
        while r:
            top = r.bit_length()
            if top not in pivots:
                pivots[top] = r
                break
            r ^= pivots[top]
    return len(pivots)


def kernel(n, rows):
    return {x for x in range(2 ** n) if all(ones(r & x) % 2 == 0 for r in rows)}


def columns(n, rows):
    """The transpose: n numbers."""
    return [sum((r >> j & 1) << i for i, r in enumerate(rows)) for j in range(n)]


def hyper(n1, H1, n2, H2):
    """Both check matrices of the product as numbers, from Kronecker products."""
    r1, r2 = len(H1), len(H2)
    cut = n1 * n2
    T1, T2 = columns(n1, H1), columns(n2, H2)
    X = [sum(1 << a * n2 + b for a in range(n1) if H1[i] >> a & 1) | sum(1 << cut + i * r2 + j for j in range(r2) if T2[b] >> j & 1)
         for i in range(r1) for b in range(n2)]
    Z = [sum(1 << a * n2 + b for b in range(n2) if H2[j] >> b & 1) | sum(1 << cut + i * r2 + j for i in range(r1) if T1[a] >> i & 1)
         for a in range(n1) for j in range(r2)]
    return cut + r1 * r2, X, Z


def ring(size):
    return [1 << i ^ 1 << (i + 1) % size for i in range(size)]


def path(size):
    return [3 << i for i in range(size - 1)]


def basis_modulo(vectors, rows, k):
    """The first k vectors that are independent modulo the rows."""
    out, r = [], rank(rows)
    for v in vectors:
        if len(out) < k and rank(rows + out + [v]) == r + len(out) + 1:
            out.append(v)
    require(len(out) == k, "not enough classes")
    return out


# ---------------------------------------------------------------- named matrices
HAMMING, SIMPLEX = [85, 102, 120], [97, 82, 52, 120]
EXTENDED = [255, 170, 204, 240]
REED = [65535, 43690, 52428, 61680, 65280]
GOLAY = [2422785, 4845570, 3610628, 7221256, 7903248, 5621792, 1009728, 2019456, 4038912, 8077824, 5405696]
GOLAY24 = [8391797, 8394986, 8401364, 8414120, 8439632, 8490656, 8592704, 8796800, 9204992, 10021376, 11654144, 14919680]
HAMMING15 = [sum(1 << j for j in range(15) if j + 1 >> i & 1) for i in range(4)]
HADAMARD = [0, 1477, 907, 1814, 1581, 1115, 183, 366, 732, 1464, 881, 1762]
SHOR_X, SHOR_Z = [63, 504], [3, 6, 24, 48, 192, 384]
STALL = [3595, 427, 773, 1137, 2866, 1222, 728, 3476, 2156]


def turned_lines(size, places):
    return [sum(1 << (i + p) % size for p in places) for i in range(size)]


PLANE2, PLANE3, PLANE4 = turned_lines(7, (0, 1, 3)), turned_lines(13, (0, 1, 3, 9)), turned_lines(21, (0, 1, 4, 14, 16))
FANO = [[1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1]]
K4_BINARY = [[1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 1]]
K4_TERNARY = [[1, 0, 0, 1, 1, 0], [0, 1, 0, 2, 0, 1], [0, 0, 1, 0, 2, 2]]


def cert(kind, **fields):
    return {"kind": kind, **fields}


def greedy(n, d):
    kept = []
    for x in range(2 ** n):
        if all(ones(x ^ y) >= d for y in kept):
            kept.append(x)
    return kept


def counts(n, words):
    c = Counter(map(ones, words))
    return [c[i] for i in range(n + 1)]


def genuine():
    out = {}

    def code(name, n, checks, k, d, word):
        out["code_" + name] = cert("code", checks=grid(n, checks), dimension=k, distance=d, word=digits(n, word))

    code("hamming", 7, HAMMING, 4, 3, 7)
    code("simplex", 7, SIMPLEX, 3, 4, 85)
    code("extended_hamming", 8, EXTENDED, 4, 4, 15)
    code("hamming_15", 15, HAMMING15, 11, 3, 7)
    code("repetition_5", 5, path(5), 1, 5, 31)
    code("repetition_ring", 5, ring(5), 1, 5, 31)
    code("parity_6", 6, [63], 5, 2, 3)
    code("six_three_three", 6, [11, 21, 38], 3, 3, 7)
    code("twelve_four_five", 12, STALL, 4, 5, 566)
    code("whole_space", 3, [0], 3, 1, 1)

    def dual(name, n, G, H):
        out["dual_" + name] = cert("dual", generators=grid(n, G), checks=grid(n, H))

    dual("hamming_simplex", 7, SIMPLEX, HAMMING)
    dual("simplex_hamming", 7, HAMMING, SIMPLEX)
    dual("repetition_parity", 6, [63], path(6))
    dual("golay_24", 24, GOLAY24, GOLAY24)
    pairs = [a & b for a, b in itertools.combinations(REED[1:], 2)]
    dual("reed_muller_16", 16, REED, REED + pairs)

    def self_dual(name, n, G):
        out["self_dual_" + name] = cert("selfDual", generators=grid(n, G))

    self_dual("two", 2, [3])
    self_dual("pairs", 6, [3, 12, 48])
    self_dual("extended_hamming", 8, EXTENDED)
    self_dual("golay_24", 24, GOLAY24)

    def weigh(name, n, G):
        words = span(G)
        other = kernel(n, G)
        out["weights_" + name] = cert("weights", generators=grid(n, G), weights=counts(n, words), dualWeights=counts(n, other))

    weigh("hamming", 7, SIMPLEX)
    weigh("simplex", 7, HAMMING)
    weigh("extended_hamming", 8, EXTENDED)
    weigh("repetition_5", 5, [31])
    weigh("reed_muller_16", 16, REED)

    def decode(name, n, H, y, e):
        out["decode_" + name] = cert("decode", checks=grid(n, H), received=digits(n, y), error=digits(n, e))

    decode("hamming_one", 7, HAMMING, 7 ^ 16, 16)
    decode("repetition_two", 5, path(5), 31 ^ 9, 9)
    decode("golay_three", 23, GOLAY, 3189 ^ 1 << 2 ^ 1 << 9 ^ 1 << 22, 1 << 2 | 1 << 9 | 1 << 22)
    decode("nothing", 7, HAMMING, 7, 0)
    decode("stalled_pattern", 12, STALL, 566 ^ 3, 3)
    decode("tie", 4, [15], 1, 8)

    def perfect(name, n, H, t):
        out["perfect_" + name] = cert("perfect", checks=grid(n, H), radius=t)

    perfect("hamming", 7, HAMMING, 1)
    perfect("hamming_15", 15, HAMMING15, 1)
    perfect("golay", 23, GOLAY, 3)
    perfect("repetition_3", 3, path(3), 1)
    perfect("repetition_7", 7, path(7), 3)
    perfect("whole_space", 4, [0], 0)

    def optimal(name, n, d, words, bound):
        out["optimal_" + name] = cert("optimal", length=n, distance=d, words=grid(n, words), bound=bound)

    optimal("simplex", 7, 4, sorted(span(HAMMING)), "plotkin")
    optimal("hadamard_12", 11, 6, HADAMARD, "plotkin")
    optimal("hamming", 7, 3, sorted(span(SIMPLEX)), "hamming")
    optimal("parity_4", 4, 2, sorted(span([3, 6, 12])), "singleton")
    optimal("repetition_6", 6, 6, [0, 63], "singleton")
    optimal("four_three", 4, 3, [0, 7], "plotkin")
    optimal("empty_words", 0, 1, [0], "singleton")

    def excluded(name, n, k, d, bound):
        out["excluded_" + name] = cert("excluded", length=n, dimension=k, distance=d, bound=bound)

    excluded("four_two_three", 4, 2, 3, "plotkin")
    excluded("six_three_four", 6, 3, 4, "plotkin")
    excluded("seven_five_three", 7, 5, 3, "hamming")
    excluded("five_three_four", 5, 3, 4, "singleton")
    excluded("sixty_four", 64, 58, 3, "hamming")
    excluded("quarter_rate", 40, 10, 21, "plotkin")

    def maximal(name, n, d, words):
        out["maximal_" + name] = cert("maximal", length=n, distance=d, words=grid(n, words))

    maximal("greedy_7_3", 7, 3, greedy(7, 3))
    maximal("greedy_6_4", 6, 4, greedy(6, 4))
    maximal("greedy_8_5", 8, 5, greedy(8, 5))
    maximal("two_words", 4, 3, [0, 15])
    maximal("small_but_stuck", 5, 3, [0, 7, 25, 30])
    maximal("single", 3, 4, [5])

    planar = hyper(3, path(3), 3, path(3))
    flat = hyper(3, path(3), 2, path(2))
    torus = {size: hyper(size, ring(size), size, ring(size)) for size in (2, 3)}
    mixed = hyper(7, HAMMING, 3, path(3))
    looped = hyper(7, HAMMING, 3, ring(3))

    def complexes(name, n, X, Z, k, d=None, e=None):
        out["complex_" + name] = cert("complex", X=grid(n, X), Z=grid(n, Z), dimension=k)
        if d:
            def light(A, B, weight):
                pool = (sum(1 << p for p in places) for places in itertools.combinations(range(n), weight))
                return next(v for v in pool if all(ones(v & r) % 2 == 0 for r in A) and rank(B + [v]) > rank(B))
            out["distance_" + name] = cert("distance", X=grid(n, X), Z=grid(n, Z), dimension=k, cycleDistance=d, cocycleDistance=e,
                                           cycle=digits(n, light(X, Z, d)), cocycle=digits(n, light(Z, X, e)))

    complexes("steane", 7, HAMMING, HAMMING, 1, 3, 3)
    complexes("shor", 9, SHOR_X, SHOR_Z, 1, 3, 3)
    complexes("four_two_two", 4, [15], [15], 2, 2, 2)
    complexes("torus_2", *torus[2], 2, 2, 2)
    complexes("torus_3", *torus[3], 2, 3, 3)
    complexes("planar_3", *planar, 1, 3, 3)
    complexes("rectangle", *flat, 1, 3, 2)
    complexes("hamming_path", *mixed, 4, 3, 3)
    complexes("hamming_ring", *looped, 4)
    complexes("exact", 3, [7], [3, 6], 0)

    def nontrivial(name, n, X, Z, v):
        out["nontrivial_" + name] = cert("nontrivial", X=grid(n, X), Z=grid(n, Z), cycle=digits(n, v))

    nontrivial("steane_all", 7, HAMMING, HAMMING, 127)
    nontrivial("shor_column", 9, SHOR_X, SHOR_Z, 73)
    nontrivial("torus_3_loop", *torus[3], 73)
    nontrivial("torus_3_other", *torus[3], 3584)
    nontrivial("torus_3_diagonal", *torus[3], 73 ^ 3584)
    nontrivial("torus_3_moved", *torus[3], 73 ^ torus[3][2][0] ^ torus[3][2][4])

    def filling(name, n, Z, chosen):
        v = 0
        for i in chosen:
            v ^= Z[i]
        out["filling_" + name] = cert("filling", Z=grid(n, Z), vector=digits(n, v), filling=[int(i in chosen) for i in range(len(Z))])

    filling("two_squares", 18, torus[3][2], (0, 1))
    filling("all_squares", 18, torus[3][2], range(9))
    filling("steane_word", 7, HAMMING, (0, 2))
    filling("shor_pair", 9, SHOR_Z, (0, 1))

    def basis(name, n, X, Z, k, cycles=None):
        if cycles is None:
            pool = (sum(1 << p for p in places) for w in range(1, n + 1) for places in itertools.combinations(range(n), w))
            cycles = basis_modulo((v for v in itertools.islice(pool, 40000) if all(ones(v & r) % 2 == 0 for r in X)), Z, k)
        out["basis_" + name] = cert("basis", X=grid(n, X), Z=grid(n, Z), cycles=grid(n, cycles))

    basis("torus_2", *torus[2], 2, [5, 48])
    basis("torus_3", *torus[3], 2, [73, 3584])
    basis("steane", 7, HAMMING, HAMMING, 1, [127])
    basis("shor", 9, SHOR_X, SHOR_Z, 1)
    basis("four_two_two", 4, [15], [15], 2)
    basis("hamming_path", *mixed, 4)

    def clash(name, n, X, Z, i, j):
        out["clash_" + name] = cert("clash", X=grid(n, X), Z=grid(n, Z), row=i, other=j)

    clash("shifted_hamming", 7, HAMMING, [106, 51, 60], 0, 0)
    clash("one_place", 1, [1], [1], 0, 0)
    clash("odd_weight", 3, [7], [7], 0, 0)
    clash("last_rows", 5, path(5), path(5), 3, 2)

    def prod(name, n1, H1, n2, H2, k):
        n, X, Z = hyper(n1, H1, n2, H2)
        out["product_" + name] = cert("product", first=grid(n1, H1), second=grid(n2, H2), X=grid(n, X), Z=grid(n, Z), dimension=k)

    prod("torus_2", 2, ring(2), 2, ring(2), 2)
    prod("torus_3", 3, ring(3), 3, ring(3), 2)
    prod("planar_3", 3, path(3), 3, path(3), 1)
    prod("hamming_path", 7, HAMMING, 3, path(3), 4)
    prod("hamming_ring", 7, HAMMING, 3, ring(3), 4)
    prod("ones", 1, [1], 1, [1], 0)
    prod("zero_factor", 2, [0], 3, [5, 5], 5)

    def four(name, n, H, i, j, a, b):
        out["four_cycle_" + name] = cert("fourCycle", checks=grid(n, H), row=i, other=j, place=a, otherPlace=b)

    four("stall", 12, STALL, 0, 1, 0, 1)
    four("hamming", 7, HAMMING, 0, 1, 2, 6)
    four("smallest", 2, [3, 3], 1, 0, 1, 0)

    def rounds(name, n, H, t):
        out["one_round_" + name] = cert("oneRound", checks=grid(n, H), errors=t)

    rounds("plane_2", 7, PLANE2, 1)
    rounds("plane_3", 13, PLANE3, 2)
    rounds("plane_4", 21, PLANE4, 2)
    rounds("ring_5", 5, ring(5), 1)
    rounds("tetrahedron", 6, columns(4, [3, 5, 9, 6, 10, 12]), 1)

    def stall(name, n, H, d, e):
        out["stall_" + name] = cert("stall", checks=grid(n, H), distance=d, error=digits(n, e))

    stall("twelve_places", 12, STALL, 5, 3)
    stall("ring_5", 5, ring(5), 5, 6)
    stall("ring_7", 7, ring(7), 7, 14)
    stall("path_5", 5, path(5), 5, 3)

    def uniform(name, q, M, r):
        out["uniform_" + name] = cert("uniform", field=q, matrix=M, rank=r)

    uniform("two_four", 3, [[1, 0, 1, 1], [0, 1, 1, 2]], 2)
    uniform("triangle", 2, [[1, 0, 1], [0, 1, 1]], 2)
    uniform("one_five", 2, [[1, 1, 1, 1, 1]], 1)
    uniform("three_four", 2, [[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]], 3)
    uniform("three_four_ternary", 3, [[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]], 3)
    uniform("free", 3, [[1, 0], [2, 1]], 2)
    uniform("none", 2, [[0, 0, 0]], 0)

    def plane(name, q, M, full):
        out["plane_" + name] = cert("plane", field=q, matrix=M, allLines=full)

    plane("fano", 2, FANO, True)
    plane("fano_other_basis", 2, [FANO[0], [a ^ b for a, b in zip(FANO[0], FANO[1])], FANO[2]], True)
    plane("fano_four_rows", 2, FANO + [FANO[2]], True)
    plane("non_fano", 3, FANO, False)
    plane("non_fano_scaled", 3, [FANO[0], FANO[1], [2 * a for a in FANO[2]]], False)

    def regular(name, M, N):
        out["regular_" + name] = cert("regular", binary=M, ternary=N)

    regular("four_vertices", K4_BINARY, K4_TERNARY)
    regular("triangle", [[1, 1, 0], [0, 1, 1], [1, 0, 1]], [[1, 2, 0], [0, 1, 2], [2, 0, 1]])
    regular("parallel", [[1, 1]], [[1, 2]])
    regular("three_four", [[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]], [[1, 0, 0, 2], [0, 1, 0, 1], [0, 0, 1, 1]])

    def least(name, M, rows, cols, det):
        out["minor_" + name] = cert("minor", matrix=M, rows=rows, columns=cols, determinant=det)

    least("fano_line", FANO, [0, 1, 2], [2, 4, 5], -2)
    least("signs", [[1, 1], [1, -1]], [0, 1], [0, 1], -2)
    least("triangle", [[1, 1, 0], [0, 1, 1], [1, 0, 1]], [0, 1, 2], [0, 1, 2], 2)
    least("five_ring", [[int(j in (i, (i + 1) % 5)) for j in range(5)] for i in range(5)], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], 2)
    least("single_entry", [[1, 0], [0, 3]], [1], [1], 3)
    least("inside", [[0, 1, 0, 1], [1, 0, 0, 1], [0, 1, 0, -1]], [0, 2], [1, 3], -2)
    return out


# ---------------------------------------------------------------- certificates with a fault
def change(c, *changes):
    c = copy.deepcopy(c)
    for place, value in changes:
        spot = c
        *way, last = place if isinstance(place, tuple) else (place,)
        for k in way:
            spot = spot[k]
        spot[last] = value
    return c


def tampered(g):
    out, number_of = {}, Counter()

    def bad(name, faults, *changes):
        c = change(g[name], *changes)
        number_of[c["kind"]] += 1
        out[f"{c['kind']}_{number_of[c['kind']]:02}"] = (c, faults.split())

    # codes
    bad("code_hamming", "dimensionMismatch", ("dimension", 3))
    bad("code_hamming", "lighterWord weightMismatch", ("distance", 4))
    bad("code_hamming", "weightMismatch", ("distance", 2))
    bad("code_hamming", "notAWord", ("word", digits(7, 11)))
    bad("code_hamming", "zeroWord weightMismatch", ("word", [0] * 7))
    bad("code_hamming", "lighterWord notAWord", ("checks", grid(7, [85, 102, 119])))
    bad("code_whole_space", "zeroWord", ("distance", 0), ("word", [0] * 3))
    bad("code_extended_hamming", "dimensionMismatch lighterWord", ("checks", grid(8, EXTENDED[1:])))
    bad("dual_hamming_simplex", "notOrthogonal", ("generators", grid(7, [96] + SIMPLEX[1:])))
    bad("dual_hamming_simplex", "rankMismatch", ("generators", grid(7, SIMPLEX[1:])))
    bad("dual_golay_24", "notOrthogonal rankMismatch", ("checks", grid(24, [1])))
    bad("self_dual_extended_hamming", "rankMismatch", ("generators", grid(8, EXTENDED[1:])))
    bad("self_dual_pairs", "notOrthogonal", ("generators", grid(6, [3, 12, 16])))
    bad("self_dual_two", "notOrthogonal rankMismatch", ("generators", [[1, 0], [0, 1]]))
    bad("weights_hamming", "weightsMismatch dualWeightsMismatch", ("weights", [1, 0, 0, 7, 7, 1, 0, 0]))
    bad("weights_hamming", "dualWeightsMismatch", ("dualWeights", [1, 0, 0, 0, 6, 1, 0, 0]))
    bad("weights_repetition_5", "notIndependent dualWeightsMismatch", ("generators", grid(5, [31, 31])), ("weights", [2, 0, 0, 0, 0, 2]),
        ("dualWeights", [1, 0, 10, 0, 6, 0]))
    bad("weights_repetition_5", "notIndependent", ("generators", grid(5, [31, 31])), ("weights", [2, 0, 0, 0, 0, 2]))
    bad("weights_repetition_5", "weightsMismatch", ("weights", [2, 0, 0, 0, 0, 0]), ("dualWeights", [1, 5, 10, 10, 5, 1]))
    bad("decode_hamming_one", "syndromeMismatch", ("error", digits(7, 32)))
    bad("decode_hamming_one", "lighterError", ("error", digits(7, 16 ^ 7)))
    bad("decode_hamming_one", "syndromeMismatch lighterError", ("error", digits(7, 3)))
    bad("decode_golay_three", "syndromeMismatch", ("error", digits(23, 7)))
    bad("perfect_hamming", "syndromesCollide spaceLeft", ("radius", 2))
    bad("perfect_hamming", "spaceLeft", ("radius", 0))
    bad("perfect_repetition_3", "syndromesCollide", ("checks", [[1, 0, 0], [0, 1, 0]]))
    bad("perfect_golay", "spaceLeft", ("radius", 2))
    # numbers of words
    bad("optimal_simplex", "tooClose", (("words", 1), digits(7, 1)))
    bad("optimal_simplex", "boundNotApplicable", ("distance", 3))
    bad("optimal_simplex", "notTight", ("bound", "hamming"))
    bad("optimal_simplex", "notTight", ("bound", "singleton"))
    bad("optimal_hadamard_12", "notTight", ("words", grid(11, HADAMARD[:-1])))
    bad("optimal_four_three", "tooClose notTight", ("words", grid(4, [0, 7, 3])), ("bound", "singleton"))
    bad("optimal_parity_4", "boundNotApplicable notTight", ("distance", 0), ("words", grid(4, [0, 3])), ("bound", "hamming"))
    bad("excluded_four_two_three", "boundAllows", ("bound", "singleton"))
    bad("excluded_four_two_three", "boundAllows", ("bound", "hamming"), ("dimension", 1))
    bad("excluded_four_two_three", "boundNotApplicable", ("distance", 2))
    bad("excluded_four_two_three", "boundNotApplicable boundAllows", ("bound", "singleton"), ("distance", 0))
    bad("excluded_sixty_four", "boundAllows", ("dimension", 57))
    bad("maximal_greedy_7_3", "tooClose", ("distance", 4))
    bad("maximal_greedy_7_3", "uncovered", ("distance", 1))
    bad("maximal_greedy_7_3", "uncovered", ("words", grid(7, greedy(7, 3)[:-1])))
    bad("maximal_two_words", "distanceZero uncovered", ("distance", 0))
    bad("maximal_two_words", "tooClose uncovered", ("words", grid(4, [0, 1])))
    bad("maximal_single", "distanceZero", ("length", 0), ("words", [[]]), ("distance", 0))
    # complexes
    bad("complex_steane", "homologyMismatch", ("dimension", 0))
    bad("complex_steane", "notComplex", ("Z", grid(7, [106, 51, 60])))
    bad("complex_steane", "notComplex homologyMismatch", ("Z", grid(7, [1])))
    bad("distance_steane", "notComplex lighterCocycle", ("Z", grid(7, [85, 102, 57])), ("cocycle", digits(7, 97)))
    bad("distance_steane", "homologyMismatch", ("dimension", 2))
    bad("distance_steane", "lighterCycle cycleWeight", ("cycleDistance", 4))
    bad("distance_steane", "lighterCocycle cocycleWeight", ("cocycleDistance", 4))
    bad("distance_steane", "cycleWeight", ("cycle", [1] * 7))
    bad("distance_steane", "cocycleWeight", ("cocycleDistance", 2))
    bad("distance_steane", "notCycle", ("cycle", digits(7, 11)))
    bad("distance_steane", "notCocycle", ("cocycle", digits(7, 11)))
    bad("distance_steane", "trivialCycle cycleWeight", ("cycle", digits(7, 85)))
    bad("distance_steane", "trivialCocycle cocycleWeight", ("cocycle", digits(7, 120)))
    bad("distance_torus_2", "trivialCycle", ("cycle", [0] * 8), ("cycleDistance", 0))
    bad("distance_torus_2", "trivialCocycle", ("cocycle", [0] * 8), ("cocycleDistance", 0))
    bad("distance_rectangle", "lighterCocycle cocycleWeight", ("cocycleDistance", 3))
    bad("nontrivial_torus_3_loop", "trivialCycle", ("cycle", digits(18, 99845)))
    bad("nontrivial_torus_3_loop", "notCycle", ("cycle", digits(18, 1)))
    bad("nontrivial_shor_column", "trivialCycle", ("cycle", digits(9, 5)))
    bad("nontrivial_shor_column", "notCycle trivialCycle", ("X", grid(9, [1])), ("Z", grid(9, [3])), ("cycle", digits(9, 3)))
    bad("filling_two_squares", "fillingMismatch", (("filling", 2), 1))
    bad("filling_steane_word", "fillingMismatch", (("vector", 6), 1))
    bad("basis_torus_3", "notCycle", (("cycles", 0, 1), 1))
    bad("basis_torus_3", "notGenerating", ("cycles", grid(18, [73])))
    bad("basis_torus_3", "notIndependent", ("cycles", grid(18, [73, 3584, 73 ^ 3584])))
    bad("basis_torus_3", "notIndependent notGenerating", ("cycles", grid(18, [99845])))
    bad("basis_steane", "notComplex", ("Z", grid(7, [106, 51, 60])))
    bad("clash_shifted_hamming", "rowsCommute", ("Z", grid(7, HAMMING)))
    bad("clash_shifted_hamming", "indexRange rowsCommute", ("row", 3))
    bad("clash_one_place", "indexRange rowsCommute", ("other", 64))
    bad("product_torus_2", "homologyMismatch", ("dimension", 1))
    bad("product_torus_2", "productXMismatch", (("X", 0, 1), 1))
    bad("product_torus_2", "productZMismatch", ("Z", g["product_torus_2"]["Z"][:-1]))
    bad("product_hamming_path", "productXMismatch productZMismatch", ("X", g["product_hamming_path"]["Z"]),
        ("Z", g["product_hamming_path"]["X"]))
    # graphs and matroids
    bad("four_cycle_stall", "notFourCycle", ("otherPlace", 2))
    bad("four_cycle_stall", "notFourCycle", ("other", 0))
    bad("four_cycle_stall", "notFourCycle", ("otherPlace", 0))
    bad("four_cycle_stall", "indexRange notFourCycle", ("row", 9))
    bad("one_round_plane_2", "degreeTooSmall", ("errors", 2))
    bad("one_round_plane_2", "sharedPlaces", (("checks", 0, 2), 1))
    bad("one_round_plane_4", "degreeTooSmall", ("errors", 3))
    bad("one_round_ring_5", "sharedPlaces degreeTooSmall", ("checks", [[1, 1, 0], [1, 1, 1]]))
    bad("stall_twelve_places", "notStalled", ("error", digits(12, 1)))
    bad("stall_twelve_places", "notStalled", ("error", [0] * 12))
    bad("stall_twelve_places", "lighterWord", ("distance", 6))
    bad("stall_twelve_places", "tooManyErrors", ("distance", 4))
    bad("stall_ring_5", "tooManyErrors notStalled", ("error", [1] * 5))
    bad("uniform_two_four", "notUniform", ("rank", 1))
    bad("uniform_two_four", "notUniform", ("field", 2), ("matrix", [[1, 0, 1, 1], [0, 1, 1, 0]]))
    bad("uniform_two_four", "notUniform", (("matrix", 1, 3), 1))
    bad("plane_fano", "notPlane", ("field", 3))
    bad("plane_fano", "notPlane", ("allLines", False))
    bad("plane_non_fano", "notPlane", ("allLines", True))
    bad("plane_non_fano", "notPlane", ("field", 2))
    bad("regular_four_vertices", "matroidsDiffer", ("ternary", K4_BINARY))
    bad("regular_three_four", "matroidsDiffer", (("ternary", 1, 3), 0))
    bad("minor_fano_line", "determinantMismatch", ("determinant", 2))
    bad("minor_fano_line", "smallDeterminant", ("columns", [0, 1, 3]), ("determinant", 1))
    bad("minor_fano_line", "determinantMismatch", ("columns", [0, 1, 3]))
    bad("minor_fano_line", "notIncreasing", ("columns", [4, 2, 5]), ("determinant", 2))
    bad("minor_signs", "notIncreasing determinantMismatch", ("rows", [0, 2]))
    bad("minor_signs", "notIncreasing determinantMismatch smallDeterminant", ("rows", [1, 1]), ("determinant", 1))
    bad("minor_signs", "notIncreasing determinantMismatch", ("columns", [0]))
    return out


# ---------------------------------------------------------------- texts that are refused
def malformed(g):
    small = json.dumps(g["excluded_four_two_three"])
    hamming = g["code_hamming"]

    def swap(text, old, new):
        require(text.count(old) >= 1, f"{old} does not occur")
        return text.replace(old, new, 1)

    def odd(name, *changes):
        return json.dumps(change(g[name], *changes))

    long = "9" * 60
    return {
        "empty_text": ("", "notJson"),
        "open_brace": ("{", "notJson"),
        "trailing_comma": (small[:-1] + ",}", "notJson"),
        "two_values": (small + small, "notJson"),
        "deep_nesting": ("[" * 100000, "notJson"),
        "leading_zero": (swap(small, '"length": 4', '"length": 04'), "notJson"),
        "a_list": ("[]", "notObject"),
        "a_number": ("7", "notObject"),
        "a_text": ('"code"', "notObject"),
        "null": ("null", "notObject"),
        "no_kind": ("{}", "unknownKind"),
        "kind_unknown": (swap(small, "excluded", "forbidden"), "unknownKind"),
        "kind_capital": (swap(small, "excluded", "Excluded"), "unknownKind"),
        "kind_as_list": (swap(small, '"excluded"', '["excluded"]'), "unknownKind"),
        "field_missing": (swap(small, '"length": 4, ', ""), "missingField"),
        "field_extra": (swap(small, '"length": 4', '"length": 4, "size": 4'), "unknownField"),
        "field_renamed": (swap(small, '"length"', '"Length"'), "missingField"),
        "key_twice": (swap(small, '"length": 4', '"length": 4, "length": 4'), "duplicateKey"),
        "kind_twice": (swap(small, '"length": 4', '"length": 4, "kind": "code"'), "duplicateKey"),
        "key_twice_inside": (swap(small, '"length": 4', '"length": {"a": 1, "a": 1}'), "duplicateKey"),
        "decimal": (swap(small, '"length": 4', '"length": 4.0'), "floatNumber"),
        "exponent": (swap(small, '"length": 4', '"length": 4e0'), "floatNumber"),
        "not_a_number": (swap(small, '"length": 4', '"length": NaN'), "floatNumber"),
        "infinite": (swap(small, '"length": 4', '"length": -Infinity'), "floatNumber"),
        "decimal_before_key": ('{"kind": "code", "kind": 0.5}', "floatNumber"),
        "natural_negative": (swap(small, '"length": 4', '"length": -1'), "badNatural"),
        "natural_as_text": (swap(small, '"length": 4', '"length": "4"'), "badNatural"),
        "natural_as_boolean": (swap(small, '"length": 4', '"length": true'), "badNatural"),
        "natural_null": (swap(small, '"length": 4', '"length": null'), "badNatural"),
        "natural_65": (swap(small, '"length": 4', '"length": 65'), "tooLarge"),
        "natural_60_digits": (swap(small, '"length": 4', '"length": ' + long), "tooLarge"),
        "natural_10000_digits": (swap(small, '"length": 4', '"length": ' + "7" * 10000), "tooLarge"),
        "negative_10000_digits": (swap(small, '"length": 4', '"length": -' + "7" * 10000), "badNatural"),
        "bound_unknown": (swap(small, "plotkin", "elias"), "unknownWord"),
        "bound_as_number": (swap(small, '"plotkin"', "3"), "unknownWord"),
        "digit_two": (odd("code_hamming", (("checks", 0, 0), 2)), "badDigit"),
        "digit_negative": (odd("code_hamming", (("checks", 0, 0), -1)), "badDigit"),
        "digit_boolean": (odd("code_hamming", (("checks", 0, 0), True)), "badDigit"),
        "digit_text": (odd("code_hamming", (("word", 0), "1")), "badDigit"),
        "matrix_empty": (odd("code_hamming", ("checks", [])), "badShape"),
        "matrix_without_columns": (odd("code_hamming", ("checks", [[]])), "badShape"),
        "matrix_ragged": (odd("code_hamming", (("checks", 1), [1, 0])), "badShape"),
        "matrix_flat": (odd("code_hamming", ("checks", [1, 0, 1])), "badShape"),
        "matrix_as_number": (odd("code_hamming", ("checks", 85)), "badShape"),
        "matrix_33_rows": (odd("code_hamming", ("checks", [hamming["checks"][0]] * 33)), "tooLarge"),
        "word_too_short": (odd("code_hamming", ("word", [1, 1, 1])), "badShape"),
        "search_too_large": (odd("code_hamming_15", ("distance", 7)), "tooLarge"),
        "widths_differ": (odd("complex_steane", ("Z", [[1, 1]])), "badShape"),
        "no_rows_below": (odd("complex_steane", ("Z", [])), "badShape"),
        "weights_too_few": (odd("weights_hamming", ("weights", [1])), "badShape"),
        "dual_weights_too_few": (odd("weights_hamming", ("dualWeights", [1])), "badShape"),
        "weights_negative": (odd("weights_hamming", (("weights", 0), -1)), "badNatural"),
        "weights_huge": (odd("weights_hamming", (("weights", 0), 10 ** 9 + 1)), "tooLarge"),
        "weights_17_places": (odd("weights_hamming", ("generators", [[1] * 17])), "tooLarge"),
        "weights_7_rows": (odd("weights_hamming", ("generators", [[1]] * 7)), "tooLarge"),
        "decode_heavy_error": (odd("decode_golay_three", ("error", [1] * 23)), "tooLarge"),
        "perfect_heavy": (odd("perfect_golay", ("radius", 4)), "tooLarge"),
        "perfect_13_checks": (odd("perfect_repetition_3", ("checks", [[1, 1, 0]] * 13)), "tooLarge"),
        "words_of_other_length": (odd("optimal_simplex", ("length", 8)), "badShape"),
        "no_words": (odd("maximal_two_words", ("words", [])), "badShape"),
        "maximal_9_places": (odd("maximal_two_words", ("length", 9)), "tooLarge"),
        "filling_too_long": (odd("filling_steane_word", ("filling", [1, 0, 1, 0])), "badShape"),
        "product_too_long": (odd("product_hamming_ring", ("second", [[1] * 5])), "tooLarge"),
        "product_wrong_width": (odd("product_torus_2", ("second", [[1, 1]])), "badShape"),
        "field_of_5": (odd("uniform_two_four", ("field", 5)), "unknownWord"),
        "field_as_text": (odd("uniform_two_four", ("field", "3")), "unknownWord"),
        "digit_2_in_binary": (odd("uniform_two_four", ("field", 2)), "badDigit"),
        "matroid_8_places": (odd("uniform_one_five", ("matrix", [[1] * 8])), "tooLarge"),
        "matroid_5_rows": (odd("uniform_one_five", ("matrix", [[1]] * 5)), "tooLarge"),
        "plane_6_points": (odd("plane_fano", ("matrix", [r[:6] for r in FANO])), "badShape"),
        "lines_as_number": (odd("plane_fano", ("allLines", 1)), "badBoolean"),
        "lines_as_text": (odd("plane_fano", ("allLines", "true")), "badBoolean"),
        "regular_other_width": (odd("regular_parallel", ("ternary", [[1, 2, 0]])), "badShape"),
        "entry_as_text": (odd("minor_signs", (("matrix", 0, 0), "1")), "badInteger"),
        "entry_65": (odd("minor_signs", (("matrix", 0, 0), -65)), "tooLarge"),
        "determinant_boolean": (odd("minor_signs", ("determinant", True)), "badInteger"),
        "minor_of_size_6": (odd("minor_signs", ("rows", [0] * 6)), "tooLarge"),
    }


# ---------------------------------------------------------------- Lean text
def lean_raw(x):
    """Parsed data as a term of the Lean type `Raw`."""
    if x is None:
        return ".null"
    if isinstance(x, bool):
        return f".bool {str(x).lower()}"
    if isinstance(x, int):
        return f".int {x}" if x >= 0 else f".int ({x})"
    if isinstance(x, str):
        return f".text {json.dumps(x, ensure_ascii=False)}"
    if isinstance(x, CK.Decimal):
        return ".decimal"
    if isinstance(x, list):
        if x and all(CK.is_int(v) and v in (0, 1) for v in x):
            return f"cells [{', '.join(map(str, x))}]"
        return ".list [" + ", ".join(map(lean_raw, x)) + "]"
    if isinstance(x, CK.Object):
        return ".obj [" + ", ".join(f"({json.dumps(k)}, {lean_raw(v)})" for k, v in x.pairs) + "]"
    raise TypeError(type(x).__name__)


def lean_verdict(answer):
    result, detail = answer
    if result == "accepted":
        return ".accepted"
    if result == "rejected":
        return ".rejected [" + ", ".join("." + t for t in detail) + "]"
    return f".refused .{detail}"


def wrapped(text, first, rest, width=118):
    """Break a term at spaces that follow a comma."""
    lines, line = [], first
    for word in re.split(r"(?<=,) ", text):
        if len(line) + len(word) + 1 > width and line.strip():
            lines.append(line.rstrip())
            line = rest
        line += word + " "
    return "\n".join(lines + [line.rstrip()])


NOTE = "/-\nWritten by python/test_coding_homology.py. Do not edit by hand.\n-/\n"
HEAD = NOTE + "namespace CodingHomology.Suite\nopen Raw\n"
TAIL = "\nend CodingHomology.Suite\n"


def lean_entry(name, text, answer):
    raw = lean_raw(CK.parse(text))
    return (f"def {name} : Raw :=\n{wrapped(raw, '  ', '    ')}\n\n"
            f"theorem {name}_verdict : verdict {name} = {lean_verdict(answer)} := by decide +kernel\n")


def in_lean(text):
    """Texts that are JSON with numbers of a reasonable size have a counterpart in Lean."""
    return CK.verdict(text) != ("refused", "notJson") and len(text) < 5000


def lean_suite(good, bad, broken):
    """The suite: file name to content."""
    files = {}
    parts = {name: [] for name in FAMILIES}
    family = {kind: name for name, kinds in FAMILIES.items() for kind in kinds}
    for name, c in good.items():
        parts[family[c["kind"]]].append(lean_entry(f"good_{name}", json.dumps(c), ("accepted", None)))
    for name, (c, faults) in bad.items():
        parts[family[c["kind"]]].append(lean_entry(f"bad_{name}", json.dumps(c), ("rejected", faults)))
    parts["Refused"] = [lean_entry(f"odd_{name}", text, ("refused", why)) for name, (text, why) in broken.items() if in_lean(text)]
    for name, entries in parts.items():
        files[f"Suite/{name}.lean"] = "import CodingHomology.Reader\n" + HEAD + "\n" + "\n".join(entries) + TAIL

    def listed(title, about, names):
        body = wrapped(", ".join(names), "  [", "   ")
        return f"/-- {about} -/\ndef {title} : List Raw :=\n{body}]\n"

    def proof(names, step):
        """One step for each item; the empty list closes the proof."""
        return "\n".join(f"  refine List.forall_mem_cons.2 ⟨{step(n)}, ?_⟩" for n in names) + "\n  exact fun _ h => nomatch h"

    goods, bads = [f"good_{n}" for n in good], [f"bad_{n}" for n in bad]
    odds = [f"odd_{n}" for n, (text, _) in broken.items() if in_lean(text)]
    files["CertificateSuite.lean"] = (
        "".join(f"import CodingHomology.Suite.{n}\n" for n in parts) + HEAD + "\n"
        + listed("genuine", "All genuine inputs.", goods) + "\n"
        + listed("tampered", "All inputs with a fault.", bads) + "\n"
        + listed("malformed", "All inputs that do not fit the format.", odds) + "\n"
        + f"/-- **Every genuine input proves its claim.** There are {len(goods)} of them. -/\n"
        + "theorem genuine_claims : ∀ x ∈ genuine, ∃ c, x.certificate = .ok c ∧ c.Claim := by\n"
        + proof(goods, lambda n: f"accepted_claim {n}_verdict") + "\n\n"
        + f"/-- Every one of the {len(bads)} tampered inputs is rejected with a list of faults. -/\n"
        + "theorem tampered_rejected : ∀ x ∈ tampered, ∃ tags, x.verdict = .rejected tags := by\n"
        + proof(bads, lambda n: f"⟨_, {n}_verdict⟩") + "\n\n"
        + f"/-- Every one of the {len(odds)} malformed inputs is refused with a reason. -/\n"
        + "theorem malformed_refused : ∀ x ∈ malformed, ∃ why, x.verdict = .refused why := by\n"
        + proof(odds, lambda n: f"⟨_, {n}_verdict⟩") + "\n" + TAIL)
    return files


# ---------------------------------------------------------------- random changes
def spots(x, way=()):
    """All places inside a certificate except the kind."""
    items = x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else ()
    for k, v in items:
        if way or k != "kind":
            yield way + (k,)
            yield from spots(v, way + (k,))


def look(c, way):
    for k in way:
        c = c[k]
    return c


def mutate(c, rng):
    """One random change that keeps the JSON syntax."""
    c = copy.deepcopy(c)
    places = list(spots(c))
    leaves = [p for p in places if not isinstance(look(c, p), (list, dict))]
    singles = [p for p in leaves if len(p) == 1]
    lists = [p for p in places if isinstance(look(c, p), list)]
    pick = rng.randrange(100)
    if pick < 35 and singles:
        way, action = rng.choice(singles), "value"
    elif pick < 75:
        way, action = rng.choice(leaves), "value"
    elif pick < 95 and lists:
        way, action = rng.choice(lists), rng.choice(["swap"] * 6 + ["last", "again"])
    else:
        way, action = rng.choice(places), rng.choice(["drop", "null", "wrap", "object"])
    spot, last = look(c, way[:-1]), way[-1]
    old = spot[last]
    if action == "drop":
        del spot[last]
    elif action == "null":
        spot[last] = None
    elif action == "wrap":
        spot[last] = [old]
    elif action == "object":
        spot[last] = {}
    elif action == "swap" and len(old) > 1:
        i, j = rng.sample(range(len(old)), 2)
        old[i], old[j] = old[j], old[i]
    elif action == "last" and old:
        old.pop()
    elif action in ("again", "swap", "last"):
        old.append(copy.deepcopy(old[-1]) if old else 0)
    elif isinstance(old, bool):
        spot[last] = rng.choice([not old, not old, not old, int(old)])
    elif not isinstance(old, (int, str)):
        spot[last] = 0
    elif isinstance(old, str):
        spot[last] = rng.choice(["singleton", "hamming", "plotkin", "elias"])
    elif last == "field":
        spot[last] = rng.choice([2, 3, 5 - old, 5 - old, 4])
    elif c["kind"] in ("weights", "minor") or not isinstance(last, int):
        spot[last] = rng.choice([old + 1, old - 1, old + 1, old - 1, old + 2, 0, 1, 2, -old, 65])
    else:
        spot[last] = rng.choice([1 - old] * 12 + [2]) if old in (0, 1) else rng.choice([0, 1, 3])
    return c


def mutants(good):
    """1200 different changes of genuine certificates, the same ones in every run. Kinds take turns."""
    rng = random.Random(SEED)
    by_kind = {}
    for c in good.values():
        by_kind.setdefault(c["kind"], []).append(c)
    seen = {json.dumps(c) for c in good.values()}
    out = []
    for kind in itertools.cycle(by_kind):
        if len(out) == MUTANTS:
            return out
        for _ in range(50):
            c = mutate(rng.choice(by_kind[kind]), rng)
            if rng.randrange(100) < 15:
                c = mutate(c, rng)
            text = json.dumps(c)
            if text not in seen:
                seen.add(text)
                out.append(text)
                break


def lean_mutants(part, good):
    """A Lean file in which the kernel confirms every fourth answer."""
    texts = mutants(good)[part - 1::PARTS]
    lines = ["import CodingHomology.Reader", "set_option format.width 100000", "namespace CodingHomology.Raw", ""]
    size = 25
    count = 0
    for start in range(0, len(texts), size):
        group = texts[start:start + size]
        name = f"mutants_{part}_{start // size}"
        lines.append(f"theorem {name} : [")
        lines.append(",\n".join("    " + lean_raw(CK.parse(t)) for t in group) + "].map verdict = [")
        lines.append(",\n".join("    " + lean_verdict(CK.verdict(t)) for t in group) + "] := by decide +kernel")
        lines += [f"#print axioms {name}", ""]
        count += len(group)
    lines.append("end CodingHomology.Raw")
    lines.append(f"-- comparisons {count}")
    return "\n".join(lines)


# ---------------------------------------------------------------- the theorems on small cases
def random_rows(rng, n, m):
    return [rng.randrange(2 ** n) for _ in range(m)]


def volume(n, t):
    return sum(comb(n, k) for k in range(t + 1))


def cofactors(M):
    """The determinant, expanded along the first row."""
    if not M:
        return 1
    return sum((-1) ** j * a * cofactors([r[:j] + r[j + 1:] for r in M[1:]]) for j, a in enumerate(M[0]))


def krawtchouk(n, j, i):
    return sum((-1) ** s * comb(i, s) * comb(n - i, j - s) for s in range(j + 1) if j - s >= 0)


def scan_codes(rng):
    """Pillar 1: duals, dimensions, the MacWilliams identity and decoding by syndromes."""
    n = Counter()
    for _ in range(150):
        length = rng.randint(1, 8)
        G = random_rows(rng, length, rng.randint(1, 4))
        words, other = span(G), kernel(length, G)
        require(len(words) * len(other) == 2 ** length, "dimensions of a code and its dual")
        require(kernel(length, sorted(other)) == words, "the dual of the dual")
        A, B = counts(length, words), counts(length, other)
        for j in range(length + 1):
            require(len(words) * B[j] == sum(A[i] * krawtchouk(length, j, i) for i in range(length + 1)), "MacWilliams")
        n["macwilliams"] += length + 1
        own = all(ones(a & b) % 2 == 0 for a in words for b in words)
        require((words == other) == (own and len(words) ** 2 == 2 ** length), "self-dual")
        n["duals"] += 3
        if len(other) > 1:
            d = min(ones(x) for x in other if x)
            light = [x for x in range(2 ** length) if 2 * ones(x) < d]
            require(len({tuple(ones(r & x) % 2 for r in G) for x in light}) == len(light), "unique decoding")
            n["syndromes"] += len(light)
    return n


def largest(n, d):
    """The largest number of words of length n with distance d, by search. One word may be 0."""
    def grow(size, pool):
        best = size
        while pool and size + len(pool) > best:
            x = pool.pop()
            best = max(best, grow(size + 1, [y for y in pool if ones(x ^ y) >= d]))
        return best
    return grow(1, [x for x in range(1, 2 ** n) if ones(x) >= d])


def scan_sizes(rng):
    """Pillar 2: the upper bounds and the greedy code against the true maximum, and codes that meet the Singleton bound."""
    n = Counter()
    for length in range(1, 7):
        for d in range(1, length + 1):
            if (length, d) in ((6, 1), (6, 2)):
                continue
            best = largest(length, d)
            require(best <= 2 ** (length + 1 - d), "Singleton")
            require(best * volume(length, (d - 1) // 2) <= 2 ** length, "Hamming")
            require(2 * d <= length or best <= 2 * (d // (2 * d - length)), "Plotkin")
            kept = len(greedy(length, d))
            require(kept <= best and kept * volume(length, d - 1) >= 2 ** length, "Gilbert and Varshamov")
            n["true_maximum"] += 4
    for length in range(1, 6):
        spaces = {frozenset({0})}
        for _ in range(length):
            spaces |= {frozenset(s | {x ^ y for y in s}) for s in map(set, spaces) for x in range(2 ** length)}
        for s in spaces - {frozenset({0})}:
            k, d = len(s).bit_length() - 1, min(ones(x) for x in s if x)
            require(k + d <= length + 1, "Singleton for linear codes")
            require(k + d < length + 1 or d in (1, 2, length), "binary codes that meet the Singleton bound")
            n["all_linear_codes"] += 1
    return n


def scan_complexes(rng):
    """Pillar 3: dimension of the homology, duality, and the quotient test, by listing all vectors."""
    n = Counter()
    for _ in range(120):
        length = rng.randint(2, 8)
        X = random_rows(rng, length, rng.randint(1, 3))
        cycles = sorted(kernel(length, X))
        Z = [rng.choice(cycles) for _ in range(rng.randint(1, 3))]
        boundaries, cocycles = span(Z), kernel(length, Z)
        k = length - dim(X) - dim(Z)
        require(len({min(z ^ b for b in boundaries) for z in cycles}) == 2 ** k, "number of classes")
        require(len({min(x ^ b for b in span(X)) for x in cocycles}) == 2 ** k, "number of dual classes")
        n["classes"] += 2
        for z in cycles:
            require((z in boundaries) == all(ones(z & x) % 2 == 0 for x in cocycles), "quotient test")
            n["quotient_test"] += 1
    return n


def shortest_loop(size):
    """The least number of edges in a closed walk that winds around the torus an odd number of times, by breadth first search."""
    start = (0, 0, 0, 0)
    best, seen, queue = None, {start: 0}, deque([start])
    while queue:
        x, y, a, b = here = queue.popleft()
        if (x, y) == (0, 0) and (a or b):
            best = seen[here] if best is None else min(best, seen[here])
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            u, v = x + dx, y + dy
            to = (u % size, v % size, a ^ (u not in range(size)), b ^ (v not in range(size)))
            if to not in seen:
                seen[to] = seen[here] + 1
                queue.append(to)
    return best


def scan_products(rng):
    """Pillar 4: the chain condition, the dimension, the weights and the distances of products."""
    n = Counter()
    for _ in range(200):
        n1, n2 = rng.randint(1, 4), rng.randint(1, 4)
        H1, H2 = random_rows(rng, n1, rng.randint(1, 4)), random_rows(rng, n2, rng.randint(1, 4))
        length, X, Z = hyper(n1, H1, n2, H2)
        require(all(ones(x & z) % 2 == 0 for x in X for z in Z), "chain condition")
        r1, r2 = dim(H1), dim(H2)
        require(length - rank(X) - rank(Z) == (n1 - r1) * (n2 - r2) + (len(H1) - r1) * (len(H2) - r2), "Kunneth")
        most = max(map(ones, H1 + H2 + columns(n1, H1) + columns(n2, H2)))
        require(max(map(ones, X + Z)) <= 2 * most, "sparse checks")
        n["products"] += 3
    for size in range(2, 9):
        length, X, Z = hyper(size, ring(size), size, ring(size))
        require(length == 2 * size * size and length - rank(X) - rank(Z) == 2, "torus")
        require(shortest_loop(size) == size, "shortest loop")
        n["torus"] += 2
    for d in range(1, 6):
        length, X, Z = hyper(d, path(d), d, path(d))
        require(length == d * d + (d - 1) ** 2 and length - rank(X) - rank(Z) == 1, "planar")
        n["planar"] += 1
    return n


def girth_above_four(n, H):
    """Breadth first search from each check: no place is reached twice within two steps."""
    T = columns(n, H)
    for i, r in enumerate(H):
        reached = Counter(k for j in range(n) if r >> j & 1 for k in range(len(H)) if k != i and T[j] >> k & 1)
        if any(v > 1 for v in reached.values()):
            return False
    return True


def one_flip(n, H, y):
    """One round on numbers. A place is flipped if more than half of its checks fail."""
    s = [ones(r & y) % 2 for r in H]
    out = y
    for j in range(n):
        mine = [f for r, f in zip(H, s) if r >> j & 1]
        if 2 * sum(mine) > len(mine):
            out ^= 1 << j
    return out


def scan_graphs(rng):
    """Pillar 5: 4-cycles, one round of flipping, stalls and the distance from the degrees."""
    n = Counter()
    for H in itertools.product(range(16), repeat=3):
        free = girth_above_four(4, H)
        require(free == all(ones(a & b) <= 1 for a, b in itertools.combinations(H, 2)), "4-cycles")
        n["four_cycles"] += 1
        t = min(map(ones, columns(4, H))) // 2
        for e in range(1, 16):
            if ones(e) <= t:
                y = one_flip(4, H, e)
                require(not free or y == 0, "one round")
                n["rounds"] += 1
    for length, H, t in ((7, PLANE2, 1), (13, PLANE3, 2), (21, PLANE4, 2), (5, ring(5), 1)):
        require(girth_above_four(length, H), "girth of a plane")
        for k in range(1, t + 1):
            for places in itertools.combinations(range(length), k):
                require(one_flip(length, H, sum(1 << p for p in places)) == 0, "one round on a plane")
                n["rounds"] += 1
        if length < 20:
            low = min(map(ones, columns(length, H)))
            require(all(ones(x) > low for x in kernel(length, H) if x), "distance from the degrees")
            n["degrees"] += 1
    stuck = [e for e in range(1, 2 ** 12) if ones(e) == 2 and one_flip(12, STALL, e) == e]
    T = columns(12, STALL)
    require(3 in stuck and all(ones(T[a] & T[b]) > 1 for a, b in
                               ([j for j in range(12) if e >> j & 1] for e in stuck)), "stalls need a shared pair")
    n["stalls"] += len(stuck)
    return n


def points(q):
    """One vector for each line through 0 in dimension 3."""
    return [v for v in itertools.product(range(q), repeat=3) if any(v) and next(a for a in v if a) == 1]


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - b[0] * (a[1] * c[2] - a[2] * c[1]) + c[0] * (a[1] * b[2] - a[2] * b[1]))


def fields_with_plane(q, lines):
    """The number of ways to choose points 2, 4, 5, 6 in general coordinates so that exactly these lines are lines."""
    fixed = {0: (1, 0, 0), 1: (0, 1, 0), 3: (0, 0, 1)}
    found = 0
    for rest in itertools.product(points(q), repeat=4):
        p = {**fixed, **dict(zip((2, 4, 5, 6), rest))}
        found += all((det3(p[a], p[b], p[c]) % q == 0) == ((a, b, c) in lines) for a, b, c in itertools.combinations(range(7), 3))
    return found


def scan_matroids(rng):
    """Pillar 6: which small fields represent U(2, 4) and the two planes, and lifts of the Hamming matrix."""
    n = Counter()
    for q in (2, 3, 5):
        vectors = [v for v in itertools.product(range(q), repeat=2) if any(v)]
        found = any(all((a[0] * b[1] - a[1] * b[0]) % q for a, b in itertools.combinations(four, 2))
                    for four in itertools.combinations(vectors, 4))
        require(found == (q > 2), "U(2, 4)")
        n["uniform"] += 1
    lines = {(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)}
    for q in (2, 3):
        require((fields_with_plane(q, lines) > 0) == (q == 2), "Fano plane")
        require((fields_with_plane(q, lines - {(2, 4, 5)}) > 0) == (q != 2), "non-Fano plane")
        n["planes"] += 2
    ones_at = [(i, j) for i in range(3) for j in range(7) if FANO[i][j]]
    for signs in itertools.product((1, -1), repeat=len(ones_at)):
        M = [[0] * 7 for _ in range(3)]
        for (i, j), s in zip(ones_at, signs):
            M[i][j] = s
        cols = list(zip(*M))
        require(any(abs(det3(a, b, c)) >= 2 for a, b, c in itertools.combinations(cols, 3)), "a signed lift without a large determinant")
        n["signed_lifts"] += 1
    for m in range(3, 7):
        M = [[int(j in (i, (i + 1) % m)) for j in range(m)] for i in range(m)]
        require(cofactors(M) == (2 if m % 2 else 0), "incidence of a cycle")
        n["odd_cycles"] += 1
    return n


# ---------------------------------------------------------------- everything together
def digest(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def declared_pairs():
    """Kinds with their fault tags, read from the Lean definitions."""
    base = (LEAN / "Checker" / "Base.lean").read_text(encoding="utf-8")
    known = set(re.findall(r"\w+", base.split("inductive Tag where", 1)[1].split("deriving", 1)[0]))
    pairs = set()
    for name in FAMILIES:
        text = (LEAN / "Checker" / f"{name}.lean").read_text(encoding="utf-8")
        for kind, section in re.findall(r"^namespace (\w+)Cert\n(.*?)^end \1Cert", text, re.M | re.S):
            body = re.split(r"\n\n", section.split("def faults", 1)[1])[0]
            pairs |= {(kind[0].lower() + kind[1:], t) for t in re.findall(r"\.(\w+)", body) if t in known}
    require({t for _, t in pairs} == known, "a fault tag without a use")
    return pairs


def source_faults():
    """Statements that the two scripts must not contain: bare asserts, floats, unsafe calls and other imports."""
    faults = []
    allowed = {"ast", "copy", "hashlib", "importlib.util", "itertools", "json", "random", "re", "subprocess", "sys",
               "collections", "math", "pathlib"}
    for script in (CHECKER, Path(__file__).resolve()):
        for node in ast.walk(ast.parse(script.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Assert):
                faults.append("assert")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div) and not (
                    isinstance(node.right, ast.JoinedStr) or isinstance(getattr(node.right, "value", None), str)):
                faults.append("true division")  # a slash before a text joins two parts of a file name
            if isinstance(node, ast.Constant) and type(node.value) not in (int, str, bool, bytes, type(None)):
                faults.append(f"constant {node.value}")
            if isinstance(node, ast.Name) and node.id in ("eval", "exec", "float", "compile", "pickle"):
                faults.append(node.id)
            if isinstance(node, ast.keyword) and node.arg == "shell":
                faults.append("shell")
            if isinstance(node, ast.Import):
                faults += [a.name for a in node.names if a.name not in allowed]
            if isinstance(node, ast.ImportFrom) and node.module not in allowed:
                faults.append(node.module)
    return faults


def stored(data):
    """JSON with one certificate in each line."""
    parts = []
    for part, entries in data.items():
        body = ",\n".join("  " + json.dumps(e) for e in entries)
        parts.append(f' "{part}": [\n{body}\n ]')
    return "{\n" + ",\n".join(parts) + "\n}\n"


def outputs():
    """All files that depend on the certificates, and a summary."""
    good = genuine()
    bad, broken = tampered(good), malformed(good)
    for name, c in good.items():
        answer = CK.verdict(json.dumps(c))
        require(answer == ("accepted", None), f"genuine {name}: {answer}")
    for name, (c, faults) in bad.items():
        answer = CK.verdict(json.dumps(c))
        require(answer == ("rejected", faults), f"tampered {name}: {answer}, expected {faults}")
    for name, (text, why) in broken.items():
        answer = CK.verdict(text)
        require(answer == ("refused", why), f"malformed {name}: {answer}, expected {why}")
    pairs = {(c["kind"], t) for c, faults in bad.values() for t in faults}
    alone = {(c["kind"], faults[0]) for c, faults in bad.values() if len(faults) == 1}
    declared = declared_pairs()
    require(pairs == declared, f"fault tags without a test, or unknown ones: {sorted(pairs ^ declared)}")
    require({c["kind"] for c in good.values()} == set(CK.KINDS), "a kind without a genuine certificate")
    require(not source_faults(), f"not allowed in the sources: {source_faults()}")
    answers = [CK.verdict(t) for t in mutants(good)]
    tally = Counter(a for a, _ in answers)
    scans = {scan.__name__[5:]: dict(sorted(scan(random.Random(SEED)).items()))
             for scan in (scan_codes, scan_sizes, scan_complexes, scan_products, scan_graphs, scan_matroids)}
    data = {"genuine": [{"name": k, "certificate": c} for k, c in good.items()],
            "tampered": [{"name": k, "faults": f, "certificate": c} for k, (c, f) in bad.items()],
            "malformed": [{"name": k, "reason": w, "text": t} for k, (t, w) in broken.items()]}
    files = {CERTIFICATES: stored(data)}
    files |= {LEAN.joinpath(name): text for name, text in lean_suite(good, bad, broken).items()}
    summary = {
        "kinds": len(CK.KINDS),
        "genuine_accepted": len(good),
        "tampered_rejected": len(bad),
        "malformed_refused": len(broken),
        "malformed_in_lean": sum(in_lean(t) for t, _ in broken.values()),
        "fault_tags": len({t for _, t in pairs}),
        "kind_tag_pairs": len(pairs),
        "kind_tag_pairs_seen_alone": len(alone),
        "refusal_reasons": len({w for _, w in broken.values()}),
        "random_changes": {"count": len(answers), **{k: tally[k] for k in ("accepted", "rejected", "refused")},
                           "answers_sha256": digest(repr(answers))},
        "scan_checks": scans,
        "scan_checks_total": sum(sum(s.values()) for s in scans.values()),
        "bare_asserts": 0,
        "files_sha256": {p.relative_to(HERE.parent).as_posix(): digest(t) for p, t in files.items()},
    }
    return files, summary


def in_all_modes(*arguments):
    """Run a script in the three modes. All outputs must be the same bytes, which are returned too."""
    results, printed = {}, set()
    for mode in MODES:
        run = subprocess.run([sys.executable, *mode, *map(str, arguments)], capture_output=True, check=False)
        name = " ".join(("python3", *mode))
        printed.add(run.stdout)
        results[name] = {"exit": run.returncode, "stdout_sha256": digest(run.stdout), "stderr_bytes": len(run.stderr)}
        require(run.returncode == 0 and not run.stderr, f"{name}: {run.stdout.decode()[-500:]}{run.stderr.decode()[-1500:]}")
    require(len(printed) == 1, "the modes print different bytes")
    return results, printed.pop()


def main(argv):
    if argv[:1] == ["--mutants"] and len(argv) == 2 and argv[1] in ("1", "2", "3", "4"):
        print(lean_mutants(int(argv[1]), genuine()))
        return 0
    if argv == ["--summary"]:
        files, summary = outputs()
        for file, text in files.items():
            require(file.exists() and file.read_text(encoding="utf-8") == text, f"{file.name} differs from the stored file")
        print(json.dumps(summary, indent=1, sort_keys=True))
        return 0
    if argv not in ([], ["--write"]):
        print(__doc__)
        return 2
    if argv:
        for file, text in outputs()[0].items():
            file.parent.mkdir(exist_ok=True)
            file.write_text(text, encoding="utf-8")
    checker, _ = in_all_modes(CHECKER, CERTIFICATES)
    harness, printed = in_all_modes(Path(__file__).resolve(), "--summary")
    receipt = json.dumps({"summary": json.loads(printed), "checker_modes": checker, "test_modes": harness, "modes_identical": True},
                         indent=1, sort_keys=True) + "\n"
    if argv:
        RECEIPT.write_text(receipt, encoding="utf-8")
    require(RECEIPT.read_text(encoding="utf-8") == receipt, "mode_checks.json differs from this run")
    print(printed.decode(), end="")
    print("all tests passed; three modes print the same bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
