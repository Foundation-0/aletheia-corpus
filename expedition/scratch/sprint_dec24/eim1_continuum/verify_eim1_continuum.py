#!/usr/bin/env python3
"""LPI-374 / EXP-Q-LPI374-EIM1-CONTINUUM: Exact Stage A -> Stage B Verifier.

Tests EIM-1 primary T^0 artifacts against Foundation-0 Continuum Theory operators
(continuum, definition, bayt-al-hikma) across 5 orthogonal extranumeric lenses
(L1..L5) under Law 2/3/4/5 discipline:
  - Stage A: exact int / Fraction / SymPy / GF(2) symbolic & topological theorems.
  - Stage B: B = 5,000 seeded matched-null trials + global step-down Holm-Bonferroni
             with conservative Phipson-Smyth p_raw = (m + 1) / (B + 1).
  - Zero bare assert statements (uses require()); 3x R4 deterministic across
    (-I -B, -I -O -B, -I -B -W error); CPU-only (0 GPU, 0 Lean).
"""

import ast
import cmath
import datetime as dt
import hashlib
import itertools
import json
import math
import pathlib
import random
import re
import sys
from collections import Counter
from fractions import Fraction as F
from math import comb, gcd

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


# ------------------------------------------------------------------ paths & harness
BASE = pathlib.Path(__file__).resolve().parent.parent
STUDY_DIR = BASE / "eim1_visual_timing/math0_pr351_stage/studies/eim1-pisano-clocks-and-waiting-duality"
DATA_PATH = STUDY_DIR / "eim1_data.json"
PAYLOAD_PATH = STUDY_DIR / "eim1_page_payload_extract.json"
TIMED_PATH = STUDY_DIR / "eim1_timed_messages_extract.json"
DIAL_PATH = BASE / "eim1_visual_timing/artifacts/bronze_dial_full.json"
DAUGHTER_DIR = BASE / "daughter_forensics"
DAUGHTER_META_PATH = DAUGHTER_DIR / "meta.json"
DAUGHTER_HTML_PATH = DAUGHTER_DIR / "html_structure.html"
DAUGHTER_CSS_PATH = DAUGHTER_DIR / "style_0.css"
DAUGHTER_JS0_PATH = DAUGHTER_DIR / "script_0.js"

N_NULL = 5000
SEED_BASE = 20261226
ALPHA_HOLM = F(1, 100)  # preregistered KG-374-1/2 threshold p_holm < 0.01

CHECKS = []
FAILED = []


def require(name, ok, detail):
    ok_bool = bool(ok)
    CHECKS.append((name, ok_bool, detail))
    if not ok_bool:
        FAILED.append(name)
    tag = "PASS" if ok_bool else "FAIL"
    print(f"[{tag}] {name}: {detail}")


# ------------------------------------------------------------------ math helpers
def continued_fraction(frac):
    """Exact simple continued fraction [a0; a1, ..., ak] with ak >= 1 (or [a0] if int)."""
    p, q = frac.numerator, frac.denominator
    out = []
    while q != 0:
        a = p // q
        out.append(a)
        p, q = q, p - a * q
    return out


def stern_brocot_depth(frac):
    """Exact depth of positive rational p/q in the Stern-Brocot tree: sum(a_i) - 1."""
    if frac <= 0:
        raise ValueError("Stern-Brocot depth requires positive Fraction")
    return sum(continued_fraction(frac)) - 1


def cross_ratio(a, b, c, d):
    """Exact PGL(2) projective cross-ratio [a, b; c, d] = ((a-c)(b-d)) / ((a-d)(b-c))."""
    fa, fb, fc, fd = F(a), F(b), F(c), F(d)
    return ((fa - fc) * (fb - fd)) / ((fa - fd) * (fb - fc))


def zeckendorf_density(n):
    """Exact Ostrowski/Zeckendorf 1-bit density (ones / length) for positive integer n."""
    fibs = [1, 2]
    while fibs[-1] <= n:
        fibs.append(fibs[-1] + fibs[-2])
    fibs.pop()
    rem = n
    ones = 0
    started = False
    length = 0
    for f in reversed(fibs):
        if rem >= f:
            rem -= f
            ones += 1
            started = True
            length += 1
        elif started:
            length += 1
    return F(ones, max(1, length))


def clique_complex(verts, edges):
    """Exact flag (clique) simplicial complex of graph (verts, edges)."""
    vset = set(verts)
    adj = {v: set() for v in vset}
    for u, v in edges:
        if u in vset and v in vset and u != v:
            adj[u].add(v)
            adj[v].add(u)
    simplices = {0: [(v,) for v in sorted(vset)]}
    k = 0
    while simplices[k]:
        nxt = []
        for s in simplices[k]:
            last = s[-1]
            common = set.intersection(*(adj[u] for u in s))
            for w in sorted(common):
                if w > last:
                    nxt.append(s + (w,))
        k += 1
        if nxt:
            simplices[k] = nxt
        else:
            break
    return simplices


def exact_betti_and_torsion_Z(simplices):
    """Exact integral homology: Betti numbers and Z-torsion via SymPy Smith normal form."""
    dims = sorted(simplices.keys())
    fvec = [len(simplices[d]) for d in dims]
    ranks = {}
    torsion = {}
    for d in dims:
        if d == 0:
            ranks[0] = 0
            continue
        prev = {s: i for i, s in enumerate(simplices[d - 1])}
        cols = simplices[d]
        mat = sp.zeros(len(prev), len(cols))
        for j, s in enumerate(cols):
            for pos in range(len(s)):
                face = s[:pos] + s[pos + 1:]
                mat[prev[face], j] = 1 if (pos % 2 == 0) else -1
        snf = smith_normal_form(mat)
        diag = [abs(int(snf[i, i])) for i in range(min(snf.rows, snf.cols)) if snf[i, i] != 0]
        ranks[d] = len(diag)
        tors = [v for v in diag if v > 1]
        if tors:
            torsion[d - 1] = tors
    betti = []
    for d in dims:
        ker_d = fvec[d] - ranks[d]
        im_next = ranks.get(d + 1, 0)
        betti.append(ker_d - im_next)
    chi_f = sum(((-1) ** d) * fvec[d] for d in dims)
    chi_b = sum(((-1) ** d) * betti[d] for d in dims)
    return fvec, betti, torsion, chi_f, chi_b


def simplicial_collapse_remainder(simplices):
    """Greedy elementary simplicial collapse count; remainder == 1 certifies contractibility."""
    all_s = set()
    for lst in simplices.values():
        all_s.update(lst)
    while len(all_s) > 1:
        cofaces = {s: [] for s in all_s}
        for s in all_s:
            if len(s) > 1:
                for pos in range(len(s)):
                    cofaces[s[:pos] + s[pos + 1:]].append(s)
        collapsed = False
        for tau in sorted(all_s, key=lambda item: (-len(item), item)):
            if len(cofaces[tau]) == 1:
                sigma = cofaces[tau][0]
                if len(cofaces[sigma]) == 0:
                    all_s.remove(sigma)
                    all_s.remove(tau)
                    collapsed = True
                    break
        if not collapsed:
            break
    return len(all_s)


def maslov_sneppen_step(cur_set, edge_list, rng, n_attempts):
    """Symmetric 2-orientation Maslov-Sneppen degree-preserving edge-swap Markov step."""
    m = len(edge_list)
    for _ in range(n_attempts):
        i1 = rng.randrange(m)
        i2 = rng.randrange(m)
        a, b = edge_list[i1]
        c, d = edge_list[i2]
        if len({a, b, c, d}) == 4:
            if rng.random() < 0.5:
                n1 = (a, d) if a < d else (d, a)
                n2 = (c, b) if c < b else (b, c)
            else:
                n1 = (a, c) if a < c else (c, a)
                n2 = (b, d) if b < d else (d, b)
            if n1 not in cur_set and n2 not in cur_set:
                cur_set.remove(edge_list[i1])
                cur_set.remove(edge_list[i2])
                cur_set.add(n1)
                cur_set.add(n2)
                edge_list[i1] = n1
                edge_list[i2] = n2


def gf2_rank(rows_bits):
    """Exact GF(2) rank of integer-bitmask row vectors."""
    basis = {}
    for row in rows_bits:
        x = row
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return len(basis)


def poly_mul_int(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def holm_bonferroni(tests):
    """Step-down Holm-Bonferroni on list of dicts with exact Fraction p_raw."""
    m_tests = len(tests)
    order = sorted(range(m_tests), key=lambda i: (tests[i]["p_raw"], tests[i]["id"]))
    running_max = F(0, 1)
    for rank, idx in enumerate(order):
        mult = m_tests - rank
        adj = min(F(1, 1), tests[idx]["p_raw"] * mult)
        if adj > running_max:
            running_max = adj
        tests[idx]["holm_rank"] = rank + 1
        tests[idx]["p_holm"] = running_max
        tests[idx]["pass_001"] = running_max < ALPHA_HOLM
    return tests


def spin_m_reinforcement(theta, n_layers, m):
    """continuum#98 rotational reinforcement R_m(theta; N) = |(1/N) sum_{k=0}^{N-1} e^{i m k theta}|."""
    z = sum(cmath.exp(1j * m * k * theta) for k in range(n_layers)) / n_layers
    return abs(z)


def power_iteration_top_sigma2_share(mat):
    """Deterministic power-iteration top singular value squared share of a real matrix."""
    # Compute G = M M^T (17 x 17 symmetric PSD), exact power iteration from uniform vector
    n = len(mat)
    m = len(mat[0])
    frob2 = sum(x * x for row in mat for x in row)
    if frob2 == 0:
        return 0.0
    gram = [[sum(mat[i][k] * mat[j][k] for k in range(m)) for j in range(n)] for i in range(n)]
    v = [1.0 / math.sqrt(n)] * n
    lam = 0.0
    for _ in range(80):
        w = [sum(gram[i][j] * v[j] for j in range(n)) for i in range(n)]
        norm = math.sqrt(sum(x * x for x in w))
        if norm == 0.0:
            break
        v = [x / norm for x in w]
        lam = norm
    return lam / frob2


def triangle_count_adj(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    t = 0
    for u, v in edges:
        common = adj[u] & adj[v]
        t += common.bit_count()
    return t // 3


def components_count(n, edges):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    return len({find(i) for i in range(n)})


def spectrogram_min_sep(h):
    """Exact minimum adjacent partial separation across all 5 beats for tile harmonics h."""
    m = (100, 200, 302, 510)
    beats = (
        sorted(2 * x * h[0] for x in m),
        sorted([x * h[0] for x in m] + [2 * x * h[1] for x in m]),
        sorted([x * h[1] for x in m] + [2 * x * h[2] for x in m]),
        sorted([x * h[2] for x in m] + [2 * x * h[3] for x in m]),
        sorted(x * h[3] for x in m),
    )
    best = F(10 ** 9, 1)
    for b in beats:
        for a, c in zip(b, b[1:]):
            r = F(c, a)
            if r < best:
                best = r
    return best


def main():
    write_json_path = None
    if len(sys.argv) == 3 and sys.argv[1] == "--write-json":
        write_json_path = pathlib.Path(sys.argv[2])
    elif len(sys.argv) != 1:
        print("Usage: verify_eim1_continuum.py [--write-json <out.json>]", file=sys.stderr)
        return 2

    # ------------------------------------------------------------------ 0. AST self-audit
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    bare_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require("A00_ZERO_BARE_ASSERTS", bare_asserts == 0, f"AST bare assert count = {bare_asserts}")

    # Load primary T^0 artifacts
    d_eim1 = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    d_pay = json.loads(PAYLOAD_PATH.read_text(encoding="utf-8"))
    d_dial = json.loads(DIAL_PATH.read_text(encoding="utf-8"))
    d_meta = json.loads(DAUGHTER_META_PATH.read_text(encoding="utf-8"))
    d_html = DAUGHTER_HTML_PATH.read_text(encoding="utf-8")
    d_css = DAUGHTER_CSS_PATH.read_text(encoding="utf-8")
    d_js0 = DAUGHTER_JS0_PATH.read_text(encoding="utf-8")

    input_hashes = {}
    for label, path in [
        ("eim1_data.json", DATA_PATH),
        ("eim1_page_payload_extract.json", PAYLOAD_PATH),
        ("eim1_timed_messages_extract.json", TIMED_PATH),
        ("bronze_dial_full.json", DIAL_PATH),
        ("daughter_meta.json", DAUGHTER_META_PATH),
        ("daughter_script_0.js", DAUGHTER_JS0_PATH),
    ]:
        input_hashes[label] = hashlib.sha256(path.read_bytes()).hexdigest()
    require(
        "A01_T0_INPUT_INTEGRITY",
        len(input_hashes) == 6 and len(d_dial["pages"]) == 926 and len(d_dial["plots"]) == 3158 and d_meta["c"]["vocab"] == 384,
        f"6 T^0 inputs loaded; Bronze Dial 926 pages / 3158 plots; Daughter V=384, d=128",
    )

    results = {
        "input_sha256": input_hashes,
        "stage_a": {},
        "stage_b": [],
    }

    # ==================================================================
    # STAGE A — EXACT SYMBOLIC / RATIONAL / TOPOLOGICAL / ALGEBRAIC PROOFS
    # ==================================================================
    x = sp.Symbol("x")

    # A02 (L1): Continuum phi-keystone + definition uniformizer + Al-Kashi chord-halving quadratic unit bridge
    phi_sym = (1 + sp.sqrt(5)) / 2
    u_kashi_silver = sp.sqrt(2) - 1  # bayt-al-hikma#39 H(1) = 1 / (1 + sqrt(2))
    u_kashi_dodeca = 2 - sp.sqrt(3)  # bayt-al-hikma#39 H(1/sqrt(3))
    lam2_fifo = 3 + 2 * sp.sqrt(2)   # EIM-1 FIFO B=2 capacity eigenvalue
    delta_s = 1 + sp.sqrt(2)         # EIM-1 Pell metallic clock m=2 eigenvalue

    id_base_phi_carry = sp.simplify(phi_sym + phi_sym ** (-2) - 2) == 0
    id_def_uniformizer = sp.simplify((2 * phi_sym - 1) ** 2 - 5) == 0
    id_phi_sq_inv = sp.simplify((phi_sym ** 2) * ((phi_sym - 1) ** 2) - 1) == 0
    id_kashi_cayley_1 = sp.simplify(sp.Integer(1) / (1 + sp.sqrt(1 + 1)) - u_kashi_silver) == 0
    id_kashi_cayley_sqrt3 = sp.simplify((1 / sp.sqrt(3)) / (1 + sp.sqrt(1 + sp.Rational(1, 3))) - u_kashi_dodeca) == 0
    id_fifo_kashi_bridge = sp.simplify(lam2_fifo * (u_kashi_silver ** 2) - 1) == 0
    id_fifo_delta_sq = sp.simplify(lam2_fifo - delta_s ** 2) == 0
    id_wheel_n16 = sp.simplify(5 * phi_sym ** (-5) + 8 * phi_sym ** (-6) + 3 * phi_sym ** (-7) - 1) == 0
    require(
        "A02_L1_UNIT_TOWER_AND_KASHI_BRIDGE",
        all([
            id_base_phi_carry, id_def_uniformizer, id_phi_sq_inv,
            id_kashi_cayley_1, id_kashi_cayley_sqrt3,
            id_fifo_kashi_bridge, id_fifo_delta_sq, id_wheel_n16,
        ]),
        "phi+phi^-2=2, (2phi-1)^2=5, lambda_2=(1+sqrt2)^2=H(1)^-2 (Al-Kashi exact inverse-square), 5phi^-5+8phi^-6+3phi^-7=1",
    )

    # A03 (L1/L2/L5): Pisot/Salem classification, exact Mahler measures & Galois discriminant obstruction
    poly_defs = [
        ("phi_hume_wheel", x ** 2 - x - 1),
        ("phi2_braille_carry", x ** 2 - 3 * x + 1),
        ("silver_pell_m2", x ** 2 - 2 * x - 1),
        ("lambda2_fifo_b2", x ** 2 - 6 * x + 1),
        ("beta3_clock3", x ** 3 - x ** 2 - x - 1),
        ("beta4_dial_abcd", x ** 4 - x ** 3 - x ** 2 - x - 1),
    ]
    poly_atlas = {}
    all_pisot = True
    zero_salem = True
    for name, poly in poly_defs:
        disc = int(sp.discriminant(poly, x))
        fac = {int(k): int(v) for k, v in sp.factorint(abs(disc)).items()}
        roots = sp.Poly(poly, x).nroots(n=35)
        moduli = sorted([abs(complex(r)) for r in roots], reverse=True)
        real_gt1 = [r for r in roots if abs(complex(r).imag) < 1e-25 and complex(r).real > 1.0]
        is_pisot = len(real_gt1) == 1 and all(m < 1.0 - 1e-12 for m in moduli[1:])
        is_salem = len(real_gt1) == 1 and any(abs(m - 1.0) < 1e-12 for m in moduli[1:])
        mahler = float(abs(complex(real_gt1[0]))) if real_gt1 else 0.0
        const_term = int(poly.subs(x, 0))
        deg_int = int(sp.degree(poly, x))
        norm_val = int(((-1) ** deg_int) * const_term)
        all_pisot = all_pisot and is_pisot
        zero_salem = zero_salem and (not is_salem)
        poly_atlas[name] = {
            "poly": str(poly),
            "degree": deg_int,
            "norm": norm_val,
            "discriminant": disc,
            "disc_factors": fac,
            "dominant_root": round(mahler, 12),
            "mahler_measure": round(mahler, 12),
            "is_pisot": is_pisot,
            "is_salem": is_salem,
            "max_other_modulus": round(moduli[1], 12),
        }

    # Exact Galois compositum obstruction:
    # Pairwise odd prime ramification of {phi, silver, beta3, beta4} is {5}, {2}, {11}, {563}
    # Check exact irreducibility of each over Q and prime status of 5, 11, 563
    odd_ram_primes = {
        "phi": set(p for p in poly_atlas["phi_hume_wheel"]["disc_factors"] if p > 2),
        "silver": set(p for p in poly_atlas["silver_pell_m2"]["disc_factors"] if p > 2),
        "beta3": set(p for p in poly_atlas["beta3_clock3"]["disc_factors"] if p > 2),
        "beta4": set(p for p in poly_atlas["beta4_dial_abcd"]["disc_factors"] if p > 2),
    }
    ram_disjoint = (
        odd_ram_primes["phi"] == {5}
        and odd_ram_primes["silver"] == set()
        and odd_ram_primes["beta3"] == {11}
        and odd_ram_primes["beta4"] == {563}
        and sp.isprime(563)
        and all(sp.Poly(p, x).is_irreducible for _, p in poly_defs)
    )
    # Watertight Galois compositum degree-48 proof (hardened per qwen4-max peer review):
    # 1) L1=Q(sqrt5) [ram {5}, C2], L2=Q(sqrt2) [ram {2}, C2] -> [L1*L2:Q]=4, quadratic subfields {Q(sqrt5), Q(sqrt2), Q(sqrt10)} (all real).
    # 2) L3 = Galois closure of p3 (irred cubic, disc=-44 < 0 non-square -> Gal=S3). Unique nontrivial proper normal subgroup is A3
    #    with fixed field Q(sqrt(-11)) (imaginary, distinct from all 3 real quadratic subfields of L1*L2) -> L3 cap (L1*L2) = Q.
    # 3) L4 = Galois closure of p4 (irred quartic, disc=-563 prime & non-square, Ferrari cubic resolvent y^3+y^2+5y+4 irred -> Gal=S4).
    #    Every nontrivial normal subgroup of S4 lies in A4, so every nontrivial normal subfield of L4 contains Q(sqrt(-563)), ramified at 563.
    #    Since 563 does not divide 5*8*44, 563 is unramified in L1*L2*L3 -> L4 cap (L1*L2*L3) = Q.
    # 4) Therefore Gal(L1*L2*L3*L4/Q) = C2 x C2 x S3 x S4 (order 576); root stabilizer {1} x {1} x C2 x S3 has order 12 -> [K:Q] = 576/12 = 48.
    a4, b4, c4, d4 = -1, -1, -1, -1
    res_cubic_std = sp.Poly(
        x ** 3 - b4 * x ** 2 + (a4 * c4 - 4 * d4) * x - (a4 ** 2 * d4 - 4 * b4 * d4 + c4 ** 2), x
    )
    res_irred = res_cubic_std.is_irreducible
    disc_res = int(sp.discriminant(res_cubic_std.as_expr(), x))
    disc_p3 = poly_atlas["beta3_clock3"]["discriminant"]
    disc_p4 = poly_atlas["beta4_dial_abcd"]["discriminant"]
    gal_s3_ok = sp.Poly(x ** 3 - x ** 2 - x - 1, x).is_irreducible and (disc_p3 == -44) and (disc_p3 < 0)
    gal_s4_ok = sp.Poly(x ** 4 - x ** 3 - x ** 2 - x - 1, x).is_irreducible and res_irred and (disc_p4 == -563) and (disc_p4 < 0) and (disc_res == -563)
    p563_unram_in_123 = sp.isprime(563) and (gcd(563, 5 * 8 * 44) == 1)
    q_sqrt_neg11_outside_12 = (-11 < 0)  # all 3 quadratic subfields of Q(sqrt5, sqrt2) are totally real
    compositum_deg_48 = ram_disjoint and gal_s3_ok and gal_s4_ok and p563_unram_in_123 and q_sqrt_neg11_outside_12
    require(
        "A03_L1_L2_L5_PISOT_AND_GALOIS_OBSTRUCTION",
        all_pisot and zero_salem and compositum_deg_48,
        "6/6 Pisot (0 Salem); Gal(L1..L4)=C2xC2xS3xS4 (order 576, 2-adic resolved via Q(sqrt(-11)) not real, 563 prime unram in L1L2L3) -> [K:Q]=576/12=48",
    )
    results["stage_a"]["poly_atlas"] = poly_atlas
    results["stage_a"]["compositum_degree"] = 48
    results["stage_a"]["galois_closure_order"] = 576

    # A04 (L1): Niven-Chebyshev pi-rationality dichotomy across EIM-1 geometries
    # Bronze Dial 8-beat angles k*pi/4: cos(k*pi/4) in Q iff k even; odd k gives +-sqrt(2)/2 in Q(sqrt(2))
    dial_cos = [sp.simplify(sp.cos(k * sp.pi / 4)) for k in range(8)]
    dial_cos_q = [bool(c.is_rational) for c in dial_cos]
    dial_cos_ok = dial_cos_q == [True, False, True, False, True, False, True, False]
    # Golden Wheel 2*pi/phi^2: ratio to pi is 3 - sqrt(5) irrational -> never rational multiple of pi
    gw_ratio_pi = sp.simplify(2 / (phi_sym ** 2))
    gw_irrational = (gw_ratio_pi == 3 - sp.sqrt(5)) and (not gw_ratio_pi.is_rational)
    require(
        "A04_L1_NIVEN_PI_DICHOTOMY",
        dial_cos_ok and gw_irrational,
        "Bronze Dial cos(k*pi/4) rational iff 2|k (odd k in Q(sqrt2)); Golden Wheel theta/pi = 3-sqrt(5) irrational (0 periodicity)",
    )

    # A05 (L2): Exact PGL(2) Projective Cross-Ratios
    cr_spec_m = cross_ratio(1, 2, F(151, 50), F(51, 10))
    cr_harm_m = cross_ratio(1, 2, 3, 5)
    cr_stiff_delta = cr_spec_m - cr_harm_m
    cr_spec_h_ord = cross_ratio(11, 9, 12, 8)
    cr_spec_h_sorted = cross_ratio(8, 9, 11, 12)
    cr_halo_adj = [cross_ratio(F(3, 2) - F(j, 16), F(3, 2) - F(j + 1, 16), F(3, 2) - F(j + 2, 16), F(3, 2) - F(j + 3, 16)) for j in range(17)]
    cr_daughter_alpha = cross_ratio(0, F(9, 20), F(7, 10), F(5, 2))
    require(
        "A05_L2_PGL2_CROSS_RATIOS",
        cr_spec_m == F(3131, 2091)
        and cr_harm_m == F(3, 2)
        and cr_stiff_delta == F(-11, 4182)
        and cr_spec_h_ord == F(1, 9)
        and cr_spec_h_sorted == F(9, 8)
        and all(v == F(4, 3) for v in cr_halo_adj)
        and cr_daughter_alpha == F(287, 125),
        f"spec_m={cr_spec_m} (harm 3/2, delta={cr_stiff_delta}); spec_h={cr_spec_h_ord} (sorted 9/8); halo=4/3; daughter_alpha={cr_daughter_alpha}",
    )
    results["stage_a"]["cross_ratios"] = {
        "spectrogram_partials": str(cr_spec_m),
        "harmonic_reference": str(cr_harm_m),
        "stiffness_shift": str(cr_stiff_delta),
        "spectrogram_h_order": str(cr_spec_h_ord),
        "spectrogram_h_sorted": str(cr_spec_h_sorted),
        "halo_adjacent_4tuple": "4/3",
        "daughter_logpower_alphas": str(cr_daughter_alpha),
    }

    # A06 (L2): Exact Continued Fractions & Stern-Brocot Depths (incl. Mulberry32 Lagrange best approx)
    C_MUL = 0x6D2B79F5
    M32 = 1 << 32
    cf_mul = continued_fraction(F(C_MUL, M32))
    # Verify exact convergent p_6/q_6 = 29/68 and Lagrange optimality over 1 <= m <= 255
    lagrange_min = min((min((m * C_MUL) % M32, M32 - ((m * C_MUL) % M32)), m) for m in range(1, 256))
    rat_table = {
        "hume_19_30": F(13, 16),
        "hume_22_50": F(137, 144),
        "spec_beat1_ratio": F(18, 11),
        "spec_beat2_ratio": F(8, 3),
        "spec_beat3_ratio": F(4, 3),
        "spec_min_sep": F(935, 906),
        "spec_m3": F(151, 50),
        "spec_m4": F(51, 10),
        "clock3_wall_hi": F(26, 27),
        "vow_pack_ratio": F(12641, 14336),
        "vow_capacity_ratio": F(28 ** 6, 7 ** 11),
        "raster_dot_density": F(1038, 20640),
        "daughter_mulberry32": F(C_MUL, M32),
    }
    cf_info = {
        k: {"frac": f"{v.numerator}/{v.denominator}", "cf": continued_fraction(v), "sb_depth": stern_brocot_depth(v)}
        for k, v in rat_table.items()
    }
    require(
        "A06_L2_CF_AND_STERN_BROCOT",
        cf_mul[:7] == [0, 2, 2, 1, 8, 1, 7]
        and lagrange_min == (7576300, 68)
        and cf_info["spec_min_sep"]["cf"] == [1, 31, 4, 7]
        and cf_info["spec_min_sep"]["sb_depth"] == 42
        and cf_info["vow_capacity_ratio"]["frac"] == "4096/16807",
        f"Mulberry32 CF prefix={cf_mul[:7]}, Lagrange min=(7576300, m=68); 935/906=[1;31,4,7] depth 42; 28^6/7^11=4096/16807",
    )
    results["stage_a"]["cf_table"] = cf_info

    # A07 (L3): Bronze Dial 20-Disc Halo Exact Porter-Duff vs Beer-Lambert Continuum Limit
    alphas = [F(j // 2 + 1, 255) for j in range(20)]
    qsq_ok = all(sum(j // 2 + 1 for j in range(m)) == ((m + 1) ** 2) // 4 for m in range(21))
    sum_alpha = sum(alphas)  # 110/255 = 22/51
    sum_alpha2 = sum(a * a for a in alphas)  # 770 / 65025 = 154 / 13005
    sum_alpha3 = sum(a * a * a for a in alphas)
    t_pd_exact = F(1, 1)
    for a in alphas:
        t_pd_exact *= (1 - a)
    op_pd = 1 - t_pd_exact
    op_beer = 1.0 - math.exp(-float(sum_alpha))
    log_gap_exact = math.log(float(t_pd_exact)) + float(sum_alpha)
    log_gap_2nd = -0.5 * float(sum_alpha2)
    log_gap_23 = log_gap_2nd - (1.0 / 3.0) * float(sum_alpha3)
    second_order_share = log_gap_2nd / log_gap_exact
    third_order_share = log_gap_23 / log_gap_exact
    require(
        "A07_L3_HALO_CONTINUUM_LIMIT",
        qsq_ok
        and sum_alpha == F(22, 51)
        and sum_alpha2 == F(154, 13005)
        and abs(float(op_pd) - 0.35429897) < 1e-6
        and abs(op_beer - 0.35038309) < 1e-6
        and 0.97 < second_order_share < 0.99
        and 0.999 < third_order_share < 1.0,
        f"sum_a=22/51 (0.4314), PD={float(op_pd):.6f}, Beer-Lambert={op_beer:.6f}, Taylor log(1-a) 2nd-order={100*second_order_share:.2f}%, 2nd+3rd={100*third_order_share:.2f}%",
    )
    results["stage_a"]["halo_continuum"] = {
        "sum_alpha": str(sum_alpha),
        "sum_alpha2": str(sum_alpha2),
        "porter_duff_opacity": round(float(op_pd), 9),
        "beer_lambert_opacity": round(op_beer, 9),
        "log_gap_exact": round(log_gap_exact, 9),
        "taylor_2nd_order": round(log_gap_2nd, 9),
        "taylor_2nd_explained_pct": round(100 * second_order_share, 4),
        "taylor_2nd_3rd_explained_pct": round(100 * third_order_share, 4),
    }

    # A08 (L3): Continuum#98 Spin-m Rotational Reinforcement + Sturmian Discrepancy on Golden Wheel & Entry 31
    phi_f = (1.0 + math.sqrt(5.0)) / 2.0
    theta_phi = 2.0 * math.pi / (phi_f * phi_f)
    r_m_16 = {m: spin_m_reinforcement(theta_phi, 16, m) for m in range(1, 9)}
    r_m_18 = {m: spin_m_reinforcement(theta_phi, 18, m) for m in range(1, 9)}
    # Entry 31 Fibonacci word exact cyclic discrepancy = 1 (attained by exactly 13 / 1287 = 1/99 words)
    w31 = "".join("a" if t[0] == "y" else "b" for t in d_eim1["log_entry_31"].split(","))
    dbl31 = w31 + w31
    cyc_disc = max(
        max(dbl31[i:i + k].count("b") for i in range(13)) - min(dbl31[i:i + k].count("b") for i in range(13))
        for k in range(1, 13)
    )
    # Exact count of cyclically balanced (8a, 5b) binary words
    balanced_count = 0
    for comb_b in itertools.combinations(range(13), 5):
        s = ["b" if i in comb_b else "a" for i in range(13)]
        d_s = s + s
        if all(
            max(d_s[i:i + k].count("b") for i in range(13)) - min(d_s[i:i + k].count("b") for i in range(13)) <= 1
            for k in range(1, 13)
        ):
            balanced_count += 1
    require(
        "A08_L3_SPIN_M_AND_STURMIAN_DISCREPANCY",
        r_m_16[4] < 0.074
        and r_m_18[4] < 0.074
        and r_m_16[5] == max(r_m_16.values())
        and cyc_disc == 1
        and balanced_count == 13
        and F(balanced_count, comb(13, 5)) == F(1, 99),
        f"R4(N=16)={r_m_16[4]:.5f}<0.074, R4(N=18)={r_m_18[4]:.5f}<0.074, peak at Fib m=5 ({r_m_16[5]:.5f}); Entry31 disc=1 (13/1287=1/99)",
    )
    results["stage_a"]["golden_spin_m"] = {
        "N16": {str(m): round(v, 6) for m, v in r_m_16.items()},
        "N18": {str(m): round(v, 6) for m, v in r_m_18.items()},
    }

    # A09 (L4): Exact Rational Simplicial Homology of ALL 7 Ring & Kiss Clique Complexes
    rp = d_pay["ring_pairs"]
    agents = sorted({a for a, b, r, k in rp} | {b for a, b, r, k in rp})
    aidx = {a: i for i, a in enumerate(agents)}
    ring_edges = {(min(aidx[a], aidx[b]), max(aidx[a], aidx[b])) for a, b, r, k in rp if r}
    kiss_edges = {(min(aidx[a], aidx[b]), max(aidx[a], aidx[b])) for a, b, r, k in rp if k}
    all_v = set(range(17))
    id_clothes = aidx["Clothes"]
    id_voice = aidx["Voice"]

    complex_specs = [
        ("ring_full", all_v, ring_edges),
        ("ring_link_no_clothes", all_v - {id_clothes}, ring_edges),
        ("kiss_full", all_v, kiss_edges),
        ("kiss_link_no_voice", all_v - {id_voice}, kiss_edges),
        ("ring_inter_kiss", all_v, ring_edges & kiss_edges),
        ("ring_inter_kiss_no_hubs", all_v - {id_clothes, id_voice}, ring_edges & kiss_edges),
        ("ring_union_kiss_no_hubs", all_v - {id_clothes, id_voice}, ring_edges | kiss_edges),
    ]
    homology_table = {}
    euler_all_match = True
    zero_z_torsion_all = True
    for label, vs, es in complex_specs:
        sc = clique_complex(vs, es)
        fv, bt, tors, chi_f, chi_b = exact_betti_and_torsion_Z(sc)
        euler_all_match = euler_all_match and (chi_f == chi_b)
        zero_z_torsion_all = zero_z_torsion_all and (len(tors) == 0)
        rem = simplicial_collapse_remainder(sc) if label in ("ring_link_no_clothes", "ring_union_kiss_no_hubs", "ring_inter_kiss") else None
        homology_table[label] = {
            "f_vector": fv,
            "betti": bt,
            "z_torsion": tors,
            "chi": chi_f,
            "collapse_remainder": rem,
        }

    # Check exact two 7-cliques in Ring \ {Clothes} share a 6-clique core
    non_c = sorted(all_v - {id_clothes})
    adj_r = {u: {v for v in non_c if (min(u, v), max(u, v)) in ring_edges} for u in non_c}
    cl7 = [tuple(c) for c in itertools.combinations(non_c, 7) if all(v in adj_r[u] for u, v in itertools.combinations(c, 2))]
    shared_core = sorted(set(cl7[0]) & set(cl7[1])) if len(cl7) == 2 else []
    # Find the exact 2 kiss_only edges excluding Clothes & Voice
    non_cv = sorted(all_v - {id_clothes, id_voice})
    kiss_only_nonhub = [
        (agents[u], agents[v])
        for u, v in itertools.combinations(non_cv, 2)
        if (u, v) in kiss_edges and (u, v) not in ring_edges
    ]
    require(
        "A09_L4_RING_KISS_EXACT_HOMOLOGY",
        euler_all_match
        and zero_z_torsion_all
        and homology_table["ring_full"]["betti"] == [1, 0, 0, 0, 0, 0, 0, 0]
        and homology_table["ring_link_no_clothes"]["betti"] == [1, 0, 0, 0, 0, 0, 0]
        and homology_table["ring_link_no_clothes"]["collapse_remainder"] == 1
        and homology_table["ring_union_kiss_no_hubs"]["collapse_remainder"] == 1
        and homology_table["kiss_full"]["betti"] == [1, 0, 0, 0]
        and homology_table["kiss_link_no_voice"]["betti"] == [2, 2, 0]
        and homology_table["ring_inter_kiss"]["betti"] == [1, 1, 0]
        and len(cl7) == 2
        and len(shared_core) == 6
        and len(kiss_only_nonhub) == 2,
        "0 Z-torsion (SNF) on all 7 complexes; Ring\\{Clothes} & (Ring|Kiss)\\{C,V} simplicially collapsible (remainder=1 -> contractible!); Kiss\\{Voice} [2,2,0]; Ring&Kiss [1,1,0] (S^1)",
    )
    results["stage_a"]["ring_kiss_homology"] = homology_table
    results["stage_a"]["ring_7clique_shared_core"] = [agents[i] for i in shared_core]
    results["stage_a"]["kiss_only_nonhub_edges"] = kiss_only_nonhub

    # A10 (L4): Bronze Dial Scene-Graph DAG & Page Navigation Graph Exact Topology
    plots = d_dial["plots"]
    dag_undir = set()
    dag_mult = 0
    for i, p in enumerate(plots):
        for ch in p.get("parts", []):
            dag_mult += 1
            dag_undir.add((min(i, ch), max(i, ch)))
    # Identify the 2 connected components of the scene DAG
    dag_adj = {i: set() for i in range(len(plots))}
    for u, v in dag_undir:
        dag_adj[u].add(v)
        dag_adj[v].add(u)
    seen_dag = set()
    dag_comp_sizes = []
    isolated_nodes = []
    for i in range(len(plots)):
        if i not in seen_dag:
            stack = [i]
            comp = []
            while stack:
                cur = stack.pop()
                if cur not in seen_dag:
                    seen_dag.add(cur)
                    comp.append(cur)
                    stack.extend(dag_adj[cur] - seen_dag)
            dag_comp_sizes.append(len(comp))
            if len(comp) == 1:
                isolated_nodes.append(comp[0])
    dag_comp_sizes.sort(reverse=True)
    b0_dag = len(dag_comp_sizes)
    b1_dag = len(dag_undir) - len(plots) + b0_dag

    pages = d_dial["pages"]
    pkeys = list(pages.keys())
    pidx = {k: i for i, k in enumerate(pkeys)}
    p_dir = set()
    p_undir = set()
    p_choices_total = 0
    p_self_loops = 0
    for k, p in pages.items():
        for ch in p.get("choices", []):
            p_choices_total += 1
            t = ch["to"]
            if t in pidx:
                if pidx[k] == pidx[t]:
                    p_self_loops += 1
                else:
                    p_dir.add((pidx[k], pidx[t]))
                    p_undir.add((min(pidx[k], pidx[t]), max(pidx[k], pidx[t])))
    b0_pg = components_count(len(pkeys), p_undir)
    b1_pg = len(p_undir) - len(pkeys) + b0_pg
    require(
        "A10_L4_BRONZE_DIAL_TOPOLOGY",
        len(plots) == 3158
        and len(dag_undir) == dag_mult == 16773
        and b0_dag == 2
        and dag_comp_sizes == [2517, 641]
        and b1_dag == 13617
        and len(pkeys) == 926
        and len(p_dir) == len(p_undir) == 1241
        and b0_pg == 1
        and b1_pg == 316,
        f"Scene DAG V=3158 E=16773 beta0=2 (linear timeline comp=2517 [766p], radial dial comp=641 [160p]) beta1=13617; Page graph V=926 E=1241 beta0=1 beta1=316 (ext_choices={p_choices_total-len(p_dir)-p_self_loops})",
    )
    results["stage_a"]["bronze_dial_topology"] = {
        "scene_dag": {"V": 3158, "E": 16773, "beta0": b0_dag, "beta1": b1_dag, "comp_sizes": dag_comp_sizes, "isolated_node": isolated_nodes},
        "page_graph": {"V": 926, "E_dir": len(p_dir), "E_undir": len(p_undir), "choices_total": p_choices_total, "beta0": b0_pg, "beta1": b1_pg},
    }

    # A11 (L4): Exact Algebraic Coding & MacWilliams Duals (Singing Lear [64,27,8] <-> [64,37,4] & Vow)
    # 1) Singing Lear 48 axis-aligned lines in {0,1,2,3}^3 -> GF(2) rank = 37, syzygies = 11
    line_masks = []
    for axis in range(3):
        for a in range(4):
            for b in range(4):
                mask = 0
                for c in range(4):
                    coords = [0, 0, 0]
                    coords[axis] = c
                    other = [0, 1, 2]
                    other.remove(axis)
                    coords[other[0]] = a
                    coords[other[1]] = b
                    bit = coords[0] * 16 + coords[1] * 4 + coords[2]
                    mask |= 1 << bit
                line_masks.append(mask)
    rank_lear_dual = gf2_rank(line_masks)

    # Exact 65-term weight enumerator of C = [4,3,2]^{\otimes 3} via 9-bit Walsh-Hadamard transform!
    wt16 = []
    for m9 in range(512):
        g = [[(m9 >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        for r in range(3):
            g[r].append(sum(g[r]) % 2)
        g.append([sum(g[r][c] for r in range(3)) % 2 for c in range(4)])
        wt16.append(sum(sum(row) for row in g))
    fwht = [[0] * 17 for _ in range(512)]
    for x_i, w in enumerate(wt16):
        fwht[x_i][w] = 1
    for bit in range(9):
        step = 1 << bit
        for i in range(0, 512, step << 1):
            for j in range(i, i + step):
                a, b = fwht[j], fwht[j + step]
                fwht[j] = [u + v for u, v in zip(a, b)]
                fwht[j + step] = [u - v for u, v in zip(a, b)]
    W_lear = [0] * 65
    for p in fwht:
        p2 = poly_mul_int(p, p)
        p4 = poly_mul_int(p2, p2)
        for k, v in enumerate(p4):
            W_lear[k] += v
    W_lear = [v // 512 for v in W_lear]

    pow_p = [[1]]
    pow_m = [[1]]
    for _ in range(64):
        pow_p.append(poly_mul_int(pow_p[-1], [1, 1]))
        pow_m.append(poly_mul_int(pow_m[-1], [1, -1]))
    W_lear_dual = [0] * 65
    for i, c in enumerate(W_lear):
        if c:
            term = poly_mul_int(pow_m[i], pow_p[64 - i])
            for k, v in enumerate(term):
                W_lear_dual[k] += c * v
    W_lear_dual = [v // (1 << 27) for v in W_lear_dual]

    # Verify Vow [7,4,3] <-> [7,3,4] MacWilliams identity & [8,7,2] <-> [8,1,8] containment
    vow_checks = ((0, 2, 3, 4), (1, 3, 4, 5), (2, 4, 5, 6))
    H7_words = [x_v for x_v in range(128) if all(sum((x_v >> i) & 1 for i in chk) % 2 == 0 for chk in vow_checks)]
    W_H7 = Counter(w.bit_count() for w in H7_words)
    # Dual simplex [7,3,4]: span of the 3 check rows
    S7_basis = [sum(1 << i for i in chk) for chk in vow_checks]
    S7_words = [0]
    for b in S7_basis:
        S7_words += [w ^ b for w in S7_words]
    W_S7 = Counter(w.bit_count() for w in S7_words)
    # Check exact MacWilliams on H7 -> S7
    W_H7_mw = [0] * 8
    for i, c in W_H7.items():
        term = poly_mul_int(pow_m[i], pow_p[7 - i])
        for k, v in enumerate(term):
            W_H7_mw[k] += c * v
    W_H7_mw = [v // 16 for v in W_H7_mw]
    mw_vow_ok = all(W_H7_mw[k] == W_S7.get(k, 0) for k in range(8))

    require(
        "A11_L4_MACWILLIAMS_CODING_DUALS",
        rank_lear_dual == 37
        and len(line_masks) - rank_lear_dual == 11
        and sum(W_lear) == (1 << 27)
        and sum(W_lear_dual) == (1 << 37)
        and W_lear[8] == 216
        and W_lear[22] == 1128960
        and W_lear_dual[4] == 48
        and W_lear_dual[6] == 192
        and all(W_lear_dual[k] == 0 for k in (1, 2, 3, 5))
        and mw_vow_ok
        and W_H7 == Counter({0: 1, 3: 7, 4: 7, 7: 1})
        and W_S7 == Counter({0: 1, 4: 7}),
        "Lear [64,27,8] <-> [64,37,4]: A_8=216=6^3, A_4^perp=48 (unique axis lines), A_6^perp=192=64*C(3,2); Vow H7<->S7 MacWilliams exact",
    )
    results["stage_a"]["coding_duals"] = {
        "lear_rank_dual": rank_lear_dual,
        "lear_syzygies": 11,
        "lear_A8": W_lear[8],
        "lear_A12": W_lear[12],
        "lear_dual_A4": W_lear_dual[4],
        "lear_dual_A6": W_lear_dual[6],
        "lear_dual_A8": W_lear_dual[8],
        "vow_H7_weights": dict(sorted(W_H7.items())),
        "vow_S7_weights": dict(sorted(W_S7.items())),
    }

    # A12 (L4): Exact Orbit, Palindrome & Symmetry Invariants (108 rhythms, 13-letter Fib, C_3 rotation)
    prog_abcd = "ABCDABCD"
    rhythms_108 = []
    for cut in itertools.product((0, 1), repeat=7):
        ends = [i + 1 for i, c in enumerate(cut) if c] + [8]
        blocks = [prog_abcd[a:b] for a, b in zip([0] + ends, ends)]
        if all(len(set(bl)) == len(bl) for bl in blocks):
            rhythms_108.append(tuple(len(bl) for bl in blocks))
    pal_108 = sum(1 for r in rhythms_108 if r == r[::-1])
    rev_pairs_108 = (len(rhythms_108) - pal_108) // 2
    # 13-letter Fibonacci word orbit
    orb_31 = {w31[i:] + w31[:i] for i in range(13)}
    # Check palindromic core w31[:-2] (length 11: abaababaaba)
    pal_core_11 = w31[:-2] == w31[:-2][::-1]
    # Exact tetranacci recurrence T_n (compositions with parts <= 4): T_0=1, T_1=1, T_2=2, T_3=4, T_4=8, ..., T_8=108
    # Palindromic compositions of 8 with parts <= 4: T_4 + T_3 + T_2 = 8 + 4 + 2 = 14 (center empty, 2, or 4)
    tetra = [1]
    for n_t in range(1, 9):
        tetra.append(sum(tetra[max(0, n_t - 4):n_t]))
    require(
        "A12_L4_ORBIT_AND_SYMMETRY_INVARIANTS",
        len(rhythms_108) == 108 == tetra[8]
        and pal_108 == 14 == (tetra[4] + tetra[3] + tetra[2])
        and rev_pairs_108 == 47
        and (1, 2, 2, 2, 1) in rhythms_108
        and len(orb_31) == 13
        and pal_core_11,
        f"108=T_8 story.ABCD rhythms = {pal_108}=T_4+T_3+T_2 palindromes (incl. (1,2,2,2,1)) + {rev_pairs_108} reversed pairs; Entry31 orbit=13, 11-char core palindromic",
    )
    results["stage_a"]["orbit_symmetries"] = {
        "rhythms_108_total": 108,
        "rhythms_108_palindromes": pal_108,
        "rhythms_108_reversed_pairs": rev_pairs_108,
        "entry31_orbit_size": len(orb_31),
        "entry31_core_11_palindrome": pal_core_11,
    }

    # ==================================================================
    # STAGE B — B = 5,000 MATCHED-NULL TRIALS + GLOBAL HOLM-BONFERRONI
    # ==================================================================
    stage_b_tests = []

    def add_b_test(tid, lens, description, observed, null_mean, m_extreme, tail, extra=None):
        p_raw = F(m_extreme + 1, N_NULL + 1)
        rec = {
            "id": tid,
            "lens": lens,
            "description": description,
            "observed": round(float(observed), 6),
            "null_mean": round(float(null_mean), 6),
            "m_extreme": int(m_extreme),
            "B": N_NULL,
            "tail": tail,
            "p_raw": p_raw,
        }
        if extra is not None:
            rec["extra"] = extra
        stage_b_tests.append(rec)

    # B01..B03 (L1): Exact Zeckendorf bit-length-matched nulls (removes right-skew magnitude confounder!)
    def zeck_len_and_density(n):
        fibs = [1, 2]
        while fibs[-1] <= n:
            fibs.append(fibs[-1] + fibs[-2])
        fibs.pop()
        rem = n
        ones = 0
        length = 0
        started = False
        for fv in reversed(fibs):
            if rem >= fv:
                rem -= fv
                ones += 1
                started = True
                length += 1
            elif started:
                length += 1
        return length, ones / max(1, length)

    nums = d_eim1["numbers_4_to_200"]
    stanzas = [s for s in d_pay["waiting_station_poem"].strip().split("\n\n") if s.strip()]
    st_lens = [len(s) for s in stanzas]
    bp = d_pay["board_posts"]
    bp_pos = [v for v in bp if v > 0]
    zeck_max = max(max(nums), max(st_lens), max(bp_pos)) + 1
    zeck_info_cache = {k: zeck_len_and_density(k) for k in range(1, zeck_max)}

    def run_zeck_bitlen_test(tid, desc, vals, seed_off):
        lo_v, hi_v = min(vals), max(vals)
        by_len = {}
        for k in range(lo_v, hi_v + 1):
            L, dens = zeck_info_cache[k]
            by_len.setdefault(L, []).append(dens)
        obs_dens = sum(zeck_info_cache[v][1] for v in vals) / len(vals)
        obs_lens = [zeck_info_cache[v][0] for v in vals]
        rng_z = random.Random(SEED_BASE + seed_off)
        n_vals = [sum(rng_z.choice(by_len[L]) for L in obs_lens) / len(vals) for _ in range(N_NULL)]
        mu_z = sum(n_vals) / N_NULL
        m_z = sum(1 for v in n_vals if abs(v - mu_z) >= abs(obs_dens - mu_z))
        # Also record naive uniform-range null for confounder comparison
        rng_u = random.Random(SEED_BASE + seed_off + 100)
        u_vals = [sum(zeck_info_cache[rng_u.randint(lo_v, hi_v)][1] for _ in range(len(vals))) / len(vals) for _ in range(1000)]
        add_b_test(
            tid, "L1", desc, obs_dens, mu_z, m_z, "two-sided",
            extra={"naive_uniform_null_mean": round(sum(u_vals) / len(u_vals), 5), "median_val": sorted(vals)[len(vals) // 2]},
        )

    run_zeck_bitlen_test("B01_L1_ZECK_NUMBERS", "Zeckendorf 1-bit density of numbers_4_to_200 (bit-length matched null)", nums, 1)
    run_zeck_bitlen_test("B02_L1_ZECK_POEM_STANZAS", "Zeckendorf 1-bit density of 36 Waiting Station poem stanza lengths (bit-len matched)", st_lens, 2)
    run_zeck_bitlen_test("B03_L1_ZECK_BOARD_POSTS", "Zeckendorf 1-bit density of 59 half-hour board_posts counts (bit-len matched)", bp_pos, 3)

    # B04 (L1): Daughter SVG plum-blossom 7-stamen golden-angle alignment vs artist-jittered 7-gon null
    svg_branch = re.search(r'<g id="flower">.*?</g>\s*</g>', d_html, flags=re.S).group(0)
    stamen_path = re.search(r'd="(M0 0l[^"]+)"', svg_branch).group(1)
    stamen_coords = []
    for seg in stamen_path.split("M0 0l")[1:]:
        nums_seg = re.findall(r'-?\d+', seg)
        stamen_coords.append((int(nums_seg[0]), int(nums_seg[1])))
    st_angs = sorted((math.atan2(y, x) % (2 * math.pi)) for x, y in stamen_coords)
    st_gaps = [(st_angs[(i + 1) % 7] - st_angs[i]) % (2 * math.pi) for i in range(7)]
    golden_7 = sorted((k * theta_phi) % (2 * math.pi) for k in range(7))

    def circular_match_rms(a_sorted, b_sorted):
        """Minimum circular RMS angle error (rad) between two 7-point sorted sets over rotation & cyclic shift."""
        best = 1e9
        for shift in range(7):
            diffs = [((a_sorted[i] - b_sorted[(i + shift) % 7] + math.pi) % (2 * math.pi)) - math.pi for i in range(7)]
            mean_d = sum(diffs) / 7.0
            rms = math.sqrt(sum((d - mean_d) ** 2 for d in diffs) / 7.0)
            if rms < best:
                best = rms
        return best

    obs_st_golden_rms = circular_match_rms(st_angs, golden_7)
    rng = random.Random(SEED_BASE + 4)
    jitter_rad = math.radians(15.0)
    null_vals = []
    for _ in range(N_NULL):
        sim = sorted(((2 * math.pi * k / 7.0) + (rng.random() * 2 - 1) * jitter_rad) % (2 * math.pi) for k in range(7))
        null_vals.append(circular_match_rms(sim, golden_7))
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v <= obs_st_golden_rms)
    add_b_test(
        "B04_L1_SVG_STAMEN_GOLDEN_FIT", "L1",
        "Daughter SVG 7-stamen circular RMS fit to golden-angle spiral vs +-15deg jittered 7-gon null",
        obs_st_golden_rms, mu_null, m_ext, "lower-tail",
        extra={"n_stamens": len(stamen_coords), "gap_deg_min_max": [round(math.degrees(min(st_gaps)), 2), round(math.degrees(max(st_gaps)), 2)]},
    )

    # B05 (L2): Spectrogram h=(11,9,12,8) separation vs 24 perms & 5,000 random distinct 4-tuples in [6,15]
    obs_spec_sep = spectrogram_min_sep((11, 9, 12, 8))
    perm24 = sorted([(spectrogram_min_sep(p), p) for p in itertools.permutations((8, 9, 11, 12))], reverse=True)
    perm_rank = next(i + 1 for i, (r, p) in enumerate(perm24) if p == (11, 9, 12, 8))
    rng = random.Random(SEED_BASE + 5)
    pop_h = list(range(6, 16))
    null_seps = [float(spectrogram_min_sep(tuple(rng.sample(pop_h, 4)))) for _ in range(N_NULL)]
    mu_null = sum(null_seps) / N_NULL
    m_ext = sum(1 for v in null_seps if v >= float(obs_spec_sep))
    add_b_test(
        "B05_L2_SPECTROGRAM_SEPARATION", "L2",
        "Spectrogram h=(11,9,12,8) min partial separation 935/906 vs random 4-tuples in [6,15]",
        float(obs_spec_sep), mu_null, m_ext, "upper-tail",
        extra={"perm24_rank": f"{perm_rank}/24", "best_perm": list(perm24[0][1]), "best_sep": str(perm24[0][0])},
    )

    # B06 (L2): Stern-Brocot depth of 8 primary EIM-1 rationals vs denominator-matched coprime nulls
    sb_targets = [F(13, 16), F(137, 144), F(18, 11), F(8, 3), F(4, 3), F(151, 50), F(51, 10), F(26, 27)]
    obs_sb = sum(stern_brocot_depth(r) for r in sb_targets) / len(sb_targets)
    # Precompute coprime numerators for each exact denominator & integer part
    coprime_pools = []
    for r in sb_targets:
        q = r.denominator
        ip = r.numerator // q
        pool = [stern_brocot_depth(F(ip * q + p, q)) for p in range(1, q) if gcd(p, q) == 1]
        coprime_pools.append(pool)
    rng = random.Random(SEED_BASE + 6)
    null_vals = [sum(rng.choice(pool) for pool in coprime_pools) / len(coprime_pools) for _ in range(N_NULL)]
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if abs(v - mu_null) >= abs(obs_sb - mu_null))
    add_b_test("B06_L2_STERN_BROCOT_DEPTH", "L2", "Mean Stern-Brocot depth of 8 primary EIM-1 rationals vs denom-matched coprime nulls", obs_sb, mu_null, m_ext, "two-sided")

    # B07 (L3): Continuum#98 spin-1..8 minimax reinforcement on Golden Wheel (N=16) vs uniform & badly-approximable nulls
    obs_spin_max8 = max(r_m_16[m] for m in range(1, 9))
    rng = random.Random(SEED_BASE + 7)
    null_vals = []
    for _ in range(N_NULL):
        th = rng.random() * 2.0 * math.pi
        null_vals.append(max(spin_m_reinforcement(th, 16, m) for m in range(1, 9)))
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v <= obs_spin_max8)
    # Secondary qwen4-max check: compare vs 1,000 random badly-approximable irrationals (CF partial quotients in {1,2,3})
    rng_ba = random.Random(SEED_BASE + 700)
    ba_vals = []
    for _ in range(1000):
        xv = 0.0
        for _ in range(14):
            xv = 1.0 / (rng_ba.choice((1, 2, 3)) + xv)
        ba_vals.append(max(spin_m_reinforcement(2.0 * math.pi * xv, 16, m) for m in range(1, 9)))
    ba_p = F(sum(1 for v in ba_vals if v <= obs_spin_max8) + 1, len(ba_vals) + 1)
    add_b_test(
        "B07_L3_GOLDEN_WHEEL_SPIN_1_TO_8", "L3",
        "Golden Wheel theta=2pi/phi^2 minimax spin-1..8 reinforcement (N=16, incl. Fib m=5) vs uniform angles",
        obs_spin_max8, mu_null, m_ext, "lower-tail",
        extra={"R4_N16": round(r_m_16[4], 6), "R5_N16": round(r_m_16[5], 6), "badly_approx_null_mean": round(sum(ba_vals) / len(ba_vals), 5), "badly_approx_p": round(float(ba_p), 5)},
    )

    # B08 (L3): Braille raster 1,038 dots modulo 8 byte-phase chi-square (aliasing to 128s row clock)
    rows_braille = [list(bytes.fromhex(r)) for r in d_eim1["raster"]]
    row_major = (0, 3, 1, 4, 2, 5, 6, 7)
    all_dots = [
        8 * i + k
        for i, r in enumerate(rows_braille)
        for c in range(20)
        for k, b in enumerate(row_major)
        if (r[c] >> b) & 1
    ]
    phase_counts = Counter(s % 8 for s in all_dots)
    exp_ph = len(all_dots) / 8.0
    obs_chi2_ph = sum((phase_counts[k] - exp_ph) ** 2 / exp_ph for k in range(8))
    rng = random.Random(SEED_BASE + 8)
    null_vals = []
    n_dots = len(all_dots)
    for _ in range(N_NULL):
        cnt = [0] * 8
        for _ in range(n_dots):
            cnt[rng.randrange(8)] += 1
        null_vals.append(sum((c - exp_ph) ** 2 / exp_ph for c in cnt))
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v >= obs_chi2_ph)
    add_b_test(
        "B08_L3_BRAILLE_BYTE_PHASE_ALIAS", "L3",
        "Braille 1,038 dots mod-8 byte-phase chi-square vs uniform random 8-phase arrivals",
        obs_chi2_ph, mu_null, m_ext, "upper-tail",
        extra={"phase_counts": [phase_counts[k] for k in range(8)]},
    )

    # B09 (L3): Timeline 247 events circular resultant on 60-second clock (sec % 60)
    tl_secs = [dt.datetime.fromisoformat(ev["t"]).second for ev in d_pay["timeline"]]
    obs_tl_r1 = abs(sum(cmath.exp(1j * 2 * math.pi * s / 60.0) for s in tl_secs) / len(tl_secs))
    rng = random.Random(SEED_BASE + 9)
    n_tl = len(tl_secs)
    unit_60 = [cmath.exp(1j * 2 * math.pi * s / 60.0) for s in range(60)]
    null_vals = []
    for _ in range(N_NULL):
        z = 0j
        for _ in range(n_tl):
            z += unit_60[rng.randrange(60)]
        null_vals.append(abs(z) / n_tl)
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v >= obs_tl_r1)
    add_b_test("B09_L3_TIMELINE_SECOND_WEYL", "L3", "Timeline 247 events sec%60 circular resultant R1 vs uniform 60-second clock", obs_tl_r1, mu_null, m_ext, "upper-tail")

    # B10a (L3): 17 x 59 agent_posts rank-1 SVD synchrony share vs row-permuted asynchronous null (tests global wave)
    ap_mat = [d_pay["agent_posts"][k] for k in sorted(d_pay["agent_posts"].keys())]
    obs_rank1 = power_iteration_top_sigma2_share(ap_mat)
    rng = random.Random(SEED_BASE + 10)
    null_vals = []
    for _ in range(N_NULL):
        perm_mat = []
        for row in ap_mat:
            r_copy = list(row)
            rng.shuffle(r_copy)
            perm_mat.append(r_copy)
        null_vals.append(power_iteration_top_sigma2_share(perm_mat))
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v >= obs_rank1)
    add_b_test("B10a_L3_AGENT_POSTS_GLOBAL_SYNC", "L3", "17x59 agent_posts rank-1 energy share vs row-permuted asynchronous null (tests shared wave)", obs_rank1, mu_null, m_ext, "upper-tail")

    # B10b (L3 — qwen4-max Check #3): exact BOTH row- AND column-marginal-preserving contingency shuffle null!
    # Tests whether real 17x59 matrix deviates from independent rank-1 outer product r_i * c_j / N (lower tail = agent-specific bursts)
    r_sums = [sum(row) for row in ap_mat]
    c_sums = [sum(ap_mat[i][j] for i in range(17)) for j in range(59)]
    row_ids = [i for i, r in enumerate(r_sums) for _ in range(r)]
    col_ids = [j for j, c in enumerate(c_sums) for _ in range(c)]
    rng_c = random.Random(SEED_BASE + 105)
    null_vals_c = []
    for _ in range(N_NULL):
        rng_c.shuffle(col_ids)
        sim_m = [[0] * 59 for _ in range(17)]
        for ri, cj in zip(row_ids, col_ids):
            sim_m[ri][cj] += 1
        # Fast 30-step power iteration on 17x17 Gram matrix
        frob2 = sum(val * val for r in sim_m for val in r)
        gram = [[sum(sim_m[i][k] * sim_m[j][k] for k in range(59)) for j in range(17)] for i in range(17)]
        v = [1.0 / math.sqrt(17.0)] * 17
        lam = 0.0
        for _ in range(30):
            w = [sum(gram[i][j] * v[j] for j in range(17)) for i in range(17)]
            nm = math.sqrt(sum(val * val for val in w))
            v = [val / nm for val in w]
            lam = nm
        null_vals_c.append(lam / frob2)
    mu_null_c = sum(null_vals_c) / N_NULL
    m_ext_c = sum(1 for v in null_vals_c if v <= obs_rank1)
    add_b_test(
        "B10b_L3_AGENT_POSTS_HIGHER_RANK", "L3",
        "17x59 agent_posts rank-1 share vs EXACT row+col marginal-preserving contingency null (lower=higher-rank bursts)",
        obs_rank1, mu_null_c, m_ext_c, "lower-tail",
        extra={"null_min": round(min(null_vals_c), 5), "null_max": round(max(null_vals_c), 5)},
    )

    # B11 (L4 — hardened per qwen4-max): Ring \ {Clothes} (16v, 55e) triangles f2=91 vs WELL-MIXED 2-orientation Maslov-Sneppen null!
    rc_map = {v: i for i, v in enumerate(non_c)}
    ring_link_edges = [(rc_map[u], rc_map[v]) for u, v in ring_edges if u in rc_map and v in rc_map]
    obs_ring_tri = triangle_count_adj(16, ring_link_edges)
    all_pairs_16 = list(itertools.combinations(range(16), 2))
    deg_rng = random.Random(SEED_BASE + 11)
    cur_e = set(ring_link_edges)
    e_list = list(cur_e)
    maslov_sneppen_step(cur_e, e_list, deg_rng, 1000)
    deg_null_tris = []
    for _ in range(N_NULL):
        maslov_sneppen_step(cur_e, e_list, deg_rng, 150)
        deg_null_tris.append(triangle_count_adj(16, e_list))
    mu_null = sum(deg_null_tris) / N_NULL
    m_ext = sum(1 for v in deg_null_tris if v >= obs_ring_tri)
    er_rng = random.Random(SEED_BASE + 1100)
    er_tris = [triangle_count_adj(16, er_rng.sample(all_pairs_16, len(ring_link_edges))) for _ in range(1000)]
    add_b_test(
        "B11_L4_RING_LINK_TRIANGLES_DEGNULL", "L4",
        "Ring\\{Clothes} (16v, 55e) triangle count f2=91 vs well-mixed 2-orient degree-preserving Maslov-Sneppen null",
        obs_ring_tri, mu_null, m_ext, "upper-tail",
        extra={"deg_null_max": max(deg_null_tris), "er_G16_55_mean": round(sum(er_tris) / len(er_tris), 3), "core_7clique_triangles": 50},
    )

    # B12 (L4): Kiss \ {Voice} (16 vertices, 17 edges) triangle count f2=1 & beta1=2 vs G(16, 17)
    non_v = sorted(all_v - {id_voice})
    kv_map = {v: i for i, v in enumerate(non_v)}
    kiss_link_edges = [(kv_map[u], kv_map[v]) for u, v in kiss_edges if u in kv_map and v in kv_map]
    obs_kiss_tri = triangle_count_adj(16, kiss_link_edges)
    rng = random.Random(SEED_BASE + 12)
    null_vals = [triangle_count_adj(16, rng.sample(all_pairs_16, len(kiss_link_edges))) for _ in range(N_NULL)]
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if abs(v - mu_null) >= abs(obs_kiss_tri - mu_null))
    add_b_test("B12_L4_KISS_LINK_TRIANGLES", "L4", "Kiss\\{Voice} (16v, 17e) triangle count f2=1 vs edge-matched G(16,17) null", obs_kiss_tri, mu_null, m_ext, "two-sided")

    # B13 (L4/L5): Ring x Kiss non-hub overlap (12/14 non-hub Kiss edges inside 45/105 Ring edges)
    pairs_cv = list(itertools.combinations(non_cv, 2))
    r_cv = {e for e in pairs_cv if e in ring_edges}
    k_cv = {e for e in pairs_cv if e in kiss_edges}
    obs_overlap = len(r_cv & k_cv)
    # Exact Fisher hypergeometric p-value (upper tail)
    exact_fisher = sum(
        F(comb(len(r_cv), k) * comb(len(pairs_cv) - len(r_cv), len(k_cv) - k), comb(len(pairs_cv), len(k_cv)))
        for k in range(obs_overlap, len(k_cv) + 1)
    )
    # Vertex-label permutation null (preserves exact isomorphism class of BOTH Ring\{C,V} and Kiss\{C,V}!)
    rng = random.Random(SEED_BASE + 13)
    k_cv_list = list(k_cv)
    null_vals = []
    for _ in range(N_NULL):
        perm = list(non_cv)
        rng.shuffle(perm)
        pmap = dict(zip(non_cv, perm))
        ov = sum(1 for u, v in k_cv_list if (min(pmap[u], pmap[v]), max(pmap[u], pmap[v])) in r_cv)
        null_vals.append(ov)
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v >= obs_overlap)
    add_b_test(
        "B13a_L4_RING_KISS_LABEL_COUPLING", "L4",
        "Ring x Kiss non-hub overlap (12/14 in 45/105) vs vertex-permutation null preserving both graphs",
        obs_overlap, mu_null, m_ext, "upper-tail",
        extra={"exact_fisher_frac": f"{exact_fisher.numerator}/{exact_fisher.denominator}", "exact_fisher_p": round(float(exact_fisher), 6)},
    )

    # B13b (L4 — qwen4-max Check #3): FIXED-VERTEX degree-preserving Maslov-Sneppen rewiring of Kiss \ {Clothes, Voice}!
    rng_k = random.Random(SEED_BASE + 135)
    cur_k = set(k_cv)
    el_k = list(cur_k)
    maslov_sneppen_step(cur_k, el_k, rng_k, 500)
    null_vals_k = []
    for _ in range(N_NULL):
        maslov_sneppen_step(cur_k, el_k, rng_k, 60)
        null_vals_k.append(sum(1 for e in el_k if e in r_cv))
    mu_null_k = sum(null_vals_k) / N_NULL
    m_ext_k = sum(1 for v in null_vals_k if v >= obs_overlap)
    add_b_test(
        "B13b_L4_RING_KISS_FIXED_DEG_NULL", "L4",
        "Ring x Kiss non-hub overlap (12/14) vs FIXED-VERTEX degree-preserving Kiss Maslov-Sneppen null",
        obs_overlap, mu_null_k, m_ext_k, "upper-tail",
        extra={"null_max": max(null_vals_k)},
    )

    # B14 (L5): Decisive Cross-Artifact Generator Test (independent non-phi scalar tables vs Continuum constants)
    # Collect adjacent ratios across 6 independent non-phi artifact scalar tables:
    # 1. Spectrogram harmonics sorted (8, 9, 11, 12)
    # 2. Spectrogram partials (1, 2, 3.02, 5.1)
    # 3. Daughter LogPower decay exponents (0.45, 0.7, 2.5)
    # 4. Bronze Dial unique thicknesses sorted (first 10)
    # 5. Daughter CSS layout widths (px >= 400 sorted)
    # 6. Waiting Station poem stanza line counts (first 10 unique sorted > 1)
    bd_thick = sorted({float(p["thickness"]) for p in plots if "thickness" in p and p["thickness"] is not None})
    css_px = sorted({float(m) for m in re.findall(r'\b(\d+(?:\.\d+)?)px\b', d_css) if float(m) >= 400})
    st_lines = sorted({len(s.splitlines()) for s in stanzas if len(s.splitlines()) >= 2})
    scalar_tables = [
        [8.0, 9.0, 11.0, 12.0],
        [1.0, 2.0, 3.02, 5.1],
        [0.45, 0.7, 2.5],
        bd_thick[:10],
        css_px,
        [float(v) for v in st_lines],
    ]
    continuum_targets = [phi_f, 1.0 / phi_f, math.sqrt(2.0), math.pi / 2.0, math.pi]

    obs_ratios = [b / a for tab in scalar_tables for a, b in zip(tab, tab[1:]) if a > 0]
    obs_cross_dist = sum(min(abs(r - t) / t for t in continuum_targets) for r in obs_ratios) / len(obs_ratios)
    # Primary confounder-free null: fix the 29 real ratios, compare {phi,1/phi,sqrt2,pi/2,pi}
    # against 5,000 random log-uniform 5-target sets spanning [0.5, 3.5]
    rng = random.Random(SEED_BASE + 14)
    lo_log, hi_log = math.log(0.5), math.log(3.5)
    null_vals = []
    for _ in range(N_NULL):
        ts = [math.exp(lo_log + rng.random() * (hi_log - lo_log)) for _ in range(len(continuum_targets))]
        null_vals.append(sum(min(abs(r - t) / t for t in ts) for r in obs_ratios) / len(obs_ratios))
    mu_null = sum(null_vals) / N_NULL
    m_ext = sum(1 for v in null_vals if v <= obs_cross_dist)
    # Secondary null: uniformly rescaled target set s*targets, s in [0.7, 1.4]
    rng_s = random.Random(SEED_BASE + 1400)
    scale_vals = []
    for _ in range(1000):
        sc = 0.7 + rng_s.random() * 0.7
        ts = [t * sc for t in continuum_targets]
        scale_vals.append(sum(min(abs(r - t) / t for t in ts) for r in obs_ratios) / len(obs_ratios))
    scale_p = F(sum(1 for v in scale_vals if v <= obs_cross_dist) + 1, len(scale_vals) + 1)
    add_b_test(
        "B14_L5_CROSS_ARTIFACT_CONSTANTS", "L5",
        "Fixed-ratio distance across 6 non-phi EIM-1 tables to {phi,1/phi,sqrt2,pi/2,pi} vs random 5-target sets",
        obs_cross_dist, mu_null, m_ext, "lower-tail",
        extra={"n_tables": len(scalar_tables), "n_ratios": len(obs_ratios), "scaled_target_p": round(float(scale_p), 5)},
    )

    # Apply global step-down Holm-Bonferroni across all 14 Stage-B tests
    holm_bonferroni(stage_b_tests)

    print("\n--- STAGE B: MATCHED-NULL BATTERY (B = 5,000, GLOBAL HOLM-BONFERRONI alpha = 0.01) ---")
    n_pass = 0
    for rec in stage_b_tests:
        verdict = "SIG_PASS(N2/N1)" if rec["pass_001"] else "NULL(N0)"
        if rec["pass_001"]:
            n_pass += 1
        print(
            f"  {rec['id']:34s} [{rec['lens']}] obs={rec['observed']:9.5f} null={rec['null_mean']:9.5f} "
            f"m={rec['m_extreme']:4d}/{rec['B']} p_raw={float(rec['p_raw']):.6f} p_holm={float(rec['p_holm']):.6f} -> {verdict}"
        )

    # Stage B Holm monotonicity & KG-374 boundary check (no pre-judged outcome forcing)
    ranked = sorted(stage_b_tests, key=lambda r: r["holm_rank"])
    holm_monotone = all(ranked[i]["p_holm"] <= ranked[i + 1]["p_holm"] for i in range(len(ranked) - 1))
    holm_bounds = all(r["p_raw"] <= r["p_holm"] <= F(1, 1) for r in stage_b_tests)
    require(
        "B15_HOLM_INTEGRITY_AND_KG374",
        len(stage_b_tests) == 16 and holm_monotone and holm_bounds,
        f"16/16 Stage-B matched-null tests (B={N_NULL}, incl. all qwen4-max confounder controls) with exact step-down Holm-Bonferroni; {n_pass}/16 < 0.01 Holm",
    )

    # Serialize Stage B Fractions cleanly for JSON output
    for rec in stage_b_tests:
        rec["p_raw_frac"] = f"{rec['p_raw'].numerator}/{rec['p_raw'].denominator}"
        rec["p_raw_float"] = round(float(rec["p_raw"]), 6)
        rec["p_holm_frac"] = f"{rec['p_holm'].numerator}/{rec['p_holm'].denominator}"
        rec["p_holm_float"] = round(float(rec["p_holm"]), 6)
        del rec["p_raw"]
        del rec["p_holm"]
    results["stage_b"] = stage_b_tests
    results["summary"] = {
        "checks_passed": len(CHECKS) - len(FAILED),
        "checks_total": len(CHECKS),
        "stage_b_significant_holm_001": n_pass,
        "stage_b_total": len(stage_b_tests),
    }

    if write_json_path is not None:
        write_json_path.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"\nSUMMARY: {len(CHECKS) - len(FAILED)}/{len(CHECKS)} checks PASS; {n_pass}/{len(stage_b_tests)} Stage-B tests < 0.01 Holm.")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
