#!/usr/bin/env python3
"""Exact exterior census for Mechanism A on the Buckmaster quarter-square.

Reads the read-only navier-stokes mirror. Does not write into that tree.
Accounting is integer and rational. No bare assert (R4 -O safe).
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path


MIRROR = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "buckmaster_thread_lpi491/repos/navier-stokes"
)
LEAN = MIRROR / "lean"
NSORBIT = MIRROR / "certificate" / "nsorbit"

H0 = 40960
R_SUPPORT = 165
L_STAR = 78
LMAX = 15
N_BLOCKS = L_STAR + 1
C_BUDGET = Fraction(3, 50)
PORT_FILES_EXPECTED = 75799
HOLD_FILES_EXPECTED = 1334
CERTIFIED_CELLS_PUBLISHED = 2548
ENTRY_BYTES = 16


def check(cond, msg):
    if not cond:
        raise SystemExit("CHECK_FAIL: " + msg)


def lines_of(path):
    return path.read_text(encoding="utf-8").splitlines()


def require_line(path, lineno, needle):
    file_lines = lines_of(path)
    check(1 <= lineno <= len(file_lines), "%s has no line %s" % (path, lineno))
    text = file_lines[lineno - 1]
    check(needle in text, "%s:%s lacks %r (got %r)" % (path.name, lineno, needle, text))
    return text


def tail_level(levels, v):
    """TailEnclosures.level: count of levels strictly below v (tail.py:64-65)."""
    return sum(1 for level in levels if v > level)


def mode_level(levels, v):
    """ModeWeights.level: count of levels strictly below abs(v) (mode_weights.py:26-27)."""
    return sum(1 for level in levels if abs(v) > level)


def diamond_size(level):
    """Beat diamond D_level = {(n, l) : |l| <= level and |l - n| <= level}."""
    width = 2 * level + 1
    return width * width


def triangular(n):
    return n * (n + 1) // 2


# H_norm is a stated normalization, not a mesh measurement. Omega1, theta1, s_lo,
# W^r, nu, and a_frame are data-dependent and are not literals in the mirror.
# tail.py:198 sets Omega_N = N * Omega1. tail.py:202-203 with grad_eps = 0 is
#   c1 - c2 = s_lo * lambda * Omega - lambda^2 * F^2 / (4 * theta).
# The optimal skew weight is lambda_* = 2 * theta * s_lo * Omega / F^2, with gain
#   G = theta * s_lo^2 * Omega^2 / F^2.
# class_certificates.py:85-86: N = 2*v and N >= 2*(L+1), so a piece whose first
# level is l0 has Omega >= 2*(l0+1)*Omega1. Under H_norm, Omega = 2*k, k = l0+1,
# F = |y|/2, and G = 16*k^2/|y|^2. G >= c = 3/50 iff 800*k^2 >= 3*|y|^2.
# tail.py:206 subtracts c3, inner, and c4 as well. Those three terms are mesh
# data, so this inequality is only the c1-c2 floor. It is not the certified gate.
H_NORM = "Omega1=1,theta=1,s_lo=1,grad_lambda=0,W=0,nu=0,F=|y|/2"
H_NORM_SCOPE = "c1_minus_c2"
BAND_EDGES = tuple([R_SUPPORT * (1 << k) for k in range(8)] + [H0])


def minimal_transport_k(radius_sq_num, scale_sq):
    """Smallest integer k >= 1 with 800 * k^2 * scale_sq >= 3 * radius_sq_num.

    radius_sq_num / scale_sq is |y|^2. scale_sq is 2^{2*level}.
    """
    check(radius_sq_num > 0, "radius_sq")
    check(scale_sq > 0, "scale_sq")
    lo = 1
    hi = 1
    while 800 * hi * hi * scale_sq < 3 * radius_sq_num:
        hi *= 2
        check(hi <= (1 << 20), "transport k overflow")
    while lo < hi:
        mid = (lo + hi) // 2
        if 800 * mid * mid * scale_sq >= 3 * radius_sq_num:
            hi = mid
        else:
            lo = mid + 1
    check(800 * lo * lo * scale_sq >= 3 * radius_sq_num, "k below the gate")
    if lo > 1:
        check(800 * (lo - 1) * (lo - 1) * scale_sq < 3 * radius_sq_num, "k not minimal")
    return lo


def l0_from_radius_sq(radius_sq_num, scale_sq):
    k = minimal_transport_k(radius_sq_num, scale_sq)
    return k - 1, k


def surplus_fraction(radius_sq_num, scale_sq, k):
    """G - c = (800 k^2 scale_sq - 3 radius_sq) / (50 * radius_sq)."""
    num = 800 * k * k * scale_sq - 3 * radius_sq_num
    den = 50 * radius_sq_num
    check(num >= 0, "negative surplus")
    value = Fraction(num, den)
    alt = Fraction(16 * k * k * scale_sq, radius_sq_num) - C_BUDGET
    check(value == alt, "surplus identity")
    return value


def band_rows():
    """Seven dyadic bands (165, 21120] plus the outer band of ratio 64/33."""
    check(BAND_EDGES[0] == R_SUPPORT, "band origin")
    check(BAND_EDGES[7] == 21120, "seventh dyadic edge")
    check(BAND_EDGES[7] == R_SUPPORT * 128, "165 * 2^7")
    check(BAND_EDGES[8] == H0, "outer cap")
    check(Fraction(H0, BAND_EDGES[7]) == Fraction(64, 33), "outer ratio 64/33")
    rows = []
    previous = -1
    for index in range(8):
        lo = BAND_EDGES[index]
        hi = BAND_EDGES[index + 1]
        l0_lo, _k_lo = l0_from_radius_sq(lo * lo, 1)
        l0_hi, k_hi = l0_from_radius_sq(hi * hi, 1)
        check(l0_hi >= l0_lo >= previous, "band floor fell")
        previous = l0_hi
        if l0_hi < L_STAR:
            status = "below_Lstar"
        elif l0_hi == L_STAR:
            status = "floor_meets_Lstar"
        else:
            status = "transport_exceeds_Lstar"
        rows.append({
            "lo": lo,
            "hi": hi,
            "l0_necessary": l0_lo,
            "l0_sufficient": l0_hi,
            "k_sufficient": k_hi,
            "surplus": surplus_fraction(hi * hi, 1, k_hi),
            "status": status,
        })
    return rows


def modes_above(top):
    """Modes of D_78 whose frequency index |l| is strictly above top.

    For each such l, n runs through 2*78+1 values. This is the activity test
    (zone versus TailEnclosures.level), which does not see the beat partner n.
    """
    if top >= L_STAR:
        return 0
    return 2 * (L_STAR - top) * (2 * L_STAR + 1)


def young_cross(force_sq, lam, omega):
    """Paper penalty (lambda / Omega) * |b|^2. omega must be positive."""
    check(omega > 0, "young omega")
    return force_sq * lam / omega


def square_kind(level, i, j):
    """Classify the closed dyadic square against |y| = 165.

    Corners are (i, j) * H0 / 2^level in the (r, y_3) quarter-square.
    |y|^2 = r^2 + y_3^2. Strict exterior means every point has |y| > 165,
    which is the closest corner. Interior means every point has |y| <= 165,
    which is the farthest corner. The boundary |y| = 165 stays out of the
    strict exterior.
    """
    scale = 1 << level
    close = (i * H0) * (i * H0) + (j * H0) * (j * H0)
    far = ((i + 1) * H0) * ((i + 1) * H0) + ((j + 1) * H0) * ((j + 1) * H0)
    bound = R_SUPPORT * R_SUPPORT * scale * scale
    if far <= bound:
        return "interior"
    if close > bound:
        return "exterior"
    return "straddle"


def radius_sq_scaled(level, i, j, which):
    """Return |corner|^2 * 2^{2 level}. which is close or far."""
    scale_i = i if which == "close" else i + 1
    scale_j = j if which == "close" else j + 1
    return (scale_i * H0) * (scale_i * H0) + (scale_j * H0) * (scale_j * H0)


# Corner tags of the closed square [i, i+1] x [j, j+1]. sw is closest to the origin.
CORNER_STEPS = (("sw", 0, 0), ("se", 1, 0), ("nw", 0, 1), ("ne", 1, 1))


def corner_on_circle(level, a, b):
    """Grid index (a, b) at this level lies on |y| = 165 exactly."""
    scale = 1 << level
    dist = (a * H0) * (a * H0) + (b * H0) * (b * H0)
    return dist == R_SUPPORT * R_SUPPORT * scale * scale


def circle_touches(leaves):
    """Every leaf corner that lands on |y| = 165.

    The uniform dyadic grid of [0, 40960]^2 does hit the circle. The certified
    2,548-cell mesh is a different complex: LIMITS.md says none of those corners
    lie on the radius. A touch is not strict exterior.
    """
    found = []
    for level, i, j, kind in leaves:
        for name, di, dj in CORNER_STEPS:
            a = i + di
            b = j + dj
            if corner_on_circle(level, a, b):
                found.append((level, i, j, kind, name, a, b))
    found.sort()
    return found


def axis_circle_index(level):
    """Unique nonnegative solution of a^2 + b^2 = (33 * 2^{level-13})^2 on the axes.

    165 * 2^13 = 33 * 40960, so (165, 0) is the level-13 grid point (33, 0).
    """
    check(level >= 13, "no dyadic point of |y| = 165 below level 13")
    return 33 * (1 << (level - 13))


def octave_of_scaled(dist_sq_times_scale_sq, scale):
    """Eight dyadic octaves of radius past 165. The last octave is unbounded above."""
    for k in range(7):
        lo = (R_SUPPORT * (1 << k)) ** 2 * scale * scale
        hi = (R_SUPPORT * (1 << (k + 1))) ** 2 * scale * scale
        if lo < dist_sq_times_scale_sq <= hi:
            return k
    return 7


def separating_leaves(max_level=LMAX):
    """Minimal quadtree whose leaves are pure interior, pure exterior, or max-level straddle."""
    leaves = []

    def walk(level, i, j):
        kind = square_kind(level, i, j)
        if kind != "straddle" or level == max_level:
            leaves.append((level, i, j, kind))
            return
        for a in (0, 1):
            for b in (0, 1):
                walk(level + 1, 2 * i + a, 2 * j + b)

    walk(0, 0, 0)
    leaves.sort()
    return leaves


def uniform_atomic_counts(level):
    """Count the uniform 2^level grid by exact integer tests. Loops only the disk index box."""
    n_side = 1 << level
    scale = n_side
    bound = R_SUPPORT * R_SUPPORT * scale * scale
    h0 = H0
    radial = 0
    while radial * radial * h0 * h0 <= bound:
        radial += 1
    radial += 2
    cap = min(n_side, radial)
    interior = 0
    straddle = 0
    for i in range(cap):
        i_close = (i * h0) * (i * h0)
        i_far = ((i + 1) * h0) * ((i + 1) * h0)
        for j in range(cap):
            close = i_close + (j * h0) * (j * h0)
            far = i_far + ((j + 1) * h0) * ((j + 1) * h0)
            if far <= bound:
                interior += 1
            elif close > bound:
                pass
            else:
                straddle += 1
    total = n_side * n_side
    exterior = total - interior - straddle
    return {"interior": interior, "straddle": straddle, "exterior": exterior, "total": total}


def leaf_area(level):
    return Fraction(H0, 1 << level) ** 2


def streaming_peak(weights, parent):
    """P(T) = max_v (W(v) + sum of W on proper ancestors). parent[v] is None at the root."""

    def ancestor_sum(index):
        total = 0
        cursor = parent[index]
        seen = 0
        while cursor is not None:
            total += weights[cursor]
            cursor = parent[cursor]
            seen += 1
            check(seen <= len(weights), "parent cycle")
        return total

    check(len(weights) > 0, "empty tree")
    return max(weights[index] + ancestor_sum(index) for index in range(len(weights)))


def path_tree(weights_root_first):
    weights = list(weights_root_first)
    parent = [None]
    for index in range(1, len(weights)):
        parent.append(index - 1)
    return weights, parent


def fork_tree(root_weight, leaf_weights):
    weights = [root_weight] + list(leaf_weights)
    parent = [None] + [0] * len(leaf_weights)
    return weights, parent


def load_source_locks():
    functions = NSORBIT / "weights" / "functions.py"
    tail = NSORBIT / "weights" / "tail.py"
    charge = NSORBIT / "plane" / "admissible_charge.py"
    mode_weights = NSORBIT / "cells" / "mode_weights.py"
    classes = NSORBIT / "weights" / "class_certificates.py"
    side = NSORBIT / "checks" / "side_conditions.py"
    clauses = NSORBIT / "checks" / "clauses.py"
    final_py = NSORBIT / "final.py"
    read_py = NSORBIT / "data" / "read.py"
    mesh = NSORBIT / "cells" / "mesh.py"
    cell_layer = LEAN / "CellLayerChallenge.lean"
    certificate = LEAN / "CertificateChallenge.lean"
    require_line(functions, 72, "J = len(levels)")
    require_line(functions, 73, 'require(J == 1, "there is not exactly one tail level")')
    require_line(functions, 75, "the levels are not increasing integers >= 0, one per piece")
    require_line(tail, 65, "return sum(v > L for L in self.levels)")
    require_line(tail, 110, "abs(l) <= levels[0] and abs(l - n) <= levels[0]")
    require_line(tail, 198, 'Omega_N = cls["N"] * Omega1')
    require_line(tail, 200, "inner = s_eps * (a_up + .5 * (1 + t0) * omega_sup + .5 * t1c * enc.area(gradW_back)")
    require_line(tail, 202, "c1 = s_lo * eps_lo * Omega_N")
    require_line(tail, 203, "c2 = (eps_up * frame[side] + s_up ** 2 * grad_eps / L0) ** 2 / (4 * theta1)")
    require_line(tail, 204, "c3 = s_eps ** 2 * W_partial * s_up * enc.velocity(W_back) / (4 * th2)")
    require_line(tail, 205, "c4 = .5 * eps_up * ell * gradomega_sup")
    require_line(tail, 206, "A_flat = A_flat + c1 - c2 - c3 - inner - c4")
    require_line(tail, 283, "(zone >= 1) & (zone <= len(levels))")
    require_line(tail, 284, 'np.asarray(table["top_block"]) == np.array(levels)[np.asarray(table["zone"]) - 1]')
    require_line(tail, 410, "active = cc.zone > a")
    require_line(charge, 55, "require(len(levels) == 1 and bool(np.all(np.asarray(cc.zone) == 1))")
    require_line(charge, 56, 'np.asarray(cc.table.top_block) == levels[0]')
    require_line(charge, 57, '"one level: every cell resolves exactly the blocks |l| <= l_*"')
    require_line(mode_weights, 27, "return sum(abs(v) > lev for lev in self.levels)")
    require_line(classes, 85, "N = 2 * v")
    require_line(classes, 86, "N >= 2 * (L + 1)")
    require_line(final_py, 245, 'fields["largest_force_mode"] <= weights["first_tail_level"]')
    require_line(side, 673, "as_number(H0) == 40960")
    require_line(side, 674, "Fraction(40960)")
    require_line(clauses, 22, '"c": Fraction(3, 50)')
    require_line(read_py, 59, "PORT_FILES = 75799")
    require_line(read_py, 60, "HOLD_FILES = 1334")
    require_line(mesh, 27, "def __init__(self, root_size, max_level, refine, q):")
    require_line(cell_layer, 5200, "coercivity_eq : D.coercivity = 3 / 50")
    require_line(certificate, 219, "theorem certificate_orbit")
    require_line(certificate, 220, "sorry")
    certificate_lines = lines_of(certificate)
    check(certificate_lines[220] == "", "CertificateChallenge.lean:221 is not blank")
    require_line(certificate, 222, "end Breakdown")
    require_line(LEAN / "ExtendedCertificateChallenge.lean", 269, "end Breakdown")
    require_line(LEAN / "FractionalCertificateChallenge.lean", 339, "end SteadyCert")
    require_line(LEAN / "FractionalCertificateChallenge.lean", 341, "end Breakdown")
    limits = MIRROR.parent.parent / "repos" / "navier-stokes-certificate-audit" / "LIMITS.md"
    check(limits.is_file(), "LIMITS.md missing at %s" % limits)
    limits_text = limits.read_text(encoding="utf-8")
    check("held as 165 exactly" in limits_text, "LIMITS.md does not hold radius 165")
    check("the nearest is 0.0758 away" in limits_text, "LIMITS.md does not record gap 0.0758")
    check("2,548" in limits_text, "LIMITS.md does not record 2,548 cells")
    return {"limits": str(limits)}


CHALLENGE_DECL = {
    "Breakdown.isExtendedCertificate_withUnitWeight": ("ExtendedCertificateChallenge.lean", 257),
    "Breakdown.isExtendedCertificate_atProfile": ("ExtendedCertificateChallenge.lean", 261),
    "Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm": ("ExtendedCoerciveChallenge.lean", 210),
    "Breakdown.CoerciveWeak.vortGradMap_secondDerivField": ("ExtendedCoerciveChallenge.lean", 229),
    "Breakdown.CoerciveWeak.pieceMultiplierDensityWeak": ("ExtendedCoerciveChallenge.lean", 367),
}

SOLUTION_ONLY = {
    "Breakdown.certificate_breakdown_on_space": 295,
    "Breakdown.extended_certificate_breakdown_on_space": 298,
    "Breakdown.fractional_certificate_breakdown": 301,
}

SOLUTION_LINE = {
    "Breakdown.isExtendedCertificate_withUnitWeight": 217,
    "Breakdown.isExtendedCertificate_atProfile": 221,
    "Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm": 241,
    "Breakdown.CoerciveWeak.vortGradMap_secondDerivField": 246,
    "Breakdown.CoerciveWeak.pieceMultiplierDensityWeak": 251,
    "Breakdown.certificate_breakdown_on_space": 295,
    "Breakdown.extended_certificate_breakdown_on_space": 298,
    "Breakdown.fractional_certificate_breakdown": 301,
}

CELL_LAYER_LINES = {
    "CellLayerChallenge.lean": (7048, 7069, 7075),
    "CellLayerTheorems.lean": (12, 18, 24),
    "Solution.lean": (338, 344, 350),
}


PRINT_AXIOM_NEEDLE = {
    "Breakdown.isExtendedCertificate_withUnitWeight": "theorem isExtendedCertificate_withUnitWeight",
    "Breakdown.isExtendedCertificate_atProfile": "theorem isExtendedCertificate_atProfile",
    "Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm": "theorem IsWeakSecondDerivState.secondDeriv_symm",
    "Breakdown.CoerciveWeak.vortGradMap_secondDerivField": "theorem vortGradMap_secondDerivField",
    "Breakdown.CoerciveWeak.pieceMultiplierDensityWeak": "theorem pieceMultiplierDensityWeak",
    "Breakdown.certificate_breakdown_on_space": "theorem certificate_breakdown_on_space",
    "Breakdown.extended_certificate_breakdown_on_space": "theorem extended_certificate_breakdown_on_space",
    "Breakdown.fractional_certificate_breakdown": "theorem fractional_certificate_breakdown",
}


def parse_print_axioms():
    path = LEAN / "scripts" / "PrintAxioms.lean"
    names = []
    for line in lines_of(path):
        stripped = line.strip()
        if stripped.startswith("#print axioms "):
            names.append(stripped[len("#print axioms "):])
    check(len(names) == len(set(names)), "duplicate PrintAxioms name")
    check(len(names) == 27, "PrintAxioms count %s" % len(names))
    return names


def parse_comparators():
    covered = []
    by_file = {}
    for path in sorted(LEAN.glob("comparator*.json")):
        payload = json.loads(path.read_text(encoding="utf-8"))
        theorem_names = payload["theorem_names"]
        check(isinstance(theorem_names, list), path.name)
        by_file[path.name] = {
            "challenge_module": payload["challenge_module"],
            "solution_module": payload["solution_module"],
            "theorem_names": list(theorem_names),
        }
        covered.extend(theorem_names)
    check(len(covered) == len(set(covered)), "comparator name overlap")
    return by_file, covered


def declaration_sites(needle):
    hits = []
    candidates = sorted(LEAN.glob("*.lean")) + sorted((LEAN / "scripts").glob("*.lean"))
    for path in candidates:
        for lineno, line in enumerate(lines_of(path), 1):
            stripped = line.strip()
            if stripped.startswith(needle):
                hits.append((path.name, lineno, stripped))
    return hits


def theorem_header(path, needle):
    file_lines = lines_of(path)
    start = None
    for index, line in enumerate(file_lines):
        if line.strip().startswith(needle):
            start = index
            break
    check(start is not None, "no header %s in %s" % (needle, path.name))
    chunk = []
    for line in file_lines[start:]:
        chunk.append(line.strip())
        if ":=" in line:
            break
    text = " ".join(chunk)
    head, _, _rest = text.partition(":=")
    return " ".join(head.split())


def cell_layer_facts():
    challenge = LEAN / "CellLayerChallenge.lean"
    theorems = LEAN / "CellLayerTheorems.lean"
    solution = LEAN / "Solution.lean"
    challenge_lines = lines_of(challenge)
    theorem_lines = lines_of(theorems)
    needles = [
        "theorem breakdownOnSpace_of_cell_system_condition",
        "theorem breakdownOnTorus_of_cell_system_condition",
        "theorem breakdownOnSpaceAndTorus_of_cell_system_condition",
    ]
    headers = {}
    for needle in needles:
        headers[needle] = {
            "CellLayerChallenge": theorem_header(challenge, needle),
            "CellLayerTheorems": theorem_header(theorems, needle),
            "Solution": theorem_header(solution, needle),
        }
        check(
            headers[needle]["CellLayerChallenge"] == headers[needle]["CellLayerTheorems"],
            "header drift challenge vs theorems for %s" % needle,
        )
        check(
            headers[needle]["CellLayerChallenge"] == headers[needle]["Solution"],
            "header drift challenge vs solution for %s" % needle,
        )
    sorry_challenge = sum(1 for line in challenge_lines if line.strip() == "sorry")
    sorry_theorems = sum(1 for line in theorem_lines if line.strip() == "sorry")
    import_line = theorem_lines[0].strip()
    check(import_line == "import Breakdown.CertCell.StatementDefs", import_line)
    return {
        "challenge_lines": len(challenge_lines),
        "theorems_lines": len(theorem_lines),
        "sorry_challenge": sorry_challenge,
        "sorry_theorems": sorry_theorems,
        "headers_agree": True,
    }


def wiring_audit():
    print_names = parse_print_axioms()
    by_file, covered = parse_comparators()
    missing = [name for name in print_names if name not in set(covered)]
    check(len(covered) == 19, "covered %s" % len(covered))
    check(len(missing) == 8, "missing %s" % len(missing))
    check(set(missing) == set(PRINT_AXIOM_NEEDLE), "missing set drifted: %s" % missing)
    cell = by_file["comparator-cell-layer.json"]
    check(cell["challenge_module"] == "CellLayerTheorems", cell["challenge_module"])
    check(cell["solution_module"] == "Solution", cell["solution_module"])
    sites = {}
    for full_name, needle in PRINT_AXIOM_NEEDLE.items():
        hits = declaration_sites(needle)
        check(hits, "no declaration for %s" % full_name)
        sites[full_name] = [{"file": hit[0], "line": hit[1]} for hit in hits]
        solution_hits = [hit for hit in hits if hit[0] == "Solution.lean"]
        check(len(solution_hits) == 1, "Solution declarations of %s: %s" % (full_name, solution_hits))
        check(solution_hits[0][1] == SOLUTION_LINE[full_name], "Solution line drift %s" % full_name)
        if full_name in CHALLENGE_DECL:
            filename, lineno = CHALLENGE_DECL[full_name]
            challenge_hits = [hit for hit in hits if hit[0] == filename and hit[1] == lineno]
            check(challenge_hits, "challenge site drift %s" % full_name)
            challenge_header = theorem_header(LEAN / filename, PRINT_AXIOM_NEEDLE[full_name])
            solution_header = theorem_header(LEAN / "Solution.lean", PRINT_AXIOM_NEEDLE[full_name])
            check(
                challenge_header == solution_header,
                "header mismatch %s: %s || %s" % (full_name, challenge_header, solution_header),
            )
        else:
            check(full_name in SOLUTION_ONLY, "unclassified missing name %s" % full_name)
            check(len(hits) == 1, "solution-only name also declared at %s" % hits)
            check(SOLUTION_ONLY[full_name] == solution_hits[0][1], "solution-only line %s" % full_name)
    for filename, lines in CELL_LAYER_LINES.items():
        needles = (
            "theorem breakdownOnSpace_of_cell_system_condition",
            "theorem breakdownOnTorus_of_cell_system_condition",
            "theorem breakdownOnSpaceAndTorus_of_cell_system_condition",
        )
        for lineno, needle in zip(lines, needles):
            require_line(LEAN / filename, lineno, needle)
    require_line(LEAN / "comparator-cell-layer.json", 2, '"challenge_module": "CellLayerTheorems"')
    layer = cell_layer_facts()
    return {
        "print_names": print_names,
        "by_file": by_file,
        "covered": covered,
        "missing": missing,
        "sites": sites,
        "layer": layer,
    }


def geometry_census():
    leaves = separating_leaves(LMAX)
    counts = {"interior": 0, "straddle": 0, "exterior": 0}
    areas = {"interior": Fraction(0), "straddle": Fraction(0), "exterior": Fraction(0)}
    octave_leaves = [0] * 8
    octave_span = 0
    close_on_circle = 0
    far_on_circle = 0
    for level, i, j, kind in leaves:
        counts[kind] += 1
        areas[kind] += leaf_area(level)
        scale = 1 << level
        close = radius_sq_scaled(level, i, j, "close")
        far = radius_sq_scaled(level, i, j, "far")
        bound = R_SUPPORT * R_SUPPORT * scale * scale
        check(far > close, "degenerate square")
        if close == bound:
            close_on_circle += 1
            check(kind == "straddle", "closest corner on |y| = 165 is not strict exterior")
        if far == bound:
            far_on_circle += 1
            check(kind == "interior", "farthest corner on |y| = 165 is closed interior")
        if kind == "exterior":
            check(close > bound, "exterior leaf meets |y| <= 165")
            near = octave_of_scaled(close, scale)
            far_oct = octave_of_scaled(far, scale)
            octave_leaves[near] += 1
            if far_oct != near:
                octave_span += 1
    touches = circle_touches(leaves)
    axis = axis_circle_index(LMAX)
    expected_touches = (
        (LMAX, 0, axis - 1, "straddle", "nw", 0, axis),
        (LMAX, 0, axis, "straddle", "sw", 0, axis),
        (LMAX, axis - 1, 0, "straddle", "se", axis, 0),
        (LMAX, axis, 0, "straddle", "sw", axis, 0),
    )
    check(tuple(touches) == expected_touches, "circle touches %s" % (touches,))
    check(close_on_circle == 2, "close-on-circle leaves %s" % close_on_circle)
    check(far_on_circle == 0, "far-on-circle leaves %s" % far_on_circle)
    check(all(item[3] == "straddle" for item in touches), "a circle touch was deactivated")
    scale = 1 << LMAX
    check(axis * H0 == R_SUPPORT * scale, "level-15 corner is not 165")
    check(axis_circle_index(13) * H0 == R_SUPPORT * (1 << 13), "level-13 corner is not 165")
    total_area = sum(areas.values(), Fraction(0))
    check(total_area == H0 * H0, "leaf areas sum to %s" % total_area)
    check(sum(counts.values()) == len(leaves), "count mismatch")
    atomic = uniform_atomic_counts(LMAX)
    check(atomic["total"] == (1 << LMAX) * (1 << LMAX), "atomic total")
    check(atomic["exterior"] + atomic["interior"] + atomic["straddle"] == atomic["total"], "atomic split")
    check(atomic["straddle"] == counts["straddle"], "straddle leaves are not the level-15 atoms")
    side_min = Fraction(H0, 1 << LMAX)
    side_max_paper = Fraction(H0, 4)
    check(side_min == Fraction(5, 4), "min side %s" % side_min)
    check(side_max_paper == 10240, "level-2 side %s" % side_max_paper)
    return {
        "leaves": leaves,
        "counts": counts,
        "areas": areas,
        "octave_leaves": octave_leaves,
        "octave_span": octave_span,
        "on_circle": close_on_circle + far_on_circle,
        "circle_touches": touches,
        "atomic": atomic,
        "n_leaves": len(leaves),
    }


def front_weight(active_count):
    return triangular(active_count)


def transport_assignment(leaves):
    """Per-leaf top_block from the far-corner H_norm floor.

    Interior and straddle meet the closed ball and stay at L_*. An exterior
    leaf whose far-corner floor is strictly below L_* deactivates to that
    floor. A floor of L_* meets the locked diamond with no reduction. A floor
    above L_* means D_78 itself fails H_norm at that corner; the cell is not
    lowered, and the flag is transport_exceeds_Lstar.
    """
    tops = []
    zones_l0 = []
    l0_fars = []
    l0_closes = []
    n_exceeds = 0
    n_meets = 0
    n_beyond_side = 0
    side_sq = H0 * H0
    floor_165, _k_165 = l0_from_radius_sq(R_SUPPORT * R_SUPPORT, 1)
    for level, i, j, kind in leaves:
        if kind != "exterior":
            tops.append(L_STAR)
            continue
        scale = 1 << level
        scale_sq = scale * scale
        far = radius_sq_scaled(level, i, j, "far")
        close = radius_sq_scaled(level, i, j, "close")
        bound = R_SUPPORT * R_SUPPORT * scale_sq
        check(close > bound, "exterior leaf meets |y| <= 165")
        l0_far, _k_far = l0_from_radius_sq(far, scale_sq)
        l0_close, _k_close = l0_from_radius_sq(close, scale_sq)
        check(l0_far >= l0_close >= floor_165, "exterior floor below the circle")
        l0_fars.append(l0_far)
        l0_closes.append(l0_close)
        if far > side_sq * scale_sq:
            n_beyond_side += 1
        if l0_far < L_STAR:
            tops.append(l0_far)
            zones_l0.append(l0_far)
        elif l0_far == L_STAR:
            tops.append(L_STAR)
            n_meets += 1
        else:
            tops.append(L_STAR)
            n_exceeds += 1
    check(l0_fars, "no exterior leaf")
    lowered = sorted(set(zones_l0))
    levels = tuple(lowered + [L_STAR])
    for index in range(len(levels) - 1):
        check(levels[index] < levels[index + 1], "levels are not strictly increasing")
    zones = []
    for top in tops:
        zones.append(levels.index(top) + 1)
    check(all(levels[zone - 1] == top for zone, top in zip(zones, tops)), "zone table")
    n_exterior = len(l0_fars)
    n_deactivated = len(zones_l0)
    check(n_deactivated + n_meets + n_exceeds == n_exterior, "exterior split")
    corner_l0, corner_k = l0_from_radius_sq(2 * H0 * H0, 1)
    return {
        "tops": tops,
        "zones": zones,
        "levels": levels,
        "l0_far_min": min(l0_fars),
        "l0_far_max": max(l0_fars),
        "l0_close_min": min(l0_closes),
        "l0_close_max": max(l0_closes),
        "n_exterior": n_exterior,
        "n_deactivated": n_deactivated,
        "n_meets": n_meets,
        "n_exceeds": n_exceeds,
        "n_beyond_side": n_beyond_side,
        "corner_l0": corner_l0,
        "corner_k": corner_k,
        "floor_at_165": floor_165,
    }


def mechanism_memory(leaves):
    assignment = transport_assignment(leaves)
    tops = assignment["tops"]
    check(len(tops) == len(leaves), "top per leaf")
    locked_active = [len(tops)] * N_BLOCKS
    mecha_active = [sum(1 for top in tops if top >= block) for block in range(N_BLOCKS)]
    locked_fronts = [front_weight(count) for count in locked_active]
    mecha_fronts = [front_weight(count) for count in mecha_active]
    locked_path, locked_parent = path_tree(locked_fronts)
    mecha_path, mecha_parent = path_tree(mecha_fronts)
    full_size = diamond_size(L_STAR)
    mode_locked = len(tops) * full_size
    entries_locked = len(tops) * triangular(full_size)
    mode_mecha = 0
    entries_mecha = 0
    activity = 0
    for top in tops:
        size = diamond_size(top)
        mode_mecha += size
        entries_mecha += triangular(size)
        activity += modes_above(top)
    n_deactivated = assignment["n_deactivated"]
    n_full = len(tops) - n_deactivated
    check(all(top >= 0 for top in tops), "negative top")
    check(mecha_active[0] == len(tops), "block 0 dropped a cell")
    return {
        "n_ext": n_deactivated,
        "n_full": n_full,
        "sequential_peak_locked": max(locked_fronts),
        "sequential_peak_mecha": max(mecha_fronts),
        "path_peak_locked": streaming_peak(locked_path, locked_parent),
        "path_peak_mecha": streaming_peak(mecha_path, mecha_parent),
        "mode_slots_locked": mode_locked,
        "mode_slots_mecha": mode_mecha,
        "port_entries_locked": entries_locked,
        "port_entries_mecha": entries_mecha,
        "sum_fronts_locked": sum(locked_fronts),
        "sum_fronts_mecha": sum(mecha_fronts),
        "activity_deactivated": activity,
        "assignment": assignment,
        "bands": band_rows(),
    }


def published_front_bytes():
    real_hi = triangular(152642) * 16
    real_mid = triangular(76080) * 16
    complex_hi = triangular(79386) * 32
    return {
        "B_152642": real_hi,
        "B_76080": real_mid,
        "B_79386": complex_hi,
        "B_sum_real_hi_complex": real_hi + complex_hi,
        "B_sum_two_real": real_hi + real_mid,
    }


def identity_peaks():
    path_w, path_p = path_tree([5, 4, 3])
    fork_w, fork_p = fork_tree(10, [7, 6])
    return {
        "path_5_4_3": streaming_peak(path_w, path_p),
        "fork_10_7_6": streaming_peak(fork_w, fork_p),
    }


def emit(key, value):
    print("%s=%s" % (key, value))


def emit_fraction(key, value):
    emit(key, "%s" % value)


def verify_local_patch(print_names):
    """The patch lives next to this script. It is not applied to the mirror."""
    patch_root = Path(__file__).resolve().parent / "issue26_local_patch"
    check(patch_root.is_dir(), "local patch directory missing")
    mirror_files = {path.name: json.loads(path.read_text(encoding="utf-8")) for path in sorted(LEAN.glob("comparator*.json"))}
    patched = {}
    for name, payload in mirror_files.items():
        local = patch_root / name
        if local.is_file():
            patched[name] = json.loads(local.read_text(encoding="utf-8"))
        else:
            patched[name] = payload
    check(patched["comparator-cell-layer.json"]["challenge_module"] == "CellLayerChallenge", "cell layer not retargeted")
    check(patched["comparator-cell-layer.json"]["solution_module"] == "Solution", "cell layer solution drifted")
    check(
        patched["comparator-cell-layer.json"]["theorem_names"] == mirror_files["comparator-cell-layer.json"]["theorem_names"],
        "cell layer names drifted",
    )
    certificate_added = [
        "Breakdown.isExtendedCertificate_withUnitWeight",
        "Breakdown.isExtendedCertificate_atProfile",
        "Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm",
        "Breakdown.CoerciveWeak.vortGradMap_secondDerivField",
        "Breakdown.CoerciveWeak.pieceMultiplierDensityWeak",
        "Breakdown.certificate_breakdown_on_space",
        "Breakdown.extended_certificate_breakdown_on_space",
    ]
    certificate_names = patched["comparator-certificate.json"]["theorem_names"]
    check(
        certificate_names == mirror_files["comparator-certificate.json"]["theorem_names"] + certificate_added,
        "certificate comparator delta",
    )
    fractional_names = patched["comparator-fractional-certificate.json"]["theorem_names"]
    check(
        fractional_names == mirror_files["comparator-fractional-certificate.json"]["theorem_names"] + [
            "Breakdown.fractional_certificate_breakdown"
        ],
        "fractional comparator delta",
    )
    covered = []
    for payload in patched.values():
        check(payload["solution_module"] == "Solution", "solution module")
        covered.extend(payload["theorem_names"])
    check(sorted(covered) == sorted(print_names), "patched coverage is not the PrintAxioms set")
    check(len(covered) == len(set(covered)) == 27, "patched coverage count")
    stubs = {
        "CertificateChallenge.lean": "theorem certificate_breakdown_on_space (h : CertificateHypothesis) : BreakdownOnSpace := by",
        "ExtendedCertificateChallenge.lean": "theorem extended_certificate_breakdown_on_space (h : ExtendedCertificateHypothesis) : BreakdownOnSpace := by",
        "FractionalCertificateChallenge.lean": "theorem fractional_certificate_breakdown (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)",
    }
    for filename, needle in stubs.items():
        text = (patch_root / "stubs" / filename).read_text(encoding="utf-8")
        check(needle in text, "stub %s lacks the Solution signature" % filename)
        check("sorry" in text, "stub %s is not a challenge-side sorry" % filename)
    certificate_stub = (patch_root / "stubs" / "CertificateChallenge.lean").read_text(encoding="utf-8")
    check("CertificateChallenge.lean:222" in certificate_stub, "stub still cites the blank line")
    check("221 is blank" in certificate_stub, "stub does not record the blank line")
    return {"patched_covered": len(covered), "cell_layer_module": "CellLayerChallenge"}


def run_census():
    load_source_locks()
    wiring = wiring_audit()
    wiring["patch"] = verify_local_patch(wiring["print_names"])
    geo = geometry_census()
    memory = mechanism_memory(geo["leaves"])
    fronts = published_front_bytes()
    peaks = identity_peaks()
    check(peaks["path_5_4_3"] == 12, "path peak")
    check(peaks["fork_10_7_6"] == 17, "fork peak")
    check(memory["sequential_peak_locked"] == memory["sequential_peak_mecha"], "block-0 peak moves")
    check(memory["path_peak_locked"] > memory["path_peak_mecha"], "path model does not drop")
    check(memory["mode_slots_locked"] > memory["mode_slots_mecha"], "mode slots do not drop")
    brute = 0
    for ell in range(-L_STAR, L_STAR + 1):
        if abs(ell) > 0:
            brute += 2 * L_STAR + 1
    check(modes_above(0) == brute == 24492, "activity gap at top 0")
    check(modes_above(L_STAR) == 0, "activity gap at L_*")
    assignment = memory["assignment"]
    check(assignment["n_exterior"] == geo["counts"]["exterior"], "exterior leaves")
    check(assignment["floor_at_165"] < L_STAR, "circle floor already at L_*")
    check(assignment["corner_l0"] > L_STAR, "quarter corner is inside L_*")
    check(assignment["n_deactivated"] > 0, "no leaf deactivates")
    check(assignment["n_exceeds"] > 0, "every far corner is below L_*")
    check(diamond_size(L_STAR) == 157 * 157, "D_78")
    check(tail_level((L_STAR,), L_STAR) == 0, "tail level at 78")
    check(tail_level((L_STAR,), L_STAR + 1) == 1, "tail level above 78")
    check(mode_level((L_STAR,), -(L_STAR + 1)) == 1, "mode level uses abs")
    check(tail_level((L_STAR,), -(L_STAR + 1)) == 0, "tail level does not use abs")
    return {"wiring": wiring, "geo": geo, "memory": memory, "fronts": fronts, "peaks": peaks}


def print_report(report):
    geo = report["geo"]
    memory = report["memory"]
    fronts = report["fronts"]
    wiring = report["wiring"]
    layer = wiring["layer"]
    emit("mirror", MIRROR)
    emit("H0", H0)
    emit("R_support", R_SUPPORT)
    emit("L_star", L_STAR)
    emit("Lmax", LMAX)
    emit("min_side", "5/4")
    emit("level2_side", 10240)
    emit("n_blocks", N_BLOCKS)
    emit("D78", diamond_size(L_STAR))
    emit("weight_zones_locked", 1)
    emit("spatial_octaves", 8)
    emit("separating_leaves", geo["n_leaves"])
    emit("separating_interior", geo["counts"]["interior"])
    emit("separating_straddle", geo["counts"]["straddle"])
    emit("separating_exterior", geo["counts"]["exterior"])
    emit_fraction("area_interior", geo["areas"]["interior"])
    emit_fraction("area_straddle", geo["areas"]["straddle"])
    emit_fraction("area_exterior", geo["areas"]["exterior"])
    emit_fraction("area_total", H0 * H0)
    for index, count in enumerate(geo["octave_leaves"]):
        emit("octave_%s_exterior_leaves" % index, count)
    emit("exterior_leaves_spanning_octaves", geo["octave_span"])
    emit("corners_on_circle", geo["on_circle"])
    emit("circle_touch_leaves", len(geo["circle_touches"]))
    emit("circle_touch_exterior", 0)
    for index, item in enumerate(geo["circle_touches"]):
        level, i, j, kind, name, a, b = item
        scale = 1 << level
        emit(
            "circle_touch_%s" % index,
            "L%s,i%s,j%s,%s,%s,(%s,%s)"
            % (level, i, j, kind, name, Fraction(a * H0, scale), Fraction(b * H0, scale)),
        )
    emit("atomic_level15_total", geo["atomic"]["total"])
    emit("atomic_level15_interior", geo["atomic"]["interior"])
    emit("atomic_level15_straddle", geo["atomic"]["straddle"])
    emit("atomic_level15_exterior", geo["atomic"]["exterior"])
    emit("certified_cells_published", CERTIFIED_CELLS_PUBLISHED)
    emit("certified_exterior_split", "UNMEASURED")
    emit("port_files_published", PORT_FILES_EXPECTED)
    emit("hold_files_published", HOLD_FILES_EXPECTED)
    emit("published_port_file_split", "UNMEASURED")
    assignment = memory["assignment"]
    emit("h_norm", H_NORM)
    emit("h_norm_scope", H_NORM_SCOPE)
    emit("h_norm_inequality", "800*k^2>=3*|y|^2")
    emit("h_norm_omega", "2*(l0+1)")
    emit("tail_surplus_line", 206)
    emit("tail_surplus", "c1-c2-c3-inner-c4")
    emit("c3", "UNMEASURED")
    emit("inner", "UNMEASURED")
    emit("c4", "UNMEASURED")
    emit("certified_tail_gate", "UNMEASURED")
    emit("mesh_Omega1", "UNMEASURED")
    emit("mesh_theta", "UNMEASURED")
    emit("mesh_s_lo", "UNMEASURED")
    emit("mesh_Wr", "UNMEASURED")
    emit("mesh_nu", "UNMEASURED")
    emit("mesh_a_frame", "UNMEASURED")
    emit("l0_at_165", assignment["floor_at_165"])
    for index, row in enumerate(memory["bands"]):
        emit(
            "band_%s" % index,
            "%s..%s,l0_necessary=%s,l0_sufficient=%s,surplus=%s,status=%s"
            % (row["lo"], row["hi"], row["l0_necessary"], row["l0_sufficient"], row["surplus"], row["status"]),
        )
    emit("outer_band_ratio", "64/33")
    emit("quarter_corner_l0", assignment["corner_l0"])
    emit("exterior_l0_far_min", assignment["l0_far_min"])
    emit("exterior_l0_far_max", assignment["l0_far_max"])
    emit("exterior_l0_close_min", assignment["l0_close_min"])
    emit("exterior_l0_close_max", assignment["l0_close_max"])
    emit("exterior_top_block", "per_leaf")
    emit("full_top_block", L_STAR)
    emit("weight_zones_mecha", len(assignment["levels"]))
    emit("J_mecha", len(assignment["levels"]))
    emit("levels_mecha", ",".join(str(level) for level in assignment["levels"]))
    emit("band_status_is", "outer_edge_uniform_floor")
    emit("levels_mecha_min", assignment["levels"][0])
    emit("levels_mecha_max", assignment["levels"][-1])
    emit("cells_full_resolution", memory["n_full"])
    emit("cells_exterior_deactivated", memory["n_ext"])
    emit("cells_floor_meets_Lstar", assignment["n_meets"])
    emit("cells_transport_exceeds_Lstar", assignment["n_exceeds"])
    emit("exterior_leaves_beyond_square_side", assignment["n_beyond_side"])
    emit("activity_deactivated_sum", memory["activity_deactivated"])
    emit("mode_slots_locked", memory["mode_slots_locked"])
    emit("mode_slots_mecha", memory["mode_slots_mecha"])
    emit("mode_slots_reduction", memory["mode_slots_locked"] - memory["mode_slots_mecha"])
    emit("port_entries_locked", memory["port_entries_locked"])
    emit("port_entries_mecha", memory["port_entries_mecha"])
    emit("port_entries_reduction", memory["port_entries_locked"] - memory["port_entries_mecha"])
    emit("port_entry_bytes", ENTRY_BYTES)
    emit("dense_bytes_locked", memory["port_entries_locked"] * ENTRY_BYTES)
    emit("dense_bytes_mecha", memory["port_entries_mecha"] * ENTRY_BYTES)
    emit("dense_bytes_reduction", (memory["port_entries_locked"] - memory["port_entries_mecha"]) * ENTRY_BYTES)
    emit("sequential_block_peak_locked", memory["sequential_peak_locked"])
    emit("sequential_block_peak_mecha", memory["sequential_peak_mecha"])
    emit("sequential_block_peak_reduction", memory["sequential_peak_locked"] - memory["sequential_peak_mecha"])
    emit("path_block_peak_locked", memory["path_peak_locked"])
    emit("path_block_peak_mecha", memory["path_peak_mecha"])
    emit("path_block_peak_reduction", memory["path_peak_locked"] - memory["path_peak_mecha"])
    emit("P_path_5_4_3", report["peaks"]["path_5_4_3"])
    emit("P_fork_10_7_6", report["peaks"]["fork_10_7_6"])
    emit("B_152642", fronts["B_152642"])
    emit("B_76080", fronts["B_76080"])
    emit("B_79386", fronts["B_79386"])
    emit("B_sum_real_hi_complex", fronts["B_sum_real_hi_complex"])
    emit("published_front_parent_map", "UNMEASURED")
    emit("print_axioms", len(wiring["print_names"]))
    emit("comparator_covered", len(wiring["covered"]))
    emit("comparator_missing", len(wiring["missing"]))
    for index, name in enumerate(wiring["missing"], 1):
        site = wiring["sites"][name]
        solution = [hit for hit in site if hit["file"] == "Solution.lean"][0]
        emit("missing_%s" % index, "%s Solution.lean:%s" % (name, solution["line"]))
        if name in CHALLENGE_DECL:
            filename, lineno = CHALLENGE_DECL[name]
            emit("missing_%s_challenge" % index, "%s:%s" % (filename, lineno))
        else:
            emit("missing_%s_challenge" % index, "ABSENT")
    emit("cell_layer_challenge_lines", layer["challenge_lines"])
    emit("cell_layer_theorems_lines", layer["theorems_lines"])
    emit("cell_layer_challenge_sorry", layer["sorry_challenge"])
    emit("cell_layer_theorems_sorry", layer["sorry_theorems"])
    emit("cell_layer_headers_agree", "yes")
    emit("comparator_cell_layer_challenge_module", "CellLayerTheorems")
    emit("comparator_cell_layer_solution_module", "Solution")
    emit("local_patch_cell_layer_module", wiring["patch"]["cell_layer_module"])
    emit("local_patch_covered", wiring["patch"]["patched_covered"])
    emit("local_patch_applied_to_mirror", "no")
    emit("certificate_orbit_line", 219)
    emit("certificate_sorry_line", 220)
    emit("certificate_blank_line", 221)
    emit("end_Breakdown_line", 222)
    emit("final_py_force_gate_line", 245)
    emit("coercive_budget", "3/50")
    emit("status", "EXTERIOR_CENSUS_MECH_A_PASS")


def main():
    report = run_census()
    print_report(report)


if __name__ == "__main__":
    main()
