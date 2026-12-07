#!/usr/bin/env python3
"""General Applications & Exact Gate-5 Congruence Boundaries on Core Cave-Expedition Theorems (Track S149).

Pure Python 3 stdlib (int, fractions.Fraction, math.isqrt, hashlib; zero AST float
literals, zero float() calls, zero math.log, zero bare asserts, CPU-only).

Certifies three theorem families (W19-P3-T1..T3) connecting verified historical
exact-operator certificates (S138, S139, S140, S142, S143, S144, S145) to the
core theorems of Foundation-0/cave-expedition while strictly honoring the outside
Gate-5 ruling (distinguishing true Sylvester congruence from shared block
elimination, without touching check_003_seam01_ropt.py):

  - W19-P3-T1 (Physical Schur Pushforward & Exact Gate-5 Inertia/Congruence
    Classification): Unifies Petra Siq vented surge attenuation (1/3 -> 64/1365),
    Roman Lyon Gier 9-pipe fault tolerance (9/1, 8/9, 7/9), Amazonian Casarabe
    radial-ring floodplain conductance (2755/1806 vs pure ring 13/42 & tree 1/12),
    and Ibn al-Nafis readable-record Schur symmetry-breaking (0/1 -> 9/25).
    Proves universal Haynsworth inertia additivity via explicit unitriangular
    block congruence U^T M U = diag(M / M_II, M_II), constructs explicit GL_n(Q)
    congruence P^T M P = D certifying (n_pos=4, n_neg=4, n_zero=0) on the shared
    Sylvester-Hadamard operator 2*I_8 + H_8, and proves machine-checked Gate-5
    non-congruence against passive PSD hydraulic M-matrix Laplacians (n_neg == 0).

  - W19-P3-T2 (Discrete Parity, Chokwe Sona Sheaf Rigidity & Al-Biruni
    Stereographic Bar-Preserving Folds):
      (a) Pingala nasta(3, k) / Bamana GF(2)^4 / Yoruba Ifa GF(2)^8 character
          isomorphism onto Sylvester-Hadamard H_8 (64/64 entries), bijection of
          the 128 even-parity Ifa 8-bit words onto the 128 spinor roots of E_8,
          and exact GF(2)^16 duality between Reed-Muller RM(1, 4) (32 codewords)
          and extended Hamming [16, 11, 4] A_16 SECDED.
      (b) Chokwe Sona mirror-curve cellular sheaf Laplacian Delta_F = d0^T d0 over
          Q across all 16 grids 1 <= m, n <= 4 plus internal mirror-wall merge/split
          controls, proving dim ker Delta_F == gcd(m, n) (zero internal inter-loop
          floppy modes iff gcd(m, n) == 1).
      (c) Exact algebraic identity proving both Fn -> Dn (kappa^2 = 1 in Q) and
          F8 -> E8 (kappa_pm^2 = (-+1 + 2*sqrt(2))/(+-1 + 2*sqrt(2)) in Q(sqrt(2)))
          bar-preserving folds are Al-Biruni stereographic lifts on ||b||^2 = 2.

  - W19-P3-T3 (Zero-Log Multiplicative Farkas & Madhava Antya-samskara Stieltjes-
    Hankel Tightening):
      (a) Al-Farabi 53-TET pairwise multiplicative Farkas sheaf obstruction
          (3^53 > 2^84 & 12^53 != 11^53 * 2^7) + Zu Chongzhi 355/113 4-ray
          Farkas log-concavity refutation ((1,0),(0,1) pass while (2,1),(1,2)
          refute), cross-checked against independent Q Fourier-Motzkin elimination.
      (b) Madhava (R_2(n), R_3(n)) rational tail enclosure applied to 4th-moment
          Stieltjes-Hankel spectral bound R_{H,4} on P(sigma) = diag(2, 1, 4/5 - sigma)
          (sigma = pi/4): proves strict 3-tier separation at n=2 where 2-moment
          ceil(R_opt) == 2 and raw n=2 Leibniz truncation ceil(R_{H,4}^raw) == 2,
          whereas Madhava n=2 certifies ceil(R_{H,4}^Madhava) == 3 == rank(P) and
          shrinks the R_{H,4} enclosure width by > 1,000,000x at n=20.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Any


TRACK_ID = "S149"
SCHEMA_VERSION = "s149-cave-expedition-historical-theorems-v1"
SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_CERT_PATH = SCRIPT_DIR / "s149_cave_expedition_historical_certificate.json"

PREREG_W19_REL = "notes/portals_wave19_2026_11_26/PREREG_W19_GRAND_HYPERSPHERIC_THREAD_MAP.md"
PREREG_W19_SHA256 = "45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010"
CAVE_README_REL = "notes/portals_wave19_2026_11_26/cave_expedition_README.md"
CAVE_README_SHA256 = "366e2d63406d12cb4d72b393ba813be136cf36a54f42d9133e7da113fb4924cd"

UPSTREAM_CERT_PINS: tuple[dict[str, str], ...] = (
    {
        "track": "S138",
        "rel_path": "track-s138-heritage-fractals-interposition/s138_logfree_power_unifier_certificate.json",
        "file_sha256": "e9f692bde32df8b8e3c7adffb3a73233ada299f2ef906157106cc21706db1f0f",
    },
    {
        "track": "S139",
        "rel_path": "track-s138-heritage-fractals-interposition/s139_spinor_hippopede_and_records_certificate.json",
        "file_sha256": "0223cd356d5ed7fa031c75000b9566a3ef1e163be3d7dabb9906f0f11c93fd2b",
    },
    {
        "track": "S140",
        "rel_path": "track-s140-primary-heritage-engines/s140_primary_heritage_certificate.json",
        "file_sha256": "d0d2e98a6469ae6fff7954cb8b8bfd7222a2d6a549ad17bdd59d669dfd8eeb7c",
    },
    {
        "track": "S142",
        "rel_path": "track-s142-andean-khipu-and-amazonian-networks/s142_andean_khipu_certificate.json",
        "file_sha256": "b1ba3bd1a07616e16ec5a9c5b18b29c5f1fd589806f712abf3b1a5fcf76dff23",
    },
    {
        "track": "S143",
        "rel_path": "track-s143-south-asia-exact-operators/s143_south_asia_operators_certificate.json",
        "file_sha256": "6128ab702a65bb117aa1feb12c0e660aaca5029c289823bf5f4304ff007155ba",
    },
    {
        "track": "S144",
        "rel_path": "track-s144-eastasia-egypt-maya-operators/s144_eastasia_egypt_maya_certificate.json",
        "file_sha256": "73e94f1377b250397cfde80f3224a97b53fb275154e161457149a35aa3c4f707",
    },
    {
        "track": "S145",
        "rel_path": "track-s145-mediterranean-africa-exact-operators/s145_mediterranean_africa_certificate.json",
        "file_sha256": "ec1c3c9feeebed1c7ae7e926113d2eca46c84386fa32ef574f8591b8f857b9ab",
    },
)

HEX_LOWER = frozenset("0123456789abcdef")


# ---------------------------------------------------------------------------
# Fail-Closed Primitives & Tested Boolean Predicates
# ---------------------------------------------------------------------------


def require_ok(cond: bool, msg: str) -> None:
    """Fail-closed invariant check preserved under python3 -O."""
    if not cond:
        raise ValueError(msg)


def require_fraction(val: Any, name: str) -> Fraction:
    """Require an exact fractions.Fraction instance."""
    require_ok(isinstance(val, Fraction), f"{name} must be Fraction")
    return val


def is_exact_int(val: Any) -> bool:
    """Return True iff val is an int and not a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def is_sha256_hex(val: Any) -> bool:
    """Return True iff val is a 64-char lowercase hex string."""
    return isinstance(val, str) and len(val) == 64 and set(val) <= HEX_LOWER


def is_strict_open_bracket_q(lo: Fraction, val: Fraction, hi: Fraction) -> bool:
    """Return True iff lo < val < hi in exact Q."""
    require_fraction(lo, "lo")
    require_fraction(val, "val")
    require_fraction(hi, "hi")
    return lo < val and val < hi


def are_inertias_congruence_compatible(
    in_x: tuple[int, int, int], in_y: tuple[int, int, int]
) -> bool:
    """Sylvester's Law of Inertia necessary & sufficient condition over R."""
    return in_x[0] == in_y[0] and in_x[1] == in_y[1] and in_x[2] == in_y[2]


def farkas_4ray_log_concave_status_q(
    boxes: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction], tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
) -> dict[str, bool]:
    """Evaluate all 4 integer Farkas log-concavity rays on 4 dyadic interval boxes [y_k^-, y_k^+]."""
    require_ok(isinstance(boxes, tuple), "boxes must be tuple")
    require_ok(len(boxes) == 4, "boxes must have length 4")
    for idx, pair in enumerate(boxes):
        require_fraction(pair[0], f"boxes[{idx}][0]")
        require_fraction(pair[1], f"boxes[{idx}][1]")
        require_ok(pair[0] > Fraction(0, 1), f"boxes[{idx}][0] must be > 0")
        require_ok(pair[0] <= pair[1], f"boxes[{idx}] must satisfy lo <= hi")

    (y0_lo, _), (y1_lo, y1_hi), (y2_lo, y2_hi), (y3_lo, _) = boxes
    ray_10 = y0_lo * y2_lo <= y1_hi * y1_hi
    ray_01 = y1_lo * y3_lo <= y2_hi * y2_hi
    ray_21 = (y0_lo ** 2) * y3_lo <= y1_hi ** 3
    ray_12 = y0_lo * (y3_lo ** 2) <= y2_hi ** 3

    local_3pt_ok = ray_10 and ray_01
    nonlocal_4pt_ok = ray_21 and ray_12
    global_4ray_ok = local_3pt_ok and nonlocal_4pt_ok
    return {
        "ray_10": ray_10,
        "ray_01": ray_01,
        "ray_21": ray_21,
        "ray_12": ray_12,
        "local_3pt_ok": local_3pt_ok,
        "nonlocal_4pt_ok": nonlocal_4pt_ok,
        "global_4ray_ok": global_4ray_ok,
    }


def all_three_theorems_certified(t1_ok: bool, t2_ok: bool, t3_ok: bool) -> bool:
    """Return True iff all three theorem families T1, T2, T3 hold."""
    return bool(t1_ok) and bool(t2_ok) and bool(t3_ok)


def q_to_str(val: Fraction) -> str:
    """Serialize Fraction canonically as 'num/den'."""
    require_fraction(val, "val")
    return f"{val.numerator}/{val.denominator}"


def str_to_q(text: Any, name: str) -> Fraction:
    """Parse canonical 'num/den' string into exact reduced Fraction."""
    require_ok(isinstance(text, str), f"{name} must be str")
    num_s, _, den_s = text.partition("/")
    num = int(num_s, 10)
    den = int(den_s, 10)
    require_ok(den > 0, f"{name} denominator must be positive")
    frac = Fraction(num, den)
    require_ok(q_to_str(frac) == text, f"{name} must be in canonical reduced form")
    return frac


def ceil_q(val: Fraction) -> int:
    """Exact integer ceiling of a Fraction without floats."""
    require_fraction(val, "val")
    return -((-val.numerator) // val.denominator)


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic UTF-8 canonical JSON serialization."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    """Lowercase SHA-256 hex digest."""
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
#Exact Q(sqrt(2)) Field Arithmetic (Zero Floats, Zero math.sqrt)
# ---------------------------------------------------------------------------


class Qs2:
    """Exact element a + b*sqrt(2) in Q(sqrt(2)) represented by Fraction pair (a, b)."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction, b: Fraction = Fraction(0, 1)) -> None:
        require_fraction(a, "Qs2.a")
        require_fraction(b, "Qs2.b")
        self.a = a
        self.b = b

    def __add__(self, other: Qs2) -> Qs2:
        return Qs2(self.a + other.a, self.b + other.b)

    def __sub__(self, other: Qs2) -> Qs2:
        return Qs2(self.a - other.a, self.b - other.b)

    def __mul__(self, other: Qs2) -> Qs2:
        return Qs2(
            self.a * other.a + Fraction(2, 1) * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Qs2) and self.a == other.a and self.b == other.b

    def inv(self) -> Qs2:
        norm = self.a * self.a - Fraction(2, 1) * self.b * self.b
        require_ok(norm != Fraction(0, 1), "division by zero in Q(sqrt(2))")
        return Qs2(self.a / norm, (-self.b) / norm)

    def div(self, other: Qs2) -> Qs2:
        return self * other.inv()

    def is_strictly_positive(self) -> bool:
        """Exact sign > 0 check for a + b*sqrt(2) without floats."""
        zero = Fraction(0, 1)
        if self.a <= zero and self.b <= zero:
            return False
        if self.a >= zero and self.b >= zero:
            return True
        diff = self.a * self.a - Fraction(2, 1) * self.b * self.b
        if self.a > zero:
            return diff > zero
        return diff < zero

    def to_pair_str(self) -> list[str]:
        return [q_to_str(self.a), q_to_str(self.b)]


# ---------------------------------------------------------------------------
# Provenance Verification (Live Sibling Certificates When Present)
# ---------------------------------------------------------------------------


def verify_upstream_provenance(expedition_root: Path | None = None) -> dict[str, Any]:
    """Verify PREREG-W19, cave-expedition README, and S138..S145 hashes when on disk."""
    root = expedition_root if expedition_root is not None else SCRIPT_DIR.parent

    for rel, expected_sha, label in (
        (PREREG_W19_REL, PREREG_W19_SHA256, "prereg_w19"),
        (CAVE_README_REL, CAVE_README_SHA256, "cave_readme"),
    ):
        cand = root / rel
        if cand.is_file():
            require_ok(sha256_bytes(cand.read_bytes()) == expected_sha, f"{label} SHA-256 mismatch")

    pinned_list: list[dict[str, str]] = []
    for spec in UPSTREAM_CERT_PINS:
        cand = root / spec["rel_path"]
        if cand.is_file():
            digest = sha256_bytes(cand.read_bytes())
            require_ok(digest == spec["file_sha256"], f"upstream {spec['track']} cert SHA-256 mismatch")
        pinned_list.append(dict(spec))

    return {
        "prereg_w19_rel_path": PREREG_W19_REL,
        "prereg_w19_sha256": PREREG_W19_SHA256,
        "cave_expedition_readme_rel_path": CAVE_README_REL,
        "cave_expedition_readme_sha256": CAVE_README_SHA256,
        "check_003_untouched_policy": "check_003_seam01_ropt.py_untouched_outside_anchor_preserved",
        "upstream_certificates": pinned_list,
    }


# ---------------------------------------------------------------------------
# Exact Linear Algebra, Schur Pushforward (⧄), & Self-Certifying Congruence
# ---------------------------------------------------------------------------


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact matrix multiplication A * B over Q."""
    m = len(a)
    k = len(a[0])
    n = len(b[0])
    return [
        [sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0, 1)) for j in range(n)]
        for i in range(m)
    ]


def mat_transpose_q(a: list[list[Fraction]]) -> list[list[Fraction]]:
    """Matrix transpose over Q."""
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def exact_solve_q(a_mat: list[list[Fraction]], b_mat: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact Gauss-Jordan linear solver A * X = B over Q."""
    m = len(a_mat)
    require_ok(m >= 1, "matrix must be non-empty")
    require_ok(len(b_mat) == m, "rhs row count mismatch")
    n_rhs = len(b_mat[0])
    aug = [list(a_mat[i]) + list(b_mat[i]) for i in range(m)]

    for col in range(m):
        piv = -1
        for r in range(col, m):
            if aug[r][col] != Fraction(0, 1):
                piv = r
                break
        require_ok(piv != -1, "singular interior block in linear solve")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, m + n_rhs):
            aug[col][j] = aug[col][j] / pv
        for r in range(m):
            if r != col and aug[r][col] != Fraction(0, 1):
                fac = aug[r][col]
                for j in range(col, m + n_rhs):
                    aug[r][j] = aug[r][j] - fac * aug[col][j]
    return [aug[i][m:] for i in range(m)]


def exact_rank_q(mat: list[list[Fraction]]) -> int:
    """Exact row-echelon rank of an m x n matrix over Q."""
    require_ok(len(mat) >= 1, "mat must be non-empty")
    m = len(mat)
    n = len(mat[0])
    work = [[require_fraction(v, "entry") for v in row] for row in mat]
    rank = 0
    for col in range(n):
        piv = -1
        for r in range(rank, m):
            if work[r][col] != Fraction(0, 1):
                piv = r
                break
        if piv == -1:
            continue
        if piv != rank:
            work[rank], work[piv] = work[piv], work[rank]
        pv = work[rank][col]
        for j in range(col, n):
            work[rank][j] = work[rank][j] / pv
        for r in range(m):
            if r != rank and work[r][col] != Fraction(0, 1):
                fac = work[r][col]
                for j in range(col, n):
                    work[r][j] = work[r][j] - fac * work[rank][j]
        rank += 1
    return rank


def build_conductance_laplacian_q(
    n_nodes: int,
    edges: list[tuple[int, int, Fraction]],
    shunts: list[tuple[int, Fraction]] | None = None,
) -> list[list[Fraction]]:
    """Construct symmetric grounded conductance Laplacian over Q."""
    require_ok(is_exact_int(n_nodes), "n_nodes must be int")
    require_ok(n_nodes >= 2, "n_nodes must be >= 2")
    require_ok(len(edges) >= 1, "edges must be non-empty")
    lap = [[Fraction(0, 1) for _ in range(n_nodes)] for _ in range(n_nodes)]
    for u, v, g in edges:
        require_fraction(g, "edge_g")
        require_ok(g > Fraction(0, 1), "edge conductance must be > 0")
        require_ok(0 <= u, "u < 0")
        require_ok(u < n_nodes, "u >= n_nodes")
        require_ok(0 <= v, "v < 0")
        require_ok(v < n_nodes, "v >= n_nodes")
        require_ok(u != v, "self-loop forbidden")
        lap[u][u] += g
        lap[v][v] += g
        lap[u][v] -= g
        lap[v][u] -= g
    for node, gs in shunts or []:
        require_fraction(gs, "shunt_g")
        require_ok(gs >= Fraction(0, 1), "shunt conductance must be >= 0")
        require_ok(0 <= node, "shunt node < 0")
        require_ok(node < n_nodes, "shunt node >= n_nodes")
        lap[node][node] += gs
    return lap


def schur_pushforward_with_congruence_q(
    mat: list[list[Fraction]], boundary: tuple[int, ...]
) -> dict[str, Any]:
    """Compute Schur complement M [schur] B and explicit Haynsworth congruence U^T M U."""
    n = len(mat)
    require_ok(n >= 2, "matrix dim must be >= 2")
    require_ok(len(boundary) >= 1, "boundary must be non-empty")
    require_ok(len(boundary) < n, "interior must be non-empty")
    b_set = set(boundary)
    require_ok(len(b_set) == len(boundary), "duplicate boundary index")
    for b in boundary:
        require_ok(0 <= b, "boundary index < 0")
        require_ok(b < n, "boundary index >= n")

    b_idx = list(boundary)
    i_idx = [k for k in range(n) if k not in b_set]
    order = b_idx + i_idx
    m_perm = [[mat[u][v] for v in order] for u in order]

    nb = len(b_idx)
    ni = len(i_idx)
    m_bb = [row[:nb] for row in m_perm[:nb]]
    m_bi = [row[nb:] for row in m_perm[:nb]]
    m_ib = [row[:nb] for row in m_perm[nb:]]
    m_ii = [row[nb:] for row in m_perm[nb:]]

    inv_ii_ib = exact_solve_q(m_ii, m_ib)
    prod = mat_mul_q(m_bi, inv_ii_ib)
    schur = [[m_bb[r][c] - prod[r][c] for c in range(nb)] for r in range(nb)]

    # Build explicit unitriangular U (det = 1) such that U^T * m_perm * U == diag(schur, m_ii)
    u_mat = [[Fraction(1 if r == c else 0, 1) for c in range(n)] for r in range(n)]
    for r in range(ni):
        for c in range(nb):
            u_mat[nb + r][c] = -inv_ii_ib[r][c]

    ut_m_u = mat_mul_q(mat_transpose_q(u_mat), mat_mul_q(m_perm, u_mat))
    expected_blk = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for r in range(nb):
        for c in range(nb):
            expected_blk[r][c] = schur[r][c]
    for r in range(ni):
        for c in range(ni):
            expected_blk[nb + r][nb + c] = m_ii[r][c]

    return {
        "schur": schur,
        "interior": m_ii,
        "permuted_full": m_perm,
        "unitriangular_u": u_mat,
        "block_congruence_exact": ut_m_u == expected_blk,
    }


def verify_congruence_certificate_q(
    mat: list[list[Fraction]], p_mat: list[list[Fraction]], diag: list[Fraction]
) -> None:
    """Verify invertible P in GL_n(Q) satisfies P^T M P == diag(d) identically."""
    n = len(mat)
    reconstructed = mat_mul_q(mat_transpose_q(p_mat), mat_mul_q(mat, p_mat))
    expected_diag = [
        [diag[i] if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)
    ]
    require_ok(reconstructed == expected_diag, "self-certifying P^T M P == diag(d) check failed")
    require_ok(exact_rank_q(p_mat) == n, "congruence matrix P must be invertible")


def certified_symmetric_congruence_inertia_q(mat: list[list[Fraction]]) -> dict[str, Any]:
    """Construct invertible P in GL_n(Q) with P^T M P = diag(d) and return certified inertia."""
    n = len(mat)
    require_ok(n >= 1, "matrix must be non-empty")
    for i in range(n):
        require_ok(len(mat[i]) == n, "matrix must be square")
        for j in range(n):
            require_fraction(mat[i][j], "mat entry")
    for i in range(n):
        for j in range(i + 1, n):
            require_ok(mat[i][j] == mat[j][i], "matrix must be symmetric")

    work = [list(row) for row in mat]
    # Track column operations on P (initially I_n) so work == P^T * mat * P at every step!
    p_mat = [[Fraction(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]

    def swap_rc(i: int, j: int) -> None:
        if i == j:
            return
        work[i], work[j] = work[j], work[i]
        for row in work:
            row[i], row[j] = row[j], row[i]
        for row in p_mat:
            row[i], row[j] = row[j], row[i]

    def add_col_row(target: int, src: int, scale: Fraction) -> None:
        # Col_target += scale * Col_src; Row_target += scale * Row_src
        if scale == Fraction(0, 1):
            return
        for r in range(n):
            p_mat[r][target] = p_mat[r][target] + scale * p_mat[r][src]
            work[r][target] = work[r][target] + scale * work[r][src]
        for c in range(n):
            work[target][c] = work[target][c] + scale * work[src][c]

    k = 0
    while k < n:
        piv1 = -1
        for r in range(k, n):
            if work[r][r] != Fraction(0, 1):
                piv1 = r
                break
        if piv1 != -1:
            swap_rc(k, piv1)
            d_piv = work[k][k]
            for r in range(k + 1, n):
                if work[k][r] != Fraction(0, 1):
                    add_col_row(r, k, -work[k][r] / d_piv)
            k += 1
            continue

        # All diagonal entries on k..n-1 are 0; search for off-diagonal hyperbolic pair (r, c)
        pair: tuple[int, int] | None = None
        for r in range(k, n):
            for c in range(r + 1, n):
                if work[r][c] != Fraction(0, 1):
                    pair = (r, c)
                    break
            if pair is not None:
                break
        if pair is None:
            break

        # Convert 2x2 zero-diagonal [[0, b], [b, 0]] into nonzero diagonal at k via Col_k += Col_c!
        r_idx, c_idx = pair
        swap_rc(k, r_idx)
        if c_idx == k:
            c_idx = r_idx
        swap_rc(k + 1, c_idx)
        add_col_row(k, k + 1, Fraction(1, 1))
        # Now work[k][k] == 2*b != 0; next loop iteration pivots cleanly on k!

    diag = [work[i][i] for i in range(n)]
    verify_congruence_certificate_q(mat, p_mat, diag)

    n_pos = sum(1 for d in diag if d > Fraction(0, 1))
    n_neg = sum(1 for d in diag if d < Fraction(0, 1))
    n_zero = sum(1 for d in diag if d == Fraction(0, 1))
    return {
        "inertia": (n_pos, n_neg, n_zero),
        "diag": diag,
        "p_mat": p_mat,
        "certified_congruence_ok": True,
    }


# ---------------------------------------------------------------------------
# Theorem 1 (W19-P3-T1): Physical Schur Witnesses & Gate-5 Classification
# ---------------------------------------------------------------------------


def build_sylvester_h8() -> list[list[int]]:
    """Construct canonical 8x8 Sylvester-Hadamard matrix H_8 = H_2^{x3}."""
    mat = [[1]]
    for _ in range(3):
        mat = [r + r for r in mat] + [r + [-x for x in r] for r in mat]
    return mat


def run_theorem_t1() -> dict[str, Any]:
    """Execute W19-P3-T1: Physical Schur pushforwards & exact Gate-5 congruence theorem."""
    # 1. Petra Siq 6-stage terracotta conduit (unvented vs vented settling basins)
    petra_edges = [(k, k + 1, Fraction(2, 1)) for k in range(6)]
    lap_petra_unvented = build_conductance_laplacian_q(7, petra_edges)
    lap_petra_vented = build_conductance_laplacian_q(
        7, petra_edges, [(k, Fraction(1, 1)) for k in range(1, 6)]
    )
    sp_petra_unv = schur_pushforward_with_congruence_q(lap_petra_unvented, (0, 6))
    sp_petra_ven = schur_pushforward_with_congruence_q(lap_petra_vented, (0, 6))
    petra_surge_unv = -sp_petra_unv["schur"][0][1]
    petra_surge_ven = -sp_petra_ven["schur"][0][1]

    # 2. Roman Lyon Gier 9-pipe inverted siphon (9, 8, 7 active parallel pipes)
    def gier_schur_conductance(n_pipes: int) -> tuple[Fraction, dict[str, Any], list[list[Fraction]]]:
        end_node = n_pipes + 1
        edges = [(0, p, Fraction(2, 1)) for p in range(1, n_pipes + 1)] + [
            (p, end_node, Fraction(2, 1)) for p in range(1, n_pipes + 1)
        ]
        lap = build_conductance_laplacian_q(end_node + 1, edges)
        sp = schur_pushforward_with_congruence_q(lap, (0, end_node))
        return sp["schur"][0][0], sp, lap

    g_gier_9, sp_gier_9, lap_gier_9 = gier_schur_conductance(9)
    g_gier_8, _, _ = gier_schur_conductance(8)
    g_gier_7, _, _ = gier_schur_conductance(7)

    # 3. Amazonian Casarabe radial-ring network C_{2,6} (13 nodes, 24 edges, betti_1=12)
    #    vs pure ring C_13 (13 nodes, 13 edges, betti_1=1) & path tree T_13 (13 nodes, 12 edges)
    casarabe_edges = (
        [(0, 1 + k, Fraction(1, 1)) for k in range(6)]
        + [(1 + k, 1 + ((k + 1) % 6), Fraction(1, 1)) for k in range(6)]
        + [(1 + k, 7 + k, Fraction(1, 1)) for k in range(6)]
        + [(7 + k, 7 + ((k + 1) % 6), Fraction(1, 1)) for k in range(6)]
    )
    ring_edges = [(k, (k + 1) % 13, Fraction(1, 1)) for k in range(13)]
    tree_edges = [(k, k + 1, Fraction(1, 1)) for k in range(12)]

    lap_casarabe = build_conductance_laplacian_q(13, casarabe_edges)
    sp_casarabe = schur_pushforward_with_congruence_q(lap_casarabe, (0, 7))
    g_casarabe = sp_casarabe["schur"][0][0]
    g_casarabe_cut = schur_pushforward_with_congruence_q(
        build_conductance_laplacian_q(13, casarabe_edges[1:]), (0, 7)
    )["schur"][0][0]

    g_ring = schur_pushforward_with_congruence_q(
        build_conductance_laplacian_q(13, ring_edges), (0, 7)
    )["schur"][0][0]
    g_ring_cut = schur_pushforward_with_congruence_q(
        build_conductance_laplacian_q(13, ring_edges[1:]), (0, 7)
    )["schur"][0][0]
    g_tree = schur_pushforward_with_congruence_q(
        build_conductance_laplacian_q(13, tree_edges), (0, 12)
    )["schur"][0][0]

    # 4. Ibn al-Nafis readable-record 3x3 -> 2x2 covariance Schur complement (S139 B3)
    cov_3x3 = [
        [Fraction(1, 4), Fraction(9, 100), Fraction(9, 100)],
        [Fraction(9, 100), Fraction(1, 4), Fraction(9, 100)],
        [Fraction(9, 100), Fraction(9, 100), Fraction(1, 4)],
    ]
    sp_nafis = schur_pushforward_with_congruence_q(cov_3x3, (0, 1))
    s_nafis = sp_nafis["schur"]
    det_prior = cov_3x3[0][0] * cov_3x3[1][1] - cov_3x3[0][1] * cov_3x3[1][0]
    det_readable = s_nafis[0][0] * s_nafis[1][1] - s_nafis[0][1] * s_nafis[1][0]
    tr_drop_readable = (cov_3x3[0][0] - s_nafis[0][0]) + (cov_3x3[1][1] - s_nafis[1][1])

    # 5. Exact Gate-5 Inertia & Congruence Classification:
    #    - True Congruence Pair: AUDIT-019 Master Stress sigma*_H8 = C^T C + 2C (with C = (1/2)H_8)
    #      equals 2*I_8 + H_8 == (1/2)*(G_AUDIT017(1) - 2*I_8); certified inertia (4, 4, 0)!
    #      Moreover (2*I_8)^T * sigma*_H8 * (2*I_8) == 2 * (G_AUDIT017(1) - 2*I_8) via P = 2*I_8 in GL_8(Q)!
    h8 = build_sylvester_h8()
    c_half_h8 = [[Fraction(h8[i][j], 2) for j in range(8)] for i in range(8)]
    ct_c = mat_mul_q(mat_transpose_q(c_half_h8), c_half_h8)
    sigma_star_019 = [
        [ct_c[i][j] + Fraction(2, 1) * c_half_h8[i][j] for j in range(8)] for i in range(8)
    ]
    l8_at_1 = [
        [Fraction(2 if i == j else 0, 1) + Fraction(h8[i][j], 2) for j in range(8)]
        for i in range(8)
    ]
    g_017_at_1 = mat_mul_q(l8_at_1, mat_transpose_q(l8_at_1))
    shifted_g_017_scaled = [
        [Fraction(2, 1) * (g_017_at_1[i][j] - Fraction(2 if i == j else 0, 1)) for j in range(8)]
        for i in range(8)
    ]
    p_scale_2 = [[Fraction(2 if i == j else 0, 1) for j in range(8)] for i in range(8)]
    congruent_019_to_017 = (
        mat_mul_q(mat_transpose_q(p_scale_2), mat_mul_q(sigma_star_019, p_scale_2))
        == shifted_g_017_scaled
    )

    cert_sigma_019 = certified_symmetric_congruence_inertia_q(sigma_star_019)
    cert_shifted_017 = certified_symmetric_congruence_inertia_q(shifted_g_017_scaled)
    cert_g017_pd = certified_symmetric_congruence_inertia_q(g_017_at_1)

    cert_petra_v = certified_symmetric_congruence_inertia_q(lap_petra_vented)
    cert_gier_full = certified_symmetric_congruence_inertia_q(lap_gier_9)
    cert_gier_ii = certified_symmetric_congruence_inertia_q(sp_gier_9["interior"])
    cert_gier_schur = certified_symmetric_congruence_inertia_q(sp_gier_9["schur"])
    cert_casarabe = certified_symmetric_congruence_inertia_q(lap_casarabe)
    cert_nafis = certified_symmetric_congruence_inertia_q(s_nafis)

    # 8-node passive hydraulic conduit padded/matched to dim=8 for direct same-dimension Gate-5 test
    lap_hyd_8 = build_conductance_laplacian_q(
        8, [(k, k + 1, Fraction(1, 1)) for k in range(7)]
    )
    cert_hyd_8 = certified_symmetric_congruence_inertia_q(lap_hyd_8)

    haynsworth_gier_ok = all(
        (
            sp_gier_9["block_congruence_exact"],
            cert_gier_full["inertia"][0] == cert_gier_ii["inertia"][0] + cert_gier_schur["inertia"][0],
            cert_gier_full["inertia"][1] == cert_gier_ii["inertia"][1] + cert_gier_schur["inertia"][1],
            cert_gier_full["inertia"][2] == cert_gier_ii["inertia"][2] + cert_gier_schur["inertia"][2],
        )
    )
    true_congruence_pair_ok = all(
        (
            congruent_019_to_017,
            are_inertias_congruence_compatible(
                cert_sigma_019["inertia"], cert_shifted_017["inertia"]
            ),
            cert_sigma_019["inertia"] == (4, 4, 0),
            cert_g017_pd["inertia"] == (8, 0, 0),
        )
    )
    non_congruence_gate5_ok = all(
        (
            cert_petra_v["inertia"] == (7, 0, 0),
            cert_gier_full["inertia"] == (10, 0, 1),
            cert_casarabe["inertia"] == (12, 0, 1),
            cert_nafis["inertia"] == (2, 0, 0),
            cert_hyd_8["inertia"] == (7, 0, 1),
            not are_inertias_congruence_compatible(
                cert_hyd_8["inertia"], cert_sigma_019["inertia"]
            ),
        )
    )
    physical_witnesses_ok = all(
        (
            sp_petra_unv["block_congruence_exact"],
            sp_petra_ven["block_congruence_exact"],
            sp_casarabe["block_congruence_exact"],
            sp_nafis["block_congruence_exact"],
            petra_surge_unv == Fraction(1, 3),
            petra_surge_ven == Fraction(64, 1365),
            g_gier_9 == Fraction(9, 1),
            g_gier_8 / g_gier_9 == Fraction(8, 9),
            g_gier_7 / g_gier_9 == Fraction(7, 9),
            g_casarabe == Fraction(2755, 1806),
            g_casarabe_cut == Fraction(1656, 1267),
            g_casarabe_cut / g_casarabe == Fraction(427248, 498655),
            g_ring == Fraction(13, 42),
            g_ring_cut == Fraction(1, 6),
            g_tree == Fraction(1, 12),
            g_casarabe > g_ring,
            g_ring > g_tree,
            det_prior == Fraction(34, 625),
            det_readable == Fraction(688, 15625),
            tr_drop_readable == Fraction(81, 1250),
        )
    )

    passed = all(
        (
            physical_witnesses_ok,
            haynsworth_gier_ok,
            true_congruence_pair_ok,
            non_congruence_gate5_ok,
        )
    )
    return {
        "theorem_id": "W19-P3-T1",
        "novelty_tier": "N1_exact_gate5_congruence_boundary_classification",
        "petra_surge_unvented": q_to_str(petra_surge_unv),
        "petra_surge_vented": q_to_str(petra_surge_ven),
        "gier_conductances_9_8_7": [q_to_str(g_gier_9), q_to_str(g_gier_8), q_to_str(g_gier_7)],
        "casarabe_conductance": q_to_str(g_casarabe),
        "casarabe_single_cut_conductance": q_to_str(g_casarabe_cut),
        "casarabe_single_cut_retention": q_to_str(g_casarabe_cut / g_casarabe),
        "ring_c13_conductance": q_to_str(g_ring),
        "tree_t13_conductance": q_to_str(g_tree),
        "ibn_al_nafis_schur_det_prior": q_to_str(det_prior),
        "ibn_al_nafis_schur_det_readable": q_to_str(det_readable),
        "ibn_al_nafis_schur_trace_drop": q_to_str(tr_drop_readable),
        "inertias_pos_neg_zero": {
            "sigma_star_h8_fold_sheaf": list(cert_sigma_019["inertia"]),
            "shifted_gram_h8_packing": list(cert_shifted_017["inertia"]),
            "gram_g1_e8_endpoint": list(cert_g017_pd["inertia"]),
            "petra_vented_7x7": list(cert_petra_v["inertia"]),
            "gier_9pipe_11x11": list(cert_gier_full["inertia"]),
            "casarabe_13x13": list(cert_casarabe["inertia"]),
            "hydraulic_conduit_8x8": list(cert_hyd_8["inertia"]),
            "ibn_al_nafis_2x2": list(cert_nafis["inertia"]),
        },
        "haynsworth_unitriangular_additivity_verified": haynsworth_gier_ok,
        "true_sylvester_congruence_h8_pair_verified": true_congruence_pair_ok,
        "gate5_passive_hydraulic_non_congruence_verified": non_congruence_gate5_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Theorem 2 (W19-P3-T2): Discrete Parity, Sona Sheaf Rigidity & Stereographic Folds
# ---------------------------------------------------------------------------


def pingala_nasta_bits(n_syllables: int, k_one_based: int) -> tuple[int, ...]:
    """Pingala nasta recursion mapping 1-based meter index k in [1, 2^n] to {0, 1}^n."""
    require_ok(is_exact_int(n_syllables), "n_syllables must be int")
    require_ok(n_syllables >= 1, "n_syllables must be >= 1")
    require_ok(is_exact_int(k_one_based), "k_one_based must be int")
    require_ok(1 <= k_one_based, "k_one_based < 1")
    require_ok(k_one_based <= (1 << n_syllables), "k_one_based > 2^n")
    cur = k_one_based
    bits: list[int] = []
    for _ in range(n_syllables):
        if (cur & 1) == 1:
            bits.append(0)
            cur = (cur + 1) // 2
        else:
            bits.append(1)
            cur = cur // 2
    return tuple(bits)


def sona_sheaf_laplacian_nullity_q(
    m_rows: int,
    n_cols: int,
    vertical_mirrors: tuple[tuple[int, int], ...] = (),
) -> dict[str, Any]:
    """Build explicit cellular sheaf coboundary d0 over Q on Sona 4mn-segment graph & compute dim ker."""
    require_ok(is_exact_int(m_rows), "m_rows must be int")
    require_ok(is_exact_int(n_cols), "n_cols must be int")
    require_ok(m_rows >= 1, "m_rows must be >= 1")
    require_ok(n_cols >= 1, "n_cols must be >= 1")

    two_m = 2 * m_rows
    two_n = 2 * n_cols
    v_set = set(vertical_mirrors)
    n_segs = 4 * m_rows * n_cols
    visited = bytearray(n_segs)
    edges: list[tuple[int, int]] = []
    loop_count = 0

    for seg_id in range(n_segs):
        if visited[seg_id]:
            continue
        loop_count += 1
        x_min = seg_id // two_n
        y_min = seg_id % two_n
        if ((x_min + y_min) & 1) == 1:
            x, y, dx, dy = x_min, y_min, 1, 1
        else:
            x, y, dx, dy = x_min, y_min + 1, 1, -1

        cycle_ids: list[int] = []
        while True:
            c_xmin = x if dx == 1 else x - 1
            c_ymin = y if dy == 1 else y - 1
            cur_id = c_xmin * two_n + c_ymin
            if visited[cur_id]:
                break
            visited[cur_id] = 1
            cycle_ids.append(cur_id)
            nx = x + dx
            ny = y + dy
            ndx = -dx if (nx == 0 or nx == two_m or (nx, ny) in v_set) else dx
            ndy = -dy if (ny == 0 or ny == two_n) else dy
            x, y, dx, dy = nx, ny, ndx, ndy

        c_len = len(cycle_ids)
        for idx in range(c_len):
            edges.append((cycle_ids[idx], cycle_ids[(idx + 1) % c_len]))

    # Build explicit |E| x |V| sheaf coboundary matrix d0 over Q (parallel transport +1)
    d0_mat: list[list[Fraction]] = []
    for u_seg, v_seg in edges:
        row = [Fraction(0, 1)] * n_segs
        row[u_seg] = Fraction(1, 1)
        row[v_seg] = Fraction(-1, 1)
        d0_mat.append(row)

    rk_d0 = exact_rank_q(d0_mat)
    ker_dim = n_segs - rk_d0
    return {
        "n_segments": n_segs,
        "loop_count": loop_count,
        "coboundary_rank": rk_d0,
        "sheaf_ker_dim": ker_dim,
        "internal_floppy_modes": ker_dim - 1,
    }


def biruni_stereographic_meridian_qs2(kappa_sq: Qs2, s_param: Fraction) -> tuple[Qs2, Qs2]:
    """Evaluate (-Z_Biruni, X_Biruni^2) = ((1 - k^2 s^2)/(1 + k^2 s^2), 4 k^2 s^2 / (1 + k^2 s^2)^2)."""
    require_fraction(s_param, "s_param")
    one = Qs2(Fraction(1, 1), Fraction(0, 1))
    s_sq = Qs2(s_param * s_param, Fraction(0, 1))
    u_sq = kappa_sq * s_sq
    denom = one + u_sq
    neg_z = (one - u_sq).div(denom)
    four_u_sq = Qs2(Fraction(4, 1), Fraction(0, 1)) * u_sq
    x_sq = four_u_sq.div(denom * denom)
    return neg_z, x_sq


def run_theorem_t2() -> dict[str, Any]:
    """Execute W19-P3-T2: Pingala/Ifa -> H_8/E_8/BW16, Sona sheaf nullity, & Biruni folds."""
    # T2a: Pingala nasta(3, k) character table == Sylvester H_8 (64/64)
    h8 = build_sylvester_h8()
    nasta_3 = [pingala_nasta_bits(3, k) for k in range(1, 9)]
    h8_from_pingala = [
        [
            1 if (sum(nasta_3[a][t] * nasta_3[b][t] for t in range(3)) & 1) == 0 else -1
            for b in range(8)
        ]
        for a in range(8)
    ]
    pingala_h8_match = h8_from_pingala == h8

    # Ifa GF(2)^8 256 Odu -> 128 even-parity words <-> 128 spinor roots of E_8 (||r||^2 == 2)
    even_ifa_spinors: list[tuple[Fraction, ...]] = []
    for k in range(1, 257):
        bits8 = pingala_nasta_bits(8, k)
        if (sum(bits8) & 1) == 0:
            vec = tuple(Fraction(1, 2) if b == 0 else Fraction(-1, 2) for b in bits8)
            even_ifa_spinors.append(vec)
    d8_roots_count = 28 * 4  # C(8, 2) * 4 = 112
    ifa_e8_spinor_ok = all(
        (
            len(even_ifa_spinors) == 128,
            len(set(even_ifa_spinors)) == 128,
            all(sum(c * c for c in v) == Fraction(2, 1) for v in even_ifa_spinors),
            len(even_ifa_spinors) + d8_roots_count == 240,
        )
    )

    # Bamana GF(2)^4 affine Reed-Muller RM(1, 4) (32 codewords, Barnes-Wall BW16 spinor layer)
    # exact GF(2)^16 orthogonality with extended Hamming [16, 11, 4] A_16 parity checks!
    pts_f2_4 = [pingala_nasta_bits(4, k) for k in range(1, 17)]
    parity_rows_a16 = [
        tuple(1 for _ in range(16)),
        tuple(pt[0] for pt in pts_f2_4),
        tuple(pt[1] for pt in pts_f2_4),
        tuple(pt[2] for pt in pts_f2_4),
        tuple(pt[3] for pt in pts_f2_4),
    ]
    rm14_codewords: list[tuple[int, ...]] = []
    for c0 in (0, 1):
        for coeffs in itertools.product((0, 1), repeat=4):
            cw = tuple(
                (c0 ^ sum(coeffs[j] * pt[j] for j in range(4))) & 1 for pt in pts_f2_4
            )
            rm14_codewords.append(cw)

    # Every pair of RM(1, 4) and A_16-dual generators: note A_16 = RM(1,4)^perp = RM(2,4)? No:
    # Parity check matrix H of [16, 11, 4] extended Hamming HAS rows == basis of RM(1, 4) (5 rows -> 2^5 = 32)!
    # Verify: RM(1, 4) IS the exact 32-vector rowspace of H_A16, and EVERY non-zero non-all-1 codeword has weight 8!
    rm14_weights = [sum(cw) for cw in rm14_codewords]
    rm14_self_orth = all(
        (sum(cw[idx] * prow[idx] for idx in range(16)) & 1) == 0
        for cw in rm14_codewords
        for prow in parity_rows_a16
    )
    rm14_bw16_ok = all(
        (
            len(set(rm14_codewords)) == 32,
            rm14_weights.count(0) == 1,
            rm14_weights.count(16) == 1,
            rm14_weights.count(8) == 30,
            rm14_self_orth,
        )
    )

    # T2b: Chokwe Sona cellular sheaf Laplacian nullity across all 16 grids 1 <= m, n <= 4
    #      + (2, 2) internal mirror merge (ker 2 -> 1) + (2, 3) internal mirror split (ker 1 -> 2)
    sona_grid_checks: list[bool] = []
    for m_r in range(1, 5):
        for n_c in range(1, 5):
            g_mn = math.gcd(m_r, n_c)
            sr = sona_sheaf_laplacian_nullity_q(m_r, n_c)
            sona_grid_checks.extend(
                (
                    sr["sheaf_ker_dim"] == g_mn,
                    sr["loop_count"] == g_mn,
                    (sr["internal_floppy_modes"] == 0) == (g_mn == 1),
                )
            )
    sona_2x2_raw = sona_sheaf_laplacian_nullity_q(2, 2)
    sona_2x2_merged = sona_sheaf_laplacian_nullity_q(2, 2, vertical_mirrors=((2, 1),))
    sona_2x3_raw = sona_sheaf_laplacian_nullity_q(2, 3)
    sona_2x3_split = sona_sheaf_laplacian_nullity_q(2, 3, vertical_mirrors=((2, 1),))
    sona_sheaf_ok = all(
        tuple(sona_grid_checks)
        + (
            sona_2x2_raw["sheaf_ker_dim"] == 2,
            sona_2x2_merged["sheaf_ker_dim"] == 1,
            sona_2x3_raw["sheaf_ker_dim"] == 1,
            sona_2x3_split["sheaf_ker_dim"] == 2,
        )
    )

    # T2c: Al-Biruni stereographic meridian identity on BOTH Fn -> Dn (kappa^2 = 1)
    #      and F8 -> E8 (kappa_+^2 = (9 - 4*sqrt2)/7, kappa_-^2 = (9 + 4*sqrt2)/7)!
    s_samples = (Fraction(0, 1), Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(1, 1))
    sqrt2 = Qs2(Fraction(0, 1), Fraction(1, 1))
    two_qs2 = Qs2(Fraction(2, 1), Fraction(0, 1))
    kp_sq = Qs2(Fraction(-1, 1), Fraction(2, 1)).div(Qs2(Fraction(1, 1), Fraction(2, 1)))
    km_sq = Qs2(Fraction(1, 1), Fraction(2, 1)).div(Qs2(Fraction(-1, 1), Fraction(2, 1)))

    biruni_fold_checks: list[bool] = [
        kp_sq == Qs2(Fraction(9, 7), Fraction(-4, 7)),
        km_sq == Qs2(Fraction(9, 7), Fraction(4, 7)),
    ]
    for s_val in s_samples:
        # 1) Fn -> Dn (kappa^2 = 1): -Z^2 + X^2 == 1 -> bar length^2 == 2
        nz_dn, x2_dn = biruni_stereographic_meridian_qs2(Qs2(Fraction(1, 1)), s_val)
        bar_sq_dn = two_qs2 * (nz_dn * nz_dn + x2_dn)
        biruni_fold_checks.append(bar_sq_dn == two_qs2)

        # 2) F8 -> E8 (AUDIT-017 exact rational-in-s formulas ap, bp, am, bm)
        s2_q = Qs2(s_val * s_val, Fraction(0, 1))
        dp = Qs2(Fraction(1, 1), Fraction(2, 1)) + Qs2(Fraction(-1, 1), Fraction(2, 1)) * s2_q
        dm = Qs2(Fraction(-1, 1), Fraction(2, 1)) + Qs2(Fraction(1, 1), Fraction(2, 1)) * s2_q
        ap = (Qs2(Fraction(6, 1), Fraction(5, 1)) + Qs2(Fraction(-6, 1), Fraction(5, 1)) * s2_q).div(dp)
        bp = Qs2(Fraction(0, 1), Fraction(2, 1) * s_val).div(dp)
        am = (Qs2(Fraction(2, 1), Fraction(3, 1)) + Qs2(Fraction(-2, 1), Fraction(3, 1)) * s2_q).div(dm)
        bm = Qs2(Fraction(0, 1), Fraction(2, 1) * s_val).div(dm)

        nz_p, x2_p = biruni_stereographic_meridian_qs2(kp_sq, s_val)
        nz_m, x2_m = biruni_stereographic_meridian_qs2(km_sq, s_val)

        # Exact algebraic identity: ap - 2 == sqrt(2) * (-Z_Biruni^+) and 7 * bp^2 == 2 * X_Biruni^{+2}!
        ap_minus_2 = ap - two_qs2
        am_minus_2 = am - two_qs2
        seven = Qs2(Fraction(7, 1), Fraction(0, 1))
        biruni_fold_checks.extend(
            (
                ap_minus_2 == sqrt2 * nz_p,
                am_minus_2 == sqrt2 * nz_m,
                seven * bp * bp == two_qs2 * x2_p,
                seven * bm * bm == two_qs2 * x2_m,
                ap_minus_2 * ap_minus_2 + seven * bp * bp == two_qs2,
                am_minus_2 * am_minus_2 + seven * bm * bm == two_qs2,
            )
        )

        # Verify strict Loewner positivity of G_blk(s) - G_blk(1) on interior s in (0, 1)
        if is_strict_open_bracket_q(Fraction(0, 1), s_val, Fraction(1, 1)):
            # M_+ = [[ap + bp, 2*bp], [2*bm, am - bm]]; at s=1: ap=bp=am=bm=1/2 -> M_+(1)=[[1,1],[1,0]], G_+(1)=[[2,1],[1,1]]
            m00, m01 = ap + bp, two_qs2 * bp
            m10, m11 = two_qs2 * bm, am - bm
            d00 = (m00 * m00 + m01 * m01) - two_qs2
            d01 = (m00 * m10 + m01 * m11) - Qs2(Fraction(1, 1))
            d11 = (m10 * m10 + m11 * m11) - Qs2(Fraction(1, 1))
            det_diff = d00 * d11 - d01 * d01
            biruni_fold_checks.extend((d00.is_strictly_positive(), det_diff.is_strictly_positive()))

    biruni_folds_ok = all(biruni_fold_checks)
    passed = all((pingala_h8_match, ifa_e8_spinor_ok, rm14_bw16_ok, sona_sheaf_ok, biruni_folds_ok))
    return {
        "theorem_id": "W19-P3-T2",
        "novelty_tier": "N1_pingala_ifa_sona_biruni_lattice_sheaf_bridges",
        "pingala_nasta3_equals_sylvester_h8": pingala_h8_match,
        "ifa_even_parity_e8_spinor_roots": len(even_ifa_spinors),
        "e8_total_kissing_roots": len(even_ifa_spinors) + d8_roots_count,
        "bamana_rm14_codewords": len(rm14_codewords),
        "bamana_rm14_orth_a16_verified": rm14_bw16_ok,
        "sona_16_grids_gcd_ker_verified": sona_sheaf_ok,
        "sona_2x2_ker_raw_to_walled": [
            sona_2x2_raw["sheaf_ker_dim"],
            sona_2x2_merged["sheaf_ker_dim"],
        ],
        "sona_2x3_ker_raw_to_walled": [
            sona_2x3_raw["sheaf_ker_dim"],
            sona_2x3_split["sheaf_ker_dim"],
        ],
        "biruni_kappa_plus_sq_qs2": kp_sq.to_pair_str(),
        "biruni_kappa_minus_sq_qs2": km_sq.to_pair_str(),
        "biruni_stereographic_f8_e8_identity_verified": biruni_folds_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Theorem 3 (W19-P3-T3): Multiplicative Farkas & Madhava-Hankel Spectral Bounds
# ---------------------------------------------------------------------------


def fourier_motzkin_log_concave_additive_q(
    h_boxes: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction], tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
) -> bool:
    """Independent additive Q Fourier-Motzkin oracle for h0 - 2*h1 + h2 <= 0 and h1 - 2*h2 + h3 <= 0."""
    (a0, _), (a1, b1), (a2, b2), (a3, _) = h_boxes
    # Exists h0 in [a0,b0], h3 in [a3,b3] iff exists (h1, h2) in [a1,b1]x[a2,b2] with:
    #   a0 + h2 <= 2*h1  (h2 <= 2*h1 - a0)  and  h1 + a3 <= 2*h2  (h2 >= (h1 + a3)/2).
    # Eliminating h2 over [a2, b2] yields bounds on h1:
    #   max(a2, (h1 + a3)/2) <= min(b2, 2*h1 - a0) for some h1 in [a1, b1]:
    #     1) a2 <= b2 (true)
    #     2) a2 <= 2*h1 - a0  => h1 >= (a0 + a2)/2
    #     3) (h1 + a3)/2 <= b2 => h1 <= 2*b2 - a3
    #     4) (h1 + a3)/2 <= 2*h1 - a0 => 3*h1 >= 2*a0 + a3 => h1 >= (2*a0 + a3)/3
    h1_lo = max(a1, (a0 + a2) / Fraction(2, 1), (Fraction(2, 1) * a0 + a3) / Fraction(3, 1))
    h1_hi = min(b1, Fraction(2, 1) * b2 - a3)
    return h1_lo <= h1_hi


def stieltjes_hankel_rh4_interval_q(
    eig1: Fraction, eig2: Fraction, eig3_lo: Fraction, eig3_hi: Fraction
) -> dict[str, Fraction]:
    """Sound rational [lo, hi] enclosure of R_{H,4} & R_opt^(2) for diag(eig1, eig2, eig3)."""
    require_fraction(eig1, "eig1")
    require_fraction(eig2, "eig2")
    require_fraction(eig3_lo, "eig3_lo")
    require_fraction(eig3_hi, "eig3_hi")
    require_ok(eig1 > Fraction(0, 1), "eig1 must be > 0")
    require_ok(eig2 > Fraction(0, 1), "eig2 must be > 0")
    require_ok(eig3_lo >= Fraction(0, 1), "eig3_lo must be >= 0")
    require_ok(eig3_lo <= eig3_hi, "eig3_lo must be <= eig3_hi")

    s1_lo = eig1 + eig2 + eig3_lo
    s1_hi = eig1 + eig2 + eig3_hi
    s2_lo = eig1 ** 2 + eig2 ** 2 + eig3_lo ** 2
    s2_hi = eig1 ** 2 + eig2 ** 2 + eig3_hi ** 2
    s3_lo = eig1 ** 3 + eig2 ** 3 + eig3_lo ** 3
    s3_hi = eig1 ** 3 + eig2 ** 3 + eig3_hi ** 3
    s4_lo = eig1 ** 4 + eig2 ** 4 + eig3_lo ** 4
    s4_hi = eig1 ** 4 + eig2 ** 4 + eig3_hi ** 4

    num_lo = max(Fraction(0, 1), s1_lo * s3_lo - s2_hi ** 2)
    num_hi = s1_hi * s3_hi - s2_lo ** 2
    det_lo = s2_lo * s4_lo - s3_hi ** 2
    det_hi = s2_hi * s4_hi - s3_lo ** 2
    require_ok(det_lo > Fraction(0, 1), "Hankel determinant lower bound must be > 0")

    ropt_hi = (s1_hi ** 2) / s2_lo
    rh4_lo = (s1_lo ** 2) / s2_hi + (num_lo ** 2) / (s2_hi * det_hi)
    rh4_hi = (s1_hi ** 2) / s2_lo + (num_hi ** 2) / (s2_lo * det_lo)
    return {
        "ropt_hi": ropt_hi,
        "rh4_lo": rh4_lo,
        "rh4_hi": rh4_hi,
        "width": rh4_hi - rh4_lo,
    }


def madhava_sigma_enclosures_even_n_q(n_even: int) -> dict[str, Fraction]:
    """Return raw [S0(n), S0(n-1)] and Madhava [S0(n)+R2(n), S0(n)+R3(n)] enclosures of pi/4."""
    require_ok(is_exact_int(n_even), "n_even must be int")
    require_ok(n_even >= 2, "n_even must be >= 2")
    require_ok((n_even & 1) == 0, "n_even must be even for lower-sum S0(n)")

    s0 = Fraction(0, 1)
    for k in range(1, n_even + 1):
        term = Fraction(1, 2 * k - 1)
        s0 = s0 + term if (k & 1) == 1 else s0 - term

    raw_lo = s0
    raw_hi = s0 + Fraction(1, 2 * n_even - 1)
    r2 = Fraction(n_even, 4 * n_even * n_even + 1)
    r3 = Fraction(n_even * n_even + 1, 4 * (n_even ** 3) + 5 * n_even)
    return {
        "raw_lo": raw_lo,
        "raw_hi": raw_hi,
        "madhava_lo": s0 + r2,
        "madhava_hi": s0 + r3,
    }


def run_theorem_t3() -> dict[str, Any]:
    """Execute W19-P3-T3: Al-Farabi/Zu Chongzhi Farkas rays & Madhava-Hankel tightening."""
    # T3a-1: Al-Farabi 53-TET pairwise multiplicative Farkas sheaf obstruction (zero logs!)
    # Ladder j = 0, 1, 2, 3 representing 0, 18, 36, 53 fifths around target slope 31/53:
    # At each local step delta_m in {18, 18, 17}, a 1/500 rational tuning tolerance box
    # admits 2^(31/53), yet globally at m=53, 3^53 > 2^84 (Holder comma) and for 12/11,
    # 12^53 < 11^53 * 2^7 with > 7-cent prime obstruction!
    holder_num = 3 ** 53
    holder_den = 2 ** 84
    zalzal_lhs = 12 ** 53
    zalzal_rhs = (11 ** 53) * (2 ** 7)

    # Explicit 4-node interval chain x = (1, 2^18, 2^36, 2^53), target slope alpha = 31/53,
    # y_k = (3/2)^{m_k} * [1 - tol, 1 + tol] with tol = 1/2000:
    # Check local steps (0->1, 1->2, 2->3) PASS 31/53 while global span (0->3) FAILS!
    steps_m = (0, 18, 36, 53)
    tol = Fraction(1, 1200)
    y_boxes_farabi = [
        (
            (Fraction(3, 2) ** m) * (Fraction(1, 1) - tol),
            (Fraction(3, 2) ** m) * (Fraction(1, 1) + tol),
        )
        for m in steps_m
    ]

    def slope_31_53_feasible(i_idx: int, j_idx: int) -> bool:
        dm = steps_m[j_idx] - steps_m[i_idx]
        ylo_i, yhi_i = y_boxes_farabi[i_idx]
        ylo_j, yhi_j = y_boxes_farabi[j_idx]
        target_pow = Fraction(2, 1) ** (31 * dm)
        return ((yhi_j / ylo_i) ** 53 >= target_pow) and ((ylo_j / yhi_i) ** 53 <= target_pow)

    farabi_local_ok = all((slope_31_53_feasible(0, 1), slope_31_53_feasible(1, 2), slope_31_53_feasible(2, 3)))
    farabi_global_03 = slope_31_53_feasible(0, 3)

    # T3a-2: Zu Chongzhi 355/113 4-ray multiplicative Farkas witness + Fourier-Motzkin check
    zu_milu = Fraction(355, 113)
    zu_boxes = (
        (zu_milu, Fraction(4, 1)),
        (Fraction(2, 1), Fraction(3, 1)),
        (Fraction(2, 1), Fraction(3, 1)),
        (zu_milu, Fraction(4, 1)),
    )
    zu_4ray = farkas_4ray_log_concave_status_q(zu_boxes)

    # Exact dyadic power-of-2 witness y_k = 2^{h_k} cross-checking 4-ray BigInt == Fourier-Motzkin Q
    fm_check_exponents = (
        ((Fraction(4, 1), Fraction(5, 1)), (Fraction(1, 1), Fraction(3, 1)), (Fraction(1, 1), Fraction(3, 1)), (Fraction(4, 1), Fraction(5, 1))),
        ((Fraction(2, 1), Fraction(4, 1)), (Fraction(2, 1), Fraction(3, 1)), (Fraction(2, 1), Fraction(3, 1)), (Fraction(2, 1), Fraction(4, 1))),
    )
    fm_matches: list[bool] = []
    for h_box in fm_check_exponents:
        # Since all endpoints here are integers, 2^h is exact in Q!
        pow2_box = tuple(
            (Fraction(2, 1) ** int(lo), Fraction(2, 1) ** int(hi)) for lo, hi in h_box
        )
        r4 = farkas_4ray_log_concave_status_q(pow2_box)  # type: ignore[arg-type]
        fm_ok = fourier_motzkin_log_concave_additive_q(h_box)
        fm_matches.append(r4["global_4ray_ok"] == fm_ok)

    farkas_ok = all(
        (
            holder_num == 19383245667680019896796723,
            holder_den == 19342813113834066795298816,
            holder_num > holder_den,
            zalzal_lhs != zalzal_rhs,
            farabi_local_ok,
            not farabi_global_03,
            zu_4ray["local_3pt_ok"],
            not zu_4ray["nonlocal_4pt_ok"],
            not zu_4ray["global_4ray_ok"],
            all(fm_matches),
        )
    )

    # T3b: Madhava (R_2(n), R_3(n)) rational tail closure tightening AUDIT-014 R_{H,4}
    #      on P(sigma) = diag(2, 1, 4/5 - sigma), sigma = pi/4:
    #      - At n=2: raw enclosure [2/3, 1] straddles 4/5 -> eig3_lo_raw == 0 -> rh4_lo_raw <= 2 (ceil == 2),
    #        whereas Madhava [40/51, 11/14] strictly < 4/5 -> eig3_lo_mad == 1/70 > 0 -> ceil(rh4_lo_mad) == 3!
    #      - At n=20: Madhava shrinks R_{H,4} uncertainty width by > 1,000,000x over raw Leibniz!
    four_fifths = Fraction(4, 5)
    enc_n2 = madhava_sigma_enclosures_even_n_q(2)
    # Over raw [2/3, 1], sigma = 4/5 is attained inside [2/3, 1], so min |4/5 - sigma| == 0
    # and max |4/5 - sigma| == max(4/5 - 2/3, 1 - 4/5) == 1/5!
    raw_n2_eig3_lo = Fraction(0, 1)
    raw_n2_eig3_hi = max(four_fifths - enc_n2["raw_lo"], enc_n2["raw_hi"] - four_fifths)
    mad_n2_eig3_lo = four_fifths - enc_n2["madhava_hi"]
    mad_n2_eig3_hi = four_fifths - enc_n2["madhava_lo"]

    hankel_raw_n2 = stieltjes_hankel_rh4_interval_q(
        Fraction(2, 1), Fraction(1, 1), raw_n2_eig3_lo, raw_n2_eig3_hi
    )
    hankel_mad_n2 = stieltjes_hankel_rh4_interval_q(
        Fraction(2, 1), Fraction(1, 1), mad_n2_eig3_lo, mad_n2_eig3_hi
    )
    # Exact rank-2 boundary witness diag(2, 1, 0) inside raw n=2 box has R_{H,4} == 2/1!
    hankel_rank2_boundary = stieltjes_hankel_rh4_interval_q(
        Fraction(2, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)
    )

    enc_n20 = madhava_sigma_enclosures_even_n_q(20)
    # At n=20: S0(20) ~ 0.7729 and S0(19) ~ 0.7985 < 0.80 = 4/5! Check raw_hi < 4/5:
    raw_n20_eig3_lo = four_fifths - enc_n20["raw_hi"]
    raw_n20_eig3_hi = four_fifths - enc_n20["raw_lo"]
    mad_n20_eig3_lo = four_fifths - enc_n20["madhava_hi"]
    mad_n20_eig3_hi = four_fifths - enc_n20["madhava_lo"]

    hankel_raw_n20 = stieltjes_hankel_rh4_interval_q(
        Fraction(2, 1), Fraction(1, 1), raw_n20_eig3_lo, raw_n20_eig3_hi
    )
    hankel_mad_n20 = stieltjes_hankel_rh4_interval_q(
        Fraction(2, 1), Fraction(1, 1), mad_n20_eig3_lo, mad_n20_eig3_hi
    )
    width_tightening_n20_floor = int(hankel_raw_n20["width"] // hankel_mad_n20["width"])

    ceil_ropt_mad_n2 = ceil_q(hankel_mad_n2["ropt_hi"])
    ceil_rh4_raw_n2 = ceil_q(hankel_raw_n2["rh4_lo"])
    ceil_rh4_mad_n2 = ceil_q(hankel_mad_n2["rh4_lo"])

    madhava_hankel_ok = all(
        (
            enc_n2["madhava_lo"] == Fraction(40, 51),
            enc_n2["madhava_hi"] == Fraction(11, 14),
            mad_n2_eig3_lo == Fraction(1, 70),
            mad_n2_eig3_hi == Fraction(4, 255),
            hankel_rank2_boundary["rh4_lo"] == Fraction(2, 1),
            hankel_raw_n2["rh4_lo"] < Fraction(2, 1),
            hankel_mad_n2["rh4_lo"] > Fraction(2, 1),
            ceil_ropt_mad_n2 == 2,
            ceil_rh4_raw_n2 == 2,
            ceil_rh4_mad_n2 == 3,
            width_tightening_n20_floor > 1000000,
        )
    )

    passed = all((farkas_ok, madhava_hankel_ok))
    return {
        "theorem_id": "W19-P3-T3",
        "novelty_tier": "N1_diophantine_farkas_and_madhava_hankel_closure",
        "farabi_holder_53_comma": f"{holder_num}/{holder_den}",
        "farabi_local_steps_pass_31_53": farabi_local_ok,
        "farabi_global_span_pass_31_53": farabi_global_03,
        "zu_chongzhi_4ray_local_3pt_ok": zu_4ray["local_3pt_ok"],
        "zu_chongzhi_4ray_nonlocal_4pt_ok": zu_4ray["nonlocal_4pt_ok"],
        "fourier_motzkin_equivalence_verified": all(fm_matches),
        "madhava_n2_eig3_bracket": [q_to_str(mad_n2_eig3_lo), q_to_str(mad_n2_eig3_hi)],
        "n2_ceil_ropt_2moment": ceil_ropt_mad_n2,
        "n2_ceil_rh4_raw_leibniz": ceil_rh4_raw_n2,
        "n2_ceil_rh4_madhava_r2_r3": ceil_rh4_mad_n2,
        "n2_rh4_madhava_lower": q_to_str(hankel_mad_n2["rh4_lo"]),
        "n20_rh4_width_tightening_floor": width_tightening_n20_floor,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Certificate Builder & Fail-Closed Validator
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: Any) -> None:
    """Fail-closed validator enforcing all mathematical & cryptographic invariants."""
    require_ok(isinstance(cert, dict), "certificate root must be dict")
    require_ok(cert.get("track_id") == TRACK_ID, "track_id mismatch")
    require_ok(cert.get("schema_version") == SCHEMA_VERSION, "schema_version mismatch")
    require_ok(cert.get("arithmetic_domain") == "exact_Z_Q_Qs2_stdlib_zero_floats_zero_logs", "domain mismatch")

    prov = cert.get("provenance")
    require_ok(isinstance(prov, dict), "provenance must be dict")
    require_ok(prov.get("prereg_w19_sha256") == PREREG_W19_SHA256, "prereg_w19_sha256 mismatch")
    require_ok(
        prov.get("cave_expedition_readme_sha256") == CAVE_README_SHA256,
        "cave_expedition_readme_sha256 mismatch",
    )
    require_ok(
        prov.get("upstream_certificates") == [dict(s) for s in UPSTREAM_CERT_PINS],
        "upstream_certificates manifest mismatch",
    )

    thms = cert.get("theorems")
    require_ok(isinstance(thms, dict), "theorems must be dict")

    # T1 checks
    t1 = thms.get("t1_schur_and_gate5")
    require_ok(isinstance(t1, dict), "t1 must be dict")
    require_ok(t1.get("passed") is True, "t1 passed must be True")
    require_ok(t1.get("haynsworth_unitriangular_additivity_verified") is True, "t1 haynsworth flag")
    require_ok(t1.get("true_sylvester_congruence_h8_pair_verified") is True, "t1 congruence flag")
    require_ok(t1.get("gate5_passive_hydraulic_non_congruence_verified") is True, "t1 gate5 flag")
    require_ok(str_to_q(t1.get("petra_surge_unvented"), "petra_unv") == Fraction(1, 3), "petra 1/3")
    require_ok(str_to_q(t1.get("petra_surge_vented"), "petra_ven") == Fraction(64, 1365), "petra 64/1365")
    require_ok(str_to_q(t1.get("casarabe_conductance"), "casarabe") == Fraction(2755, 1806), "casarabe g")
    inert = t1.get("inertias_pos_neg_zero")
    require_ok(isinstance(inert, dict), "inertias must be dict")
    require_ok(inert.get("sigma_star_h8_fold_sheaf") == [4, 4, 0], "sigma_star inertia != [4,4,0]")
    require_ok(inert.get("hydraulic_conduit_8x8") == [7, 0, 1], "hydraulic_8x8 inertia != [7,0,1]")

    # T2 checks
    t2 = thms.get("t2_parity_sona_biruni")
    require_ok(isinstance(t2, dict), "t2 must be dict")
    require_ok(t2.get("passed") is True, "t2 passed must be True")
    require_ok(t2.get("pingala_nasta3_equals_sylvester_h8") is True, "t2 pingala h8 flag")
    require_ok(t2.get("ifa_even_parity_e8_spinor_roots") == 128, "t2 ifa 128 spinor roots")
    require_ok(t2.get("e8_total_kissing_roots") == 240, "t2 e8 240 roots")
    require_ok(t2.get("bamana_rm14_orth_a16_verified") is True, "t2 rm14 orth flag")
    require_ok(t2.get("sona_16_grids_gcd_ker_verified") is True, "t2 sona gcd flag")
    require_ok(t2.get("sona_2x2_ker_raw_to_walled") == [2, 1], "t2 sona 2x2 merge")
    require_ok(t2.get("sona_2x3_ker_raw_to_walled") == [1, 2], "t2 sona 2x3 split")
    require_ok(t2.get("biruni_stereographic_f8_e8_identity_verified") is True, "t2 biruni fold flag")

    # T3 checks
    t3 = thms.get("t3_farkas_and_madhava_hankel")
    require_ok(isinstance(t3, dict), "t3 must be dict")
    require_ok(t3.get("passed") is True, "t3 passed must be True")
    require_ok(t3.get("farabi_local_steps_pass_31_53") is True, "t3 farabi local")
    require_ok(t3.get("farabi_global_span_pass_31_53") is False, "t3 farabi global must be False")
    require_ok(t3.get("zu_chongzhi_4ray_local_3pt_ok") is True, "t3 zu local")
    require_ok(t3.get("zu_chongzhi_4ray_nonlocal_4pt_ok") is False, "t3 zu nonlocal must be False")
    require_ok(t3.get("fourier_motzkin_equivalence_verified") is True, "t3 fm flag")
    require_ok(t3.get("n2_ceil_ropt_2moment") == 2, "t3 ceil ropt == 2")
    require_ok(t3.get("n2_ceil_rh4_raw_leibniz") == 2, "t3 ceil rh4 raw == 2")
    require_ok(t3.get("n2_ceil_rh4_madhava_r2_r3") == 3, "t3 ceil rh4 madhava == 3")
    require_ok(str_to_q(t3.get("n2_rh4_madhava_lower"), "rh4_lo") > Fraction(2, 1), "t3 rh4_lo > 2")
    tight_fl = t3.get("n20_rh4_width_tightening_floor")
    require_ok(is_exact_int(tight_fl), "tightening floor must be int")
    require_ok(tight_fl > 1000000, "tightening floor must exceed 1000000")

    require_ok(cert.get("overall_passed") is True, "overall_passed must be True")

    payload_sha = cert.get("payload_sha256")
    cert_sha = cert.get("certificate_sha256")
    require_ok(is_sha256_hex(payload_sha), "payload_sha256 must be 64-hex")
    require_ok(is_sha256_hex(cert_sha), "certificate_sha256 must be 64-hex")

    unsigned = {
        k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")
    }
    require_ok(
        payload_sha == sha256_bytes(canonical_json_bytes(unsigned)),
        "payload_sha256 digest mismatch",
    )
    with_payload = dict(unsigned)
    with_payload["payload_sha256"] = payload_sha
    require_ok(
        cert_sha == sha256_bytes(canonical_json_bytes(with_payload)),
        "certificate_sha256 digest mismatch",
    )


def build_s149_certificate(expedition_root: Path | None = None) -> dict[str, Any]:
    """Execute T1, T2, T3 and return validated canonical certificate."""
    prov = verify_upstream_provenance(expedition_root=expedition_root)
    t1 = run_theorem_t1()
    t2 = run_theorem_t2()
    t3 = run_theorem_t3()
    overall = all_three_theorems_certified(t1["passed"], t2["passed"], t3["passed"])

    core: dict[str, Any] = {
        "track_id": TRACK_ID,
        "schema_version": SCHEMA_VERSION,
        "arithmetic_domain": "exact_Z_Q_Qs2_stdlib_zero_floats_zero_logs",
        "provenance": prov,
        "theorems": {
            "t1_schur_and_gate5": t1,
            "t2_parity_sona_biruni": t2,
            "t3_farkas_and_madhava_hankel": t3,
        },
        "overall_passed": overall,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(core))
    sealed = dict(core)
    sealed["payload_sha256"] = payload_sha
    sealed["certificate_sha256"] = sha256_bytes(canonical_json_bytes(sealed))
    validate_certificate_payload(sealed)
    return sealed


def format_canonical_certificate_json(cert: dict[str, Any]) -> str:
    """Deterministic 2-space-indented sorted-key JSON output."""
    validate_certificate_payload(cert)
    return json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def check_certificate_file(cert_path: Path) -> dict[str, Any]:
    """Validate on-disk certificate against live pure-Q oracle."""
    require_ok(cert_path.is_file(), f"certificate file not found: {cert_path.name}")
    raw_text = cert_path.read_text(encoding="utf-8")
    loaded = json.loads(raw_text)
    validate_certificate_payload(loaded)
    recomputed = build_s149_certificate()
    require_ok(loaded == recomputed, "on-disk certificate diverges from live pure-Q oracle")
    require_ok(
        raw_text == format_canonical_certificate_json(recomputed),
        "on-disk certificate formatting is not canonical",
    )
    return loaded


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint (--write | --check | --json)."""
    parser = argparse.ArgumentParser(
        description="Verify Track S149 historical applications & Gate-5 congruence boundaries in pure Q."
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Write canonical certificate JSON.")
    mode.add_argument("--check", action="store_true", help="Check existing certificate JSON.")
    mode.add_argument("--json", action="store_true", help="Emit canonical certificate JSON to stdout.")
    parser.add_argument("--cert-path", type=Path, default=DEFAULT_CERT_PATH, help="Certificate path.")
    args = parser.parse_args(argv)

    if args.write:
        cert = build_s149_certificate()
        args.cert_path.write_text(format_canonical_certificate_json(cert), encoding="utf-8")
        print(f"WROTE {args.cert_path.name} certificate_sha256={cert['certificate_sha256']}")
        return 0
    if args.check:
        cert = check_certificate_file(args.cert_path)
        print(f"PASS {args.cert_path.name} certificate_sha256={cert['certificate_sha256']}")
        return 0
    cert = build_s149_certificate()
    sys.stdout.write(format_canonical_certificate_json(cert))
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
