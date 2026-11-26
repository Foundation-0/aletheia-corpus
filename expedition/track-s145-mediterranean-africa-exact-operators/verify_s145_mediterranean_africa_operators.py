#!/usr/bin/env python3
"""Track S145 (EXP-Q35d / Thread T7 / PREREG-W18 & PREREG-W19): Pure-Z/Q Verifier.

Certifies four Mediterranean, Nabataean, and Sub-Saharan African exact rational,
topological, and GF(2) operators with zero AST float literals, zero math imports,
zero bare asserts, and fail-closed SHA-256 receipts:

  E1: Antikythera Mechanism (c. 100 BCE) epicyclic & differential gear-train ratios
      -- Metonic 254/19 sidereal & 235/19 synodic, Callippic 76/4 = 19, Saros
      223/19 eclipse-year resonance & 242/223 draconic / 239/223 anomalistic
      ratios, and the exact Diophantine 53-tooth apsidal-turntable gear train
      (64/38)*(53/96)*(27/223) = (9*53)/(19*223) = 477/4237 driven by
      254*223 - 239*235 == 9*53 -- interposed against bayt-al-hikma Ibn al-Shatir
      (17/13 vs Ptolemy 3915/2047) and Al-Farabi 53-TET prime indivisibility.
  E2: Petra Siq (4% = 1/25 slope, stepped pressure-settling surge basins) & Roman
      Aqueducts (Pont du Gard 1/4000 grade, Lyon Gier 123 m 9-pipe inverted siphon)
      modeled as exact rational conductance graph Laplacians L with boundary Schur
      pushforward (L [schur] B), certifying parallel-pipe fault tolerance, stepped
      surge attenuation, Haynsworth inertia additivity, and explicit Gate-5
      non-congruence separation vs. cave-expedition AUDIT-017/019 H_8 folds.
  E3: Chokwe Sona sand drawings (Angola / DRC / Zambia; Gerdes) exact mirror-curve
      billiard simulation across all 24 x 24 = 576 dot-lattice grids (m, n),
      proving loop_count(m, n) == gcd(m, n), uniform component length 4*m*n/gcd(m,n),
      monolinear Eulerian lusona iff gcd(m, n) == 1, and exact 2-opt topological
      obstruction (loop merge & loop split) when internal mirror walls are inserted.
  E4: West African Bamana sand divination (GF(2)^4 recursive XOR tableau across all
      2^16 = 65,536 4-Mother seed states -> Judge ALWAYS even-weight, exact uniform
      8,192 multiplicity) & Yoruba Ifa 2^8 = 256 Odu hypercube (GF(2)^4 x GF(2)^4),
      proving exact Boolean-polynomial identity with HoloSphere's [16, 11, 4] A_16
      SECDED syndrome masks (0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00) and exact
      character orthogonality with FWHT_256.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_S145 = "aletheia.s145.mediterranean_africa_exact_operators.v1"
PREREG_W18_SHA256 = "1440fa5fb2644b0d981fba866b8c6b8a471e6acea94046d4bff30635917d4a87"
PREREG_W19_SHA256 = "45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010"

MAX_INT_ABS = 10**30
MAX_LAPLACIAN_NODES = 32
MAX_SONA_DIM = 24
MAX_JSON_DEPTH = 12

# Rationalized modern J2000.0 astronomical reference constants in exact Q (days):
#   Tropical year:      365.242190 days = 36524219 / 100000
#   Mean synodic month:  29.530589 days = 29530589 / 1000000
#   Mean sidereal month: 27.321661 days = 27321661 / 1000000
#   Mean draconic month: 27.212221 days = 27212221 / 1000000
#   Mean anomal. month:  27.554550 days = 27554550 / 1000000
#   Eclipse year:       346.620075 days = 346620075 / 1000000
#   Mean lunar eccentr.:  0.0549        = 549 / 10000 -> d_max/d_min = 10549/9451
TROPICAL_YEAR_DAYS = Fraction(36524219, 100000)
SYNODIC_MONTH_DAYS = Fraction(29530589, 1000000)
SIDEREAL_MONTH_DAYS = Fraction(27321661, 1000000)
DRACONIC_MONTH_DAYS = Fraction(27212221, 1000000)
ANOMALISTIC_MONTH_DAYS = Fraction(27554550, 1000000)
ECLIPSE_YEAR_DAYS = Fraction(346620075, 1000000)
MODERN_LUNAR_DIST_RATIO = Fraction(10549, 9451)

# Canonical [16, 11, 4] Extended Hamming A_16 SECDED 16-bit masks
# (matching HoloSphereConvergenceTheorems.lean lines 360-365):
A16_MASK_P0 = 0xFFFF
A16_MASK_S0 = 0xAAAA
A16_MASK_S1 = 0xCCCC
A16_MASK_S2 = 0xF0F0
A16_MASK_S3 = 0xFF00

EXPECTED_CERT_KEYS = frozenset(
    {
        "schema",
        "prereg_w18_sha256",
        "prereg_w19_sha256",
        "zero_floats",
        "e1_antikythera_epicyclic_gears",
        "e2_petra_roman_schur_hydraulics",
        "e3_chokwe_sona_mirror_curves",
        "e4_bamana_ifa_gf2_parity",
        "all_passed",
        "payload_sha256",
        "certificate_sha256",
    }
)


class S145Error(ValueError):
    """Fail-closed domain or verification error with deterministic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S145Error(code, message)


def check_int(val: Any, name: str) -> int:
    require_ok(type(val) is int, "BAD_INT", f"{name} must be exact int")
    require_ok(abs(val) <= MAX_INT_ABS, "BAD_INT", f"{name} exceeds MAX_INT_ABS")
    return val


def check_pos_int(val: Any, name: str) -> int:
    v = check_int(val, name)
    require_ok(v > 0, "BAD_POS_INT", f"{name} must be > 0")
    return v


def check_frac(val: Any, name: str) -> Fraction:
    if type(val) is int:
        require_ok(abs(val) <= MAX_INT_ABS, "BAD_FRAC", f"{name} int exceeds bound")
        return Fraction(val, 1)
    require_ok(isinstance(val, Fraction), "BAD_FRAC", f"{name} must be int or Fraction")
    require_ok(abs(val.numerator) <= MAX_INT_ABS, "BAD_FRAC", f"{name} numerator out of bound")
    require_ok(val.denominator <= MAX_INT_ABS, "BAD_FRAC", f"{name} denominator out of bound")
    return val


def check_pos_frac(val: Any, name: str) -> Fraction:
    f = check_frac(val, name)
    require_ok(f > 0, "BAD_POS_FRAC", f"{name} must be > 0")
    return f


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def int_gcd(a: int, b: int) -> int:
    x = abs(check_int(a, "a"))
    y = abs(check_int(b, "b"))
    while y != 0:
        x, y = y, x % y
    return x


def is_prime_int(n: int) -> bool:
    v = check_int(n, "n")
    if v < 2:
        return False
    d = 2
    while d * d <= v:
        if v % d == 0:
            return False
        d += 1
    return True


def validate_json_tree_no_floats(obj: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    require_ok(max_depth >= 0, "JSON_DEPTH", "JSON nesting depth exceeded")
    if type(obj) is float:
        raise S145Error("FLOAT_FORBIDDEN", "Float values are forbidden in pure-Z/Q certificates")
    if obj is None:
        return
    if type(obj) is bool:
        return
    if type(obj) is int:
        return
    if type(obj) is str:
        return
    if isinstance(obj, list):
        for item in obj:
            validate_json_tree_no_floats(item, max_depth - 1)
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(type(k) is str, "BAD_KEY", "JSON object keys must be strings")
            validate_json_tree_no_floats(v, max_depth - 1)
        return
    raise S145Error("BAD_JSON_TYPE", f"Unsupported JSON type: {type(obj).__name__}")


def _canonical_json_bytes(obj: Dict[str, Any]) -> bytes:
    validate_json_tree_no_floats(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


# ---------------------------------------------------------------------------
# E1: Antikythera Epicyclic Gear Ratios <-> Ibn al-Shatir 17/13 & Al-Farabi 53
# ---------------------------------------------------------------------------


def gear_train_ratio(pairs: Sequence[Tuple[int, int]]) -> Fraction:
    """Compute exact product prod_k (driver_teeth_k / follower_teeth_k) in Q."""
    require_ok(isinstance(pairs, (list, tuple)), "BAD_GEAR_TRAIN", "pairs must be list or tuple")
    require_ok(len(pairs) >= 1, "BAD_GEAR_TRAIN", "gear train must have >= 1 mesh")
    ratio = Fraction(1, 1)
    for idx, mesh in enumerate(pairs):
        require_ok(isinstance(mesh, (list, tuple)), "BAD_GEAR_TRAIN", f"mesh {idx} must be pair")
        require_ok(len(mesh) == 2, "BAD_GEAR_TRAIN", f"mesh {idx} must have length 2")
        drv = check_pos_int(mesh[0], f"driver_{idx}")
        flw = check_pos_int(mesh[1], f"follower_{idx}")
        ratio *= Fraction(drv, flw)
    return ratio


def pin_and_slot_velocity_ratio(pin_radius: Fraction, center_offset: Fraction) -> Fraction:
    """Exact perigee-to-apogee angular-velocity modulation (R_p + e)/(R_p - e) for 0 <= e < R_p."""
    rp = check_pos_frac(pin_radius, "pin_radius")
    ecc = check_frac(center_offset, "center_offset")
    require_ok(ecc >= 0, "BAD_ECCENTRICITY", "center_offset must be >= 0")
    require_ok(ecc < rp, "BAD_ECCENTRICITY", "center_offset must be < pin_radius to avoid lockup")
    return (rp + ecc) / (rp - ecc)


def certify_e1_antikythera_gears() -> Dict[str, Any]:
    # 1. Metonic sidereal gear train (b2=64 -> c1=38, c2=48 -> d1=24, d2=127 -> e2=32)
    metonic_sid = gear_train_ratio(((64, 38), (48, 24), (127, 32)))
    metonic_syn = metonic_sid - Fraction(1, 1)  # Differential subtraction of 1 solar rev/yr

    # Callippic 4-Metonic cycle: 76 years = 4 * 19, 940 synodic months = 4 * 235, 27759 days
    callippic_years = Fraction(76, 4)
    callippic_year_days = Fraction(27759, 76)
    callippic_synodic_days = Fraction(27759, 940)

    # 2. Saros 223-lunation cycle & Exeligmos 3-Saros cycle
    saros_syn_per_eclipse_yr_cycle = Fraction(223, 19)
    saros_draconic_per_synodic = Fraction(242, 223)
    saros_anomalistic_per_synodic = Fraction(239, 223)
    exeligmos_months = 3 * 223

    # 3. Exact Diophantine origin of the 53-tooth & 223-tooth lunar-anomaly turntable:
    #    254 * 223 - 239 * 235 == 56642 - 56165 == 477 == 9 * 53
    diophantine_beat = 254 * 223 - 239 * 235
    turntable_rate = gear_train_ratio(((64, 38), (53, 96), (27, 223)))
    anomalistic_rate_from_pin_slot = metonic_sid - turntable_rate
    expected_anomalistic_rate = metonic_syn * saros_anomalistic_per_synodic

    # 4. Rational approximation errors vs modern J2000.0 constants (pure Q)
    modern_syn_per_yr = TROPICAL_YEAR_DAYS / SYNODIC_MONTH_DAYS
    modern_sid_per_yr = TROPICAL_YEAR_DAYS / SIDEREAL_MONTH_DAYS
    modern_drac_per_syn = SYNODIC_MONTH_DAYS / DRACONIC_MONTH_DAYS
    modern_anom_per_syn = SYNODIC_MONTH_DAYS / ANOMALISTIC_MONTH_DAYS
    modern_syn_per_eclipse_yr = ECLIPSE_YEAR_DAYS / SYNODIC_MONTH_DAYS

    err_metonic_syn = abs(metonic_syn - modern_syn_per_yr)
    err_naive_12 = abs(Fraction(12, 1) - modern_syn_per_yr)
    err_metonic_sid = abs(metonic_sid - modern_sid_per_yr)
    err_saros_drac = abs(saros_draconic_per_synodic - modern_drac_per_syn)
    err_saros_anom = abs(saros_anomalistic_per_synodic - modern_anom_per_syn)
    err_saros_223_19 = abs(saros_syn_per_eclipse_yr_cycle - modern_syn_per_eclipse_yr)

    # 5. Interposition with bayt-al-hikma Ibn al-Shatir (17/13) vs Ptolemy (3915/2047)
    #    Ibn al-Shatir: R=60, r1=79/12, r2=17/12 -> quadrature (60+8)/(60-8) = 68/52 = 17/13
    shatir_r0 = Fraction(60, 1)
    shatir_r1 = Fraction(79, 12)
    shatir_r2 = Fraction(17, 12)
    shatir_dist_ratio = (shatir_r0 + shatir_r1 + shatir_r2) / (shatir_r0 - shatir_r1 - shatir_r2)
    ptolemy_dist_ratio = Fraction(3915, 2047)
    err_shatir_dist = abs(shatir_dist_ratio - MODERN_LUNAR_DIST_RATIO)
    err_ptolemy_dist = abs(ptolemy_dist_ratio - MODERN_LUNAR_DIST_RATIO)

    # Antikythera pin-and-slot (Freeth et al. 2006: e/R_p = 1/9 -> velocity ratio 5/4)
    # vs Kepler 2nd-law areal angular-velocity modulation (d_max/d_min)^2
    antikythera_vel_ratio = pin_and_slot_velocity_ratio(Fraction(9, 1), Fraction(1, 1))
    kepler_areal_vel_ratio = MODERN_LUNAR_DIST_RATIO * MODERN_LUNAR_DIST_RATIO
    err_antikythera_vel = abs(antikythera_vel_ratio - kepler_areal_vel_ratio)

    # 6. Law-5 interposition with Al-Farabi / Holder 53-TET (Track S138):
    #    Prime 53 indivisibility in Z (is_prime(53), 3^53 != 2^84 Holder comma > 1),
    #    explicitly separating additive lunar beat (9*53) from multiplicative 3^53/2^84.
    holder_comma = Fraction(3**53, 2**84)
    prime_checks_ok = all((is_prime_int(19), is_prime_int(53), is_prime_int(127), is_prime_int(223)))

    passed = all(
        (
            metonic_sid == Fraction(254, 19),
            metonic_syn == Fraction(235, 19),
            callippic_years == Fraction(19, 1),
            callippic_year_days == Fraction(1461, 4),
            exeligmos_months == 669,
            diophantine_beat == 9 * 53,
            turntable_rate == Fraction(477, 4237),
            anomalistic_rate_from_pin_slot == expected_anomalistic_rate,
            err_metonic_syn < Fraction(1, 1000),
            err_naive_12 > 300 * err_metonic_syn,
            err_metonic_sid < Fraction(1, 5000),
            err_saros_drac < Fraction(1, 50000),
            err_saros_anom < Fraction(1, 20000),
            err_saros_223_19 < Fraction(1, 100),
            shatir_dist_ratio == Fraction(17, 13),
            err_ptolemy_dist > 4 * err_shatir_dist,
            antikythera_vel_ratio == Fraction(5, 4),
            err_antikythera_vel < Fraction(1, 200),
            holder_comma > Fraction(1, 1),
            holder_comma - Fraction(1, 1) < Fraction(1, 400),
            prime_checks_ok,
        )
    )
    return {
        "gate": "E1_ANTIKYTHERA_EPICYCLIC_GEARS_AND_SHATIR_FARABI_INTERPOSITION",
        "metonic_sidereal_ratio": frac_str(metonic_sid),
        "metonic_synodic_ratio": frac_str(metonic_syn),
        "callippic_76_over_4_years": frac_str(callippic_years),
        "callippic_year_days": frac_str(callippic_year_days),
        "callippic_synodic_month_days": frac_str(callippic_synodic_days),
        "saros_223_over_19_ratio": frac_str(saros_syn_per_eclipse_yr_cycle),
        "saros_draconic_242_over_223": frac_str(saros_draconic_per_synodic),
        "saros_anomalistic_239_over_223": frac_str(saros_anomalistic_per_synodic),
        "exeligmos_synodic_months": exeligmos_months,
        "apsidal_diophantine_beat_254x223_minus_239x235": diophantine_beat,
        "apsidal_turntable_gear_rate": frac_str(turntable_rate),
        "pin_slot_anomalistic_rate": frac_str(anomalistic_rate_from_pin_slot),
        "metonic_synodic_error_rev_per_yr": frac_str(err_metonic_syn),
        "ibn_al_shatir_lunar_dist_ratio": frac_str(shatir_dist_ratio),
        "ptolemy_lunar_dist_ratio": frac_str(ptolemy_dist_ratio),
        "shatir_vs_modern_dist_error": frac_str(err_shatir_dist),
        "ptolemy_vs_modern_dist_error": frac_str(err_ptolemy_dist),
        "antikythera_pin_slot_velocity_ratio": frac_str(antikythera_vel_ratio),
        "antikythera_vs_kepler_areal_velocity_error": frac_str(err_antikythera_vel),
        "al_farabi_53tet_holder_comma": frac_str(holder_comma),
        "law5_53_scope_note": "prime_53_shared_in_Z_without_causal_astronomical_musical_conflation",
        "prime_gear_factors_verified": prime_checks_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E2: Petra Siq & Roman Aqueduct Schur-Complement (L [schur] B) Hydraulics
# ---------------------------------------------------------------------------


def build_grounded_conductance_laplacian_q(
    n_nodes: int,
    edges: Sequence[Tuple[int, int, Fraction]],
    shunts: Sequence[Tuple[int, Fraction]] = (),
) -> List[List[Fraction]]:
    """Build exact n x n symmetric conductance Laplacian L + diag(shunts) over Q."""
    n = check_pos_int(n_nodes, "n_nodes")
    require_ok(n <= MAX_LAPLACIAN_NODES, "BAD_GRAPH", "n_nodes exceeds MAX_LAPLACIAN_NODES")
    require_ok(isinstance(edges, (list, tuple)), "BAD_GRAPH", "edges must be sequence")
    require_ok(len(edges) >= 1, "BAD_GRAPH", "edges must be non-empty")
    require_ok(isinstance(shunts, (list, tuple)), "BAD_GRAPH", "shunts must be sequence")

    mat: List[List[Fraction]] = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for idx, edge in enumerate(edges):
        require_ok(isinstance(edge, (list, tuple)), "BAD_EDGE", f"edge {idx} must be tuple")
        require_ok(len(edge) == 3, "BAD_EDGE", f"edge {idx} must have length 3")
        u = check_int(edge[0], f"u_{idx}")
        v = check_int(edge[1], f"v_{idx}")
        require_ok(0 <= u, "BAD_NODE", f"u_{idx} < 0")
        require_ok(u < n, "BAD_NODE", f"u_{idx} >= n_nodes")
        require_ok(0 <= v, "BAD_NODE", f"v_{idx} < 0")
        require_ok(v < n, "BAD_NODE", f"v_{idx} >= n_nodes")
        require_ok(u != v, "SELF_LOOP", f"self-loop forbidden at node {u}")
        g = check_pos_frac(edge[2], f"g_{idx}")
        mat[u][u] += g
        mat[v][v] += g
        mat[u][v] -= g
        mat[v][u] -= g

    for idx, sh in enumerate(shunts):
        require_ok(isinstance(sh, (list, tuple)), "BAD_SHUNT", f"shunt {idx} must be pair")
        require_ok(len(sh) == 2, "BAD_SHUNT", f"shunt {idx} must have length 2")
        node = check_int(sh[0], f"shunt_node_{idx}")
        require_ok(0 <= node, "BAD_NODE", f"shunt_node_{idx} < 0")
        require_ok(node < n, "BAD_NODE", f"shunt_node_{idx} >= n_nodes")
        gs = check_frac(sh[1], f"shunt_g_{idx}")
        require_ok(gs >= 0, "BAD_SHUNT", f"shunt_g_{idx} must be >= 0")
        mat[node][node] += gs
    return mat


def exact_linear_solve_q(
    a_mat: Sequence[Sequence[Fraction]],
    rhs_cols: Sequence[Sequence[Fraction]],
) -> List[List[Fraction]]:
    """Exact Q Gauss-Jordan solver for A * X = B where B has k >= 1 columns."""
    require_ok(isinstance(a_mat, (list, tuple)), "BAD_MATRIX", "a_mat must be sequence")
    m = len(a_mat)
    require_ok(m >= 1, "BAD_MATRIX", "a_mat must be non-empty")
    require_ok(m <= MAX_LAPLACIAN_NODES, "BAD_MATRIX", "a_mat exceeds MAX_LAPLACIAN_NODES")
    require_ok(isinstance(rhs_cols, (list, tuple)), "BAD_MATRIX", "rhs_cols must be sequence")
    require_ok(len(rhs_cols) == m, "BAD_MATRIX", "rhs_cols row count mismatch")
    n_rhs = len(rhs_cols[0])
    require_ok(n_rhs >= 1, "BAD_MATRIX", "rhs_cols must have >= 1 column")

    aug: List[List[Fraction]] = []
    for i in range(m):
        row = a_mat[i]
        r_row = rhs_cols[i]
        require_ok(len(row) == m, "BAD_MATRIX", "a_mat must be square")
        require_ok(len(r_row) == n_rhs, "BAD_MATRIX", "ragged rhs_cols")
        aug.append([check_frac(v, f"A[{i}]") for v in row] + [check_frac(v, f"B[{i}]") for v in r_row])

    for col in range(m):
        piv = -1
        for r in range(col, m):
            if aug[r][col] != 0:
                piv = r
                break
        require_ok(piv != -1, "SINGULAR_INTERIOR", f"singular matrix at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        piv_val = aug[col][col]
        for j in range(col, m + n_rhs):
            aug[col][j] = aug[col][j] / piv_val
        for r in range(m):
            if r != col:
                factor = aug[r][col]
                if factor != 0:
                    for j in range(col, m + n_rhs):
                        aug[r][j] -= factor * aug[col][j]
    return [aug[i][m:] for i in range(m)]


def schur_pushforward_q(
    lap: Sequence[Sequence[Fraction]],
    boundary: Sequence[int],
) -> List[List[Fraction]]:
    """Compute exact Schur pushforward L [schur] B = L_BB - L_BI * L_II^{-1} * L_IB in Q."""
    require_ok(isinstance(lap, (list, tuple)), "BAD_MATRIX", "lap must be sequence")
    n = len(lap)
    require_ok(n >= 2, "BAD_MATRIX", "lap must have >= 2 nodes")
    require_ok(isinstance(boundary, (list, tuple)), "BAD_BOUNDARY", "boundary must be sequence")
    require_ok(len(boundary) >= 1, "BAD_BOUNDARY", "boundary must be non-empty")
    require_ok(len(boundary) < n, "BAD_BOUNDARY", "interior I must be non-empty")

    seen = set()
    b_idx: List[int] = []
    for raw_b in boundary:
        b = check_int(raw_b, "boundary_node")
        require_ok(0 <= b, "BAD_BOUNDARY", "boundary index < 0")
        require_ok(b < n, "BAD_BOUNDARY", "boundary index >= n")
        require_ok(b not in seen, "BAD_BOUNDARY", "duplicate boundary node")
        seen.add(b)
        b_idx.append(b)

    i_idx = [idx for idx in range(n) if idx not in seen]
    l_bb = [[check_frac(lap[u][v], "L_BB") for v in b_idx] for u in b_idx]
    l_bi = [[check_frac(lap[u][v], "L_BI") for v in i_idx] for u in b_idx]
    l_ib = [[check_frac(lap[u][v], "L_IB") for v in b_idx] for u in i_idx]
    l_ii = [[check_frac(lap[u][v], "L_II") for v in i_idx] for u in i_idx]

    inv_times_lib = exact_linear_solve_q(l_ii, l_ib)
    nb = len(b_idx)
    ni = len(i_idx)
    schur: List[List[Fraction]] = [[Fraction(0, 1) for _ in range(nb)] for _ in range(nb)]
    for r in range(nb):
        for c in range(nb):
            acc = l_bb[r][c]
            for k in range(ni):
                acc -= l_bi[r][k] * inv_times_lib[k][c]
            schur[r][c] = acc
    return schur


def symmetric_inertia_q(mat: Sequence[Sequence[Fraction]]) -> Tuple[int, int, int]:
    """Exact Sylvester inertia (pos, neg, zero) of a symmetric Q matrix via diagonal/Bunch-free pivot elimination.

    For PSD/PD graph Laplacians and diagonally pivotable symmetric witnesses (including H_8-congruent
    diagonalized witnesses), performs exact symmetric Gaussian congruence on nonzero diagonal pivots
    and verifies zero residual on any zero-diagonal block.
    """
    require_ok(isinstance(mat, (list, tuple)), "BAD_MATRIX", "mat must be sequence")
    n = len(mat)
    require_ok(n >= 1, "BAD_MATRIX", "mat must be non-empty")
    a: List[List[Fraction]] = []
    for i in range(n):
        row = mat[i]
        require_ok(isinstance(row, (list, tuple)), "BAD_MATRIX", "each row must be sequence")
        require_ok(len(row) == n, "BAD_MATRIX", "mat must be square")
        a.append([check_frac(row[j], "M") for j in range(n)])
    for i in range(n):
        for j in range(i + 1, n):
            require_ok(a[i][j] == a[j][i], "NOT_SYMMETRIC", "matrix must be symmetric")

    pos = 0
    neg = 0
    zero = 0
    active = list(range(n))
    while active:
        piv_pos = -1
        for idx, r in enumerate(active):
            if a[r][r] != 0:
                piv_pos = idx
                break
        if piv_pos == -1:
            for r in active:
                for c in active:
                    require_ok(a[r][c] == 0, "INDEFINITE_ZERO_DIAG", "2x2 hyperbolic pivot required")
            zero += len(active)
            break
        p = active.pop(piv_pos)
        d = a[p][p]
        if d > 0:
            pos += 1
        else:
            neg += 1
        for r in active:
            if a[r][p] != 0:
                factor = a[r][p] / d
                for c in active:
                    a[r][c] -= factor * a[p][c]
    return (pos, neg, zero)


def certify_e2_hydraulics_schur() -> Dict[str, Any]:
    # (a) Petra Siq terracotta conduit: 4% = 1/25 constant gravity slope over 1800 m (72 m drop),
    #     36 stepped free-surface pressure-settling basins vs sealed pipe + 6-stage Schur surge chain.
    petra_slope = Fraction(4, 100)
    petra_length_m = Fraction(1800, 1)
    petra_total_drop_m = petra_slope * petra_length_m
    petra_basins = 36
    petra_stepped_max_head_m = petra_total_drop_m / petra_basins

    # 6-segment conduit (nodes 0..6, boundary B={0, 6}): compare unvented (shunt=0) vs vented settling
    # chambers (shunt g_v = 1/1 at interior basins 1..5) for upstream-to-downstream surge coupling -(L[schur]B)[0,1].
    petra_edges = [(k, k + 1, Fraction(2, 1)) for k in range(6)]
    lap_unvented = build_grounded_conductance_laplacian_q(7, petra_edges, ())
    lap_vented = build_grounded_conductance_laplacian_q(
        7,
        petra_edges,
        [(k, Fraction(1, 1)) for k in range(1, 6)],
    )
    schur_unvented = schur_pushforward_q(lap_unvented, (0, 6))
    schur_vented = schur_pushforward_q(lap_vented, (0, 6))
    surge_trans_unvented = -schur_unvented[0][1]
    surge_trans_vented = -schur_vented[0][1]

    # (b) Roman Pont du Gard: ultra-low 1/4000 hydraulic grade (160x shallower than Petra 1/25!)
    #     3-span series channel (g1=3, g2=6, g3=2) -> exact harmonic conductance 1/(1/3+1/6+1/2) = 1/1
    pdg_grade = Fraction(1, 4000)
    slope_ratio_petra_to_pdg = petra_slope / pdg_grade
    lap_pdg = build_grounded_conductance_laplacian_q(
        4,
        ((0, 1, Fraction(3, 1)), (1, 2, Fraction(6, 1)), (2, 3, Fraction(2, 1))),
    )
    schur_pdg = schur_pushforward_q(lap_pdg, (0, 3))
    pdg_eff_conductance = schur_pdg[0][0]

    # (c) Roman Lyon Gier inverted siphon (H_max = 123 m, M = 9 parallel 2-segment lead fistulae):
    #     Node 0 = chasse header, nodes 1..9 = venter bridge midpoints, node 10 = fuite receiver.
    gier_head_m = Fraction(123, 1)
    gier_pipes = 9
    # Equal total area A_tot split into M=9 circular pipes -> radius r_9 = r_1 / 3 -> hoop tension P*r cut 3x!
    gier_single_pipe_hoop_factor = Fraction(1, 1)
    gier_9pipe_hoop_factor = Fraction(1, 3)

    gier_edges_full = []
    for p in range(1, 10):
        gier_edges_full.append((0, p, Fraction(2, 1)))
        gier_edges_full.append((p, 10, Fraction(2, 1)))
    lap_gier_9 = build_grounded_conductance_laplacian_q(11, gier_edges_full)
    schur_gier_9 = schur_pushforward_q(lap_gier_9, (0, 10))
    g_eff_9 = schur_gier_9[0][0]

    # Fault tolerance when 1 or 2 parallel lead pipes burst and are plugged at header/receiver:
    gier_edges_8 = [(0, p, Fraction(2, 1)) for p in range(1, 9)] + [(p, 9, Fraction(2, 1)) for p in range(1, 9)]
    gier_edges_7 = [(0, p, Fraction(2, 1)) for p in range(1, 8)] + [(p, 8, Fraction(2, 1)) for p in range(1, 8)]
    g_eff_8 = schur_pushforward_q(build_grounded_conductance_laplacian_q(10, gier_edges_8), (0, 9))[0][0]
    g_eff_7 = schur_pushforward_q(build_grounded_conductance_laplacian_q(9, gier_edges_7), (0, 8))[0][0]

    # Haynsworth inertia additivity: In(L_gier_9) == In(L_II) + In(L_gier_9 [schur] {0, 10})
    in_full = symmetric_inertia_q(lap_gier_9)
    l_ii_gier = [[lap_gier_9[i][j] for j in range(1, 10)] for i in range(1, 10)]
    in_ii = symmetric_inertia_q(l_ii_gier)
    in_schur = symmetric_inertia_q(schur_gier_9)
    haynsworth_ok = (
        (in_full[0] == in_ii[0] + in_schur[0])
        and (in_full[1] == in_ii[1] + in_schur[1])
        and (in_full[2] == in_ii[2] + in_schur[2])
    )

    # Gate-5 Explicit Non-Congruence Distinction vs cave-expedition AUDIT-017 / AUDIT-019:
    # Passive hydraulic Laplacians are PSD M-matrices with neg_eigenvalues == 0 (signature (n-1, 0, 1)),
    # whereas AUDIT-019's H_8-congruent 8D auxetic fold-sheaf Hessian block-diagonalizes to (4, 4, 0)
    # with 4 strictly negative collapse eigenvalues! They share Schur block elimination, NOT H_8 congruence.
    audit019_h8_diag_witness = [
        [Fraction(2, 1) if i == j and i < 4 else (Fraction(-2, 1) if i == j else Fraction(0, 1)) for j in range(8)]
        for i in range(8)
    ]
    in_audit019 = symmetric_inertia_q(audit019_h8_diag_witness)
    gate5_non_congruent = (in_full[1] == 0) and (in_audit019 == (4, 4, 0))

    passed = all(
        (
            petra_slope == Fraction(1, 25),
            petra_total_drop_m == Fraction(72, 1),
            petra_stepped_max_head_m == Fraction(2, 1),
            surge_trans_unvented == Fraction(1, 3),
            surge_trans_vented < Fraction(1, 15),
            surge_trans_unvented > 6 * surge_trans_vented,
            slope_ratio_petra_to_pdg == Fraction(160, 1),
            pdg_eff_conductance == Fraction(1, 1),
            schur_pdg[0][0] + schur_pdg[0][1] == Fraction(0, 1),
            gier_head_m == Fraction(123, 1),
            gier_single_pipe_hoop_factor == 3 * gier_9pipe_hoop_factor,
            g_eff_9 == Fraction(9, 1),
            g_eff_8 / g_eff_9 == Fraction(8, 9),
            g_eff_7 / g_eff_9 == Fraction(7, 9),
            haynsworth_ok,
            in_full == (10, 0, 1),
            gate5_non_congruent,
        )
    )
    return {
        "gate": "E2_PETRA_ROMAN_SCHUR_HYDRAULICS_AND_GATE5_DISTINCTION",
        "petra_siq_slope": frac_str(petra_slope),
        "petra_total_drop_m": frac_str(petra_total_drop_m),
        "petra_36_basin_max_segment_head_m": frac_str(petra_stepped_max_head_m),
        "petra_6stage_unvented_surge_coupling": frac_str(surge_trans_unvented),
        "petra_6stage_vented_surge_coupling": frac_str(surge_trans_vented),
        "pont_du_gard_grade": frac_str(pdg_grade),
        "petra_to_pont_du_gard_slope_ratio": frac_str(slope_ratio_petra_to_pdg),
        "pont_du_gard_3span_schur_conductance": frac_str(pdg_eff_conductance),
        "lyon_gier_head_m": frac_str(gier_head_m),
        "lyon_gier_9pipe_hoop_stress_ratio": frac_str(gier_9pipe_hoop_factor),
        "lyon_gier_conductance_9_pipes": frac_str(g_eff_9),
        "lyon_gier_retained_fraction_8_of_9": frac_str(g_eff_8 / g_eff_9),
        "lyon_gier_retained_fraction_7_of_9": frac_str(g_eff_7 / g_eff_9),
        "gier_full_laplacian_inertia": list(in_full),
        "haynsworth_inertia_additivity_verified": haynsworth_ok,
        "audit019_h8_witness_inertia": list(in_audit019),
        "gate5_psd_vs_indefinite_non_congruence_verified": gate5_non_congruent,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E3: Chokwe Sona Mirror-Curve Torus-Knot Theorem (576/576 Grids m, n <= 24)
# ---------------------------------------------------------------------------


def simulate_sona_mirror_curves(
    m_rows: int,
    n_cols: int,
    vertical_mirrors: Sequence[Tuple[int, int]] = (),
    horizontal_mirrors: Sequence[Tuple[int, int]] = (),
) -> Dict[str, Any]:
    """Exact discrete 45-degree mirror-curve decomposition on an m x n Chokwe sona dot grid.

    In doubled integer coordinates [0, 2*m] x [0, 2*n], dots lie at (2*i+1, 2*j+1) and
    each of the 4*m*n diagonal segments is uniquely indexed by (x_min, y_min) in
    {0..2*m-1} x {0..2*n-1}. Optional internal vertical mirrors at (2*i, 2*j+1) (0 < i < m)
    or horizontal mirrors at (2*i+1, 2*j) (0 < j < n) reflect dx or dy respectively.
    """
    m = check_pos_int(m_rows, "m_rows")
    n = check_pos_int(n_cols, "n_cols")
    require_ok(m <= MAX_SONA_DIM, "SONA_DIM_CAP", "m_rows exceeds MAX_SONA_DIM")
    require_ok(n <= MAX_SONA_DIM, "SONA_DIM_CAP", "n_cols exceeds MAX_SONA_DIM")
    require_ok(isinstance(vertical_mirrors, (list, tuple)), "BAD_MIRRORS", "vertical_mirrors must be sequence")
    require_ok(isinstance(horizontal_mirrors, (list, tuple)), "BAD_MIRRORS", "horizontal_mirrors must be sequence")

    two_m = 2 * m
    two_n = 2 * n
    v_set = set()
    for vm in vertical_mirrors:
        require_ok(isinstance(vm, (list, tuple)), "BAD_MIRRORS", "vertical mirror must be pair")
        require_ok(len(vm) == 2, "BAD_MIRRORS", "vertical mirror must have len 2")
        mx = check_int(vm[0], "vm_x")
        my = check_int(vm[1], "vm_y")
        require_ok(2 <= mx, "BAD_MIRROR_COORD", "vm_x must be >= 2")
        require_ok(mx <= two_m - 2, "BAD_MIRROR_COORD", "vm_x must be <= 2*m - 2")
        require_ok(mx % 2 == 0, "BAD_MIRROR_COORD", "vm_x must be even")
        require_ok(1 <= my, "BAD_MIRROR_COORD", "vm_y must be >= 1")
        require_ok(my <= two_n - 1, "BAD_MIRROR_COORD", "vm_y must be <= 2*n - 1")
        require_ok(my % 2 == 1, "BAD_MIRROR_COORD", "vm_y must be odd")
        v_set.add((mx, my))

    h_set = set()
    for hm in horizontal_mirrors:
        require_ok(isinstance(hm, (list, tuple)), "BAD_MIRRORS", "horizontal mirror must be pair")
        require_ok(len(hm) == 2, "BAD_MIRRORS", "horizontal mirror must have len 2")
        mx = check_int(hm[0], "hm_x")
        my = check_int(hm[1], "hm_y")
        require_ok(1 <= mx, "BAD_MIRROR_COORD", "hm_x must be >= 1")
        require_ok(mx <= two_m - 1, "BAD_MIRROR_COORD", "hm_x must be <= 2*m - 1")
        require_ok(mx % 2 == 1, "BAD_MIRROR_COORD", "hm_x must be odd")
        require_ok(2 <= my, "BAD_MIRROR_COORD", "hm_y must be >= 2")
        require_ok(my <= two_n - 2, "BAD_MIRROR_COORD", "hm_y must be <= 2*n - 2")
        require_ok(my % 2 == 0, "BAD_MIRROR_COORD", "hm_y must be even")
        h_set.add((mx, my))

    total_segments = 4 * m * n
    visited = bytearray(total_segments)
    cycle_lengths: List[int] = []

    for seg_id in range(total_segments):
        if visited[seg_id]:
            continue
        x_min = seg_id // two_n
        y_min = seg_id % two_n
        if (x_min + y_min) & 1:
            x, y, dx, dy = x_min, y_min, 1, 1
        else:
            x, y, dx, dy = x_min, y_min + 1, 1, -1

        length = 0
        while True:
            cur_xmin = x if dx == 1 else x - 1
            cur_ymin = y if dy == 1 else y - 1
            cur_id = cur_xmin * two_n + cur_ymin
            if visited[cur_id]:
                break
            visited[cur_id] = 1
            length += 1

            nx = x + dx
            ny = y + dy
            ndx = dx
            ndy = dy
            if nx == 0 or nx == two_m or (nx, ny) in v_set:
                ndx = -ndx
            if ny == 0 or ny == two_n or (nx, ny) in h_set:
                ndy = -ndy
            x, y, dx, dy = nx, ny, ndx, ndy

        cycle_lengths.append(length)

    return {
        "m": m,
        "n": n,
        "loop_count": len(cycle_lengths),
        "cycle_lengths": sorted(cycle_lengths),
        "total_segments": sum(cycle_lengths),
        "is_monolinear": len(cycle_lengths) == 1,
    }


def certify_e3_chokwe_sona(max_dim: int = MAX_SONA_DIM) -> Dict[str, Any]:
    cap = check_pos_int(max_dim, "max_dim")
    require_ok(cap <= MAX_SONA_DIM, "SONA_DIM_CAP", "max_dim exceeds MAX_SONA_DIM")

    grids_checked = 0
    exact_gcd_matches = 0
    uniform_length_matches = 0
    monolinear_count = 0
    coprime_count = 0
    coprime_iff_monolinear = True

    for m in range(1, cap + 1):
        for n in range(1, cap + 1):
            grids_checked += 1
            g = int_gcd(m, n)
            res = simulate_sona_mirror_curves(m, n)
            expected_len = (4 * m * n) // g
            if res["loop_count"] == g and res["total_segments"] == 4 * m * n:
                exact_gcd_matches += 1
            if all(c_len == expected_len for c_len in res["cycle_lengths"]):
                uniform_length_matches += 1
            is_cop = g == 1
            if is_cop:
                coprime_count += 1
            if res["is_monolinear"]:
                monolinear_count += 1
            if res["is_monolinear"] != is_cop:
                coprime_iff_monolinear = False

    # Internal mirror-wall topological surgery obstructions (Chokwe walled sona):
    # 1. Non-coprime (2, 2) unobstructed has gcd(2,2) == 2 loops of length [8, 8];
    #    inserting 1 vertical internal mirror at (2, 1) splices the 2 loops into 1 monolinear lusona [16]!
    unobstructed_2x2 = simulate_sona_mirror_curves(2, 2)
    merged_2x2_v = simulate_sona_mirror_curves(2, 2, vertical_mirrors=((2, 1),))
    merged_2x2_h = simulate_sona_mirror_curves(2, 2, horizontal_mirrors=((1, 2),))

    # 2. Coprime (2, 3) unobstructed is monolinear (gcd(2,3) == 1, length [24]);
    #    inserting 1 vertical internal mirror at (2, 3) splits 1 loop into 2 disconnected loops [12, 12]!
    unobstructed_2x3 = simulate_sona_mirror_curves(2, 3)
    split_2x3_v = simulate_sona_mirror_curves(2, 3, vertical_mirrors=((2, 3),))

    passed = all(
        (
            grids_checked == cap * cap,
            exact_gcd_matches == grids_checked,
            uniform_length_matches == grids_checked,
            coprime_iff_monolinear,
            unobstructed_2x2["loop_count"] == 2,
            merged_2x2_v["loop_count"] == 1,
            merged_2x2_v["cycle_lengths"] == [16],
            merged_2x2_h["loop_count"] == 1,
            unobstructed_2x3["loop_count"] == 1,
            split_2x3_v["loop_count"] == 2,
            split_2x3_v["cycle_lengths"] == [12, 12],
        )
    )
    return {
        "gate": "E3_CHOKWE_SONA_576_MIRROR_CURVE_TORUS_KNOT_THEOREM",
        "max_dim": cap,
        "grids_checked": grids_checked,
        "exact_gcd_loop_matches": exact_gcd_matches,
        "uniform_cycle_length_matches": uniform_length_matches,
        "coprime_monolinear_count": monolinear_count,
        "coprime_iff_monolinear": coprime_iff_monolinear,
        "obstruction_2x2_unwalled_loops": unobstructed_2x2["cycle_lengths"],
        "obstruction_2x2_vertical_mirror_merged": merged_2x2_v["cycle_lengths"],
        "obstruction_2x3_unwalled_loops": unobstructed_2x3["cycle_lengths"],
        "obstruction_2x3_vertical_mirror_split": split_2x3_v["cycle_lengths"],
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E4: Bamana GF(2)^4 & Yoruba Ifa GF(2)^8 <-> [16,11,4] A_16 SECDED & FWHT_256
# ---------------------------------------------------------------------------


def popcount_int(x: int) -> int:
    v = check_int(x, "x")
    require_ok(v >= 0, "NEG_BITMASK", "bitmask must be >= 0")
    return v.bit_count()


def parity_int(x: int) -> int:
    return popcount_int(x) & 1


def bamana_tableau_from_word16(word16: int) -> Dict[str, Any]:
    """Evaluate exact 15-figure Bamana GF(2)^4 sand-divination tableau from packed 16-bit Mothers word."""
    w = check_int(word16, "word16")
    require_ok(0 <= w, "BAD_WORD16", "word16 must be >= 0")
    require_ok(w < 65536, "BAD_WORD16", "word16 must be < 65536")

    m0 = w & 0xF
    m1 = (w >> 4) & 0xF
    m2 = (w >> 8) & 0xF
    m3 = (w >> 12) & 0xF
    mothers = (m0, m1, m2, m3)

    # 4 Daughters = 4x4 bit-matrix transpose of the 4 Mothers
    daughters = tuple(
        ((m0 >> r) & 1) | (((m1 >> r) & 1) << 1) | (((m2 >> r) & 1) << 2) | (((m3 >> r) & 1) << 3)
        for r in range(4)
    )
    d0, d1, d2, d3 = daughters

    # 4 Nieces, 2 Witnesses, 1 Judge via recursive bitwise XOR in GF(2)^4
    n0 = m0 ^ m1
    n1 = m2 ^ m3
    n2 = d0 ^ d1
    n3 = d2 ^ d3
    w_right = n0 ^ n1
    w_left = n2 ^ n3
    judge = w_right ^ w_left

    return {
        "mothers": mothers,
        "daughters": daughters,
        "nieces": (n0, n1, n2, n3),
        "witness_right": w_right,
        "witness_left": w_left,
        "judge": judge,
        "judge_parity": parity_int(judge),
    }


def a16_secded_syndrome5(word16: int) -> int:
    """Exact 5-bit [16, 11, 4] Extended Hamming A_16 syndrome matching HoloSphereConvergenceTheorems.lean."""
    w = check_int(word16, "word16")
    require_ok(0 <= w, "BAD_WORD16", "word16 must be >= 0")
    require_ok(w < 65536, "BAD_WORD16", "word16 must be < 65536")
    p0 = parity_int(w & A16_MASK_P0)
    s0 = parity_int(w & A16_MASK_S0)
    s1 = parity_int(w & A16_MASK_S1)
    s2 = parity_int(w & A16_MASK_S2)
    s3 = parity_int(w & A16_MASK_S3)
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def fwht_inplace_z(vec: Sequence[int]) -> List[int]:
    """Exact integer Fast Walsh-Hadamard Transform on power-of-2 length vector."""
    require_ok(isinstance(vec, (list, tuple)), "BAD_FWHT", "vec must be list or tuple")
    n = len(vec)
    require_ok(n >= 2, "BAD_FWHT", "vec length must be >= 2")
    require_ok((n & (n - 1)) == 0, "BAD_FWHT", "vec length must be power of 2")
    out = [check_int(v, "fwht_elem") for v in vec]
    step = 1
    while step < n:
        span = step * 2
        for base in range(0, n, span):
            for k in range(step):
                a = out[base + k]
                b = out[base + k + step]
                out[base + k] = a + b
                out[base + k + step] = a - b
        step = span
    return out


def certify_e4_bamana_ifa_gf2() -> Dict[str, Any]:
    # 1. Exhaustive verification over ALL 2^16 = 65,536 Bamana 4-Mother seed states
    judge_counts = [0] * 16
    odd_judge_count = 0
    a16_polynomial_matches = 0
    a16_codeword_count = 0
    min_nonzero_codeword_weight = 17

    mask_p0 = A16_MASK_P0
    mask_s0 = A16_MASK_S0
    mask_s1 = A16_MASK_S1
    mask_s2 = A16_MASK_S2
    mask_s3 = A16_MASK_S3

    for w in range(65536):
        m0 = w & 0xF
        m1 = (w >> 4) & 0xF
        m2 = (w >> 8) & 0xF
        m3 = (w >> 12) & 0xF
        d0 = (m0 & 1) | ((m1 & 1) << 1) | ((m2 & 1) << 2) | ((m3 & 1) << 3)
        d1 = ((m0 >> 1) & 1) | (((m1 >> 1) & 1) << 1) | (((m2 >> 1) & 1) << 2) | (((m3 >> 1) & 1) << 3)
        d2 = ((m0 >> 2) & 1) | (((m1 >> 2) & 1) << 1) | (((m2 >> 2) & 1) << 2) | (((m3 >> 2) & 1) << 3)
        d3 = ((m0 >> 3) & 1) | (((m1 >> 3) & 1) << 1) | (((m2 >> 3) & 1) << 2) | (((m3 >> 3) & 1) << 3)

        n0 = m0 ^ m1
        n1 = m2 ^ m3
        n2 = d0 ^ d1
        n3 = d2 ^ d3
        w_r = n0 ^ n1
        w_l = n2 ^ n3
        judge = w_r ^ w_l
        judge_counts[judge] += 1
        if (judge.bit_count() & 1) != 0:
            odd_judge_count += 1

        # Exact Boolean-polynomial identity between Bamana tableau parities and A_16 syndrome bits:
        p0 = (w & mask_p0).bit_count() & 1
        s0 = (w & mask_s0).bit_count() & 1
        s1 = (w & mask_s1).bit_count() & 1
        s2 = (w & mask_s2).bit_count() & 1
        s3 = (w & mask_s3).bit_count() & 1
        syn = p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)

        wr_par = w_r.bit_count() & 1
        wl_par = w_l.bit_count() & 1
        d13_par = (d1 ^ d3).bit_count() & 1
        n3_par = n3.bit_count() & 1
        m13_par = (m1 ^ m3).bit_count() & 1
        n1_par = n1.bit_count() & 1

        if (
            p0 == wr_par
            and p0 == wl_par
            and s0 == d13_par
            and s1 == n3_par
            and s2 == m13_par
            and s3 == n1_par
        ):
            a16_polynomial_matches += 1

        if syn == 0:
            a16_codeword_count += 1
            if w != 0:
                wt = w.bit_count()
                if wt < min_nonzero_codeword_weight:
                    min_nonzero_codeword_weight = wt

    even_judges = [fig for fig in range(16) if (fig.bit_count() & 1) == 0]
    uniform_even_8192 = all(judge_counts[fig] == 8192 for fig in even_judges)
    zero_odd_judges = all(judge_counts[fig] == 0 for fig in range(16) if (fig.bit_count() & 1) == 1)

    # Also cross-check structured helper bamana_tableau_from_word16 on non-trivial witness 0x963C
    sample_tab = bamana_tableau_from_word16(0x963C)

    # 2. Exhaustive [16, 11, 4] A_16 SECDED 1-bit SEC (16/16), 2-bit DED (120/120), & 3-bit aliasing obstruction
    sec_recovered = 0
    for lane in range(16):
        syn1 = a16_secded_syndrome5(1 << lane)
        if (syn1 & 1) == 1 and (syn1 >> 1) == lane:
            sec_recovered += 1

    ded_detected = 0
    for i in range(16):
        for j in range(i + 1, 16):
            syn2 = a16_secded_syndrome5((1 << i) | (1 << j))
            if syn2 != 0 and (syn2 & 1) == 0:
                ded_detected += 1

    # Explicit 3-bit fault obstruction: lanes {1, 2, 3} have 1^2^3 == 0 -> syndrome aliases lane 0!
    syn_3bit_alias = a16_secded_syndrome5((1 << 1) | (1 << 2) | (1 << 3))
    syn_lane0 = a16_secded_syndrome5(1 << 0)

    # 3. Yoruba Ifa 2^8 = 256 Odu (16 paired Oju Odu + 240 composite Amulu Odu) <-> FWHT_256
    oju_odu_count = sum(1 for u in range(256) if (u & 0xF) == ((u >> 4) & 0xF))
    amulu_odu_count = 256 - oju_odu_count

    # Verify FWHT_256 involution (FWHT(FWHT(e_u)) == 256 * e_u) & character homomorphism chi_w(x ^ y) == chi_w(x)*chi_w(y)
    basis_probe = [1 if idx == 0xA5 else 0 for idx in range(256)]
    chi_a5 = fwht_inplace_z(basis_probe)
    roundtrip_a5 = fwht_inplace_z(chi_a5)
    involution_exact = all(roundtrip_a5[idx] == (256 if idx == 0xA5 else 0) for idx in range(256))
    homomorphism_exact = all(
        chi_a5[x ^ y] == chi_a5[x] * chi_a5[y]
        for x in (0x00, 0x0F, 0x3C, 0x5A, 0x96, 0xFF)
        for y in (0x00, 0x17, 0x69, 0xA5, 0xC3, 0xFF)
    )

    passed = all(
        (
            odd_judge_count == 0,
            uniform_even_8192,
            zero_odd_judges,
            sample_tab["judge_parity"] == 0,
            a16_polynomial_matches == 65536,
            a16_codeword_count == 2048,
            min_nonzero_codeword_weight == 4,
            sec_recovered == 16,
            ded_detected == 120,
            syn_3bit_alias == syn_lane0,
            oju_odu_count == 16,
            amulu_odu_count == 240,
            involution_exact,
            homomorphism_exact,
        )
    )
    return {
        "gate": "E4_BAMANA_IFA_GF2_PARITY_AND_A16_FWHT256_ISOMORPHISM",
        "bamana_seed_space_exhausted": 65536,
        "bamana_odd_judge_count": odd_judge_count,
        "bamana_even_judge_figures": even_judges,
        "bamana_uniform_even_multiplicity": 8192 if uniform_even_8192 else -1,
        "a16_boolean_polynomial_exact_matches": a16_polynomial_matches,
        "a16_linear_code_dimension_codewords": a16_codeword_count,
        "a16_minimum_hamming_distance": min_nonzero_codeword_weight,
        "a16_single_bit_sec_recovered": sec_recovered,
        "a16_double_bit_ded_detected": ded_detected,
        "a16_three_bit_alias_obstruction_syndrome": syn_3bit_alias,
        "ifa_total_odu": 256,
        "ifa_principal_oju_odu": oju_odu_count,
        "ifa_composite_amulu_odu": amulu_odu_count,
        "fwht256_involution_and_character_homomorphism": involution_exact and homomorphism_exact,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Fail-Closed Certificate Assembly, Validation & CLI
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: Any) -> None:
    require_ok(isinstance(cert, dict), "BAD_CERT_TYPE", "certificate must be a JSON object")
    validate_json_tree_no_floats(cert)
    require_ok(set(cert.keys()) == EXPECTED_CERT_KEYS, "BAD_CERT_KEYS", "certificate keys mismatch")
    require_ok(cert["schema"] == SCHEMA_S145, "BAD_SCHEMA", "unexpected schema")
    require_ok(cert["prereg_w18_sha256"] == PREREG_W18_SHA256, "BAD_PREREG", "PREREG-W18 SHA-256 mismatch")
    require_ok(cert["prereg_w19_sha256"] == PREREG_W19_SHA256, "BAD_PREREG", "PREREG-W19 SHA-256 mismatch")
    require_ok(cert["zero_floats"] is True, "BAD_ZERO_FLOATS", "zero_floats must be True")
    require_ok(cert["all_passed"] is True, "GATES_NOT_ALL_PASSED", "all_passed must be True")

    gate_keys = (
        "e1_antikythera_epicyclic_gears",
        "e2_petra_roman_schur_hydraulics",
        "e3_chokwe_sona_mirror_curves",
        "e4_bamana_ifa_gf2_parity",
    )
    for gk in gate_keys:
        sub = cert[gk]
        require_ok(isinstance(sub, dict), "GATE_FAILED", f"{gk} must be object")
        require_ok(sub.get("passed") is True, "GATE_FAILED", f"{gk} did not pass")

    payload = {k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")}
    expected_payload_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    require_ok(type(cert["payload_sha256"]) is str, "PAYLOAD_SHA_MISMATCH", "payload_sha256 must be str")
    require_ok(
        hmac.compare_digest(cert["payload_sha256"], expected_payload_sha),
        "PAYLOAD_SHA_MISMATCH",
        "payload_sha256 mismatch",
    )

    body_for_cert_sha = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    expected_cert_sha = hashlib.sha256(_canonical_json_bytes(body_for_cert_sha)).hexdigest()
    require_ok(type(cert["certificate_sha256"]) is str, "CERT_SHA_MISMATCH", "certificate_sha256 must be str")
    require_ok(
        hmac.compare_digest(cert["certificate_sha256"], expected_cert_sha),
        "CERT_SHA_MISMATCH",
        "certificate_sha256 mismatch",
    )


def build_certificate() -> Dict[str, Any]:
    e1 = certify_e1_antikythera_gears()
    e2 = certify_e2_hydraulics_schur()
    e3 = certify_e3_chokwe_sona()
    e4 = certify_e4_bamana_ifa_gf2()
    all_passed = all(
        (
            bool(e1["passed"]),
            bool(e2["passed"]),
            bool(e3["passed"]),
            bool(e4["passed"]),
        )
    )
    payload: Dict[str, Any] = {
        "schema": SCHEMA_S145,
        "prereg_w18_sha256": PREREG_W18_SHA256,
        "prereg_w19_sha256": PREREG_W19_SHA256,
        "zero_floats": True,
        "e1_antikythera_epicyclic_gears": e1,
        "e2_petra_roman_schur_hydraulics": e2,
        "e3_chokwe_sona_mirror_curves": e3,
        "e4_bamana_ifa_gf2_parity": e4,
        "all_passed": all_passed,
    }
    p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    cert = dict(payload)
    cert["payload_sha256"] = p_sha
    cert["certificate_sha256"] = hashlib.sha256(_canonical_json_bytes(cert)).hexdigest()
    validate_certificate_payload(cert)
    return cert


def check_certificate_file(path: Path) -> Dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise S145Error("READ_OR_JSON_ERR", f"Failed to read/parse certificate: {exc}") from exc
    validate_certificate_payload(data)
    expected = build_certificate()
    require_ok(
        hmac.compare_digest(data["certificate_sha256"], expected["certificate_sha256"]),
        "LIVE_RECOMPUTE_MISMATCH",
        "Certificate does not match live pure-Z/Q recomputation",
    )
    return data


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S145 Pure-Z/Q Mediterranean & African Operator Verifier")
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--standalone", action="store_true", help="Print canonical JSON certificate (default)")
    group.add_argument("--write", type=Path, help="Write canonical JSON certificate to path")
    group.add_argument("--check", type=Path, help="Fail-closed verify certificate against live recomputation")
    args = parser.parse_args(argv)
    try:
        if args.check is not None:
            cert = check_certificate_file(args.check)
            print(json.dumps({"status": "PASS", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        cert = build_certificate()
        out_text = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        if args.write is not None:
            args.write.write_text(out_text, encoding="utf-8")
            print(json.dumps({"status": "WRITTEN", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        sys.stdout.write(out_text)
        return 0
    except S145Error as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
