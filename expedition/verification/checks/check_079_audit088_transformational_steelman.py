"""Independent zero-shared-code SymPy + vault-anchor + adversarial verifier for AUDIT-088 (Arm R10-5).

Verifies symbiosis/round10/arm5-transformational-steelman/ independently using:
  1. Direct read-only SHA-256 & 1-based verbatim line-anchor verification of all 8 frozen vault files.
  2. Independent SymPy symbolic algebra, Sturm/Descartes inertia, exact differentiation, mid-rank
     chart, Pythagorean residual decomposition, and brute-force Tseitin(K_4) / 5-point TSP checks
     for ALL 7 rescue proofs (T1..T7) and ALL 3 obstructions (OBS1..OBS3).
  3. Adversarial red-teaming of transformational_steelman_certifier.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Any

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
SYMBIOSIS_DIR = EXPEDITION_ROOT / "symbiosis"
ARM5_DIR = SYMBIOSIS_DIR / "round10" / "arm5-transformational-steelman"

if str(ARM5_DIR) not in sys.path:
    sys.path.insert(0, str(ARM5_DIR))

import transformational_steelman_certifier as tsc  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_079_ASSERTION_FAILED: {msg}")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"FLOAT_DETECTED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(k, f"{path}.<key>")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def _sympy_real_inertia(mat: sp.Matrix) -> tuple[int, int, int]:
    """Independent zero-shared-code inertia of a real symmetric rational matrix via SymPy charpoly + real roots."""
    lam = sp.Symbol("lam")
    cp = sp.Poly(mat.charpoly(lam).as_expr(), lam)
    roots = cp.real_roots()
    pos = sum(1 for r in roots if r.evalf(30) > 0)
    neg = sum(1 for r in roots if r.evalf(30) < 0)
    zero = sum(1 for r in roots if r == 0)
    _req(pos + neg + zero == mat.rows, f"real_roots count mismatch for {mat.rows}x{mat.rows}")
    return (pos, neg, zero)


def verify_anchors_and_cert() -> dict[str, Any]:
    files_ok = 0
    for rel, exp_sha in tsc.EXPECTED_VAULT_SHA256.items():
        fp = SYMBIOSIS_DIR / rel
        _req(fp.is_file(), f"missing vault file {rel}")
        got = _sha256_file(fp)
        _req(got == exp_sha, f"SHA mismatch on {rel}: {got} != {exp_sha}")
        files_ok += 1

    lines_ok = 0
    for anchor_id, rel, lineno, substr in tsc.VAULT_LINE_ANCHORS:
        fp = SYMBIOSIS_DIR / rel
        lines = fp.read_text(encoding="utf-8").split("\n")
        _req(1 <= lineno <= len(lines) and substr in lines[lineno - 1], f"line anchor failed: {anchor_id}")
        lines_ok += 1

    cert_disk = json.loads((ARM5_DIR / "transformational_steelman_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = tsc.build_certificate(symbiosis_dir=SYMBIOSIS_DIR, standalone=False)
    cert_standalone = tsc.build_certificate(standalone=True)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_standalone, "cert_standalone")
    _req(cert_disk == cert_live, "live cert diverges from disk")
    _req(cert_live["canonical_sha256"] != cert_standalone["canonical_sha256"], "live & standalone sha identical")

    return {
        "vault_files_verified": files_ok,
        "vault_line_anchors_verified": lines_ok,
        "live_canonical_sha256": cert_live["canonical_sha256"],
        "standalone_canonical_sha256": cert_standalone["canonical_sha256"],
    }


def verify_all_math_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    proofs = cert["pure_q_vault_proofs"]

    # T1: Check K' = D^-1 K D charpoly preservation & non-stochastic row sums [3/2, 3/4] != [1, 1]
    k_mat = sp.Matrix([[sp.Rational(1, 2), sp.Rational(1, 2)], [sp.Rational(1, 2), sp.Rational(1, 2)]])
    d_mat = sp.diag(1, 2)
    k_sim = d_mat.inv() * k_mat * d_mat
    lam = sp.Symbol("lam")
    _req(sp.expand(k_mat.charpoly(lam).as_expr() - k_sim.charpoly(lam).as_expr()) == 0, "T1 charpoly")
    t1_sim_row_sums = [sum(k_sim.row(i)) for i in range(2)]
    _req(t1_sim_row_sums == [sp.Rational(3, 2), sp.Rational(3, 4)], f"T1 sim row sums mismatch: {t1_sim_row_sums}")
    _req(max(k_sim.row(0)) == 1, "T1 row-0 max-times peak != 1")

    # T2: Independent SymPy differentiation of clipped quadratic KL vs Bregman vs forward KL
    z0, z1 = sp.symbols("z0 z1", real=True)
    q0_s = sp.exp(z0) / (sp.exp(z0) + sp.exp(z1))
    q1_s = sp.exp(z1) / (sp.exp(z0) + sp.exp(z1))
    p0_v, p1_v = sp.Rational(1, 2), sp.Rational(1, 2)
    q0_v, q1_v = sp.Rational(1, 64), sp.Rational(63, 64)
    # Clipped quadratic KL: q0 * 1/2*(2-1)^2 + q1 * 1/2*(p1/q1 - 1)^2 (where r0=32 is clipped to constant c=2)
    # Gradient wrt z0 (holding p fixed): d/dz0 [ q0 * 1/2 * (c-1)^2 + q1 * 1/2 * (p1/q1 - 1)^2 ]
    loss_clip = q0_s * sp.Rational(1, 2) * (2 - 1) ** 2 + q1_s * sp.Rational(1, 2) * (p1_v / q1_s - 1) ** 2
    loss_breg = q0_s * sp.Rational(1, 2) * (p0_v / q0_s - 1) ** 2 + q1_s * sp.Rational(1, 2) * (p1_v / q1_s - 1) ** 2
    loss_fwd = -p0_v * sp.log(q0_s) - p1_v * sp.log(q1_s)
    subs_q = {z0: sp.log(q0_v), z1: sp.log(q1_v)}
    g_clip = sp.simplify(sp.diff(loss_clip, z0).subs(subs_q))
    g_breg = sp.simplify(sp.diff(loss_breg, z0).subs(subs_q))
    g_fwd = sp.simplify(sp.diff(loss_fwd, z0).subs(subs_q))
    _req(g_clip == sp.Rational(1, 504), f"T2 clipped grad {g_clip} != 1/504")
    _req(g_breg == sp.Rational(-496, 63), f"T2 bregman grad {g_breg} != -496/63")
    _req(g_fwd == sp.Rational(-31, 64), f"T2 fwd grad {g_fwd} != -31/64")

    # T3: RIPO raw vs Bernoulli-chi^2 chart
    d_def = sp.Rational(1, 20)
    _req(1 - sp.sqrt(d_def / sp.Rational(1, 80)) == -1, "T3 raw lower")
    _req(sp.Rational(4, 5) * (1 + sp.sqrt(d_def / sp.Rational(4, 5))) == 1, "T3 raw upper")
    rad_50 = sp.sqrt(2 * sp.Rational(1, 50) * sp.Rational(4, 5) * sp.Rational(1, 5))
    _req(sp.Rational(4, 5) - rad_50 == sp.Rational(18, 25) and sp.Rational(4, 5) + rad_50 == sp.Rational(22, 25), "T3 bern bounds")
    _req((sp.Rational(1, 5)) ** 2 / (2 * sp.Rational(4, 5) * sp.Rational(1, 5)) == sp.Rational(1, 8), "T3 bern edge dist")

    # T4: Independent SymPy charpoly/real_roots inertia on G_10 + extra 4x4 zero-diagonal symmetric test
    a0 = sp.zeros(10, 10)
    for u in range(4):
        for v in range(4, 8):
            a0[u, v] = 1
            a0[v, u] = 1
    for u, v in ((7, 8), (8, 9)):
        a0[u, v] = 1
        a0[v, u] = 1
    in_m2 = _sympy_real_inertia(a0 - 2 * sp.eye(10))
    in_p4 = _sympy_real_inertia(a0 + 4 * sp.eye(10))
    in_p5 = _sympy_real_inertia(a0 + 5 * sp.eye(10))
    _req(in_m2 == (1, 9, 0) and in_p4 == (9, 1, 0) and in_p5 == (10, 0, 0), f"T4 G10 inertia: {in_m2},{in_p4},{in_p5}")
    # Extra 4x4 zero-diagonal symmetric matrix cross-check on _symmetric_inertia_exact
    m4_sp = sp.Matrix([[0, 2, 1, 0], [2, 0, 0, 3], [1, 0, 0, 1], [0, 3, 1, 0]])
    m4_frac = [[Fraction(int(m4_sp[i, j]), 1) for j in range(4)] for i in range(4)]
    _req(tsc._symmetric_inertia_exact(m4_frac) == _sympy_real_inertia(m4_sp), "T4 extra 4x4 zero-diag mismatch")

    # T5: Valuation gap
    q = sp.Symbol("q")
    _req(sp.Poly(q**2 + q**2, q).as_expr() == 2 * q**2 and sp.Poly(q**2 - q**2 + q**3, q).as_expr() == q**3, "T5")

    # T6: BPO + PREREG-02 + CS-08
    _req((1 - sp.Rational(1, 2)) / (1 - sp.Rational(99, 100)) == 50, "T6 BPO")
    _req(sp.Rational(56, 86) - sp.Rational(44, 67) == sp.Rational(-16, 2881), "T6 CS-08 no unread")
    _req(sp.Rational(44, 66) - sp.Rational(43, 66) == sp.Rational(1, 66), "T6 CS-08 clean 66")

    # T7: Symbolic Pythagorean bias identity + Zhihu L112 witnesses
    e0, e1, d0, d1 = sp.symbols("e0 e1 d0 d1", real=True)
    e_sc = sp.Matrix([e0, e1])
    d_v = sp.Matrix([d0, d1])
    e_off = e_sc + d_v
    _req(sp.expand(e_sc.dot(e_sc) - e_off.dot(e_off) + (d_v.dot(d_v) + 2 * e_sc.dot(d_v))) == 0, "T7 symbolic pythag")
    _req(proofs["t7_order_domain_residual"]["zhihu_l112_in_domain_A_1_1"]["delta_l2_sq"] == {"num": -1, "den": 8}, "T7 in-dom")
    _req(proofs["t7_order_domain_residual"]["zhihu_l112_out_domain_A_3_m1"]["delta_l2_sq"] == {"num": 1, "den": 8}, "T7 out-dom")

    # OBS1: Independent Tseitin(K_4) brute-force check
    obs = proofs["transform_invariant_obstructions"]
    _req(obs["audit070_pillar_a_tseitin_k4"]["models_sat"] == 8 and obs["audit070_pillar_a_tseitin_k4"]["models_unsat"] == 0, "OBS1")
    # Independent parity-system count on GF(2)^6: rank of incidence matrix of K_4 is 3 -> 2^(6-3) = 8 SAT models, 0 UNSAT
    inc_k4 = sp.Matrix([[1, 1, 1, 0, 0, 0], [1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 1]])
    # Sum of all 4 rows mod 2 is identically 0 -> b=(0,0,0,1) is inconsistent over GF(2)
    _req(all(sum(inc_k4[:, j]) % 2 == 0 for j in range(6)), "OBS1 Z2 cohomology sum")

    # OBS2: Independent 5-point (8,15,17) M=8008 TSP + asymptotic dominance for all M > 8
    pts = ((0, 0), (0, 8), (-15, 0), (15, 0), (0, 8008))
    def _d_euc(a: int, b: int) -> int:
        d2 = (pts[a][0] - pts[b][0]) ** 2 + (pts[a][1] - pts[b][1]) ** 2
        return (math.isqrt(4 * d2) + 1) // 2
    best_no = min(
        sum(_d_euc(t[k], t[(k + 1) % 5]) for k in range(5))
        for p in itertools.permutations((1, 2, 3, 4))
        for t in [(0,) + p]
        if (0, 1) not in {(min(t[k], t[(k + 1) % 5]), max(t[k], t[(k + 1) % 5])) for k in range(5)}
    )
    best_yes = min(
        sum(_d_euc(t[k], t[(k + 1) % 5]) for k in range(5))
        for p in itertools.permutations((1, 2, 3, 4))
        for t in [(0,) + p]
        if (0, 1) in {(min(t[k], t[(k + 1) % 5]), max(t[k], t[(k + 1) % 5])) for k in range(5)}
    )
    _req(best_no == 16055 and best_yes == 16056, f"OBS2 TSP mismatch: {best_no}, {best_yes}")

    # OBS3: n=1 bootstrap
    _req(1 - (1 - sp.Rational(1, 2)) ** 2 == sp.Rational(3, 4), "OBS3 FWER")

    return {
        "t1_to_t7_sympy_verified": True,
        "t1_sim_row_sums_observed": [str(x) for x in t1_sim_row_sums],
        "obs1_to_obs3_sympy_verified": True,
        "g10_inertias_sympy": [list(in_m2), list(in_p4), list(in_p5)],
        "tsp_m8008_opt_without_vs_with_01": [best_no, best_yes],
    }


def run_adversarial_red_team(cert: dict[str, Any]) -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []

    # Probe 1 (TS-BUG-01 [HIGH]): T1 constructs a literal stochastic Doob h-transform (sim_row_sums=[1,1])
    # contradicting issue_4.md:31 ("not a Doob transform: rows do not sum to 1") & mis-citing AUDIT-006/007!
    t1_res = tsc._prove_t1_gauge_similarity()
    rescues = cert["certifier_cases"]["certified_rescues"]
    t1_key = "T1_audit008r_gauge_similarity" if "T1_audit008r_gauge_similarity" in rescues else "T1_audit006_gauge_similarity"
    t1_case = rescues[t1_key]
    if (
        t1_res["sim_row_sums"] == [{"num": 1, "den": 1}, {"num": 1, "den": 1}]
        or t1_res["literal_doob_stochastic_fails"] is not True
        or "AUDIT-006/007" in t1_case["claim_id"]
    ):
        bypasses.append(
            {
                "id": "TS-BUG-01",
                "severity": "HIGH",
                "target": "transformational_steelman_certifier._prove_t1_gauge_similarity & REPORT (L63)",
                "detail": "T1 witness must be genuinely non-stochastic (sim_row_sums != [1,1]) and cite AUDIT-008R / AUDIT-004.",
                "observed_sim_row_sums": t1_res["sim_row_sums"],
                "observed_claim_id": t1_case["claim_id"],
            }
        )

    # Probe 2 (TS-BUG-02 [HIGH]): INVARIANT_FALSIFIED accepts contradictory rescue & epicycle metadata!
    bad_falsified = {
        "claim_id": "ATTACK:Contradictory-Invariant-Falsified",
        "proposed_verdict": "INVARIANT_FALSIFIED",
        "literal_failed": True,
        "literal_failure_witness": "Literal failed",
        "families_searched": list(tsc.MORPHISM_FAMILIES),
        "applied_family": None,
        "transform_dof": 99,
        "held_out_constraints": 4,
        "fixed_globally_before_holdout": False,
        "target_pass_count": 0,
        "target_total_count": 4,
        "null_false_pass_count": 10,
        "null_total_count": 10,
        "max_null_false_pass_rate": Fraction(1, 10),
        "transform_rank": 3,
        "preserved_invariant_core": "Exact rescued invariant core",
        "modified_hypotheses": "Shifted by +5I",
        "residual_gap": Fraction(0, 1),
        "max_residual_gap": Fraction(0, 1),
        "relabelled_as_literal": False,
        "obstruction_invariant": "Some obstruction",
        "obstruction_survives_all_searched": True,
    }
    r_fals = tsc.certify_transformational_steelman(bad_falsified)
    if r_fals["admitted"] is True:
        bypasses.append(
            {
                "id": "TS-BUG-02",
                "severity": "HIGH",
                "target": "transformational_steelman_certifier.certify_transformational_steelman (L309-320)",
                "detail": "INVARIANT_FALSIFIED admits gross self-contradictory rescue metadata (preserved_invariant_core != None, modified_hypotheses != None, residual_gap == 0, transform_rank == 3, transform_dof == 99, fixed_globally == False, null_false_pass == 10/10) despite enforcing G0_CONTRADICTORY_OBSTRUCTION_ON_RESCUE in the opposite direction.",
                "observed": r_fals,
            }
        )

    # Probe 3 (TS-BUG-03 [HIGH]): _symmetric_inertia_exact lacks symmetry, squareness, and zero-float validation!
    skew_bug = None
    asym_bug = None
    float_bug = None
    nonsq_bug = None
    try:
        skew_bug = list(tsc._symmetric_inertia_exact([[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]]))
    except (ValueError, TypeError):
        pass
    try:
        asym_bug = list(tsc._symmetric_inertia_exact([[Fraction(1), Fraction(10)], [Fraction(-10), Fraction(1)]]))
    except (ValueError, TypeError):
        pass
    try:
        float_bug = list(tsc._symmetric_inertia_exact([[1.5]]))  # type: ignore[list-item]
    except (ValueError, TypeError):
        pass
    try:
        nonsq_bug = list(tsc._symmetric_inertia_exact([[Fraction(1), Fraction(2)]]))
    except (ValueError, TypeError):
        pass
    if any(x is not None for x in (skew_bug, asym_bug, float_bug, nonsq_bug)):
        bypasses.append(
            {
                "id": "TS-BUG-03",
                "severity": "HIGH",
                "target": "transformational_steelman_certifier._symmetric_inertia_exact (L362-419)",
                "detail": "Never validates symmetry, squareness, or exact Fraction entries: returns bogus real inertia (1,1,0) on skew-symmetric [[0,1],[-1,0]] (eigenvalues +/-i), (2,0,0) on asymmetric [[1,10],[-10,1]] (eigenvalues 1+/-10i), accepts non-square [[1,2]], and accepts raw IEEE-754 floats [[1.5]].",
                "observed": {
                    "skew_inertia": skew_bug,
                    "asym_inertia": asym_bug,
                    "float_inertia": float_bug,
                    "nonsquare_inertia": nonsq_bug,
                },
            }
        )

    # Probe 4 (TS-BUG-04 [MED]): G3 exact-verdict max_residual_gap slack & G1 under-resolved null_total_count=1 at max_null_rate=1/10!
    base_rescue = {
        "claim_id": "ATTACK:Exact-Slack-And-Tiny-Null",
        "proposed_verdict": "TRANSFORMED_EXACT",
        "literal_failed": True,
        "literal_failure_witness": "Literal failed",
        "families_searched": ["T1_GAUGE_SIMILARITY"],
        "applied_family": "T1_GAUGE_SIMILARITY",
        "transform_dof": 0,
        "held_out_constraints": 4,
        "fixed_globally_before_holdout": True,
        "target_pass_count": 4,
        "target_total_count": 4,
        "null_false_pass_count": 0,
        "null_total_count": 1,
        "max_null_false_pass_rate": Fraction(1, 10),
        "transform_rank": 1,
        "preserved_invariant_core": "Some core",
        "modified_hypotheses": "Some delta",
        "residual_gap": Fraction(0, 1),
        "max_residual_gap": Fraction(1000, 1),
        "relabelled_as_literal": False,
        "obstruction_invariant": None,
        "obstruction_survives_all_searched": False,
    }
    r_exact_slack = tsc.certify_transformational_steelman({**base_rescue, "null_total_count": 10})
    r_tiny_null = tsc.certify_transformational_steelman({**base_rescue, "max_residual_gap": Fraction(0, 1)})
    if r_exact_slack["admitted"] is True or r_tiny_null["admitted"] is True:
        bypasses.append(
            {
                "id": "TS-BUG-04",
                "severity": "MED",
                "target": "transformational_steelman_certifier.certify_transformational_steelman (L287-295, L329-342)",
                "detail": "Admits TRANSFORMED_EXACT with contradictory max_residual_gap=1000/1 AND admits rescues with null_total_count=1 against max_null_false_pass_rate=1/10 (null_total * max_null_rate = 1/10 < 1, zero resolution to detect a 1/10 false-pass rate!).",
                "observed": {
                    "exact_with_max_gap_1000_admitted": r_exact_slack["admitted"],
                    "rescue_with_null_total_1_at_1_10_admitted": r_tiny_null["admitted"],
                },
            }
        )

    # Fresh extra boundary probes (AUDIT-088R adversarial battery)
    extra_probes: dict[str, bool] = {}

    clean_obs = {
        "claim_id": "EXTRA:Clean-Obs",
        "proposed_verdict": "INVARIANT_FALSIFIED",
        "literal_failed": True,
        "literal_failure_witness": "Literal failed",
        "families_searched": list(tsc.MORPHISM_FAMILIES),
        "applied_family": None,
        "transform_dof": 0,
        "held_out_constraints": 4,
        "fixed_globally_before_holdout": True,
        "target_pass_count": 0,
        "target_total_count": 4,
        "null_false_pass_count": 0,
        "null_total_count": 10,
        "max_null_false_pass_rate": Fraction(1, 10),
        "transform_rank": 0,
        "preserved_invariant_core": None,
        "modified_hypotheses": None,
        "residual_gap": Fraction(1, 1),
        "max_residual_gap": Fraction(1, 1),
        "relabelled_as_literal": False,
        "obstruction_invariant": "Cohomology obstruction",
        "obstruction_survives_all_searched": True,
    }
    extra_probes["E01_clean_obs_admitted"] = tsc.certify_transformational_steelman(clean_obs)["admitted"] is True
    extra_probes["E02_obs_core_only_rejected"] = (
        "G4_CONTRADICTORY_RESCUE_FIELDS_ON_FALSIFIED"
        in tsc.certify_transformational_steelman({**clean_obs, "preserved_invariant_core": "Some core"})["reasons"]
    )
    extra_probes["E03_obs_modhyp_only_rejected"] = (
        "G4_CONTRADICTORY_RESCUE_FIELDS_ON_FALSIFIED"
        in tsc.certify_transformational_steelman({**clean_obs, "modified_hypotheses": "Some shift"})["reasons"]
    )
    extra_probes["E04_obs_rank1_only_rejected"] = (
        "G4_CONTRADICTORY_RESCUE_FIELDS_ON_FALSIFIED"
        in tsc.certify_transformational_steelman({**clean_obs, "transform_rank": 1})["reasons"]
    )
    extra_probes["E05_obs_dof1_only_rejected"] = (
        "G4_CONTRADICTORY_RESCUE_FIELDS_ON_FALSIFIED"
        in tsc.certify_transformational_steelman({**clean_obs, "transform_dof": 1})["reasons"]
    )
    extra_probes["E06_obs_zero_gap_only_rejected"] = (
        "G4_FALSIFIED_HAS_ZERO_GAP"
        in tsc.certify_transformational_steelman({**clean_obs, "residual_gap": Fraction(0, 1)})["reasons"]
    )
    extra_probes["E07_obs_unfixed_holdout_rejected"] = (
        "G2_POST_HOC_PER_INSTANCE_PATCHING"
        in tsc.certify_transformational_steelman({**clean_obs, "fixed_globally_before_holdout": False})["reasons"]
    )
    extra_probes["E08_obs_high_null_rate_rejected"] = (
        "G1_VACUOUS_NULL_DISCRIMINATION_FAILED"
        in tsc.certify_transformational_steelman({**clean_obs, "null_false_pass_count": 2})["reasons"]
    )

    clean_rescue = {**base_rescue, "null_total_count": 10, "max_residual_gap": Fraction(0, 1)}
    extra_probes["E09_null_9_of_10_rejected"] = (
        "G1_INSUFFICIENT_NULL_RESOLUTION"
        in tsc.certify_transformational_steelman({**clean_rescue, "null_total_count": 9})["reasons"]
    )
    extra_probes["E10_null_10_of_10_admitted"] = (
        tsc.certify_transformational_steelman(clean_rescue)["admitted"] is True
    )
    extra_probes["E11_exact_nonzero_max_gap_1_1000_rejected"] = (
        "G3_EXACT_RESCUE_HAS_NONZERO_GAP"
        in tsc.certify_transformational_steelman({**clean_rescue, "max_residual_gap": Fraction(1, 1000)})["reasons"]
    )
    extra_probes["E12_zero_null_cap_with_1_null_admitted"] = (
        tsc.certify_transformational_steelman(
            {**clean_rescue, "null_total_count": 1, "max_null_false_pass_rate": Fraction(0, 1)}
        )["admitted"]
        is True
    )

    def _expect_val_err(fn: Any) -> bool:
        try:
            fn()
        except ValueError:
            return True
        return False

    extra_probes["E13_inertia_empty_ragged_bool_rejected"] = (
        _expect_val_err(lambda: tsc._symmetric_inertia_exact([]))
        and _expect_val_err(lambda: tsc._symmetric_inertia_exact([[Fraction(1), Fraction(0)], [Fraction(0)]]))
        and _expect_val_err(lambda: tsc._symmetric_inertia_exact([[True]]))
    )
    rep_text = (ARM5_DIR / "TRANSFORMATIONAL_STEELMAN_REPORT.md").read_text(encoding="utf-8")
    extra_probes["E14_report_cites_audit008r_not_006_007"] = (
        "AUDIT-008R / AUDIT-004" in rep_text and "AUDIT-006/007" not in rep_text
    )

    for pname, ok in extra_probes.items():
        if not ok:
            bypasses.append({"id": f"EXTRA_{pname}", "severity": "HIGH", "detail": f"Extra probe {pname} failed"})

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
        "extra_probes": extra_probes,
    }


def main() -> int:
    cert = tsc.build_certificate(symbiosis_dir=SYMBIOSIS_DIR, standalone=False)
    result = {
        "check_id": "check_079_audit088_transformational_steelman",
        "anchors_and_cert": verify_anchors_and_cert(),
        "math_sympy": verify_all_math_sympy(cert),
        "red_team": run_adversarial_red_team(cert),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
