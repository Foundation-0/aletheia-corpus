#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q verifier for LPI-24 Stage-1 study.

Strictly stdlib-only, zero imports from math_retrodiction_s1.py, zero floats,
zero bare asserts, zero hardcoded host paths. Verifies:
  - Suite A: M13 Executable Lakatos (SOS exact 0/1 residual, alpha* sharpness,
             trace Rayleigh cuts, DI-2/DI-3 ablation, dyadic non-exactness).
  - Suite B: M3 Extended-Frege Compression + M2 Quotient + M16 Irreversibility
             (ground identity checks, exact arithmetic ratios, matched nulls).
  - Suite C: M9 Proof-Term Minimization + DI-1 Axiom-Inflation Guard
             (partition/sharpness, countermodel evaluations, DI-1 set checks).
  - Lean:    Static hygiene + required theorem inventory on MathRetrodictionS1.lean.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


class VerificationError(RuntimeError):
    """Raised on any verification failure (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(raw: str) -> Any:
    raise VerificationError(f"Float literal forbidden in exact-Q certificate: {raw}")


def parse_frac(val: Any) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        if "." in val or "e" in val or "E" in val:
            raise VerificationError(f"Non-exact rational string: {val}")
        return Fraction(val)
    raise VerificationError(f"Unexpected rational representation: {val!r}")


def parse_matrix(mat: list[list[Any]]) -> list[list[Fraction]]:
    rows = [[parse_frac(x) for x in row] for row in mat]
    n = len(rows)
    require(n > 0, "Matrix must be non-empty")
    for r in rows:
        require(len(r) == n, "Matrix must be square")
    for i in range(n):
        for j in range(n):
            require(rows[i][j] == rows[j][i], f"Matrix not symmetric at ({i},{j})")
    return rows


def quad_eval(mat: list[list[Fraction]], vec: list[Fraction]) -> Fraction:
    n = len(mat)
    require(len(vec) == n, "Vector dimension mismatch")
    total = Fraction(0, 1)
    for i in range(n):
        row_dot = Fraction(0, 1)
        for j in range(n):
            row_dot += mat[i][j] * vec[j]
        total += vec[i] * row_dot
    return total


def matrix_linear_comb(
    alpha: Fraction,
    mat_a: list[list[Fraction]],
    mat_c: list[list[Fraction]],
) -> list[list[Fraction]]:
    n = len(mat_a)
    return [
        [alpha * mat_a[i][j] + mat_c[i][j] for j in range(n)]
        for i in range(n)
    ]


def verify_sos_exact(
    target: list[list[Fraction]],
    sos_terms: list[dict[str, Any]],
    label: str,
) -> None:
    n = len(target)
    rebuilt = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    require(len(sos_terms) >= 1, f"{label}: empty SOS certificate")
    for idx, term in enumerate(sos_terms):
        w = parse_frac(term["weight"])
        require(w > 0, f"{label}: non-positive SOS weight at term {idx}: {w}")
        ell = [parse_frac(x) for x in term["linear_form"]]
        require(len(ell) == n, f"{label}: linear_form dim mismatch at term {idx}")
        for i in range(n):
            for j in range(n):
                rebuilt[i][j] += w * ell[i] * ell[j]
    for i in range(n):
        for j in range(n):
            diff = rebuilt[i][j] - target[i][j]
            require(
                diff == 0,
                f"{label}: SOS residual != 0 at ({i},{j}): got {diff}",
            )


def verify_suite_a(suite_a: dict[str, Any]) -> dict[str, Any]:
    require(suite_a.get("all_families_exact_certified") is True, "Suite A not all certified")
    require(suite_a.get("di2_di3_ablation_witnessed") is True, "Suite A DI-2/DI-3 ablation flag false")

    families = suite_a["families"]
    expected_names = {"Q_Schur", "Q_WCS", "Q_MM"}
    require(set(families.keys()) == expected_names, f"Unexpected family set: {set(families.keys())}")

    checked_sos = 0
    checked_refutations = 0
    checked_trace_steps = 0

    for fname in sorted(expected_names):
        fam = families[fname]
        mat_a = parse_matrix(fam["A"])
        mat_c = parse_matrix(fam["C"])
        alpha_star = parse_frac(fam["expected_alpha_star"])
        mat_star = matrix_linear_comb(alpha_star, mat_a, mat_c)

        # Canonical minimal ray must lie in kernel of M(alpha*) and have positive A-norm.
        canon_ray = [parse_frac(x) for x in fam["canonical_minimal_ray"]]
        require(quad_eval(mat_a, canon_ray) > 0, f"{fname}: canonical ray has non-positive A-norm")
        require(quad_eval(mat_star, canon_ray) == 0, f"{fname}: canonical ray not in ker(M(alpha*))")

        # Verify both multimode_rref and sequential_novel runs.
        for run_key in ("multimode_rref", "sequential_novel"):
            run = fam[run_key]
            require(run["converged"] is True, f"{fname}.{run_key}: did not converge")
            require(
                parse_frac(run["alpha_star"]) == alpha_star,
                f"{fname}.{run_key}: alpha_star mismatch",
            )
            verify_sos_exact(mat_star, run["sos_certificate"], f"{fname}.{run_key}")
            checked_sos += 1

            # Independently audit every trace step.
            trace = run["trace"]
            require(len(trace) >= 2, f"{fname}.{run_key}: trace too short")
            require(trace[-1]["verdict"] == "CERTIFIED", f"{fname}.{run_key}: final step not CERTIFIED")
            require(parse_frac(trace[-1]["alpha"]) == alpha_star, f"{fname}.{run_key}: final alpha mismatch")

            for step in trace[:-1]:
                require(step["verdict"] == "REFUTED", f"{fname}.{run_key}: non-refuted intermediate step")
                alpha = parse_frac(step["alpha"])
                next_alpha = parse_frac(step["next_alpha"])
                w = [parse_frac(x) for x in step["primary_witness"]]
                m_cur = matrix_linear_comb(alpha, mat_a, mat_c)
                w_val = quad_eval(m_cur, w)
                require(w_val < 0, f"{fname}.{run_key}: witness not strictly negative")
                require(
                    w_val == parse_frac(step["witness_value"]),
                    f"{fname}.{run_key}: witness_value mismatch",
                )
                a_norm = quad_eval(mat_a, w)
                c_val = quad_eval(mat_c, w)
                require(a_norm > 0, f"{fname}.{run_key}: witness A-norm <= 0")
                rayleigh = -c_val / a_norm
                require(
                    rayleigh == parse_frac(step["rayleigh_cut"]),
                    f"{fname}.{run_key}: rayleigh_cut mismatch",
                )
                require(alpha < next_alpha <= alpha_star, f"{fname}.{run_key}: next_alpha out of bounds")
                checked_trace_steps += 1

        # Verify multimode_rref converges in 1 step on all 3 families.
        require(fam["multimode_rref"]["tightening_steps"] == 1, f"{fname}: multimode_rref steps != 1")

        # Verify 24-step dyadic bisection misses exact rational alpha*.
        dyad = fam["dyadic_bisection_24_steps"]
        require(dyad["exact_hit"] is False, f"{fname}: dyadic 24-step unexpectedly exact")
        lo = parse_frac(dyad["bracket_lo"])
        hi = parse_frac(dyad["bracket_hi"])
        require(lo < alpha_star < hi, f"{fname}: dyadic bracket does not contain alpha*")
        require(hi - alpha_star == parse_frac(dyad["upper_gap_exact"]), f"{fname}: dyadic gap mismatch")

        # Verify sharpness above alpha*.
        above = fam["sharpness_above_alpha_star"]
        require(len(above) == 4, f"{fname}: expected 4 above-alpha* probes")
        for probe in above:
            eps = parse_frac(probe["epsilon"])
            require(eps > 0, f"{fname}: non-positive epsilon")
            require(parse_frac(probe["alpha"]) == alpha_star + eps, f"{fname}: above alpha mismatch")
            require(probe["certified"] is True, f"{fname}: alpha* + eps not certified")

        # Verify sharpness below alpha* on both synthesized witness and canonical ray.
        below = fam["sharpness_below_alpha_star"]
        require(len(below) == 4, f"{fname}: expected 4 below-alpha* probes")
        for probe in below:
            eps = parse_frac(probe["epsilon"])
            require(eps > 0, f"{fname}: non-positive epsilon")
            alpha_below = alpha_star - eps
            require(parse_frac(probe["alpha"]) == alpha_below, f"{fname}: below alpha mismatch")
            require(probe["refuted"] is True, f"{fname}: alpha* - eps not refuted")
            m_below = matrix_linear_comb(alpha_below, mat_a, mat_c)

            syn_w = [parse_frac(x) for x in probe["synthesized_witness"]]
            syn_val = quad_eval(m_below, syn_w)
            require(syn_val < 0, f"{fname}: synthesized witness >= 0 at alpha*-{eps}")
            require(syn_val == parse_frac(probe["synthesized_value"]), f"{fname}: syn val mismatch")

            can_w = [parse_frac(x) for x in probe["canonical_ray"]]
            can_val = quad_eval(m_below, can_w)
            require(can_val < 0, f"{fname}: canonical ray >= 0 at alpha*-{eps}")
            require(can_val == parse_frac(probe["canonical_ray_value"]), f"{fname}: canon val mismatch")
            checked_refutations += 2

    # Explicitly verify DI-2 / DI-3 ablation on Q_MM.
    ablation = families["Q_MM"]["naive_first_only_ablation"]
    require(ablation["converged"] is False, "Q_MM naive ablation should stall")
    require(
        ablation["stalled_reason"] == "DI2_DI3_LOCAL_MODE_COEFFICIENT_SWELL",
        "Q_MM naive ablation wrong stall reason",
    )
    require(ablation["max_alpha_bits"] > 2000, "Q_MM naive ablation did not witness >2000-bit swell")
    require(
        families["Q_MM"]["multimode_rref"]["max_alpha_bits"] < ablation["max_alpha_bits"],
        "multimode_rref failed to cure coefficient swell",
    )

    return {
        "families_verified": 3,
        "sos_certificates_exact_zero_residual": checked_sos,
        "below_alpha_refutations_verified": checked_refutations,
        "trace_steps_verified": checked_trace_steps,
    }


def verify_symmetric_identities_ground(n: int) -> None:
    """Independently check algebraic truth of T1..T6 on exact rational inputs."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    xs = [Fraction(primes[i], i + 2) for i in range(n)]
    p1 = sum(xs, Fraction(0, 1))
    p2 = sum((x * x for x in xs), Fraction(0, 1))
    e2 = (p1 * p1 - p2) / 2
    delta2 = n * p2 - p1 * p1

    # T1: sum_{i<j} (x_i - x_j)^2 == N*p2 - p1^2 == delta2
    t1_lhs = sum((xs[i] - xs[j]) ** 2 for i in range(n) for j in range(i + 1, n))
    require(t1_lhs == delta2, f"T1 identity failed at N={n}")

    # T2: 2 * sum_{i<j} x_i x_j == p1^2 - p2 == 2*e2
    t2_lhs = 2 * sum(xs[i] * xs[j] for i in range(n) for j in range(i + 1, n))
    require(t2_lhs == 2 * e2, f"T2 identity failed at N={n}")

    # T3: N * sum_i (N*x_i - p1)^2 == N^2 * delta2
    t3_lhs = n * sum((n * x - p1) ** 2 for x in xs)
    require(t3_lhs == (n * n) * delta2, f"T3 identity failed at N={n}")

    # T4: sum_{i,j} (x_i * x_j)^2 == p2^2
    t4_lhs = sum((xs[i] * xs[j]) ** 2 for i in range(n) for j in range(n))
    require(t4_lhs == p2 * p2, f"T4 identity failed at N={n}")

    # T5: sum_{i<j} ((x_i + x_j)^2 + (x_i - x_j)^2) == 2*(N-1)*p2
    t5_lhs = sum(
        (xs[i] + xs[j]) ** 2 + (xs[i] - xs[j]) ** 2
        for i in range(n)
        for j in range(i + 1, n)
    )
    require(t5_lhs == 2 * (n - 1) * p2, f"T5 identity failed at N={n}")

    # T6: sum_{i,j,k} (x_i - x_j)^2 + (x_j - x_k)^2 + (x_k - x_i)^2 == 6 * N * delta2
    t6_lhs = sum(
        (xs[i] - xs[j]) ** 2 + (xs[j] - xs[k]) ** 2 + (xs[k] - xs[i]) ** 2
        for i in range(n)
        for j in range(n)
        for k in range(n)
    )
    require(t6_lhs == 6 * n * delta2, f"T6 identity failed at N={n}")


def verify_suite_b(suite_b: dict[str, Any]) -> dict[str, Any]:
    scaling = suite_b["scaling"]
    expected_ns = [3, 4, 5, 6, 8, 10, 12]
    require([row["N"] for row in scaling] == expected_ns, "Unexpected N grid in Suite B")

    prev_delta = -1
    prev_ratio = Fraction(0, 1)
    n10_ratio = Fraction(0, 1)

    for row in scaling:
        n = row["N"]
        verify_symmetric_identities_ground(n)
        ef_tot = row["ef_def_nodes"] + row["ef_factored_proof_nodes"]
        require(ef_tot == row["ef_total_nodes"], f"N={n}: ef_total_nodes mismatch")
        delta_k = row["frege_nodes"] - ef_tot
        require(delta_k == row["delta_k"], f"N={n}: delta_k mismatch")
        require(delta_k > prev_delta, f"N={n}: delta_k not strictly increasing")
        prev_delta = delta_k

        ratio = Fraction(row["frege_nodes"], ef_tot)
        require(ratio == parse_frac(row["compression_ratio_exact"]), f"N={n}: ratio mismatch")
        require(ratio > prev_ratio, f"N={n}: compression ratio not strictly increasing")
        prev_ratio = ratio
        if n == 10:
            n10_ratio = ratio

        bit_ratio = Fraction(row["frege_total_coeff_bits"], row["ef_total_coeff_bits"])
        require(
            bit_ratio == parse_frac(row["di3_bit_compression_exact"]),
            f"N={n}: bit compression ratio mismatch",
        )
        require(bit_ratio > 1, f"N={n}: bit ratio not > 1")

        irrev_ratio = Fraction(row["ef_irreversible_steps"], row["frege_irreversible_steps"])
        require(
            irrev_ratio == parse_frac(row["m16_irrev_ratio_ef_over_frege"]),
            f"N={n}: M16 irreversibility ratio mismatch",
        )
        require(irrev_ratio < 1, f"N={n}: M16 EF irrev steps not < Frege")

    require(n10_ratio >= 10, f"Stage-1 M3 kill gate failed: N=10 ratio {n10_ratio} < 10")

    null_rand = suite_b["matched_null_random_defs"]
    require(null_rand["B"] == 20, "Matched Null 1 B != 20")
    require(null_rand["strictly_negative_count"] == 20, "Matched Null 1 not 20/20 negative")
    require(null_rand["all_strictly_negative"] is True, "Matched Null 1 flag false")
    require(null_rand["max_delta_k"] < 0, "Matched Null 1 max_delta_k >= 0")

    null_asym = suite_b["matched_null_asymmetric_targets"]
    require(null_asym["asymmetric_targets_break_SN"] is True, "Matched Null 2 SN flag false")
    require(null_asym["non_compressing_verified"] is True, "Matched Null 2 flag false")
    require(null_asym["delta_k"] <= 0, "Matched Null 2 delta_k > 0")

    return {
        "ground_identities_verified_ns": expected_ns,
        "n10_exact_ratio": str(n10_ratio),
        "random_nulls_negative": "20/20",
        "asymmetric_null_delta_k": null_asym["delta_k"],
    }


def verify_suite_c(suite_c: dict[str, Any]) -> dict[str, Any]:
    terms = suite_c["proof_terms"]
    by_name = {t["name"]: t for t in terms}
    expected = {
        "P1_SquareBinomial",
        "P2_DiffSquares",
        "P3_SchurIdentity",
        "P4_TightControl_Null",
    }
    require(set(by_name.keys()) == expected, f"Unexpected Suite C terms: {set(by_name.keys())}")

    for name in sorted(expected):
        t = by_name[name]
        amb = set(t["ambient_axioms"])
        minimal = set(t["minimal_footprint"])
        pruned = set(t["pruned_axioms"])
        require(minimal.isdisjoint(pruned), f"{name}: minimal & pruned overlap")
        require(minimal | pruned == amb, f"{name}: minimal U pruned != ambient")
        require(len(pruned) == t["pruned_count"], f"{name}: pruned_count mismatch")
        require(t["min_footprint_checks"] is True, f"{name}: min_footprint_checks false")
        require(t["drop_one_all_failed"] is True, f"{name}: drop_one_all_failed false")
        require(
            set(t["drop_one_reasons"].keys()) == minimal,
            f"{name}: drop_one_reasons keys != minimal_footprint",
        )
        for ax, reason in t["drop_one_reasons"].items():
            require(reason == f"MISSING_AXIOM:{ax}", f"{name}: unexpected drop-one reason {reason}")

    # Specific countermodel checks: P1 holds on N (no ADD_INV, no MUL_INV); P2/P3 hold on Z (no MUL_INV).
    for x in range(0, 5):
        for y in range(0, 5):
            require((x + y) * (x + y) == x * x + (x * y + x * y) + y * y, "P1 failed on N")
            require(1 + y != 0, "N unexpectedly has additive inverse for 1")
            require(2 * y != 1, "N unexpectedly has multiplicative inverse for 2")
    for x in range(-3, 4):
        for y in range(-3, 4):
            require((x - y) * (x + y) == x * x - y * y, "P2 failed on Z")
            require(2 * y != 1, "Z unexpectedly has multiplicative inverse for 2")
            for z in range(-2, 3):
                for a in range(-2, 5):
                    lhs = 2 * (a * x * x + 2 * y * y + 3 * z * z - 2 * x * y - 2 * x * z - 4 * y * z)
                    rhs = (2 * a - 9) * x * x + (2 * y - 2 * z - x) ** 2 + 2 * (z - 2 * x) ** 2
                    require(lhs == rhs, "P3 Schur SOS identity failed on Z")

    require(by_name["P4_TightControl_Null"]["pruned_count"] == 0, "P4 tight control had false prune")

    # Independently verify DI-1 guard on all 3 cases.
    di1 = suite_c["di1_axiom_inflation_guard"]
    require(di1["all_planted_inflations_caught"] is True, "DI-1 flag false")
    caught = 0
    admitted = 0
    for c in di1["cases"]:
        base_set = set(c["base_axioms"])
        ef_set = set(c["ef_axioms"])
        inflated = sorted(ef_set - base_set)
        require(inflated == c["inflated_axioms"], f"DI-1 inflated mismatch on {c['case']}")
        if inflated:
            require(
                c["verdict"] == "AXIOM_INFLATION_DETECTED_REJECTED",
                f"DI-1 failed to reject {c['case']}",
            )
            caught += 1
        else:
            require(c["verdict"] == "ADMITTED", f"DI-1 falsely rejected {c['case']}")
            admitted += 1
    require(caught == 2 and admitted == 1, f"DI-1 case counts unexpected: {caught}/{admitted}")

    return {
        "proof_terms_verified": 4,
        "tight_control_false_drops": 0,
        "di1_planted_caught": f"{caught}/2",
        "di1_clean_admitted": f"{admitted}/1",
    }


def verify_lean_hygiene(lean_path: Path) -> dict[str, Any]:
    src = lean_path.read_text(encoding="utf-8")
    forbidden_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\b", "axiom"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bby\s+grind\b", "by grind"),
        (r"\bby\s+omega\b", "by omega"),
        (r"\bby\s+simp\b", "by simp"),
        (r"\bby\s+dsimp\b", "by dsimp"),
        (r"^\s*import\s+Mathlib", "import Mathlib"),
        (r"/home/[a-zA-Z0-9_.-]+", "hardcoded unix home path"),
    ]
    # Strip block comments /- ... -/ and line comments -- ... before token checks.
    code_no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_no_block)
    for pat, label in forbidden_patterns:
        require(
            re.search(pat, code_only, flags=re.M) is None,
            f"Forbidden token {label!r} found in {lean_path.name}",
        )
    # Also ensure zero hardcoded home paths anywhere including comments.
    require(
        re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None,
        f"Hardcoded unix home path in {lean_path.name}",
    )

    pub_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", code_only, flags=re.M)
    required_thms = {
        "lakatos_schur_sos_identity",
        "lakatos_schur_psd_of_ge",
        "lakatos_schur_refute_witness_eval",
        "lakatos_schur_refute_of_lt",
        "lakatos_schur_sharp_dichotomy",
        "lakatos_rayleigh_tighten_no_overshoot",
        "ef_delta_k_pos_iff",
        "ef_quadratic_family_crossover",
        "ef_cubic_superlinear_dominance",
        "ef_null_definition_penalty",
        "ef_amortization_monotone",
        "m9_weakest_theory_sound",
        "m9_drop_required_breaks",
        "m9_prune_dead_hypothesis",
        "m3_m9_di1_axiom_inflation_rejected",
        "m14_zero_distortion_iff_sound",
        "m14_monotone_refinement_preserves_zero",
        "m14_nonzero_distortion_breaks_soundness",
        "m14_pareto_dominance_at_zero_distortion",
    }
    missing = sorted(required_thms - set(pub_thms))
    require(not missing, f"Missing required Lean theorems: {missing}")

    return {
        "public_theorems_declared": len(pub_thms),
        "required_key_theorems_present": f"{len(required_thms)}/{len(required_thms)}",
        "lean_sha256": hashlib.sha256(lean_path.read_bytes()).hexdigest(),
    }


def main() -> int:
    study_dir = Path(__file__).resolve().parent
    cert_path = study_dir / "MATH_RETRODICTION_S1_CERT.json"
    lean_path = study_dir / "MathRetrodictionS1.lean"

    raw_bytes = cert_path.read_bytes()
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float)

    require(
        data.get("schema_version") == "lpi24-math-retrodiction-s1-v1",
        "Unexpected schema_version",
    )

    summary = {
        "verdict": "PASS",
        "cert_sha256": cert_sha256,
        "suite_a": verify_suite_a(data["suite_a_m13_lakatos"]),
        "suite_b": verify_suite_b(data["suite_b_m3_ef_compression"]),
        "suite_c": verify_suite_c(data["suite_c_m9_reverse_math"]),
        "lean_static": verify_lean_hygiene(lean_path),
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
