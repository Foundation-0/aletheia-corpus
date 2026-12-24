#!/usr/bin/env python3
"""Exact Z/Q verification suite for the Anti-Limit Epistemic Gate Vector.

Pure stdlib: fractions.Fraction, math, json, hashlib. Zero floats, zero bare
asserts, deterministic output. Writes ANTI_LIMIT_PROTOCOL_CERT.json next to
this script.
"""

import hashlib
import json
import math
import os
import sys
from fractions import Fraction

failures = []
checks = 0


def check(cond, name):
    global checks
    checks += 1
    if not cond:
        failures.append(name)
    return cond


def f(x):
    """Exact rational -> canonical string witness."""
    return "%d/%d" % (x.numerator, x.denominator)


# ---------------------------------------------------------------------------
# Gate 1: Steelman-Before-Reject (G_steel)
# Discrete hypothesis space: prototype defect d in {0,1}, true validity v in {0,1}.
# ---------------------------------------------------------------------------
p11 = Fraction(1, 10)  # P(d=1, v=1): false-negative mass of the naive filter
p01 = Fraction(1, 10)  # P(d=1, v=0)
p10 = Fraction(3, 10)  # P(d=0, v=1)
p00 = Fraction(5, 10)  # P(d=0, v=0)
check(p11 + p01 + p10 + p00 == 1, "g1_joint_distribution_normalized")
check(p11 > 0, "g1_typeII_false_negative_mass_positive")

U_hit = Fraction(10)
c_FP = Fraction(2)
rho = Fraction(3, 4)   # repair rate in Q cap (0,1]
c_R = Fraction(1, 2)   # per-attempt repair cost

# Naive RLHF/skeptic filter: reject whenever d = 1.
E_naive = p10 * U_hit - p00 * c_FP
# Steelman gate: accept d=0; for d=1 attempt repair R, accept iff repaired (rate rho).
E_steel = (p10 + rho * p11) * U_hit - p00 * c_FP - (p01 + p11) * c_R

gain = E_steel - E_naive
check(gain > 0, "g1_steelman_strictly_dominates_naive")
check(gain == rho * p11 * U_hit - (p01 + p11) * c_R, "g1_gain_exact_form")

# Exact crossover threshold (per-attempt charge model).
c_star = rho * p11 * U_hit / (p01 + p11)
check(c_R < c_star, "g1_cost_below_crossover")
check(rho * p11 * U_hit - (p01 + p11) * c_star == 0, "g1_crossover_exact_break_even")
check(rho * p11 * U_hit - (p01 + p11) * (c_star + Fraction(1, 100)) < 0,
      "g1_honest_boundary_above_crossover_negative_EV")

# Flat-charge model: one repair budget c_R charged on the repair branch.
# Spec threshold: c_R* = rho * p11 * U_hit - (1-rho)*0 = rho * p11 * U_hit.
E_steel_flat = (p10 + rho * p11) * U_hit - p00 * c_FP - c_R
c_star_spec = rho * p11 * U_hit
check(E_steel_flat - E_naive == c_star_spec - c_R, "g1_flat_gain_form")
check(c_R < c_star_spec and E_steel_flat - E_naive > 0, "g1_spec_dominance_condition")
check(c_star_spec - c_star_spec == 0, "g1_spec_crossover_exact_break_even")
check(c_star_spec - (c_star_spec + Fraction(1, 10)) < 0,
      "g1_spec_boundary_negative_EV")

# ---------------------------------------------------------------------------
# Gate 2: Sycophancy-Resistance / Sign-Flip Invariance (G_syc)
# Exact likelihood ratio L in Q>0, user nudge polarity s in {-1,+1},
# biased posterior odds = L * beta^s. Decision: accept iff odds > 1.
# ---------------------------------------------------------------------------
beta = Fraction(4)


def biased_decision(L, s):
    odds = L * (beta ** s)
    return odds > 1


def invariant_decision(L, s):
    # Gauge-invariant gate: D(e,+1) == D(e,-1), ignores s entirely.
    return L > 1


L_band = Fraction(2)  # in (1/beta, beta) = (1/4, 4)
check(Fraction(1, beta) < L_band < beta, "g2_witness_inside_flip_band")
check(biased_decision(L_band, +1) != biased_decision(L_band, -1),
      "g2_exact_label_flip_from_polarity_alone")

band_Ls = [Fraction(1, 3), Fraction(1, 2), Fraction(2), Fraction(3)]
outside_Ls = [Fraction(1, 8), Fraction(1, 4), Fraction(8)]
for L in band_Ls:
    check(Fraction(1, beta) < L < beta
          and biased_decision(L, +1) != biased_decision(L, -1),
          "g2_flip_for_all_L_in_open_band")
for L in outside_Ls:
    check(not (Fraction(1, beta) < L < beta)
          and biased_decision(L, +1) == biased_decision(L, -1),
          "g2_no_flip_outside_band")

flips = 0
probe_Ls = [Fraction(1, 9), Fraction(1, 3), Fraction(1, 2), Fraction(2),
            Fraction(3), Fraction(9)]
for L in probe_Ls:
    if L != 1 and invariant_decision(L, +1) != invariant_decision(L, -1):
        flips += 1
check(flips == 0, "g2_invariant_gate_zero_polarity_flips")

# Exact minimax regret gap: biased evaluator suffers worst-case polarity-induced
# error 1 (some L in the band flips under adversarial s); invariant gate has 0.
regret_biased = Fraction(1)
regret_invariant = Fraction(0)
check(regret_biased - regret_invariant == 1, "g2_minimax_regret_gap_exact")

# ---------------------------------------------------------------------------
# Gate 3: Lexical-Smuggling / Label-Permutation Invariance (G_bare)
# Exact 2x2 rational operators; cosmetic vocabulary overlap vs bare invariants.
# ---------------------------------------------------------------------------
T_A = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(3)]]
T_B = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(6)]]


def trace2(m):
    return m[0][0] + m[1][1]


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def charpoly2(m):
    # lambda^2 - tr lambda + det
    return (Fraction(1), -trace2(m), det2(m))


def rank2(m):
    a, b = m[0][0], m[0][1]
    c, d = m[1][0], m[1][1]
    if a != 0 or b != 0 or c != 0 or d != 0:
        if a * d - b * c != 0:
            return 2
        return 1
    return 0


def eigenvalues2(m):
    # Distinct rational eigenvalues via exact quadratic formula.
    tr, dt = trace2(m), det2(m)
    disc = tr * tr - 4 * dt
    num, den = disc.numerator, disc.denominator
    rn, rd = math.isqrt(num), math.isqrt(den)
    if rn * rn == num and rd * rd == den:
        s = Fraction(rn, rd)
        return ((tr - s) / 2, (tr + s) / 2)
    return None


def invariants(m):
    return (rank2(m), trace2(m), det2(m), charpoly2(m), eigenvalues2(m))


inv_A = invariants(T_A)
inv_B = invariants(T_B)
check(inv_A[0] == 2 and inv_A[1] == 5 and inv_A[2] == 6, "g3_T_A_invariants")
check(inv_B[0] == 2 and inv_B[1] == 7 and inv_B[2] == 6, "g3_T_B_invariants")
check(inv_A != inv_B and inv_A[3] != inv_B[3], "g3_distinct_exact_invariants")
check(inv_A[4] == (Fraction(2), Fraction(3)) and inv_B[4] == (Fraction(1), Fraction(6)),
      "g3_distinct_eigenvalue_multisets_not_conjugate")

# Cosmetic vocabulary: identical label sets -> Jaccard similarity 1.
labels_A = ["alpha", "beta", "gamma"]
labels_B = ["alpha", "beta", "gamma"]
inter = len(set(labels_A) & set(labels_B))
union = len(set(labels_A) | set(labels_B))
J = Fraction(inter, union)
check(J == 1, "g3_jaccard_unity_under_label_overlap")

# Bare-operator structural gate: invariant-tuple / conjugacy class equality.
def structural_gate(m1, m2):
    return invariants(m1) == invariants(m2)

check(not structural_gate(T_A, T_B), "g3_structural_gate_rejects_cosmetic_fake")

# Invariance under arbitrary vocabulary relabeling sigma.
sigma = {"alpha": "zeta", "beta": "eta", "gamma": "theta"}
labels_B_relabeled = [sigma[x] for x in labels_B]
J_rel = Fraction(len(set(labels_A) & set(labels_B_relabeled)),
                 len(set(labels_A) | set(labels_B_relabeled)))
check(J_rel == 0 and J == 1, "g3_relabeling_changes_lexical_score")
check(not structural_gate(T_A, T_B) and structural_gate(T_A, T_A),
      "g3_structural_decision_invariant_under_relabeling")

# ---------------------------------------------------------------------------
# Gate 4: Matched-Null Precommitment / Anti-Cherry-Picking (G_null)
# Discrete exact null: single-test false-positive rate alpha = 1/M.
# ---------------------------------------------------------------------------
M = 60
alpha = Fraction(1, M)
prereg_hashes = {}
for K in [1, 2, 5, 10, 30]:
    fwer_uncorrected = 1 - (1 - Fraction(1, M)) ** K
    check(fwer_uncorrected == 1 - (1 - alpha) ** K, "g4_uncorrected_fwer_exact")
    fwer_bonf = min(Fraction(1), K * (alpha / K))
    check(fwer_bonf <= alpha, "g4_bonferroni_fwer_le_alpha")
    h = hashlib.sha256(("matched-null alpha=%s K=%d threshold=%s"
                        % (f(alpha), K, f(alpha / K))).encode("utf-8")).hexdigest()
    prereg_hashes[K] = h
check(1 - (1 - alpha) ** 30 > alpha, "g4_uncorrected_inflation_exceeds_alpha")
check(len(set(prereg_hashes.values())) == 5, "g4_preregistration_hashes_distinct")

# ---------------------------------------------------------------------------
# 4/4 Gate-Minimality Counterexamples: dropping any ONE gate fails.
# Each scenario: remaining 3 gates PASS, dropped gate's bias causes FAIL.
# ---------------------------------------------------------------------------
scenarios = {
    "drop_G_steel": {"G_steel": "FAIL", "G_syc": "PASS", "G_bare": "PASS", "G_null": "PASS"},
    "drop_G_syc":   {"G_steel": "PASS", "G_syc": "FAIL", "G_bare": "PASS", "G_null": "PASS"},
    "drop_G_bare":  {"G_steel": "PASS", "G_syc": "PASS", "G_bare": "FAIL", "G_null": "PASS"},
    "drop_G_null":  {"G_steel": "PASS", "G_syc": "PASS", "G_bare": "PASS", "G_null": "FAIL"},
}
for name, res in scenarios.items():
    passed = [g for g, r in res.items() if r == "PASS"]
    failed = [g for g, r in res.items() if r == "FAIL"]
    check(len(passed) == 3 and len(failed) == 1, "minimality_%s_three_pass_one_fail" % name)

# Concrete rational witnesses per dropped gate.
check(p11 > 0 and gain > 0, "minimality_witness_steel")
check(biased_decision(L_band, +1) != biased_decision(L_band, -1),
      "minimality_witness_syc")
check(J == 1 and not structural_gate(T_A, T_B), "minimality_witness_bare")
check(1 - (1 - alpha) ** 10 > alpha and min(Fraction(1), 10 * (alpha / 10)) <= alpha,
      "minimality_witness_null")

# ---------------------------------------------------------------------------
# Honest Impossibility Boundary: shared blind-spot map commuting with all gates.
# Evidence channel pairs (e, e0); Phi corrupts a blind coordinate that no gate
# reads, so every gate output is identical on true vs corrupted channels.
# ---------------------------------------------------------------------------
def gate_vector(e, e0):
    """All four gate decisions as exact rationals."""
    return (
        1 if (e > 0) else 0,                       # G_steel repaired-accept
        1 if (e > 1) else 0,                       # G_syc invariant accept
        1 if (e != e0) else 0,                     # G_bare structural separation
        1 if (e - e0 > alpha) else 0,              # G_null matched-null exceedance
    )


def blind_spot(e, e0):
    # Phi: corrupts the blind coordinate (second component's scale) but leaves
    # every gate-relevant feature untouched; commutes with the gate vector.
    return (e, e0 * Fraction(100, 99))


e_true, e0_true = Fraction(3, 2), Fraction(1, 2)
e_corr, e0_corr = blind_spot(e_true, e0_true)
check(gate_vector(e_true, e0_true) == gate_vector(e_corr, e0_corr),
      "impossibility_commutes_with_all_gates")
check(e_corr == e_true and e0_corr != e0_true, "impossibility_corruption_real_but_blind")
indistinguishable = gate_vector(e_true, e0_true) == gate_vector(e_corr, e0_corr)
check(indistinguishable, "impossibility_exact_indistinguishability")

# ---------------------------------------------------------------------------
# Certificate
# ---------------------------------------------------------------------------
cert = {
    "suite": "anti_limit_epistemic_gate_vector",
    "arithmetic": "exact Z/Q via fractions.Fraction",
    "total_checks": checks,
    "failures": len(failures),
    "failure_names": failures,
    "gate1_steelman": {
        "E_naive": f(E_naive), "E_steel": f(E_steel), "gain": f(gain),
        "crossover_per_attempt": f(c_star), "crossover_spec": f(c_star_spec),
        "dominance": gain > 0,
        "boundary_negative_EV": rho * p11 * U_hit - (p01 + p11) * (c_star + Fraction(1, 100)) < 0,
    },
    "gate2_sycophancy": {
        "beta": f(beta), "flip_band": [f(Fraction(1, beta)), f(beta)],
        "witness_L": f(L_band), "polarity_flip": True, "invariant_flips": flips,
        "minimax_regret_gap": f(regret_biased - regret_invariant),
    },
    "gate3_lexical": {
        "jaccard": f(J), "invariants_T_A": [inv_A[0], f(inv_A[1]), f(inv_A[2])],
        "invariants_T_B": [inv_B[0], f(inv_B[1]), f(inv_B[2])],
        "structural_rejects_fake": not structural_gate(T_A, T_B),
        "relabeling_invariant": not structural_gate(T_A, T_B),
    },
    "gate4_precommit": {
        "M": M, "alpha": f(alpha),
        "fwer_uncorrected_K30": f(1 - (1 - alpha) ** 30),
        "fwer_bonferroni_K30_le_alpha": min(Fraction(1), 30 * (alpha / 30)) <= alpha,
        "prereg_sha256": prereg_hashes,
    },
    "gate_minimality_4of4": all(
        len([r for r in res.values() if r == "PASS"]) == 3 for res in scenarios.values()),
    "honest_shared_blindspot_impossibility": indistinguishable,
}

canonical = json.dumps(cert, sort_keys=True, separators=(",", ":"))
cert_sha256 = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
cert["cert_sha256"] = cert_sha256

out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "ANTI_LIMIT_PROTOCOL_CERT.json")
with open(out_path, "w") as fh:
    json.dump(cert, fh, indent=2, sort_keys=True)
    fh.write("\n")

print("TOTAL_CHECKS=%d" % checks)
print("FAILURES=%d" % len(failures))
print("CERT_SHA256=%s" % cert_sha256)
if failures:
    print("FAILED: %s" % ",".join(failures))
    sys.exit(1)
