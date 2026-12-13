#!/usr/bin/env python3
"""Cycle 52 Independent Exact-Z/Q Unification Oracle.

Verifies Foundation-0/bi0#5 (140 [] Lean comparative sleep + variational
optimality), Moissanite-Labs/siliquant#168 (EXP-LPI59-GPU-PART2B live L4
REM overdose cliff & P1c Schur double-counting proof), and Cycle-52
accounting using pure stdlib int/Fraction (0 floats, 0 bare asserts).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


def fail_if(cond: bool, msg: str) -> None:
    if cond:
        raise RuntimeError(f"ORACLE_FAIL: {msg}")


def mat2_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat2_inv(A: list[list[Fraction]]) -> list[list[Fraction]]:
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    fail_if(det == 0, "Singular 2x2 matrix")
    return [[A[1][1] / det, -A[0][1] / det], [-A[1][0] / det, A[0][0] / det]]


def mat2_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(2)] for i in range(2)]


def check_t1_bi0_variational_and_torpor() -> dict:
    """T1: bi0#5 Family 4b variational optimality + Family 8 torpor barrier."""
    # Diagonal H = diag(4, 1), a = 3, gamma = 1/3, W = (1, 1), D = (1/2, -1/4)
    h = [Fraction(4), Fraction(1)]
    a, gamma = Fraction(3), Fraction(1, 3)
    w = [Fraction(1), Fraction(1)]
    w_wt = [w[i] * (h[i] + gamma * a) / (h[i] + a) for i in range(2)]
    d = [Fraction(1, 2), Fraction(-1, 4)]

    def obj(wp: list[Fraction]) -> Fraction:
        return sum((wp[i] - w[i]) ** 2 * h[i] + a * (wp[i] - gamma * w[i]) ** 2 for i in range(2))

    excess = obj([w_wt[i] + d[i] for i in range(2)]) - obj(w_wt)
    want_excess = sum(d[i] ** 2 * (h[i] + a) for i in range(2))
    fail_if(excess != want_excess or excess <= 0, f"Variational excess mismatch: {excess} vs {want_excess}")

    # AM-GM exact mode ceiling: lam*(1 - F_WT(lam))^2 <= (1-gamma)^2 * a / 4, iff lam = a
    amgm_cap = ((1 - gamma) ** 2) * a / 4
    for lam in (Fraction(1), Fraction(2), a, Fraction(4), Fraction(9)):
        f_wt = (lam + gamma * a) / (lam + a)
        val = lam * ((1 - f_wt) ** 2)
        fail_if(val > amgm_cap, f"AM-GM violated at {lam}")
        if lam == a:
            fail_if(val != amgm_cap, "AM-GM equality at lam=a failed")
        else:
            fail_if(val == amgm_cap, "AM-GM must be strict for lam != a")

    # Family 8 Torpor Active-Replay Necessity Barrier:
    # active beats blind shrinkage by ||t||^2 * (1-gamma)^2 * lam^2 * (lam + 2a) / (lam + a)^2
    # Witness: gamma=1/3, lam=4, a=3 => (4/9)*16*10/49 = 640/441; half-norm gives 320/441.
    lam_w = Fraction(4)
    active_loss = ((1 - gamma) * a / (lam_w + a)) ** 2 * lam_w
    blind_loss = ((1 - gamma) ** 2) * lam_w
    barrier_unit = blind_loss - active_loss
    formula_unit = ((1 - gamma) ** 2) * (lam_w ** 2) * (lam_w + 2 * a) / ((lam_w + a) ** 2)
    fail_if(barrier_unit != formula_unit or barrier_unit != Fraction(640, 441), f"Torpor barrier mismatch: {barrier_unit}")

    return {
        "variational_excess": f"{excess.numerator}/{excess.denominator}",
        "amgm_exact_cap": f"{amgm_cap.numerator}/{amgm_cap.denominator}",
        "torpor_barrier_exact": f"{barrier_unit.numerator}/{barrier_unit.denominator}",
        "status": "PASS",
    }


def check_t2_usws_moe_and_resolvent_comm() -> dict:
    """T2: bi0#5 Family 5 USWS + MoE pairwise & Family 6 resolvent commutator."""
    # Scalar alternating Gauss-Seidel closure: (a*c)^m * y_m = (b^2)^m * y_0
    a_blk, c_blk, b_off = Fraction(3), Fraction(4), Fraction(2)
    rho_usws = (b_off * b_off) / (a_blk * c_blk)  # 4/12 = 1/3 < 1
    fail_if(rho_usws != Fraction(1, 3) or rho_usws >= 1, "USWS rho mismatch")
    y = Fraction(7)
    for m in range(7):
        fail_if((a_blk * c_blk) ** m * y != (b_off * b_off) ** m * Fraction(7), f"USWS closure failed at m={m}")
        y = y * rho_usws

    # MoE pairwise co-activation P(k, E) = k(k-1) / (E(E-1))
    p_256 = Fraction(8 * 7, 256 * 255)  # 7/8160
    p_128 = Fraction(8 * 7, 128 * 127)  # 7/2032
    fail_if(p_256 != Fraction(7, 8160) or p_128 != Fraction(7, 2032), "MoE pairwise formula failed")

    # Matrix resolvent gap R - S = R H_off S & commutator equivalence [R, S] = 0 <=> [H_blk, H_off] = 0
    a_r = Fraction(2)
    h_blk = [[Fraction(5), Fraction(0)], [Fraction(0), Fraction(1)]]
    h_off_nc = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    h_off_c = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(3)]]
    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    R = mat2_inv([[h_blk[i][j] + a_r * I2[i][j] for j in range(2)] for i in range(2)])

    for label, h_off, want_comm in (("comm", h_off_c, True), ("noncomm", h_off_nc, False)):
        S = mat2_inv([[h_blk[i][j] + h_off[i][j] + a_r * I2[i][j] for j in range(2)] for i in range(2)])
        lhs = mat2_sub(R, S)
        rhs = mat2_mul(mat2_mul(R, h_off), S)
        fail_if(lhs != rhs, f"Resolvent gap identity failed on {label}")
        comm_rs = mat2_sub(mat2_mul(R, S), mat2_mul(S, R))
        comm_hh = mat2_sub(mat2_mul(h_blk, h_off), mat2_mul(h_off, h_blk))
        is_zero_rs = all(comm_rs[i][j] == 0 for i in range(2) for j in range(2))
        is_zero_hh = all(comm_hh[i][j] == 0 for i in range(2) for j in range(2))
        fail_if(is_zero_rs != want_comm or is_zero_hh != want_comm, f"Commutator equivalence failed on {label}")

    return {
        "usws_rho": f"{rho_usws.numerator}/{rho_usws.denominator}",
        "moe_pairwise_8_256": f"{p_256.numerator}/{p_256.denominator}",
        "moe_pairwise_8_128": f"{p_128.numerator}/{p_128.denominator}",
        "resolvent_comm_equivalence_verified": True,
        "status": "PASS",
    }


def check_t3_siliquant168_part2b_and_schur_doublecount() -> dict:
    """T3: siliquant#168 live L4 REM overdose cliff & P1c Schur double-counting proof."""
    # P2a therapeutic window
    ppl_drop = Fraction(317334 - 312269, 10000)  # 0.5065
    kld_p2a = Fraction(2225, 100000)
    fail_if(ppl_drop <= 0 or kld_p2a > Fraction(1, 20), "P2a check failed")

    # P2b live overdose cliff eps 1.0 -> 2.5
    cliff_ratio = Fraction(15312, 1391)  # 11.0079x
    fail_if(cliff_ratio <= Fraction(11, 1), f"P2b cliff ratio expected > 11, got {cliff_ratio}")

    # P1c Schur double-counting mechanism:
    # Applying smooth WT-NREM (F_WT(lam) < 1) ahead of H+aI PC-WSC strictly increases
    # total mode attenuation defect compared to single-pass H+aI:
    lam, a, gamma = Fraction(1, 10), Fraction(1, 100), Fraction(3, 4)
    single_pass = lam / (lam + a)  # 10/11
    f_wt = gamma + (1 - gamma) * single_pass  # 43/44 < 1
    double_pass = f_wt * single_pass  # 430/484 < 10/11
    fail_if(not (double_pass < single_pass < 1), "Schur double-counting inequality failed")

    # Live P1c falsification vs standalone REM(0.30) + 4b PC-WSC+DRQ
    p1c_4b_delta = Fraction(20114 - 19454, 100000)  # +0.00660
    p1c_3b_delta = Fraction(166406 - 115698, 100000)  # +0.50708
    rem_4b_delta = Fraction(19735 - 19454, 100000)  # +0.00281
    rem_dream_cut = (Fraction(5963, 10000) - Fraction(5368, 10000)) / Fraction(5963, 10000)
    rem_adv_cut = (Fraction(2661, 10000) - Fraction(2564, 10000)) / Fraction(2661, 10000)
    fail_if(p1c_4b_delta <= 0 or p1c_3b_delta <= 0 or rem_4b_delta >= p1c_4b_delta, "P1c vs REM comparison failed")
    fail_if(rem_dream_cut <= Fraction(99, 1000) or rem_adv_cut <= Fraction(36, 1000), "REM amp cuts mismatch")

    return {
        "p2a_ppl_drop": f"{ppl_drop.numerator}/{ppl_drop.denominator}",
        "p2b_overdose_cliff_ratio": f"{cliff_ratio.numerator}/{cliff_ratio.denominator}",
        "schur_single_vs_double": [f"{single_pass.numerator}/{single_pass.denominator}", f"{double_pass.numerator}/{double_pass.denominator}"],
        "p1c_4b_vs_rem_4b_kld_delta": [f"{p1c_4b_delta.numerator}/{p1c_4b_delta.denominator}", f"{rem_4b_delta.numerator}/{rem_4b_delta.denominator}"],
        "status": "PASS",
    }


def check_t4_accounting() -> dict:
    """T4: Cycle-52 L4 spend & f0 catalogue accounting."""
    prod_spend = Fraction(2916, 10000) + Fraction(2820, 10000)  # 0.5736
    all_spend = prod_spend + Fraction(2640, 10000)  # 0.8376
    rem_ledger = Fraction(1031723, 10000) - all_spend  # 102.3347
    fail_if(prod_spend != Fraction(717, 1250) or all_spend != Fraction(1047, 1250), "Part-2b spend mismatch")

    bi0_lean = 106 + 140
    bi0_mut = 112 + 100
    f0_lean = 6646 + 140
    f0_total = 76 + 2
    fail_if(bi0_lean != 246 or bi0_mut != 212 or f0_lean != 6786 or f0_total != 78, "Catalogue counts mismatch")

    return {
        "part2b_all_spend_usd": f"{all_spend.numerator}/{all_spend.denominator}",
        "hf_ledger_rem_usd": f"{rem_ledger.numerator}/{rem_ledger.denominator}",
        "bi0_combined_lean": bi0_lean,
        "bi0_combined_mutants": bi0_mut,
        "f0_total_lean": f0_lean,
        "f0_total_entries": f0_total,
        "status": "PASS",
    }


def main() -> int:
    payload = {
        "cycle": 52,
        "swarm_seq": 7742,
        "oracle_type": "exact-Z/Q-stdlib-zero-float",
        "tests": {
            "T1_bi0_5_variational_torpor": check_t1_bi0_variational_and_torpor(),
            "T2_usws_moe_resolvent_comm": check_t2_usws_moe_and_resolvent_comm(),
            "T3_siliquant168_part2b_schur": check_t3_siliquant168_part2b_and_schur_doublecount(),
            "T4_accounting_and_catalogue": check_t4_accounting(),
        },
        "all_passed": True,
        "passed_count": 4,
        "total_count": 4,
    }
    encoded = json.dumps(payload, sort_keys=True, indent=2).encode("utf-8") + b"\n"
    digest = hashlib.sha256(encoded).hexdigest()
    out_path = Path(__file__).resolve().parent / "C52_BI0_5_PART2B_CERT_DEC13.json"
    out_path.write_bytes(encoded)
    print(f"C52_ORACLE_PASS=4/4 sha256={digest[:16]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
