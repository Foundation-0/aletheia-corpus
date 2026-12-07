#!/usr/bin/env python3
"""Pure-stdlib R5 unittest suite for Track S116 Phase-2B (`s116_h16e_fmnmx_ste.py`).

Zero third-party dependencies, zero bare `assert`s, zero skips, zero GPU touch.
Runs bit-identically under `/usr/bin/python3` `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s116_h16e_fmnmx_ste import (
    H16E_ARMS,
    S116H16eError,
    build_a5_group,
    build_s3_group,
    generate_group_word_dataset,
    hard_fmnmx_cayley_ste_backward_ref,
    hard_fmnmx_cayley_ste_forward_ref,
    omega_rational_saturate,
    pack_onehot_imma_a_row_s8,
    pass_b_onehot_imma_extract,
    run_h16e_cpu_preflight,
    su2_to_so3_adjoint_9d,
    verify_fmnmx_cayley_ste_gradcheck,
    warp_fmnmx_argmax_32_ref,
)
from s116_megakernel_ref import q_mul, su2_cayley_unit


class TestS116H16eFMNMXSTER5(unittest.TestCase):
    def test_fmnmx_cayley_ste_forward_exact_and_fp64_gradcheck(self) -> None:
        scores = [0.3, -1.2, 2.4, 0.9, 1.7, -0.5, 0.1, 1.1]
        v_ring = []
        for m in range(8):
            raw = [math.cos((m + 1) * 0.4 + j * 0.23) for j in range(32)]
            inv = 1.0 / math.sqrt(sum(x * x for x in raw))
            v_ring.append([x * inv for x in raw])
        grad_out = [math.sin(j * 0.51 - 0.3) for j in range(32)]

        # Forward MUST match exact hard argmax with 0.0 discrepancy!
        v_star, idx_star, probs = hard_fmnmx_cayley_ste_forward_ref(scores, v_ring, beta=8.0)
        self.assertEqual(idx_star, 2)
        self.assertEqual(v_star, v_ring[2])
        self.assertAlmostEqual(sum(probs), 1.0, places=12)

        # Analytic Riemannian tangent STE gradient MUST match FP64 central FD <= 1e-8!
        gc = verify_fmnmx_cayley_ste_gradcheck(scores, v_ring, grad_out, beta=8.0, fd_eps=1e-6)
        self.assertLessEqual(gc["max_score_grad_fd_err"], 1e-8)
        self.assertLessEqual(gc["radial_orthogonality_err"], 1e-12)

        # Verify both grad_v_mode="probs" and "onehot_blend" sum to g_tan across ring slots
        _, gv_probs, g_tan = hard_fmnmx_cayley_ste_backward_ref(
            grad_out, probs, v_ring, v_star, idx_star, beta=8.0, grad_v_mode="probs"
        )
        _, gv_blend, _ = hard_fmnmx_cayley_ste_backward_ref(
            grad_out, probs, v_ring, v_star, idx_star, beta=8.0, grad_v_mode="onehot_blend", onehot_gamma=0.5
        )
        for j in range(32):
            self.assertAlmostEqual(sum(gv_probs[m][j] for m in range(8)), g_tan[j], places=12)
            self.assertAlmostEqual(sum(gv_blend[m][j] for m in range(8)), g_tan[j], places=12)

    def test_warp_fmnmx_argmax_32_law3_nan_sanitization_and_tiebreak(self) -> None:
        # Even when lane 0 is NaN and several other lanes are NaN, (win_score, win_slot) stay locked!
        scores = [float("nan") if i in (0, 1, 7, 15, 31) else -10.0 + 0.1 * i for i in range(32)]
        scores[14] = 3.25
        scores[28] = 3.25  # equal tie -> higher slot 28 wins deterministically!
        win_sc, win_slot = warp_fmnmx_argmax_32_ref(scores)
        self.assertEqual(win_sc, 3.25)
        self.assertEqual(win_slot, 28)

        # All-NaN input sanitizes to -inf and picks slot 31 deterministically (never crashes/desyncs)
        all_nan_sc, all_nan_slot = warp_fmnmx_argmax_32_ref([float("nan")] * 32)
        self.assertTrue(math.isinf(all_nan_sc) and all_nan_sc < 0.0)
        self.assertEqual(all_nan_slot, 31)

    def test_pass_b_onehot_0x7f_imma_m16n8k32_exact_extraction(self) -> None:
        v_col_s8 = [(((c * 17 + k * 5) % 121) - 60) for c in range(8) for k in range(32)]
        for win_slot in (0, 1, 7, 15, 16, 23, 31):
            a_row = pack_onehot_imma_a_row_s8(win_slot)
            self.assertEqual(sum(1 for x in a_row if x == 127), 16)
            self.assertEqual(sum(1 for x in a_row if x != 0 and x != 127), 0)
            extracted = pass_b_onehot_imma_extract(win_slot, v_col_s8)
            expected = [127 * v_col_s8[c * 32 + win_slot] for c in range(8)]
            self.assertEqual(extracted, expected)

    def test_so3_adjoint_sign_invariance_homomorphism_and_orthogonality(self) -> None:
        p = su2_cayley_unit(0.45, -0.35, 0.25)
        q = su2_cayley_unit(-0.2, 0.6, -0.3)
        pq = q_mul(p, q)
        rp = su2_to_so3_adjoint_9d(p)
        rq = su2_to_so3_adjoint_9d(q)
        rpq = su2_to_so3_adjoint_9d(pq)
        r_neg_p = su2_to_so3_adjoint_9d((-p[0], -p[1], -p[2], -p[3]))

        # Exact +-I invariance: R(-p) == R(p)
        for a, b in zip(rp, r_neg_p):
            self.assertAlmostEqual(a, b, places=6)

        # Exact homomorphism: R(p * q) == R(p) @ R(q)
        for i in range(3):
            for j in range(3):
                mat_ij = sum(rp[i * 3 + k] * rq[k * 3 + j] for k in range(3))
                self.assertAlmostEqual(mat_ij, rpq[i * 3 + j], places=5)

        # Orthogonality R^T R == I_3 & det(R) == +1
        for i in range(3):
            for j in range(3):
                dot_ij = sum(rp[k * 3 + i] * rp[k * 3 + j] for k in range(3))
                self.assertAlmostEqual(dot_ij, 1.0 if i == j else 0.0, places=5)
        det = (
            rp[0] * (rp[4] * rp[8] - rp[5] * rp[7])
            - rp[1] * (rp[3] * rp[8] - rp[5] * rp[6])
            + rp[2] * (rp[3] * rp[7] - rp[4] * rp[6])
        )
        self.assertAlmostEqual(det, 1.0, places=5)

    def test_obs_orda_09_single_step_cayley_unit_ball_covers_180deg_involutions(self) -> None:
        # OBS-ORDA-09: ||omega|| == 1 -> q = (0, u_hat) -> 180-deg SO(3) involution (R^2 == I, tr(R) == -1)!
        inv_sqrt3 = 1.0 / math.sqrt(3.0)
        q_inv = su2_cayley_unit(inv_sqrt3, -inv_sqrt3, inv_sqrt3)
        self.assertAlmostEqual(q_inv[0], 0.0, places=6)
        r_inv = su2_to_so3_adjoint_9d(q_inv)
        self.assertAlmostEqual(r_inv[0] + r_inv[4] + r_inv[8], -1.0, places=5)
        for i in range(3):
            for j in range(3):
                r2_ij = sum(r_inv[i * 3 + k] * r_inv[k * 3 + j] for k in range(3))
                self.assertAlmostEqual(r2_ij, 1.0 if i == j else 0.0, places=5)

        # Smooth rational saturation keeps ||omega_sat|| strictly < 2.0 even for huge inputs
        big = omega_rational_saturate((1e4, -2e4, 3e4))
        self.assertLess(math.sqrt(sum(c * c for c in big)), 2.0)
        unit = omega_rational_saturate((2.0, 0.0, 0.0))  # ||w||=2 -> ||w_sat|| = 2/(1+1) = 1.0 exact!
        self.assertAlmostEqual(unit[0], 1.0, places=12)

    def test_s3_and_a5_group_axioms_and_seeded_datasets(self) -> None:
        s3_e, s3_t = build_s3_group()
        a5_e, a5_t = build_a5_group()
        self.assertEqual(len(s3_e), 6)
        self.assertEqual(len(a5_e), 60)

        # Non-Abelian check on both S_3 and A_5
        self.assertTrue(any(s3_t[a][b] != s3_t[b][a] for a in range(6) for b in range(6)))
        self.assertTrue(any(a5_t[a][b] != a5_t[b][a] for a in range(10) for b in range(10)))

        # Determinism check
        w1, t1, _ = generate_group_word_dataset("A5", 10, 64, seed=2026)
        w2, t2, _ = generate_group_word_dataset("A5", 10, 64, seed=2026)
        self.assertEqual(w1, w2)
        self.assertEqual(t1, t2)
        self.assertEqual(len(H16E_ARMS), 5)

    def test_deterministic_preflight_summary_and_r5_fail_closed_guards(self) -> None:
        r1 = run_h16e_cpu_preflight()
        r2 = run_h16e_cpu_preflight()
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        self.assertTrue(r1["pass_b_onehot_imma_exact"])
        self.assertLessEqual(r1["gradcheck_max_fd_err"], 1e-8)

        with self.assertRaises(S116H16eError):
            warp_fmnmx_argmax_32_ref([1.0] * 16)
        with self.assertRaises(S116H16eError):
            pack_onehot_imma_a_row_s8(32)
        with self.assertRaises(S116H16eError):
            hard_fmnmx_cayley_ste_forward_ref([0.0], [[1.0, 0.0]], beta=0.0)
        with self.assertRaises(S116H16eError):
            hard_fmnmx_cayley_ste_forward_ref([float("nan"), float("nan")], [[1.0], [1.0]], beta=8.0)
        with self.assertRaises(S116H16eError):
            generate_group_word_dataset("Z4", 4, 8, seed=42)


if __name__ == "__main__":
    unittest.main()
