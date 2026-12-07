#!/usr/bin/env python3
"""Unit tests for gw_pcwsc_cocycle (0 bare asserts, 3x -I isolated mode safe)."""
from __future__ import annotations

import math
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gw_pcwsc_cocycle.operators import (
    biased_simultaneous_cotangent_q,
    causal_triangle_midpoint_moments_q,
    cocycle_transport_jacobian_q,
    cone_project_kkt_q,
    householder_swap_operator_q,
    lag_debiased_estimator_q,
    oblique_swap_operator_q,
    q_eye,
    q_mat_det,
    q_mat_frob_sq,
    q_mat_mul,
    q_mat_T,
    q_mat_vec,
    span_project_q,
    swap_frobenius_norm_sq_q,
    uniform_pair_estimator_q,
    unit_sphere_householder_swap_f64,
)


class TestGwPcwscCocycle(unittest.TestCase):
    def test_a1_householder_equals_oblique_iff_equal_norm(self) -> None:
        c = Fraction(2499, 2501)
        s = Fraction(100, 2501)
        vs = [Fraction(1), Fraction(0)]
        vt = [c, s]
        T = oblique_swap_operator_q(vs, vt)
        H = householder_swap_operator_q(vs, vt)
        self.assertEqual(T, H)
        self.assertEqual(q_mat_mul(H, H), q_eye(2))
        self.assertEqual(q_mat_mul(q_mat_T(H), H), q_eye(2))
        self.assertEqual(q_mat_det(H), Fraction(-1))
        self.assertEqual(q_mat_vec(H, vs), vt)
        self.assertEqual(q_mat_vec(H, vt), vs)

    def test_a1_unequal_norm_blowup_and_sphere_rescue(self) -> None:
        c = Fraction(2499, 2501)
        s = Fraction(100, 2501)
        r = Fraction(2)
        T = oblique_swap_operator_q([Fraction(1), Fraction(0)], [r * c, r * s])
        self.assertEqual(q_mat_mul(T, T), q_eye(2))
        self.assertEqual(q_mat_frob_sq(T), swap_frobenius_norm_sq_q(r, s * s))
        self.assertEqual(q_mat_frob_sq(T), Fraction(56375009, 40000))

        # Float64 unit-sphere Householder swap is isometric even for r=2 near-collinear
        H_f64 = unit_sphere_householder_swap_f64([1.0, 0.0, 0.0], [2.0 * float(c), 2.0 * float(s), 0.0])
        h_perp = [0.0, 1.0, 0.0]
        y = [sum(H_f64[i][j] * h_perp[j] for j in range(3)) for i in range(3)]
        self.assertAlmostEqual(math.sqrt(sum(v * v for v in y)), 1.0, places=12)

    def test_a2_strict_cone_vs_span_separation(self) -> None:
        v1 = [Fraction(1), Fraction(0), Fraction(0)]
        v2 = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]

        sp1 = span_project_q([Fraction(-1), Fraction(0), Fraction(0)], [v1, v2])
        cn1 = cone_project_kkt_q([Fraction(-1), Fraction(0), Fraction(0)], [v1, v2])
        self.assertEqual(sp1["dist_sq"], Fraction(0))
        self.assertEqual(cn1["dist_sq"], Fraction(1))
        self.assertTrue(cn1["kkt_certified"])

        sp2 = span_project_q([Fraction(0), Fraction(1), Fraction(0)], [v1, v2])
        cn2 = cone_project_kkt_q([Fraction(0), Fraction(1), Fraction(0)], [v1, v2])
        self.assertEqual(sp2["dist_sq"], Fraction(0))
        self.assertEqual(cn2["dist_sq"], Fraction(9, 25))
        self.assertTrue(cn2["kkt_certified"])

    def test_a3_debiasing_and_exact_midpoint_moments(self) -> None:
        k111 = [Fraction(1) for _ in range(111)]
        self.assertEqual(biased_simultaneous_cotangent_q(111, k111), Fraction(56))
        self.assertEqual(uniform_pair_estimator_q(111, k111), Fraction(1))
        self.assertEqual(lag_debiased_estimator_q(111, k111), Fraction(1))

        for M in (1, 2, 5, 16, 64, 111):
            moms = causal_triangle_midpoint_moments_q(M)
            self.assertEqual(moms["m_const"], Fraction(1))
            self.assertEqual(moms["m_u"], Fraction(1, 3))
            self.assertEqual(moms["m_v"], Fraction(2, 3))
            self.assertEqual(moms["m_lag"], Fraction(1, 3))

    def test_cocycle_transitivity(self) -> None:
        J_A = [[Fraction(2), Fraction(1)], [Fraction(-1), Fraction(3)]]
        P_BA_L = [[Fraction(1), Fraction(2)], [Fraction(0), Fraction(1)]]
        P_BA_l = [[Fraction(1), Fraction(0)], [Fraction(3), Fraction(1)]]
        P_CB_L = [[Fraction(2), Fraction(-1)], [Fraction(1), Fraction(1)]]
        P_CB_l = [[Fraction(1), Fraction(1)], [Fraction(-1), Fraction(2)]]
        J_B = cocycle_transport_jacobian_q(J_A, P_BA_L, P_BA_l)
        J_C_step = cocycle_transport_jacobian_q(J_B, P_CB_L, P_CB_l)
        J_C_direct = cocycle_transport_jacobian_q(J_A, q_mat_mul(P_CB_L, P_BA_L), q_mat_mul(P_CB_l, P_BA_l))
        self.assertEqual(J_C_step, J_C_direct)


if __name__ == "__main__":
    unittest.main()
