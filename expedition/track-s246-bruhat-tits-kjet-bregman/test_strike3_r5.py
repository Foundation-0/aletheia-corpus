# SPDX-License-Identifier: MIT
"""Unit tests for verify_strike3.py: positive paths, exact boundaries, and every named rejection.

Standard library `unittest` only; exact arithmetic only; no bare assert statements.
Run from the bundle directory:
  python3 -B -m unittest test_strike3_r5
  python3 -I -B test_strike3_r5.py
  python3 -I -B -m unittest discover -s . -p test_strike3_r5.py
"""
from __future__ import annotations

import contextlib
import io
import json
from fractions import Fraction as F
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_strike3 as vs  # noqa: E402


class CodeAssertions(unittest.TestCase):
    def assertCode(self, code, fn, *args, **kwargs):
        with self.assertRaises(vs.VerificationError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code, ctx.exception.detail)
        return ctx.exception


# =============================================================================
# Core helpers
# =============================================================================

class TestCore(CodeAssertions):
    def test_check_cond(self):
        vs.check_cond(True, "ERR_X", "ok")
        err = self.assertCode("ERR_X", vs.check_cond, False, "ERR_X", "detail")
        self.assertEqual(err.detail, "detail")
        self.assertEqual(str(err), "ERR_X: detail")

    def test_expect_fail_paths(self):
        def boom():
            raise vs.VerificationError("ERR_A", "a")

        res = vs.expect_fail(boom, "ERR_A", "lbl")
        self.assertEqual(res, {"control": "lbl", "expected_code": "ERR_A", "caught": True, "detail": "a"})
        self.assertCode("ERR_CONTROL_WRONG_ERROR_CODE", vs.expect_fail, boom, "ERR_B", "lbl")
        self.assertCode("ERR_CONTROL_UNEXPECTEDLY_PASSED", vs.expect_fail, lambda: None, "ERR_A", "lbl")

    def test_solve_linear_exact(self):
        sol = vs.solve_linear_exact([[F(0), F(2)], [F(3), F(1)]], [F(4), F(5)])
        self.assertEqual(sol, [F(1), F(2)])
        self.assertCode("ERR_SINGULAR_MATRIX", vs.solve_linear_exact, [[F(1), F(2)], [F(2), F(4)]], [F(1), F(1)])

    def test_dot(self):
        self.assertEqual(vs.dot([F(1), F(2)], [F(3), F(4)]), F(11))


# =============================================================================
# Part A
# =============================================================================

class TestPartA(CodeAssertions):
    def test_schur_res_values_and_guards(self):
        self.assertEqual(vs.schur_res(2, F(1), 3), F(7, 4))
        self.assertEqual(vs.schur_res(2, F(2), 5), F(5))
        self.assertEqual(vs.schur_res(2, F(1), 0), F(0))
        self.assertCode("ERR_INVALID_BRANCHING", vs.schur_res, 1, F(1), 3)
        self.assertCode("ERR_INVALID_BRANCHING", vs.schur_res, True, F(1), 3)
        self.assertCode("ERR_INVALID_DEPTH", vs.schur_res, 2, F(1), -1)
        self.assertCode("ERR_INVALID_RHO", vs.schur_res, 2, F(0), 3)
        self.assertCode("ERR_INVALID_RHO", vs.schur_res, 2, 1, 3)

    def test_uniform_bound_positive_and_boundary(self):
        margin = vs.certify_uniform_resistance_bound(2, F(1), F(2), 30)
        self.assertEqual(margin, F(2) - vs.schur_res(2, F(1), 30))
        # Exactly at the bound (R_3(2,2) = 3) must be rejected; one step earlier passes.
        self.assertCode("ERR_CRITICAL_OR_SUPERCRITICAL_PINCH", vs.certify_uniform_resistance_bound, 2, F(2), F(3), 3)
        self.assertEqual(vs.certify_uniform_resistance_bound(2, F(2), F(3), 2), F(1))

    def test_uniform_bound_controls(self):
        self.assertCode("ERR_CRITICAL_OR_SUPERCRITICAL_PINCH", vs.certify_uniform_resistance_bound, 2, F(2), F(10), 40)
        self.assertCode("ERR_CRITICAL_OR_SUPERCRITICAL_PINCH", vs.certify_uniform_resistance_bound, 3, F(4), F(10), 40)
        err = self.assertCode("ERR_SUBCRITICAL_BOUND_EXCEEDED", vs.certify_uniform_resistance_bound, 2, F(1), F(15, 8), 40)
        self.assertIn("R_4=15/8", err.detail)

    def test_schur_identities_positive(self):
        for rho in (F(1, 2), F(2), F(3)):
            for L1 in range(4):
                vs.certify_schur_identities(2, rho, L1, 2)

    def test_schur_identities_semigroup_fault(self):
        bad = lambda p, rho, L: vs.schur_res(p, rho, L) + F(L * L)  # noqa: E731
        self.assertCode("ERR_SEMIGROUP_FAIL", vs.certify_schur_identities, 2, F(1), 1, 1, res=bad)

    def test_schur_identities_cleared_fault(self):
        bad = lambda p, rho, L: vs.schur_res(p, rho, L) + (F(1) if L == 3 else F(0))  # noqa: E731
        self.assertCode("ERR_GEOM_CLEARED_FAIL", vs.certify_schur_identities, 2, F(1), 3, 0, res=bad)

    def test_schur_identities_critical_faults(self):
        low = lambda p, rho, L: vs.schur_res(p, rho, L) - (F(1) if L == 3 else F(0))  # noqa: E731
        self.assertCode("ERR_SUPERCRIT_DIV_FAIL", vs.certify_schur_identities, 2, F(2), 3, 0, res=low)
        high = lambda p, rho, L: vs.schur_res(p, rho, L) + (F(1) if L == 3 else F(0))  # noqa: E731
        self.assertCode("ERR_CRIT_EXACT_FAIL", vs.certify_schur_identities, 2, F(2), 3, 0, res=high)

    def test_monopole_formula_positive(self):
        w = [F(3, 2), F(1, 3), F(5, 7)]
        for d in range(3):
            phi = vs.certify_monopole_formula(2, 3, w, d)
            self.assertEqual(phi, vs.exact_monopole_energy_formula(2, 3, w, d))
            vs.certify_monopole_sandwich(2, 3, w, d, phi)

    def test_monopole_formula_rejections(self):
        w = [F(1), F(2, 3)]
        self.assertCode("ERR_NONPOSITIVE_WEIGHT", vs.certify_monopole_formula, 2, 2, [F(1), F(0)], 0)
        self.assertCode("ERR_NONPOSITIVE_WEIGHT", vs.certify_monopole_formula, 2, 2, [F(1)], 0)
        self.assertCode("ERR_DEPTH_RANGE", vs.certify_monopole_formula, 2, 2, w, 2)
        self.assertCode("ERR_DEPTH_RANGE", vs.certify_monopole_formula, 2, 2, w, -1)
        self.assertCode(
            "ERR_MONOPOLE_FORMULA_MISMATCH", vs.certify_monopole_formula, 2, 2, w, 0,
            formula=vs.naive_monopole_energy_formula,
        )
        fake_literal = lambda p, n, ww, d: (F(1), vs.exact_monopole_energy_formula(p, n, ww, d))  # noqa: E731
        self.assertCode("ERR_UNTWISTED_DTN_NONZERO", vs.certify_monopole_formula, 2, 2, w, 0, literal=fake_literal)

    def test_naive_formula_differs(self):
        w = [F(1), F(2, 3)]
        self.assertNotEqual(vs.naive_monopole_energy_formula(2, 2, w, 1), vs.exact_monopole_energy_formula(2, 2, w, 1))

    def test_sandwich_boundaries(self):
        p, n, w, d = 3, 3, [F(1), F(1, 2), F(4)], 1
        r_br = F(1) / w[d] + vs.subtree_eff_res(p, n, w, d + 1)
        lb = F(4 * (p - 1)) / (p * r_br)
        ub = F(4) / r_br
        vs.certify_monopole_sandwich(p, n, w, d, lb)
        vs.certify_monopole_sandwich(p, n, w, d, ub)
        eps = F(1, 10 ** 6)
        self.assertCode("ERR_SANDWICH_LOWER_VIOLATED", vs.certify_monopole_sandwich, p, n, w, d, lb - eps)
        self.assertCode("ERR_SANDWICH_UPPER_VIOLATED", vs.certify_monopole_sandwich, p, n, w, d, ub + eps)

    def test_root_monopole(self):
        rho = F(3, 2)
        w = [(1 / rho) ** k for k in range(3)]
        phi = vs.certify_monopole_formula(2, 3, w, 0)
        vs.certify_root_monopole(2, 3, rho, phi)
        self.assertCode("ERR_ROOT_MONOPOLE_MISMATCH", vs.certify_root_monopole, 2, 3, rho, phi + F(1, 7))

    def test_star_schur(self):
        vs.certify_star_schur(3, F(3, 5), F(7, 11))

        def bad_schur(L, interior, boundary):
            S = vs.schur_complement_exact(L, interior, boundary)
            S[0][0] += F(1, 9)
            return S

        self.assertCode("ERR_STAR_SCHUR_FAIL", vs.certify_star_schur, 3, F(3, 5), F(7, 11), schur=bad_schur)

    def test_verify_part_a(self):
        res = vs.verify_part_a()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["power_law_weight_checks"], 16)
        self.assertEqual(res["non_power_law_weight_checks"], 48)
        self.assertEqual(res["literal_twisted_laplacian_checks"], 64)
        self.assertEqual(res["star_schur_checks"], 6)


# =============================================================================
# Part B
# =============================================================================

class TestPartB(CodeAssertions):
    A = [F(2), F(-3), F(5, 4), F(1, 7)]

    def test_jet_inverse(self):
        inv = vs.jet_inv(self.A, 3)
        self.assertEqual(vs.jet_mul(self.A, inv, 3), [F(1), F(0), F(0), F(0)])
        vs.certify_jet_inverse(self.A, inv, 3)
        bad = list(inv)
        bad[3] += F(1, 1000)
        self.assertCode("ERR_JET_INV_FAIL", vs.certify_jet_inverse, self.A, bad, 3)

    def test_jet_inv_singular(self):
        self.assertCode("ERR_SINGULAR_JET_ZERO_CONSTANT", vs.jet_inv, [F(0), F(1), F(2)], 2)
        self.assertCode("ERR_SINGULAR_JET_ZERO_CONSTANT", vs.jet_inv, [], 2)

    def test_leibniz(self):
        b = [F(1), F(1, 2), F(-2), F(3)]
        vs.certify_leibniz(self.A, b, 3)

        def bad_mul(x, y, order):
            out = vs.jet_mul(x, y, order)
            out[-1] += F(1)
            return out

        self.assertCode("ERR_LEIBNIZ_FAIL", vs.certify_leibniz, self.A, b, 3, mul=bad_mul)

    def test_craig_sulem(self):
        vs.certify_craig_sulem_shift(F(3, 7), F(5, 2), 6)
        scaled = lambda a, order: [2 * x for x in vs.jet_inv(a, order)]  # noqa: E731
        self.assertCode("ERR_CS_G0_FAIL", vs.certify_craig_sulem_shift, F(3, 7), F(5, 2), 6, inv=scaled)

        def perturbed(a, order):
            out = vs.jet_inv(a, order)
            out[2] += F(1, 3)
            return out

        self.assertCode("ERR_CS_GAUGE_FAIL", vs.certify_craig_sulem_shift, F(3, 7), F(5, 2), 6, inv=perturbed)

    def test_box_inequality(self):
        self.assertEqual(vs.certify_box_inequality(F(1), F(1), F(1), F(1)), F(0))
        self.assertEqual(vs.certify_box_inequality(F(3), F(4), F(5), F(41, 70)), F(2) - F(123, 70))
        err = self.assertCode("ERR_QUAD_RESONANCE_CONST1_VIOLATED", vs.certify_box_inequality, F(1), F(1), F(7, 5), F(1))
        self.assertIn("c*min(r1,r2)=1", err.detail)

    def test_three_wave(self):
        vs.certify_three_wave(F(3), F(4), F(5))
        self.assertCode("ERR_NONPOSITIVE_FREQUENCY", vs.certify_three_wave, F(0), F(4), F(5))
        self.assertCode("ERR_3WAVE_NONRES", vs.certify_three_wave, F(1), F(1), F(2))

    def test_box_b_constant(self):
        vs.certify_box_b_constant(F(41, 70))
        self.assertCode("ERR_CSHARP_INVALID", vs.certify_box_b_constant, F(1))
        self.assertCode("ERR_CSHARP_INVALID", vs.certify_box_b_constant, F(7, 10))

    def test_rnt(self):
        w, xi = vs.rnt_point(F(1, 3), F(1, 2))
        vs.certify_rnt_point(w, xi)
        bad_xi = list(xi)
        bad_xi[0] += 1
        self.assertCode("ERR_RNT_SQ", vs.certify_rnt_point, w, bad_xi)
        self.assertCode("ERR_RNT_OMEGA", vs.certify_rnt_point, [F(1), F(2), F(3), F(4)], [F(1), F(-4), F(9), F(16)])
        self.assertCode("ERR_RNT_XI", vs.certify_rnt_point, [F(1), F(1), F(1), F(1)], [F(1), F(-1), F(1), F(1)])

    def test_vb_schur(self):
        p_vec = [F(3, 4), F(0)]
        vs.certify_vb_schur(p_vec, [F(1, 2), F(1)], F(7, 3))
        bad_solver = lambda M, b: [x + F(1, 5) for x in vs.solve_linear_exact(M, b)]  # noqa: E731
        self.assertCode("ERR_VB_SCHUR_MISMATCH", vs.certify_vb_schur, p_vec, [F(1, 2), F(1)], F(7, 3), solver=bad_solver)

    def test_curved_l_m_literal_vectors(self):
        p, xi, g = [F(3, 4), F(0)], [F(0), F(4)], F(5)
        l_vec, m_re, m_im = vs.curved_l_m(p, xi, g)
        self.assertEqual(l_vec, (F(5), F(0)))
        self.assertEqual(m_re, [F(-15, 4), F(0)])
        self.assertEqual(m_im, [F(0), F(25, 4)])

    def test_curved_LvsM(self):
        self.assertEqual(vs.verify_curved_LvsM([F(3, 4), F(0)], [F(0), F(4)], F(5)), (F(0), F(0)))
        self.assertEqual(vs.verify_curved_LvsM([F(0), F(0)], [F(3), F(4)], F(-5)), (F(0), F(0)))
        err = self.assertCode("ERR_LVSM_NONZERO", vs.verify_curved_LvsM, [F(3, 4), F(0)], [F(0), F(4)], F(6))
        self.assertIn("(11, 0)", err.detail)

    def test_n3_two_form(self):
        p = [F(3, 4), F(0)]
        k1, k2, k3 = [F(1, 2), F(1)], [F(-1, 4), F(2)], [F(-1, 4), F(1)]
        vs.verify_n3_two_form(p, k1, k2, k3, F(5), F(11, 5), F(13, 7), F(17, 9))
        self.assertCode("ERR_N3_TWOFORM_MISMATCH", vs.verify_n3_two_form, p, k1, k2, k3, F(6), F(11, 5), F(13, 7), F(17, 9))

    def test_g2_reduction(self):
        args = ([F(3), F(4)], [F(5), F(0)], [F(-8), F(8)])
        vs.certify_g2_reduction(*args, F(12), F(17, 2), F(13), F(5))
        vs.certify_g2_reduction(*args, F(-12), F(1, 3), F(-2), F(7))
        self.assertCode("ERR_G2_REC_CLOSED", vs.certify_g2_reduction, *args, F(13), F(17, 2), F(13), F(5))

    def test_double_null(self):
        H = [[3, 2], [2, 6]]
        vs.certify_double_null(H, [1, 4], 17, [1, 2], [-1, 1], [2, -3])
        self.assertCode("ERR_DOUBLE_NULL_Z", vs.certify_double_null, [[3, 5], [2, 6]], [1, 4], 17, [1, 2], [-1, 1], [2, -3])

    def test_dispersion_hessian_matrix_literal(self):
        self.assertEqual(vs.dispersion_hessian_matrix([1, 2]), [[7, -6], [-6, -2]])
        self.assertEqual(vs.bilinear_form([[1, 2], [3, 4]], [1, 0], [0, 1]), 2)

    def test_dispersion_hessian(self):
        self.assertEqual(vs.certify_dispersion_hessian([1, 2, 3]), 2)
        self.assertCode("ERR_HESS_RADIAL", vs.certify_dispersion_hessian, [0, 0])
        self.assertCode("ERR_HESS_XI0_ZERO", vs.certify_dispersion_hessian, [0, 1])

        def bad_hess(xi):
            H = vs.dispersion_hessian_matrix(xi)
            H[1][1] += 1
            return H

        self.assertCode("ERR_HESS_TAN", vs.certify_dispersion_hessian, [1, 0], hess=bad_hess)

    def test_scaling(self):
        vs.certify_scaling(3, F(6), vs.scaling_delta_s(3, F(6)))
        self.assertEqual(vs.scaling_delta_s(2, F(6)), F(1, 12))
        self.assertCode("ERR_SCALING_DELTA", vs.certify_scaling, 3, F(6), F(1, 13))

    def test_scaling_threshold(self):
        vs.certify_scaling_threshold(2, F(8))
        vs.certify_scaling_threshold(3, F(4))
        vs.certify_scaling_threshold(4, F(16, 5))
        self.assertCode("ERR_SCALING_THRESHOLD", vs.certify_scaling_threshold, 2, F(4))
        self.assertCode("ERR_SCALING_THRESHOLD_HIGH_DIM", vs.certify_scaling_threshold, 4, F(17, 5))

    def test_verify_part_b(self):
        res = vs.verify_part_b()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["rnt_checks"], 25)
        self.assertEqual(res["curved_symbol_dim_checks"], 3)
        self.assertEqual(res["three_wave_checks"], 5)
        self.assertEqual(res["hessian_positive_dirs"], [1, 2, 3, 4])


# =============================================================================
# Part C
# =============================================================================

class TestPartC(CodeAssertions):
    Q513 = vs.cone_pt(F(3), F(2))

    def test_strict_positive_defect(self):
        self.assertEqual(vs.certify_strict_positive_defect("F4", vs.P_INT, vs.Q_STAR, self.Q513), F(514, 5))
        self.assertEqual(
            vs.certify_strict_positive_defect("F3", vs.P_INT, vs.Q_STAR, [F(6), F(6), F(6)]), F(177, 5)
        )
        self.assertCode("ERR_EFLAT_ZERO_DEFECT", vs.certify_strict_positive_defect, "F3", vs.P_FLAT, vs.Q_STAR, self.Q513)
        self.assertCode("ERR_EXTERIOR_NEGATIVE_DEFECT", vs.certify_strict_positive_defect, "F4", vs.P_EXT, vs.Q_STAR, self.Q513)
        self.assertCode(
            "ERR_ZERO_DEFECT", vs.certify_strict_positive_defect, "F4", vs.P_INT, vs.Q_STAR, vs.cone_pt(F(2), F(1))
        )
        self.assertCode("ERR_UNKNOWN_POTENTIAL", vs.certify_strict_positive_defect, "F5", vs.P_INT, vs.Q_STAR, self.Q513)

    def test_cone_point_positive(self):
        for u, v in ((F(3), F(2)), (F(2), F(1)), (F(1), F(0)), (F(1), F(1))):
            vs.certify_cone_point(u, v, vs.cone_pt(u, v), vs.P_INT, vs.P_EXT, vs.P_FLAT, vs.Q_STAR)

    def test_cone_point_rejections(self):
        u, v = F(3), F(2)
        q = vs.cone_pt(u, v)
        args = (vs.P_INT, vs.P_EXT, vs.P_FLAT, vs.Q_STAR)
        self.assertCode("ERR_NOT_ON_CONE", vs.certify_cone_point, u, v, [F(5), F(12), F(14)], *args)
        self.assertCode("ERR_CONE_PARAM", vs.certify_cone_point, u, v, [F(3), F(4), F(5)], *args)
        self.assertCode("ERR_F3_NOT_ZERO", vs.certify_cone_point, u, v, q, vs.P_INT, vs.P_EXT, vs.P_INT, vs.Q_STAR)
        self.assertCode("ERR_GLOBAL_BERN_MISMATCH", vs.certify_cone_point, u, v, q, vs.P_EXT, vs.P_EXT, vs.P_FLAT, vs.Q_STAR)
        self.assertCode("ERR_EXTERIOR_NEG_MISMATCH", vs.certify_cone_point, u, v, q, vs.P_INT, vs.P_INT, vs.P_FLAT, vs.Q_STAR)
        self.assertCode(
            "ERR_STRICT_SIGN_MISMATCH", vs.certify_cone_point, F(1), F(-1), vs.cone_pt(F(1), F(-1)), *args
        )

    def test_bivariate_bernstein_pos(self):
        self.assertEqual(vs.certify_bivariate_bernstein_pos([[F(1), F(2)], [F(3), F(1, 2)]]), F(1, 2))
        self.assertCode("ERR_BERNSTEIN_NONPOSITIVE_COEFF", vs.certify_bivariate_bernstein_pos, [[F(1), F(0)], [F(3), F(2)]])
        self.assertCode("ERR_BERNSTEIN_NONPOSITIVE_COEFF", vs.certify_bivariate_bernstein_pos, [[F(1), F(-1)], [F(3), F(2)]])

    def test_poly_helpers(self):
        self.assertEqual(vs.poly2_scale(F(0), {(1, 0): F(2)}), {})
        self.assertEqual(vs.poly2_add({(0, 0): F(1)}, {(0, 0): F(-1)}), {})
        self.assertEqual(vs.poly2_pow({(1, 0): F(1), (0, 0): F(1)}, 2), {(0, 0): F(1), (1, 0): F(2), (2, 0): F(1)})
        bern = vs.mono_to_bern2({(1, 0): F(1)}, 1, 1)
        self.assertEqual(bern, [[F(0), F(0)], [F(1), F(1)]])
        self.assertEqual(vs.bern_eval2(bern, F(1, 3), F(1, 2)), F(1, 3))
        self.assertEqual(vs.bern_eval1([F(8), F(16), F(24), F(30), F(24)], F(0)), F(8))

    def test_patch(self):
        u0, du, v0, dv = vs.PATCH
        bern = vs.patch_defect_bernstein(u0, du, v0, dv)
        self.assertEqual(vs.certify_patch_min(bern, vs.PATCH_MIN), vs.PATCH_MIN)
        self.assertCode("ERR_B66_MIN_DRIFT", vs.certify_patch_min, bern, vs.PATCH_MIN + 1)
        self.assertEqual(vs.certify_patch_grid(bern, u0, du, v0, dv, vs.P_INT, vs.Q_STAR, 2), 9)
        bad = [row[:] for row in bern]
        bad[3][3] += F(1)
        self.assertCode("ERR_PATCH_EVAL_MISMATCH", vs.certify_patch_grid, bad, u0, du, v0, dv, vs.P_INT, vs.Q_STAR, 2)

    def test_trivariate(self):
        c = vs.trivariate_test_coeffs(2)
        self.assertEqual(min(c.values()), c[(0, 0, 0)])
        self.assertEqual(max(c.values()), c[(2, 2, 2)])
        self.assertEqual(vs.certify_trivariate_bernstein(c, 2, (F(0), F(0), F(0))), F(1))
        self.assertEqual(vs.certify_trivariate_bernstein(c, 2, (F(1), F(1), F(1))), F(101, 21))
        vs.certify_trivariate_bernstein(c, 2, (F(1, 3), F(2, 7), F(3, 4)))
        self.assertCode("ERR_3D_BERNSTEIN_LOWER", vs.certify_trivariate_bernstein, c, 2, (F(-1), F(-1), F(-1)))
        self.assertCode("ERR_3D_BERNSTEIN_UPPER", vs.certify_trivariate_bernstein, c, 2, (F(2), F(2), F(2)))
        bad_basis = lambda n, i, t: vs.bern_basis(n, i, t) * F(11, 10)  # noqa: E731
        self.assertCode(
            "ERR_3D_PARTITION_UNITY", vs.certify_trivariate_bernstein, c, 2, (F(1, 2), F(1, 2), F(1, 2)), basis=bad_basis
        )

    def test_dikin(self):
        self.assertEqual(vs.certify_dikin(F(0)), F(1, 2))
        self.assertEqual(vs.certify_dikin(F(1)), F(11, 6))
        self.assertCode("ERR_DIKIN_LOWER", vs.certify_dikin, F(-1, 2))
        self.assertCode("ERR_DIKIN_UPPER", vs.certify_dikin, F(2))

    def test_verify_part_c(self):
        res = vs.verify_part_c()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["global_cone_checks"], 54)
        self.assertEqual(res["bivariate_deg66_coeff_count"], 49)
        self.assertEqual(res["bivariate_deg66_min_coeff"], "3036929493/2097152")
        self.assertEqual(res["patch_grid_checks"], 25)
        self.assertEqual(res["trivariate_grid_checks"], 64)


# =============================================================================
# Must-fail controls
# =============================================================================

class TestMustFailControls(unittest.TestCase):
    def test_controls(self):
        res = vs.verify_must_fail_controls()
        self.assertEqual(len(res), 11)
        self.assertTrue(all(r["caught"] for r in res))
        codes = {r["expected_code"] for r in res}
        self.assertEqual(
            codes,
            {
                "ERR_CRITICAL_OR_SUPERCRITICAL_PINCH",
                "ERR_SUBCRITICAL_BOUND_EXCEEDED",
                "ERR_MONOPOLE_FORMULA_MISMATCH",
                "ERR_QUAD_RESONANCE_CONST1_VIOLATED",
                "ERR_JET_INV_FAIL",
                "ERR_LVSM_NONZERO",
                "ERR_N3_TWOFORM_MISMATCH",
                "ERR_EFLAT_ZERO_DEFECT",
                "ERR_EXTERIOR_NEGATIVE_DEFECT",
                "ERR_BERNSTEIN_NONPOSITIVE_COEFF",
            },
        )


# =============================================================================
# Lean hygiene
# =============================================================================

BUNDLE_FILES = (
    "lean-toolchain", "lake-manifest.json", "lakefile.toml", "LICENSE",
    "Strike3.lean", "VerifyAxioms.lean",
)


def axiom_names(root: Path):
    return vs.parse_verify_axioms(vs.strip_lean_comments((root / "VerifyAxioms.lean").read_text(encoding="utf-8")))


def fake_runner_for(names, rc=0, extra=""):
    out = "".join(f"'{n}' depends on axioms: [propext, Quot.sound]\n" for n in names) + extra
    return lambda root: (rc, out, "lean error" if rc else "")


class TestLeanScanners(CodeAssertions):
    def test_strip_nested_comments_and_strings(self):
        src = 'a /- x /- y -/ still -/ b -- tail\nc "q -- not /- comment" d\n/-- doc -/ e'
        out = vs.strip_lean_comments(src)
        self.assertEqual(vs.lean_words(out), ["a", "b", "c", "d", "e"])
        self.assertEqual(out.count("\n"), 2)
        self.assertEqual(vs.strip_lean_comments('"a\\"b"'), '""')
        self.assertEqual(vs.strip_lean_comments("/- a\nb -/x"), "  \n  x")
        self.assertEqual(vs.strip_lean_comments('"a\nb"'), '"\n"')

    def test_strip_rejections(self):
        self.assertCode("ERR_UNTERMINATED_COMMENT", vs.strip_lean_comments, "a /- /- -/ b")
        self.assertCode("ERR_UNTERMINATED_STRING", vs.strip_lean_comments, 'a "abc')

    def test_banned_tokens(self):
        vs.scan_banned_lean("ok.lean", "#print axioms foo\ntheorem t : True := trivial")
        for tok in vs.BANNED_LEAN_WORDS:
            with self.subTest(tok=tok):
                self.assertCode("ERR_BANNED_LEAN_TOKEN", vs.scan_banned_lean, "x.lean", f"theorem t := {tok}")
        self.assertCode("ERR_BANNED_LEAN_TOKEN", vs.scan_banned_lean, "x.lean", "import   " + "Mathlib.Tactic")
        hidden = vs.strip_lean_comments("/- outer /- " + "sor" + "ry -/ -/ theorem t := rfl")
        vs.scan_banned_lean("x.lean", hidden)
        exposed = vs.strip_lean_comments("/- outer /- a -/ -/ " + "sor" + "ry")
        self.assertCode("ERR_BANNED_LEAN_TOKEN", vs.scan_banned_lean, "x.lean", exposed)

    def test_banned_qualified_and_evasive_tokens(self):
        evasions = (
            "Lean." + "ofReduceBool",
            "Lean." + "trustCompiler",
            "Foo." + "skipKernelTC",
            "Grind." + "BVDecide",
            "Classical . " + "choice",
            "open Classical\ntheorem t : True := " + "choice",
            "sor" + "ryAx",
            "Foo.sor" + "ry",
        )
        for code in evasions:
            with self.subTest(code=code):
                self.assertCode("ERR_BANNED_LEAN_TOKEN", vs.scan_banned_lean, "x.lean", code)
        vs.scan_banned_lean(
            "ok.lean",
            vs.strip_lean_comments("theorem t : True := trivial\n-- Lean." + "ofReduceBool in a comment"),
        )

    def test_parse_public_theorems(self):
        code = (
            "namespace A.B\n"
            "theorem t1 : True := trivial\n"
            "private theorem hidden : True := trivial\n"
            "section S\n"
            "@[simp] protected theorem t2 : True := trivial\n"
            "end S\n"
            "theorem _root_.top : True := trivial\n"
            "section\n"
            "theorem t3 (x : Nat) : True := trivial\n"
            "end\n"
            "end A.B\n"
        )
        self.assertEqual(vs.parse_public_theorems(code, "m"), ["A.B.t1", "A.B.t2", "top", "A.B.t3"])

    def test_parse_public_lemmas(self):
        code = (
            "namespace A\n"
            "lemma l1 : True := trivial\n"
            "private lemma hidden : True := trivial\n"
            "@[simp] protected lemma l2 : True := trivial\n"
            "theorem t1 : True := trivial\n"
            "end A\n"
        )
        self.assertEqual(vs.parse_public_theorems(code, "m"), ["A.l1", "A.l2", "A.t1"])

    def test_parse_scope_rejections(self):
        self.assertCode("ERR_LEAN_SCOPE_SYNTAX", vs.parse_public_theorems, "namespace\nend", "m")
        self.assertCode("ERR_LEAN_SCOPE_MISMATCH", vs.parse_public_theorems, "end A", "m")
        self.assertCode("ERR_LEAN_SCOPE_MISMATCH", vs.parse_public_theorems, "namespace A\nend B", "m")
        self.assertCode("ERR_LEAN_SCOPE_MISMATCH", vs.parse_public_theorems, "namespace A\ntheorem t : True := trivial", "m")

    def test_parse_verify_axioms(self):
        self.assertEqual(vs.parse_verify_axioms("import Strike3\n\n#print axioms A.b\n"), ["A.b"])
        self.assertCode("ERR_VERIFYAXIOMS_EXTRA_COMMAND", vs.parse_verify_axioms, "import Strike3\n#eval 1\n")
        self.assertCode("ERR_VERIFYAXIOMS_EXTRA_COMMAND", vs.parse_verify_axioms, "#print axioms A B\n")

    def test_parse_live_output(self):
        out = "'a' depends on axioms: [propext]\n\n'b' does not depend on any axioms\n'c' depends on axioms: [Quot.sound]\n"
        self.assertEqual(vs.parse_live_axiom_output(out), ["a", "b", "c"])
        self.assertCode("ERR_DISALLOWED_AXIOM", vs.parse_live_axiom_output, "'a' depends on axioms: [" + "sor" + "ryAx]\n")
        self.assertCode(
            "ERR_DISALLOWED_AXIOM", vs.parse_live_axiom_output,
            "'a' depends on axioms: [Classical." + "choice, propext, Quot.sound]\n",
        )

    def test_check_exact_set(self):
        vs.check_exact_set(["a", "b"], ["b", "a"], "ERR_S", "lbl")
        self.assertCode("ERR_S", vs.check_exact_set, ["a", "a", "b"], ["a", "b"], "ERR_S", "lbl")
        self.assertCode("ERR_S", vs.check_exact_set, ["a"], ["a", "b"], "ERR_S", "lbl")
        self.assertCode("ERR_S", vs.check_exact_set, ["a", "b", "c"], ["a", "b"], "ERR_S", "lbl")


def copy_bundle(dst: Path) -> Path:
    """Copy the Lean/licence part of the bundle (never the Python sources) into dst/bundle."""
    root = dst / "bundle"
    (root / "Strike3").mkdir(parents=True)
    for name in BUNDLE_FILES:
        shutil.copyfile(HERE / name, root / name)
    for mod in vs.LEAN_MODULES:
        shutil.copyfile(HERE / "Strike3" / f"{mod}.lean", root / "Strike3" / f"{mod}.lean")
    return root


def real_theorem_names():
    names = []
    for mod in vs.LEAN_MODULES:
        code = vs.strip_lean_comments((HERE / "Strike3" / f"{mod}.lean").read_text(encoding="utf-8"))
        names.extend(vs.parse_public_theorems(code, mod))
    return names


class TestLeanHygiene(CodeAssertions):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = copy_bundle(Path(self._tmp.name))
        self.names = axiom_names(self.root)
        self.runner = fake_runner_for(self.names)

    def tearDown(self):
        self._tmp.cleanup()

    def edit(self, rel, fn):
        path = self.root / rel
        path.write_text(fn(path.read_text(encoding="utf-8")), encoding="utf-8")

    def run_hygiene(self, live=True, runner=None):
        return vs.verify_lean_hygiene(self.root, run_live_lean=live, runner=runner or self.runner)

    def test_copy_passes(self):
        res = self.run_hygiene()
        self.assertEqual(res["public_theorems"], 246)
        self.assertEqual(res["live_audit"], {"mode": "live_lean_4_36_0", "axiom_lines": 246, "verified": True})
        self.assertEqual(res["lean_files_checked"], 8)
        static = self.run_hygiene(live=False)
        self.assertEqual(static["live_audit"], {"mode": "static_only", "axiom_lines": 0, "verified": False})

    @unittest.skipUnless(shutil.which("lake") is not None, "Lean toolchain (lake) not installed")
    def test_real_lake_axiom_sweep(self):
        rc, out, err = vs.run_lake_axioms(HERE)
        self.assertEqual(rc, 0, err)
        live = vs.parse_live_axiom_output(out)
        names = real_theorem_names()
        self.assertEqual(len(names), vs.EXPECTED_THEOREM_COUNT)
        self.assertEqual(len(live), 246)
        vs.check_exact_set(live, names, "ERR_LIVE_AXIOM_SET_MISMATCH", "live")
        vs.check_exact_set(axiom_names(HERE), names, "ERR_AXIOM_AUDIT_COVERAGE", "VerifyAxioms.lean")

    def test_toolchain(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
        self.assertCode("ERR_LEAN_TOOLCHAIN", self.run_hygiene)

    def test_packages(self):
        self.edit("lake-manifest.json", lambda t: t.replace('"packages": []', '"packages": [{"name": "m"}]'))
        self.assertCode("ERR_NONEMPTY_PACKAGES", self.run_hygiene)

    def test_module_set(self):
        (self.root / "Strike3" / "Extra.lean").write_text("-- SPDX-License-Identifier: MIT\n", encoding="utf-8")
        self.assertCode("ERR_LEAN_MODULE_SET", self.run_hygiene)

    def test_license_missing_and_wrong(self):
        (self.root / "LICENSE").unlink()
        self.assertCode("ERR_LICENSE_MISSING", self.run_hygiene)
        (self.root / "LICENSE").write_text("Proprietary\n", encoding="utf-8")
        self.assertCode("ERR_LICENSE_NOT_MIT", self.run_hygiene)

    def test_crlf(self):
        self.edit("lakefile.toml", lambda t: t.replace("\n", "\r\n"))
        self.assertCode("ERR_CRLF_DETECTED", self.run_hygiene)

    def test_home_path(self):
        self.edit("Strike3/NonVacuity.lean", lambda t: t + "-- see /" + "home/user\n")
        self.assertCode("ERR_RAW_HOME_PATH", self.run_hygiene)

    def test_internal_id(self):
        (self.root / "NOTES.md").write_text(
            "<!-- SPDX-License-Identifier: MIT -->\n" + "STRIKE" + "-3\n", encoding="utf-8"
        )
        self.assertCode("ERR_INTERNAL_ID", self.run_hygiene)

    def test_internal_tool_name(self):
        (self.root / "NOTES.md").write_text(
            "<!-- SPDX-License-Identifier: MIT -->\n" + "ale" + "theia\n", encoding="utf-8"
        )
        self.assertCode("ERR_INTERNAL_ID", self.run_hygiene)

    def test_lemma_keyword_counts(self):
        self.edit(
            "Strike3/NonVacuity.lean",
            lambda t: t.replace("theorem nonvacuity_partA", "lemma nonvacuity_partA", 1),
        )
        res = self.run_hygiene()
        self.assertEqual(res["public_theorems"], 246)

    def test_extra_public_lemma_drift(self):
        self.edit(
            "Strike3/NonVacuity.lean",
            lambda t: t.replace("end Strike3.NonVacuity", "lemma brand_new_lemma : True := trivial\nend Strike3.NonVacuity"),
        )
        self.assertCode("ERR_THEOREM_COUNT_DRIFT", self.run_hygiene)

    def test_missing_spdx(self):
        self.edit("lakefile.toml", lambda t: t.split("\n", 1)[1])
        self.assertCode("ERR_MISSING_SPDX", self.run_hygiene)

    def test_banned_token_in_module(self):
        self.edit("Strike3/NonVacuity.lean", lambda t: t.replace("end Strike3.NonVacuity", "ax" + "iom cheat : False\nend Strike3.NonVacuity"))
        self.assertCode("ERR_BANNED_LEAN_TOKEN", self.run_hygiene)

    def test_duplicate_theorem(self):
        self.edit(
            "Strike3/NonVacuity.lean",
            lambda t: t.replace("end Strike3.NonVacuity", "theorem nonvacuity_partA_and_pinch_refutation : True := trivial\nend Strike3.NonVacuity"),
        )
        self.assertCode("ERR_DUPLICATE_THEOREM", self.run_hygiene)

    def test_theorem_count_drift(self):
        self.edit("Strike3/NonVacuity.lean", lambda t: t.replace("end Strike3.NonVacuity", "theorem brand_new : True := trivial\nend Strike3.NonVacuity"))
        self.assertCode("ERR_THEOREM_COUNT_DRIFT", self.run_hygiene)

    def test_dropped_audit_line(self):
        target = "#print axioms " + self.names[-1] + "\n"
        self.edit("VerifyAxioms.lean", lambda t: t.replace(target, ""))
        self.assertCode("ERR_AXIOM_AUDIT_COVERAGE", self.run_hygiene)

    def test_pycache(self):
        (self.root / "__pycache__").mkdir()
        self.assertCode("ERR_PYCACHE_PRESENT", self.run_hygiene)

    def test_pyc_file(self):
        (self.root / "Strike3" / "stray.pyc").write_bytes(b"x")
        self.assertCode("ERR_PYC_PRESENT", self.run_hygiene)

    def test_live_failures(self):
        self.assertCode("ERR_LIVE_LEAN_FAILED", self.run_hygiene, runner=fake_runner_for(self.names, rc=1))
        self.assertCode("ERR_LIVE_AXIOM_SET_MISMATCH", self.run_hygiene, runner=fake_runner_for(self.names[:-1]))
        self.assertCode(
            "ERR_LIVE_AXIOM_SET_MISMATCH", self.run_hygiene, runner=fake_runner_for(self.names + [self.names[0]])
        )
        self.assertCode(
            "ERR_DISALLOWED_AXIOM", self.run_hygiene,
            runner=fake_runner_for(self.names, extra="'x' depends on axioms: [" + "sor" + "ryAx]\n"),
        )


# =============================================================================
# Entry point
# =============================================================================

class TestMain(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = copy_bundle(Path(self._tmp.name))
        self.runner = fake_runner_for(axiom_names(self.root))

    def tearDown(self):
        self._tmp.cleanup()

    def run_main(self, argv, runner=None):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = vs.main(argv, runner=runner or self.runner, root=self.root)
        return rc, buf.getvalue()

    def test_static_only_is_not_verified(self):
        rc, out = self.run_main(["--skip-live-lean", "--json"])
        self.assertEqual(rc, 2)
        data = json.loads(out)
        self.assertEqual(data["overall_status"], "STATIC_ONLY_UNVERIFIED")
        self.assertEqual(data["must_fail_controls_count"], 11)
        self.assertEqual(len(data["must_fail_controls_distinct_codes"]), 10)
        self.assertFalse(data["lean_hygiene"]["live_audit"]["verified"])

    def test_live_run_pass_text(self):
        rc, out = self.run_main([])
        self.assertEqual(rc, 0)
        self.assertTrue(out.startswith("VERIFY PASS | "))
        self.assertIn("Must-fail controls: 11/11 caught, 10 distinct error codes", out)
        self.assertIn("246 public theorems, 246 live-audited (live_lean_4_36_0)", out)

    def test_live_failure_exit_code(self):
        rc, out = self.run_main([], runner=lambda root: (1, "", "boom"))
        self.assertEqual(rc, 1)
        self.assertEqual(out, "VERIFY FAIL | ERR_LIVE_LEAN_FAILED: boom\n")

    def test_static_text_banner(self):
        rc, out = self.run_main(["--skip-live-lean"], runner=lambda root: (1, "", "must not be called"))
        self.assertEqual(rc, 2)
        self.assertTrue(out.startswith("VERIFY INCOMPLETE (STATIC ONLY - NOT VERIFIED) | "))


if __name__ == "__main__":
    unittest.main()
