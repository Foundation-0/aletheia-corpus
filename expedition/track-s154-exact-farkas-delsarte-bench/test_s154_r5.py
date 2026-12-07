"""R5 fail-closed & mutation-hardened test suite for Track S154 (EXP-Q25e Part B)."""
from __future__ import annotations

from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_s154_exact_farkas_delsarte as mod


EPS_1E9 = Fraction(1, 10 ** 9)


class TestS154PrimitivesAndAstPurity(unittest.TestCase):
    def test_exact_primitives_and_rejections(self) -> None:
        self.assertEqual(mod.q_int(5), Fraction(5, 1))
        with self.assertRaisesRegex(mod.S154Error, "EXPECTED_STRICT_INT"):
            mod.q_int(True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "EXPECTED_STRICT_INT"):
            mod.q_int(1.0)  # type: ignore[arg-type]

        self.assertEqual(mod.q_make(6, 4), Fraction(3, 2))
        with self.assertRaisesRegex(mod.S154Error, "EXPECTED_INT_PAIR"):
            mod.q_make(True, 2)  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "EXPECTED_INT_PAIR"):
            mod.q_make(2, True)  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "ZERO_DENOMINATOR"):
            mod.q_make(3, 0)

        self.assertEqual(mod.q_div(Fraction(3, 4), Fraction(2, 5)), Fraction(15, 8))
        with self.assertRaisesRegex(mod.S154Error, "EXPECTED_FRACTION"):
            mod.q_div(1, Fraction(1, 2))  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "EXPECTED_FRACTION"):
            mod.q_div(Fraction(1, 2), 1)  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "ZERO_DIVISION"):
            mod.q_div(Fraction(1, 2), Fraction(0, 1))

        self.assertEqual(mod.fmt_q(Fraction(6, 4)), "3/2")
        with self.assertRaisesRegex(mod.S154Error, "FMT_EXPECTED_FRACTION"):
            mod.fmt_q(1)  # type: ignore[arg-type]

        self.assertEqual(mod.parse_q_str("3/4"), Fraction(3, 4))
        self.assertEqual(mod.parse_q_str("-7"), Fraction(-7, 1))
        for bad in ("", 123, "1/2/3", "abc", "1/xyz", "1/0"):
            with self.assertRaises(mod.S154Error):
                mod.parse_q_str(bad)  # type: ignore[arg-type]

        self.assertEqual(mod.exact_binom(6, 2), 15)
        self.assertEqual(mod.exact_binom(6, 4), 15)
        self.assertEqual(mod.exact_binom(6, 0), 1)
        self.assertEqual(mod.exact_binom(6, 6), 1)
        self.assertEqual(mod.exact_binom(6, -1), 0)
        self.assertEqual(mod.exact_binom(6, 7), 0)
        with self.assertRaisesRegex(mod.S154Error, "BAD_BINOM_ARGS"):
            mod.exact_binom(-1, 0)
        with self.assertRaisesRegex(mod.S154Error, "BAD_BINOM_ARGS"):
            mod.exact_binom(True, 0)  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "BAD_BINOM_ARGS"):
            mod.exact_binom(5, True)  # type: ignore[arg-type]

        self.assertEqual(mod.lcm_int(6, 10), 30)
        self.assertEqual(mod.lcm_int(-6, 10), 30)
        with self.assertRaisesRegex(mod.S154Error, "LCM_ZERO"):
            mod.lcm_int(0, 5)
        with self.assertRaisesRegex(mod.S154Error, "LCM_ZERO"):
            mod.lcm_int(5, 0)

    def test_ast_purity_guard_accepts_clean_and_rejects_all_forbidden_patterns(self) -> None:
        clean_src = (
            "from fractions import Fraction\n"
            "from math import gcd, isqrt\n"
            "import math\n"
            "def f(a, b, obj):\n"
            "    return gcd(a, b) + isqrt(16) + math.gcd(2, 4) + obj.log(2) + Fraction(3, 4)\n"
        )
        res = mod.verify_ast_purity(clean_src)
        self.assertGreater(res["nodes_checked"], 10)
        self.assertEqual(res["ast_div"], 0)

        # Verifier script itself must pass hardened AST self-audit
        self_src = Path(mod.__file__).read_text(encoding="utf-8")
        self_audit = mod.verify_ast_purity(self_src)
        self.assertEqual(self_audit["ast_div"], 0)
        self.assertEqual(self_audit["float_literals"], 0)
        self.assertEqual(self_audit["fraction_str_calls"], 0)

        bad_cases = [
            ("x = 1 / 2\n", "AST_FORBIDDEN_DIV"),
            ("p = Path('a') / 'b'\n", "AST_FORBIDDEN_DIV"),
            ("assert True\n", "AST_FORBIDDEN_BARE_ASSERT"),
            ("x = 1.5\n", "AST_FORBIDDEN_FLOAT_LITERAL"),
            ("import numpy as np\n", "AST_FORBIDDEN_FLOAT_IMPORT"),
            ("from scipy.optimize import linprog\n", "AST_FORBIDDEN_FLOAT_IMPORT"),
            ("from math import log\n", "AST_FORBIDDEN_MATH_IMPORT"),
            ("from math import comb\n", "AST_FORBIDDEN_MATH_IMPORT"),
            ("import math\nx = math.log(2)\n", "AST_FORBIDDEN_MATH_ATTR"),
            ("x = float(1)\n", "AST_FORBIDDEN_FLOAT_CALL"),
            ("from fractions import Fraction\nx = Fraction('1/2')\n", "AST_FORBIDDEN_FRACTION_STR"),
            ("from fractions import Fraction\nx = Fraction(f'{a}/2')\n", "AST_FORBIDDEN_FRACTION_STR"),
            ("from fractions import Fraction\nx = Fraction(numerator=1)\n", "AST_FORBIDDEN_FRACTION_KWARGS"),
            ("from fractions import Fraction\nx = Fraction()\n", "AST_FORBIDDEN_FRACTION_ARITY"),
            ("from fractions import Fraction\nx = Fraction(1, 2, 3)\n", "AST_FORBIDDEN_FRACTION_ARITY"),
        ]
        for snippet, expected in bad_cases:
            with self.subTest(snippet=snippet):
                with self.assertRaisesRegex(mod.S154Error, expected):
                    mod.verify_ast_purity(snippet)

    def test_json_tree_clean_and_strict_loader(self) -> None:
        mod.check_json_tree_clean({"ok": [1, "2/3", ("a", True)]})
        with self.assertRaisesRegex(mod.S154Error, "JSON_FORBIDDEN_FLOAT"):
            mod.check_json_tree_clean({"v": 1.25})
        for tok in mod.FORBIDDEN_LEAK_TOKENS:
            with self.assertRaisesRegex(mod.S154Error, "JSON_FORBIDDEN_LEAK"):
                mod.check_json_tree_clean({"msg": f"bad {tok} leak"})
            with self.assertRaisesRegex(mod.S154Error, "JSON_FORBIDDEN_LEAK"):
                mod.check_json_tree_clean({f"k_{tok}": 1})

        with tempfile.TemporaryDirectory() as td:
            p = Path(td).joinpath("sample.json")
            p.write_text('{"x": 1.5}\n', encoding="utf-8")
            with self.assertRaisesRegex(mod.S154Error, "JSON_FORBIDDEN_FLOAT"):
                mod.load_strict_json(p)
            p.write_text('{"x": NaN}\n', encoding="utf-8")
            with self.assertRaisesRegex(mod.S154Error, "JSON_BAD_CONST"):
                mod.load_strict_json(p)
            p.write_text("{bad json", encoding="utf-8")
            with self.assertRaisesRegex(mod.S154Error, "JSON_PARSE_ERROR"):
                mod.load_strict_json(p)
            p.write_text("[1, 2, 3]\n", encoding="utf-8")
            with self.assertRaisesRegex(mod.S154Error, "JSON_ROOT_NOT_DICT"):
                mod.load_strict_json(p)
            p.write_text('{"ok": "1/2"}\n', encoding="utf-8")
            self.assertEqual(mod.load_strict_json(p), {"ok": "1/2"})


class TestS154LinearAlgebraAndFarkasR5(unittest.TestCase):
    def test_fangcheng_vs_naive_solve_rank_and_residual(self) -> None:
        self.assertEqual(mod.fangcheng_rank_z([]), 0)
        self.assertEqual(mod.fangcheng_rank_z([[0, 2], [3, 4]]), 2)
        self.assertEqual(mod.fangcheng_rank_z([[1, 2, 3], [2, 4, 6], [0, 0, 0]]), 1)
        self.assertEqual(mod.fangcheng_rank_z([[0, 1], [0, 2]]), 1)
        self.assertEqual(mod.fangcheng_rank_z([[1, 0], [0, 1], [1, 1]]), 2)

        # Row swap + zero below pivot
        a_int = [[0, 2, 1], [3, 1, 0], [0, 0, 5]]
        b_int = [5, 5, 15]
        sol_fc = mod.fangcheng_solve_z(a_int, b_int)
        a_q = [[Fraction(v, 1) for v in r] for r in a_int]
        b_q = [Fraction(v, 1) for v in b_int]
        sol_nv = mod.naive_dense_fraction_solve_q(a_q, b_q)
        self.assertEqual(sol_fc, sol_nv)
        self.assertEqual(sol_fc, [Fraction(4, 3), Fraction(1, 1), Fraction(3, 1)])
        mod.verify_linear_residual_q(a_int, b_int, sol_fc)

        # Perturb residual by 1/10^9 -> rejected
        bad_sol = [sol_fc[0] + EPS_1E9, sol_fc[1], sol_fc[2]]
        with self.assertRaisesRegex(mod.S154Error, "LINEAR_RESIDUAL_NONZERO"):
            mod.verify_linear_residual_q(a_int, b_int, bad_sol)
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_linear_residual_q(a_int, b_int, [1.0, sol_fc[1], sol_fc[2]])  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "RESIDUAL_DIM_MISMATCH"):
            mod.verify_linear_residual_q(a_int, b_int[:2], sol_fc)
        with self.assertRaisesRegex(mod.S154Error, "RESIDUAL_DIM_MISMATCH"):
            mod.verify_linear_residual_q(a_int, b_int, sol_fc[:2])

        # Singular & bad dimension errors
        for fn, mat, rhs in (
            (mod.fangcheng_solve_z, [[1, 2], [2, 4]], [3, 6]),
            (mod.naive_dense_fraction_solve_q, [[Fraction(1, 1), Fraction(2, 1)], [Fraction(2, 1), Fraction(4, 1)]], [Fraction(3, 1), Fraction(6, 1)]),
        ):
            with self.assertRaisesRegex(mod.S154Error, "SINGULAR_SYSTEM"):
                fn(mat, rhs)  # type: ignore[arg-type]
        with self.assertRaisesRegex(mod.S154Error, "BAD_SOLVE_DIMS"):
            mod.fangcheng_solve_z([], [])
        with self.assertRaisesRegex(mod.S154Error, "BAD_SOLVE_DIMS"):
            mod.fangcheng_solve_z([[1]], [1, 2])
        with self.assertRaisesRegex(mod.S154Error, "NON_SQUARE_SYSTEM"):
            mod.fangcheng_solve_z([[1, 2], [3]], [1, 2])
        with self.assertRaisesRegex(mod.S154Error, "BAD_SOLVE_DIMS"):
            mod.naive_dense_fraction_solve_q([], [])
        with self.assertRaisesRegex(mod.S154Error, "BAD_SOLVE_DIMS"):
            mod.naive_dense_fraction_solve_q([[Fraction(1, 1)]], [Fraction(1, 1), Fraction(2, 1)])

        # _dot_q & _clear_matrix_denoms_z error guards
        with self.assertRaisesRegex(mod.S154Error, "DOT_LEN_MISMATCH"):
            mod._dot_q([Fraction(1, 1)], [])
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod._dot_q([1.0], [Fraction(1, 1)])  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod._dot_q([Fraction(1, 1)], [1.0])  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod._clear_matrix_denoms_z([[1.0]])  # type: ignore[list-item]

    def test_lp_primal_dual_r5_refusal_fixtures_max_and_min(self) -> None:
        # Canonical max_le LP: max x0 + 2 x1 s.t. x0 + x1 <= 4, x1 <= 2, 2 x0 + 2 x1 <= 8 (duplicate tight row)
        a_max = [
            [Fraction(1, 1), Fraction(1, 1)],
            [Fraction(0, 1), Fraction(1, 1)],
            [Fraction(2, 1), Fraction(2, 1)],
            [Fraction(1, 1), Fraction(0, 1)],
        ]
        b_max = [Fraction(4, 1), Fraction(2, 1), Fraction(8, 1), Fraction(5, 1)]
        c_max = [Fraction(1, 1), Fraction(2, 1)]
        x_max = [Fraction(2, 1), Fraction(2, 1)]
        y_max = [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
        res = mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "max_le", active_rows=[0, 1])
        self.assertEqual(res["primal_obj"], "6/1")
        self.assertEqual(res["dual_obj"], "6/1")
        self.assertEqual(res["active_support_rank"], 2)

        # Canonical min_ge LP: min 3 x0 + 4 x1 s.t. x0 + x1 >= 2, x0 + 2 x1 >= 3, x >= 0
        # Optimal: x = (1, 1), y = (2, 1), obj = 7
        a_min = [
            [Fraction(1, 1), Fraction(1, 1)],
            [Fraction(1, 1), Fraction(2, 1)],
        ]
        b_min = [Fraction(2, 1), Fraction(3, 1)]
        c_min = [Fraction(3, 1), Fraction(4, 1)]
        x_min = [Fraction(1, 1), Fraction(1, 1)]
        y_min = [Fraction(2, 1), Fraction(1, 1)]
        res_min = mod.verify_lp_primal_dual_q(a_min, b_min, c_min, x_min, y_min, "min_ge", active_rows=[0, 1])
        self.assertEqual(res_min["primal_obj"], "7/1")
        self.assertEqual(res_min["active_support_rank"], 2)

        # 1. Forged dual with sign flip (both large negative and -1/10^9)
        with self.assertRaisesRegex(mod.S154Error, "DUAL_SIGN_VIOLATION"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, [Fraction(1, 1), Fraction(1, 1), -EPS_1E9, Fraction(0, 1)], "max_le")
        with self.assertRaisesRegex(mod.S154Error, "PRIMAL_NEGATIVE_VAR"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, [-EPS_1E9, Fraction(2, 1)], y_max, "max_le")

        # 2. 1/10^9 violations: primal infeasible, dual infeasible, duality gap nonzero (both senses!)
        with self.assertRaisesRegex(mod.S154Error, "PRIMAL_INFEASIBLE"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, [Fraction(2, 1) + EPS_1E9, Fraction(2, 1)], y_max, "max_le")
        with self.assertRaisesRegex(mod.S154Error, "PRIMAL_INFEASIBLE"):
            mod.verify_lp_primal_dual_q(a_min, b_min, c_min, [Fraction(1, 1) - EPS_1E9, Fraction(1, 1)], y_min, "min_ge")
        with self.assertRaisesRegex(mod.S154Error, "DUAL_INFEASIBLE"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, [Fraction(1, 1) - EPS_1E9, Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)], "max_le")
        with self.assertRaisesRegex(mod.S154Error, "DUAL_INFEASIBLE"):
            mod.verify_lp_primal_dual_q(a_min, b_min, c_min, x_min, [Fraction(2, 1) + EPS_1E9, Fraction(1, 1)], "min_ge")
        with self.assertRaisesRegex(mod.S154Error, "DUALITY_GAP_NONZERO"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, [Fraction(1, 1) + EPS_1E9, Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)], "max_le")

        # 3. Rank-deficient active support (rows 0 and 2 are [1,1] and [2,2], both tight, rank 1 != 2!)
        with self.assertRaisesRegex(mod.S154Error, "RANK_DEFICIENT_ACTIVE_SUPPORT"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "max_le", active_rows=[0, 2])
        # Inactive row in support (row 3 has x0 = 2 < 5)
        with self.assertRaisesRegex(mod.S154Error, "INACTIVE_ROW_IN_SUPPORT"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "max_le", active_rows=[0, 3])
        with self.assertRaisesRegex(mod.S154Error, "EMPTY_ACTIVE_SUPPORT"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "max_le", active_rows=[])
        with self.assertRaisesRegex(mod.S154Error, "BAD_ACTIVE_ROW"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "max_le", active_rows=[-1])
        with self.assertRaisesRegex(mod.S154Error, "BAD_ACTIVE_ROW"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "max_le", active_rows=[4])

        # 4. Float injection in x_vec or y_vec (negative float ensures early type check fires before sign check)
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, [-2.0, Fraction(2, 1)], y_max, "max_le")  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, [-1.0, Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)], "max_le")  # type: ignore[list-item]

        # 5. Schema / dim / row-width guards
        with self.assertRaisesRegex(mod.S154Error, "BAD_LP_SENSE"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max, "eq")
        with self.assertRaisesRegex(mod.S154Error, "EMPTY_LP"):
            mod.verify_lp_primal_dual_q([], [], c_max, x_max, [], "max_le")
        with self.assertRaisesRegex(mod.S154Error, "EMPTY_LP"):
            mod.verify_lp_primal_dual_q(a_max, b_max, [], [], y_max, "max_le")
        with self.assertRaisesRegex(mod.S154Error, "LP_DIM_MISMATCH"):
            mod.verify_lp_primal_dual_q(a_max, b_max[:3], c_max, x_max, y_max, "max_le")
        with self.assertRaisesRegex(mod.S154Error, "LP_DIM_MISMATCH"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max[:1], y_max, "max_le")
        with self.assertRaisesRegex(mod.S154Error, "LP_DIM_MISMATCH"):
            mod.verify_lp_primal_dual_q(a_max, b_max, c_max, x_max, y_max[:3], "max_le")
        with self.assertRaisesRegex(mod.S154Error, "LP_ROW_WIDTH_MISMATCH"):
            mod.verify_lp_primal_dual_q([a_max[0][:1]] + a_max[1:], b_max, c_max, x_max, y_max, "max_le")

    def test_farkas_infeasibility_r5_refusals(self) -> None:
        a = [[Fraction(1, 1)], [Fraction(-1, 1)]]
        b = [Fraction(2, 1), Fraction(-3, 1)]
        y = [Fraction(1, 1), Fraction(1, 1)]
        cert = mod.verify_farkas_infeasibility_q(a, b, y)
        self.assertEqual(cert["b_dot_y"], "-1/1")
        self.assertTrue(cert["infeasible_certified"])

        with self.assertRaisesRegex(mod.S154Error, "FARKAS_DIM_MISMATCH"):
            mod.verify_farkas_infeasibility_q([], [], [])
        with self.assertRaisesRegex(mod.S154Error, "FARKAS_DIM_MISMATCH"):
            mod.verify_farkas_infeasibility_q(a, b[:1], y)
        with self.assertRaisesRegex(mod.S154Error, "FARKAS_DIM_MISMATCH"):
            mod.verify_farkas_infeasibility_q(a, b, y[:1])
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_farkas_infeasibility_q(a, b, [-1.0, Fraction(1, 1)])  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "FARKAS_DUAL_NEGATIVE"):
            mod.verify_farkas_infeasibility_q(a, b, [-EPS_1E9, Fraction(1, 1)])
        with self.assertRaisesRegex(mod.S154Error, "FARKAS_ATY_NONZERO"):
            mod.verify_farkas_infeasibility_q(a, b, [Fraction(1, 1) + EPS_1E9, Fraction(1, 1)])
        with self.assertRaisesRegex(mod.S154Error, "FARKAS_BTY_NOT_NEGATIVE"):
            mod.verify_farkas_infeasibility_q(a, [Fraction(3, 1), Fraction(-3, 1)], y)

    def test_sparse_quotient_lp_and_helper_guards_r5(self) -> None:
        # 2-vertex quotient: goal=0, edge 1->0 weight 3/2, mu=[1,2], caps=[5,5]
        # Optimal h=[0, 3/2], y=[2], z=[3, 0], obj = 3
        goals = [0]
        edges = [(1, 0, Fraction(3, 2))]
        mu = [Fraction(1, 1), Fraction(2, 1)]
        caps = [Fraction(5, 1), Fraction(5, 1)]
        h = [Fraction(0, 1), Fraction(3, 2)]
        dy = [Fraction(2, 1)]
        dz = [Fraction(3, 1), Fraction(0, 1)]
        res = mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, dy, dz)
        self.assertEqual(res["primal_obj"], "3/1")
        self.assertEqual(res["dual_obj"], "3/1")

        # Dimension & type & R5 refusal fixtures on sparse verifier
        with self.assertRaisesRegex(mod.S154Error, "SPARSE_DIM_MISMATCH"):
            mod.verify_quotient_lp_sparse_q(0, goals, edges, [], [], [], dy, [])
        with self.assertRaisesRegex(mod.S154Error, "SPARSE_DIM_MISMATCH"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu[:1], caps, h, dy, dz)
        with self.assertRaisesRegex(mod.S154Error, "SPARSE_DIM_MISMATCH"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps[:1], h, dy, dz)
        with self.assertRaisesRegex(mod.S154Error, "SPARSE_CERT_DIM_MISMATCH"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h[:1], dy, dz)
        with self.assertRaisesRegex(mod.S154Error, "SPARSE_CERT_DIM_MISMATCH"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, [], dz)
        with self.assertRaisesRegex(mod.S154Error, "SPARSE_CERT_DIM_MISMATCH"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, dy, dz[:1])
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, [0.0, Fraction(3, 2)], dy, dz)  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, dy, [3.0, Fraction(0, 1)])  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "NON_EXACT_VALUE"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, [2.0], dz)  # type: ignore[list-item]
        with self.assertRaisesRegex(mod.S154Error, "PRIMAL_NEGATIVE_VAR"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, [-EPS_1E9, Fraction(3, 2)], dy, dz)
        with self.assertRaisesRegex(mod.S154Error, "DUAL_SIGN_VIOLATION"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, dy, [Fraction(3, 1), -EPS_1E9])
        with self.assertRaisesRegex(mod.S154Error, "DUAL_SIGN_VIOLATION"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, [-EPS_1E9], dz)
        with self.assertRaisesRegex(mod.S154Error, "PRIMAL_INFEASIBLE"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, [EPS_1E9, Fraction(3, 2)], dy, dz)
        with self.assertRaisesRegex(mod.S154Error, "PRIMAL_INFEASIBLE"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, [Fraction(0, 1), Fraction(3, 2) + EPS_1E9], dy, dz)
        with self.assertRaisesRegex(mod.S154Error, "DUAL_INFEASIBLE"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, [Fraction(2, 1) - EPS_1E9], dz)
        with self.assertRaisesRegex(mod.S154Error, "DUALITY_GAP_NONZERO"):
            mod.verify_quotient_lp_sparse_q(2, goals, edges, mu, caps, h, [Fraction(2, 1) + EPS_1E9], [Fraction(3, 1) + EPS_1E9, Fraction(0, 1)])

        # Retention gate & local subcone helpers
        self.assertEqual(mod.verify_retention_gate_q(Fraction(1, 2), Fraction(1, 1), Fraction(1, 2)), Fraction(1, 2))
        with self.assertRaisesRegex(mod.S154Error, "OBFUSCATION_RETENTION_BELOW_GATE"):
            mod.verify_retention_gate_q(Fraction(49, 100), Fraction(1, 1), Fraction(1, 2))
        lows = [Fraction(2, 1), Fraction(2, 1)]
        highs = [Fraction(3, 1), Fraction(3, 1)]
        self.assertEqual(mod.verify_local_subcone_q(lows, highs, (0, 1), Fraction(2, 1), Fraction(1, 1)), ["2/1", "3/1"])
        with self.assertRaisesRegex(mod.S154Error, "LOCAL_SUBCONE_INFEASIBLE"):
            mod.verify_local_subcone_q(lows, highs, (0, 1), Fraction(2, 1) - EPS_1E9, Fraction(1, 1))
        with self.assertRaisesRegex(mod.S154Error, "LOCAL_SUBCONE_INFEASIBLE"):
            mod.verify_local_subcone_q(lows, highs, (0, 1), Fraction(2, 1), Fraction(1, 1) + EPS_1E9)


class TestS154FamiliesCertificateBenchmarkAndCli(unittest.TestCase):
    def test_three_families_and_deterministic_certificate_roundtrip_and_tamper(self) -> None:
        cert = mod.build_deterministic_certificate()
        payload = cert["payload"]
        self.assertEqual(payload["energy_power_status"], mod.ENERGY_POWER_STATUS)
        f1 = payload["family1_delsarte"]
        self.assertEqual([c["delsarte_exact_bound"] for c in f1["cases"]], ["16/1", "24/1", "32/1", "40/1"])
        self.assertEqual(f1["cases"][2]["obfuscated_permutation_check"]["gain_retention"], "1/1")
        self.assertEqual(f1["cases"][3]["obfuscated_permutation_check"]["gain_retention"], "1/1")
        f2 = payload["family2_quotient_lp"]
        self.assertEqual(f2["num_vertices"], 48)
        self.assertEqual(f2["orig_check"]["active_support_rank"], 48)
        self.assertEqual(f2["obfuscated_check"]["bound_retention"], "1/1")
        f3 = payload["family3_audit010_farkas"]
        self.assertEqual(f3["zu_chongzhi_global_farkas"]["b_dot_y"], "-32/113")
        self.assertEqual(f3["holder_comma_53tet"]["positive_gap"], "40432553845953101497907")
        self.assertEqual(payload["square_root_guard_check"], {"isqrt_10000": 100, "gcd_355_113": 1})

        # Also test quotient_lp cap-binding branch explicitly (unreachable vertex hits upper cap)
        qa, qb, qc, qh, qy, qact = mod.synthesize_quotient_lp_exact(
            2, [0], [], [Fraction(1, 1), Fraction(2, 1)], [Fraction(5, 1), Fraction(3, 1)]
        )
        qres = mod.verify_lp_primal_dual_q(qa, qb, qc, qh, qy, "max_le", active_rows=qact)
        self.assertEqual(qres["primal_obj"], "6/1")
        self.assertEqual(qres["active_support_rank"], 2)

        with tempfile.TemporaryDirectory() as td:
            cpath = Path(td).joinpath("cert.json")
            buf = io.StringIO()
            with patch("sys.stdout", buf):
                rc = mod.main(["--write", str(cpath)])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(buf.getvalue())["status"], "WROTE_CERT")

            buf2 = io.StringIO()
            with patch("sys.stdout", buf2):
                rc2 = mod.main(["--check", str(cpath)])
            self.assertEqual(rc2, 0)
            self.assertEqual(json.loads(buf2.getvalue())["certificate_sha256"], cert["certificate_sha256"])

            # Default stdout mode
            buf3 = io.StringIO()
            with patch("sys.stdout", buf3):
                rc3 = mod.main([])
            self.assertEqual(rc3, 0)
            self.assertEqual(json.loads(buf3.getvalue())["certificate_sha256"], cert["certificate_sha256"])

            # Tamper checks: schema, payload type, energy_power_status, payload_sha, cert_sha, live recompute
            orig = json.loads(cpath.read_text(encoding="utf-8"))
            tamper_cases = [
                ("CERT_SCHEMA_MISMATCH", lambda d: d.__setitem__("schema", "bad")),
                ("CERT_PAYLOAD_NOT_DICT", lambda d: d.__setitem__("payload", [])),
                ("CERT_ENERGY_STATUS_BAD", lambda d: d["payload"].__setitem__("energy_power_status", "BAD")),
                ("CERT_PAYLOAD_SHA_MISMATCH", lambda d: d.__setitem__("payload_sha256", "0" * 64)),
                ("CERT_SHA_MISMATCH", lambda d: d.__setitem__("certificate_sha256", "0" * 64)),
            ]
            for err_code, mutator in tamper_cases:
                bad = json.loads(json.dumps(orig))
                mutator(bad)
                tpath = Path(td).joinpath("bad_cert.json")
                tpath.write_text(json.dumps(bad), encoding="utf-8")
                with self.assertRaisesRegex(mod.S154Error, err_code):
                    mod.check_certificate_artifact(tpath)

            # Re-signed tampered payload -> caught by CERT_LIVE_RECOMPUTE_MISMATCH
            forged = json.loads(json.dumps(orig))
            forged["payload"]["square_root_guard_check"]["isqrt_10000"] = 99
            forged["payload_sha256"] = mod.sha256_json(forged["payload"])
            forged_body = {
                "schema": forged["schema"],
                "payload": forged["payload"],
                "payload_sha256": forged["payload_sha256"],
            }
            forged["certificate_sha256"] = mod.sha256_json(forged_body)
            fpath = Path(td).joinpath("forged_cert.json")
            fpath.write_text(json.dumps(forged), encoding="utf-8")
            with self.assertRaisesRegex(mod.S154Error, "CERT_LIVE_RECOMPUTE_MISMATCH"):
                mod.check_certificate_artifact(fpath)
            err_buf = io.StringIO()
            with patch("sys.stderr", err_buf):
                self.assertEqual(mod.main(["--check", str(fpath)]), 2)
            self.assertIn("CERT_LIVE_RECOMPUTE_MISMATCH", err_buf.getvalue())

    def test_cs08_benchmark_cli_and_tamper_guards(self) -> None:
        with self.assertRaisesRegex(mod.S154Error, "BAD_REPEATS"):
            mod.run_cs08_benchmark(repeats=0)
        with self.assertRaisesRegex(mod.S154Error, "BAD_REPEATS"):
            mod.run_cs08_benchmark(repeats=True)  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory() as td:
            bpath = Path(td).joinpath("bench.json")
            buf = io.StringIO()
            with patch("sys.stdout", buf):
                rc = mod.main(["--benchmark", str(bpath), "--repeats", "1"])
            self.assertEqual(rc, 0)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["status"], "WROTE_BENCH")

            buf2 = io.StringIO()
            with patch("sys.stdout", buf2):
                rc2 = mod.main(["--check-bench", str(bpath)])
            self.assertEqual(rc2, 0)
            self.assertEqual(json.loads(buf2.getvalue())["benchmark_sha256"], out["benchmark_sha256"])

            orig = json.loads(bpath.read_text(encoding="utf-8"))
            self.assertEqual(len(orig["payload"]["linear_basis_scaling"]), 3)
            self.assertTrue(orig["payload"]["within_cs08_limit"])
            self.assertTrue(orig["payload"]["w11_obs7_tractable_slowdown_control"]["slowdown_observed"])

            # Tamper benchmark fields & re-sign where needed
            def _resign(d: dict) -> dict:
                d["payload_sha256"] = mod.sha256_json(d["payload"])
                body = {"schema": d["schema"], "payload": d["payload"], "payload_sha256": d["payload_sha256"]}
                d["benchmark_sha256"] = mod.sha256_json(body)
                return d

            bench_tampers = [
                ("BENCH_SCHEMA_MISMATCH", lambda d: d.__setitem__("schema", "bad"), False),
                ("BENCH_PAYLOAD_NOT_DICT", lambda d: d.__setitem__("payload", []), False),
                ("BENCH_ENERGY_STATUS_BAD", lambda d: d["payload"].__setitem__("energy_power_status", "BAD"), False),
                ("BENCH_PAYLOAD_SHA_MISMATCH", lambda d: d.__setitem__("payload_sha256", "0" * 64), False),
                ("BENCH_SHA_MISMATCH", lambda d: d.__setitem__("benchmark_sha256", "0" * 64), False),
                ("BENCH_CS08_TIME_BAD", lambda d: d["payload"].__setitem__("total_benchmark_ns", 0), True),
                ("BENCH_CS08_TIME_BAD", lambda d: d["payload"].__setitem__("total_benchmark_ns", mod.CS08_LIMIT_NS + 1), True),
                ("BENCH_CS08_TIME_BAD", lambda d: d["payload"].__setitem__("total_benchmark_ns", True), True),
                ("BENCH_CS08_FLAG_FALSE", lambda d: d["payload"].__setitem__("within_cs08_limit", False), True),
                ("BENCH_W11_CTRL_MISSING", lambda d: d["payload"].__setitem__("w11_obs7_tractable_slowdown_control", []), True),
                ("BENCH_RATIO_NONPOSITIVE", lambda d: d["payload"]["w11_obs7_tractable_slowdown_control"].__setitem__("certified_over_direct_slowdown_q", "0/1"), True),
            ]
            for err_code, mutator, resign in bench_tampers:
                bad = json.loads(json.dumps(orig))
                mutator(bad)
                if resign:
                    _resign(bad)
                tpath = Path(td).joinpath("bad_bench.json")
                tpath.write_text(json.dumps(bad), encoding="utf-8")
                with self.assertRaisesRegex(mod.S154Error, err_code):
                    mod.check_benchmark_artifact(tpath)


if __name__ == "__main__":
    unittest.main()
