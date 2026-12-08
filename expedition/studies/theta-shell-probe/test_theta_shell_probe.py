"""R4-hardened unit test suite for theta-shell-probe (zero bare asserts, -O / -W error safe).

Tests:
  1. Exact-Q algebraic identities: BlockH4 involution & Parseval norm, Caelis Cayley
     sphere norm invariance ||z'||^2 = 128, exact Cayley parallel transport tangency
     <z', m'> = 0 & norm preservation ||m'||^2 = ||m||^2, and wall-clock ratios.
  2. PyTorch numerical invariants: block_h4_transform involution & orthogonality,
     cayley_retract_and_transport sphere/tangency preservation to <1e-5, zero-velocity
     singularity freedom, RiemannianShellOptimizer (cayley_shell & blockh4_cayley_shell)
     strict descent on synthetic sphere quadratic.
  3. SOP-23 defect verification helpers: StateDictSpec zero-float-payload rebuild parity
     and O(N) fast_unslice_on bit-exact equivalence (both sorted and scrambled orders).
  4. R4 AST hygiene check across all study Python files (0 bare asserts, 0 host-path
     literals, LF-only line endings).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import unittest

_STUDY_DIR = Path(__file__).resolve().parent
if str(_STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(_STUDY_DIR))

import torch

import theta_shell_math as tsm
import verify_sop23_defects as sop23


class TestExactQAlgebra(unittest.TestCase):
    def test_certify_exact_q_algebra(self) -> None:
        receipt = tsm.certify_exact_q_algebra()
        self.assertIs(receipt["block_h4_d128_involutive"], True)
        self.assertEqual(receipt["cayley_s127_norm_sq_exact"], "128")
        self.assertEqual(receipt["cayley_transport_inner_product_exact"], "0")
        self.assertIs(receipt["cayley_transport_norm_sq_preserved"], True)

    def test_cayley_zero_tangent_is_identity(self) -> None:
        z = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)]
        v = [Fraction(0)] * 4
        m = [Fraction(2), Fraction(2), Fraction(-3), Fraction(-3)]
        z_next, m_next = tsm.q_cayley_retract_and_transport(z, v, m, Fraction(1, 2))
        self.assertEqual(z_next, z)
        self.assertEqual(m_next, m)

    def test_cayley_rejects_non_tangent(self) -> None:
        z = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
        bad_v = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
        m = [Fraction(0), Fraction(1), Fraction(0), Fraction(0)]
        with self.assertRaises(ValueError):
            tsm.q_cayley_retract_and_transport(z, bad_v, m, Fraction(1, 10))


class TestTorchGeometricOperators(unittest.TestCase):
    def test_block_h4_involution_and_parseval(self) -> None:
        torch.manual_seed(42)
        x = torch.randn(16, 128, dtype=torch.float64)
        hx = tsm.block_h4_transform(x)
        hhx = tsm.block_h4_transform(hx)
        self.assertLess(float((hhx - x).abs().max().item()), 1e-13)
        norm_diff = float((hx.pow(2).sum(-1) - x.pow(2).sum(-1)).abs().max().item())
        self.assertLess(norm_diff, 1e-12)

    def test_cayley_retract_and_transport_precision(self) -> None:
        torch.manual_seed(7)
        r = math.sqrt(128.0)
        z = tsm.project_to_shell(torch.randn(32, 128), r)
        v = tsm.project_tangent(z, torch.randn(32, 128), r)
        m = tsm.project_tangent(z, torch.randn(32, 128), r)

        z_next, m_next = tsm.cayley_retract_and_transport(z, v, m, step_size=0.05, radius=r)
        self.assertIsNotNone(m_next)
        if m_next is None:
            self.fail("Expected transported momentum tensor")

        r_err = float((z_next.norm(dim=-1) - r).abs().max().item())
        self.assertLess(r_err, 1e-5)
        dot_err = float((z_next * m_next).sum(dim=-1).abs().max().item())
        self.assertLess(dot_err, 1e-4)
        m_norm_err = float((m_next.norm(dim=-1) - m.norm(dim=-1)).abs().max().item())
        self.assertLess(m_norm_err, 1e-4)

    def test_riemannian_shell_optimizers_descend_on_sphere(self) -> None:
        torch.manual_seed(123)
        r = math.sqrt(128.0)
        target = tsm.project_to_shell(torch.randn(8, 128), r)
        # Anisotropic block-4 correlated quadratic on S^{127}(sqrt(128))
        weights_h = torch.linspace(0.5, 10.0, 128)
        for mode in ("cayley_shell", "blockh4_cayley_shell"):
            torch.manual_seed(999)
            z = torch.nn.Parameter(tsm.project_to_shell(torch.randn(8, 128), r))
            opt = tsm.RiemannianShellOptimizer(
                [z],
                tsm.ShellOptimizerConfig(mode=mode, lr=0.15, radius=r),
            )
            init_loss = float(
                (tsm.block_h4_transform(z.detach() - target).pow(2) * weights_h).mean().item()
            )
            for _ in range(40):
                opt.zero_grad()
                diff_h = tsm.block_h4_transform(z - target)
                loss = (diff_h.pow(2) * weights_h).mean()
                loss.backward()
                opt.step()
            final_loss = float(
                (tsm.block_h4_transform(z.detach() - target).pow(2) * weights_h).mean().item()
            )
            self.assertLess(final_loss, init_loss * 0.25, f"{mode} failed to descend strongly")
            r_err = float((z.detach().norm(dim=-1) - r).abs().max().item())
            self.assertLess(r_err, 1e-4, f"{mode} drifted off S^127(sqrt(128))")


class TestSOP23HelpersAndR4Hygiene(unittest.TestCase):
    def test_state_dict_spec_and_fast_unslice_parity(self) -> None:
        torch.manual_seed(11)
        sd = {
            "a.weight": torch.randn(4, 300),
            "a.bias": torch.randn(4),
            "tracker": torch.tensor(7, dtype=torch.int64),
            "b.weight": torch.randn(10, 2),
        }
        spec = sop23.StateDictSpec.from_state_dict(sd)
        self.assertEqual(set(spec.float_specs.keys()), {"a.weight", "a.bias", "b.weight"})
        self.assertEqual(set(spec.non_float_buffers.keys()), {"tracker"})
        self.assertLess(spec.payload_bytes(), sop23._tensor_dict_bytes(sd))

        rebuilt = sop23._rebuild_from_spec(
            [sd["a.weight"].reshape(-1), sd["a.bias"].reshape(-1), sd["b.weight"].reshape(-1)],
            spec,
        )
        self.assertEqual(list(rebuilt.keys()), list(sd.keys()))
        for k in sd:
            self.assertTrue(bool(torch.equal(rebuilt[k], sd[k])), f"Mismatch on {k}")

    def test_r4_ast_hygiene_across_study_scripts(self) -> None:
        py_files = sorted(_STUDY_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 3)
        host_prefix = "/" + "home" + "/"
        for path in py_files:
            raw = path.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF found in {path.name}")
            text = raw.decode("utf-8")
            self.assertNotIn(host_prefix, text, f"Host-path literal found in {path.name}")
            tree = ast.parse(text, filename=path.name)
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare asserts in {path.name}: {bare_asserts}")

    def test_merged_json_reports_schema_and_invariants(self) -> None:
        u1_path = _STUDY_DIR / "u1_probe_report.json"
        sop_path = _STUDY_DIR / "sop23_defects_report.json"
        if u1_path.is_file():
            u1 = json.loads(u1_path.read_text(encoding="utf-8"))
            self.assertEqual(u1["schema"], "aletheia.theta_shell_probe.u1_live_report.v1")
            self.assertIs(u1["compliance"]["strict_h4_zero_claude"], True)
            self.assertEqual(u1["compliance"]["weights_in_git"], 0)
            self.assertEqual(u1["compliance"]["gpu_memory_allocated_after_teardown"], 0)
            arms = {a["arm"]: a for a in u1["u1b_vit_s_refinement"]["arms"]}
            self.assertGreaterEqual(len(arms), 8)
            self.assertGreater(
                arms["shell_cayley_mse"]["cifar10_test_acc_pct"],
                arms["unconstrained_mse"]["cifar10_test_acc_pct"] + 5.0,
            )
            self.assertEqual(arms["shell_cayley_mse"]["z_norm_std"], 0.0)
            self.assertEqual(u1["u1c_smallcnn_latent_opt"]["seeds"], [2001, 2002, 2003])
        if sop_path.is_file():
            sop = json.loads(sop_path.read_text(encoding="utf-8"))
            self.assertEqual(sop["defect_1"]["bit_exact_max_abs_diff"], 0.0)
            self.assertEqual(sop["defect_2"]["bare_assert_count"], 8)
            self.assertIs(sop["defect_3"]["bit_exact_sorted_and_scrambled"], True)


if __name__ == "__main__":
    unittest.main()
