#!/usr/bin/env python3
"""Unit, boundary, and adversarial tests for aletheia_ratchet.py.

Designed for R4 isolated execution (-I -B, -I -O -B, -I -B -W error) and R5
100% refusal-site mutant kill rate via ``python3 -m aletheia mutate``.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import json
import subprocess
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import aletheia_ratchet as ar


class TestCanonicalAndRing0(unittest.TestCase):
    def _make_spec(self) -> ar.Ring0Spec:
        return ar.Ring0Spec(
            task_id="test-task",
            oracle_class="exact",
            immutable_eval_hash=ar.sha256_domain("eval", {"k": 1}),
            hard_anchor_ids=("a0", "a1"),
            latch_ratio_limit_num=1,
            latch_ratio_limit_den=1,
        )

    def test_canonical_rejects_float_and_non_str_key(self) -> None:
        with self.assertRaisesRegex(ar.CanonicalHashError, "ERR_HASH_FLOAT_FORBIDDEN"):
            ar.canonical_json_bytes({"x": 1.5})
        with self.assertRaisesRegex(ar.CanonicalHashError, "ERR_HASH_KEY_TYPE"):
            ar.canonical_json_bytes({1: "a"})  # type: ignore[dict-item]
        with self.assertRaisesRegex(ar.CanonicalHashError, "ERR_HASH_TYPE_FORBIDDEN"):
            ar.canonical_json_bytes([object()])
        with self.assertRaisesRegex(ar.CanonicalHashError, "ERR_HASH_TAG"):
            ar.sha256_domain("", {"ok": 1})

    def test_canonical_accepts_strings_ints_bools_none(self) -> None:
        raw = ar.canonical_json_bytes({"b": True, "i": 7, "n": None, "s": "ok", "l": [1, "2"]})
        self.assertEqual(raw, b'{"b":true,"i":7,"l":[1,"2"],"n":null,"s":"ok"}')

    def test_exact_helpers_and_vector_guards(self) -> None:
        self.assertEqual(ar.fraction_str(Fraction(3, 2)), "3/2")
        self.assertEqual(ar.fraction_str(Fraction(4, 1)), "4")
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_EXACT_TYPE"):
            ar.fraction_str(1.5)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_EXACT_VECTOR"):
            ar.require_exact_vector([], "empty")
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_EXACT_VECTOR"):
            ar.require_exact_vector("not-vec", "bad")  # type: ignore[arg-type]
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_VEC_DIM"):
            ar.vec_dot((Fraction(1),), (Fraction(1), Fraction(2)))
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_VEC_DIM"):
            ar.vec_sub((Fraction(1),), (Fraction(1), Fraction(2)))
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_VEC_DIM"):
            ar.vec_add_scaled((Fraction(1),), (Fraction(1), Fraction(2)), Fraction(1))

    def test_ring0_spec_validation_and_tamper_detection(self) -> None:
        spec = self._make_spec()
        attest = spec.to_canonical_dict()
        ar.verify_ring0_unchanged(spec, attest)

        tampered = dict(attest)
        tampered["require_outside_anchor"] = False
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_TAMPER"):
            ar.verify_ring0_unchanged(spec, tampered)

        missing = dict(attest)
        del missing["task_id"]
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_KEY_MISSING"):
            ar.verify_ring0_unchanged(spec, missing)

        extra = dict(attest)
        extra["injected"] = 1
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_EXTRA_KEYS"):
            ar.verify_ring0_unchanged(spec, extra)

        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_MISSING"):
            ar.verify_ring0_unchanged(spec, "not-a-dict")  # type: ignore[arg-type]

        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_TASK_ID"):
            ar.Ring0Spec("", "exact", "a" * 64, ("a0",), 1, 1)
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_ORACLE"):
            ar.Ring0Spec("t", "heuristic", "a" * 64, ("a0",), 1, 1)
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_EVAL_HASH"):
            ar.Ring0Spec("t", "exact", "short", ("a0",), 1, 1)
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_ANCHORS"):
            ar.Ring0Spec("t", "exact", "a" * 64, ["a0"], 1, 1)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_LATCH_LIMIT"):
            ar.Ring0Spec("t", "exact", "a" * 64, ("a0",), True, 1)  # type: ignore[arg-type]
        with self.assertRaisesRegex(ar.Ring0ViolationError, "ERR_RING0_LATCH_LIMIT"):
            ar.Ring0Spec("t", "exact", "a" * 64, ("a0",), 0, 1)


class TestLexicaseAnchors(unittest.TestCase):
    def test_all_anchors_must_pass_strictly(self) -> None:
        dec = ar.evaluate_lexicase_anchors(("a0", "a1"), {"a0": True, "a1": True})
        self.assertTrue(dec.passed)
        self.assertEqual(dec.anchors_passed, 2)
        self.assertEqual(dec.failed_anchors, ())

        dec_fail = ar.evaluate_lexicase_anchors(("a0", "a1"), {"a0": True, "a1": False})
        self.assertFalse(dec_fail.passed)
        self.assertEqual(dec_fail.failed_anchors, ("a1",))

        dec_missing = ar.evaluate_lexicase_anchors(("a0", "a1"), {"a0": True})
        self.assertFalse(dec_missing.passed)
        self.assertEqual(dec_missing.failed_anchors, ("a1",))

        with self.assertRaisesRegex(ar.RatchetError, "ERR_ANCHOR_RESULTS"):
            ar.evaluate_lexicase_anchors(("a0",), ["not-a-mapping"])  # type: ignore[arg-type]
        with self.assertRaisesRegex(ar.RatchetError, "ERR_ANCHOR_BOOL"):
            ar.evaluate_lexicase_anchors(("a0",), {"a0": 1})  # type: ignore[dict-item]


class TestExactLatchTomography(unittest.TestCase):
    def test_exact_pythagorean_goodhart_window(self) -> None:
        diag = ar.diagnose_exact_latch_step(
            target=(Fraction(6), Fraction(0)),
            state=(Fraction(0), Fraction(0)),
            proxy_basis=(Fraction(1), Fraction(0)),
            outside_basis=(Fraction(0), Fraction(1)),
            direction=(Fraction(1), Fraction(2)),
            step_alpha=Fraction(6),
            latch_ratio_limit=Fraction(1, 1),
        )
        self.assertTrue(diag.pythagorean_identity_exact)
        self.assertEqual(diag.proxy_before, Fraction(36))
        self.assertEqual(diag.proxy_after, Fraction(0))
        self.assertEqual(diag.outside_before, Fraction(0))
        self.assertEqual(diag.outside_after, Fraction(144))
        self.assertEqual(diag.total_before, Fraction(36))
        self.assertEqual(diag.total_after, Fraction(144))
        self.assertEqual(diag.orthogonal_leverage, Fraction(4))
        self.assertTrue(diag.in_goodhart_latch_window)
        self.assertTrue(diag.latch_triggered)
        self.assertEqual(diag.reason, "pre_adaptation_latch_goodhart_inflation")

    def test_exact_decoupled_move_passes_cleanly(self) -> None:
        diag = ar.diagnose_exact_latch_step(
            target=(Fraction(6), Fraction(0)),
            state=(Fraction(0), Fraction(0)),
            proxy_basis=(Fraction(1), Fraction(0)),
            outside_basis=(Fraction(0), Fraction(1)),
            direction=(Fraction(1), Fraction(0)),
            step_alpha=Fraction(6),
            latch_ratio_limit=Fraction(1, 1),
        )
        self.assertTrue(diag.pythagorean_identity_exact)
        self.assertEqual(diag.total_after, Fraction(0))
        self.assertEqual(diag.orthogonal_leverage, Fraction(0))
        self.assertFalse(diag.in_goodhart_latch_window)
        self.assertFalse(diag.latch_triggered)
        self.assertEqual(diag.reason, "ok")

    def test_rejects_floats_bools_zero_dim_limit_and_non_orthogonal_bases(self) -> None:
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_EXACT_REQUIRED"):
            ar.diagnose_exact_latch_step(
                target=(6.0, 0),
                state=(0, 0),
                proxy_basis=(1, 0),
                outside_basis=(0, 1),
                direction=(1, 0),
                step_alpha=1,
                latch_ratio_limit=Fraction(1),
            )
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_EXACT_REQUIRED"):
            ar.diagnose_exact_latch_step(
                target=(True, 0),
                state=(0, 0),
                proxy_basis=(1, 0),
                outside_basis=(0, 1),
                direction=(1, 0),
                step_alpha=1,
                latch_ratio_limit=Fraction(1),
            )
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_LATCH_LIMIT"):
            ar.diagnose_exact_latch_step(
                target=(6, 0),
                state=(0, 0),
                proxy_basis=(1, 0),
                outside_basis=(0, 1),
                direction=(1, 0),
                step_alpha=1,
                latch_ratio_limit=Fraction(0),
            )
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_LATCH_DIM"):
            ar.diagnose_exact_latch_step(
                target=(6, 0),
                state=(0, 0, 0),
                proxy_basis=(1, 0),
                outside_basis=(0, 1),
                direction=(1, 0),
                step_alpha=1,
                latch_ratio_limit=Fraction(1),
            )
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_BASIS_ZERO"):
            ar.diagnose_exact_latch_step(
                target=(6, 0),
                state=(0, 0),
                proxy_basis=(0, 0),
                outside_basis=(0, 1),
                direction=(1, 0),
                step_alpha=1,
                latch_ratio_limit=Fraction(1),
            )
        with self.assertRaisesRegex(ar.ExactArithmeticError, "ERR_BASIS_NOT_ORTHOGONAL"):
            ar.diagnose_exact_latch_step(
                target=(6, 0),
                state=(0, 0),
                proxy_basis=(1, 1),
                outside_basis=(1, 0),
                direction=(1, 0),
                step_alpha=1,
                latch_ratio_limit=Fraction(1),
            )


class TestPairedNoiseGateAndLedger(unittest.TestCase):
    def test_paired_gate_boundaries_signal_noise_and_nan(self) -> None:
        # Exact n == 2 boundary must be accepted (kills n < 2 -> n <= 2 mutant).
        ok_two = ar.paired_confirmation_gate(
            incumbent_losses=[1.00, 1.00],
            candidate_losses=[0.50, 0.50],
            z_threshold=2.5,
            min_effect=0.05,
        )
        self.assertTrue(ok_two.passed)

        ok = ar.paired_confirmation_gate(
            incumbent_losses=[1.00, 1.02, 0.99, 1.01, 1.00, 0.98],
            candidate_losses=[0.80, 0.81, 0.79, 0.82, 0.80, 0.78],
            z_threshold=2.5,
            min_effect=0.05,
        )
        self.assertTrue(ok.passed)
        self.assertGreater(ok.ci95_lower, 0.0)

        flat = ar.paired_confirmation_gate(
            incumbent_losses=[1.00, 1.01, 0.99, 1.00],
            candidate_losses=[1.00, 1.00, 1.00, 1.00],
            z_threshold=2.5,
            min_effect=0.01,
        )
        self.assertFalse(flat.passed)

        nan_res = ar.paired_confirmation_gate(
            incumbent_losses=[1.0, 1.0, 1.0],
            candidate_losses=[0.5, float("inf"), 0.5],
        )
        self.assertFalse(nan_res.passed)
        self.assertEqual(nan_res.reason, "non_finite_measurement")

        with self.assertRaisesRegex(ar.RatchetError, "ERR_PAIRED_LEN"):
            ar.paired_confirmation_gate(incumbent_losses=[1.0, 1.0], candidate_losses=[0.5])
        with self.assertRaisesRegex(ar.RatchetError, "ERR_PAIRED_MIN"):
            ar.paired_confirmation_gate(incumbent_losses=[1.0], candidate_losses=[0.5])
        with self.assertRaisesRegex(ar.RatchetError, "ERR_PAIRED_Z"):
            ar.paired_confirmation_gate(
                incumbent_losses=[1.0, 1.0], candidate_losses=[0.5, 0.5], z_threshold=0.0
            )
        with self.assertRaisesRegex(ar.RatchetError, "ERR_PAIRED_MIN_EFFECT"):
            ar.paired_confirmation_gate(
                incumbent_losses=[1.0, 1.0], candidate_losses=[0.5, 0.5], min_effect=-0.1
            )
        with self.assertRaisesRegex(ar.RatchetError, "ERR_PAIRED_BOOL"):
            ar.paired_confirmation_gate(incumbent_losses=[1.0, 1.0], candidate_losses=[True, 0.5])

    def test_ledger_tamper_detection_and_ratchet_init_guard(self) -> None:
        spec = ar.Ring0Spec(
            task_id="ledger-test",
            oracle_class="exact",
            immutable_eval_hash=ar.sha256_domain("eval", {"t": 1}),
            hard_anchor_ids=("a0",),
            latch_ratio_limit_num=1,
            latch_ratio_limit_den=1,
        )
        with self.assertRaisesRegex(ar.RatchetError, "ERR_INIT_HASH"):
            ar.AletheiaRatchet(spec, "")

        ledger = ar.HashChainedLedger(spec)
        ledger.append(event="keep", candidate_hash="c1", incumbent_hash="c1", reason="ok")
        ledger.append(event="discard", candidate_hash="c2", incumbent_hash="c1", reason="flat")
        self.assertTrue(ledger.verify_chain())

        # Forged chain splice: recompute a self-consistent entry_sha256 over a
        # broken prev_sha256 so ONLY the chain-link/seq check catches it (kills M037).
        orig_second = ledger._entries[1]
        forged_body = {
            "seq": orig_second.seq,
            "event": orig_second.event,
            "candidate_hash": orig_second.candidate_hash,
            "incumbent_hash": orig_second.incumbent_hash,
            "reason": orig_second.reason,
            "prev_sha256": "0" * 64,
            "metadata": dict(orig_second.metadata),
        }
        forged_digest = ar.sha256_domain("ledger", forged_body)
        ledger._entries[1] = replace(orig_second, prev_sha256="0" * 64, entry_sha256=forged_digest)
        self.assertFalse(ledger.verify_chain())

        # Restore prev_sha256, mutate entry_sha256 -> verify_chain must return False (kills M039).
        ledger._entries[1] = replace(orig_second, entry_sha256="f" * 64)
        self.assertFalse(ledger.verify_chain())
        ledger._entries[1] = orig_second
        self.assertTrue(ledger.verify_chain())

    def test_benchmark_arg_guards_and_deterministic_cli(self) -> None:
        with self.assertRaisesRegex(ar.RatchetError, "ERR_NOISE_BENCH_ARGS"):
            ar.benchmark_regime_2_noise_null(seeds=(1, 2), steps_per_seed=10, confirm_blocks=4)
        with self.assertRaisesRegex(ar.RatchetError, "ERR_PORTAL_BENCH_ARGS"):
            ar.benchmark_regime_3_portal_escape(seeds=(1, 2), budget_evals=20)

        out = ar.run_all_benchmarks()
        self.assertTrue(out["must_fail_controls"]["all_passed"])
        r1 = out["regime_1_exact_latch"]
        self.assertTrue(r1["pythagorean_identities_verified"])
        self.assertEqual(r1["vanilla_greedy"]["final_total_error"], "144")
        self.assertEqual(r1["fork_and_flush"]["final_total_error"], "144")
        self.assertEqual(r1["aletheia_ratchet"]["final_total_error"], "0")
        self.assertEqual(r1["aletheia_ratchet"]["step1_event"], "latch_halt")
        self.assertTrue(r1["aletheia_ratchet"]["ledger_chain_valid"])

        r2 = out["regime_2_noise_null"]
        self.assertGreater(r2["vanilla_greedy"]["total_false_keeps"], 0)
        self.assertGreater(r2["vanilla_greedy"]["unchanged_identity_false_keeps"], 0)
        self.assertEqual(r2["aletheia_ratchet"]["unchanged_identity_false_keeps"], 0)
        self.assertLess(
            r2["aletheia_ratchet"]["total_false_keeps"],
            r2["vanilla_greedy"]["total_false_keeps"],
        )

        r3 = out["regime_3_portal_escape"]
        self.assertEqual(r3["dimension"], 4)
        self.assertEqual(r3["vanilla_greedy"]["escape_rate"], 0.0)
        self.assertGreater(r3["aletheia_ratchet"]["escape_rate"], r3["fork_and_flush"]["escape_rate"])
        self.assertEqual(r3["inverted_portal_negative_control"]["corrupt_portal_false_commits"], 0)

        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / "aletheia_ratchet.py"), "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        parsed = json.loads(proc.stdout)
        self.assertEqual(parsed, out)


if __name__ == "__main__":
    unittest.main()
