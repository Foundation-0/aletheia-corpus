"""Regression tests, including negative tests of the certificate audit itself."""

from importlib import util
from pathlib import Path
import sys
import unittest


spec = util.spec_from_file_location("verify_w9_dag_guard",
                                    Path(__file__).with_name("verify_w9_dag_guard.py"))
w9 = util.module_from_spec(spec)
sys.modules[spec.name] = w9
spec.loader.exec_module(w9)


class OwnershipTests(unittest.TestCase):
    def test_patch_order_and_exhaustive_frames(self):
        self.assertEqual(w9.apply_patch((7, 6), ((0, 3), (0, -1))), (-1, 6))
        r = w9.check_ownership()
        self.assertEqual(r["wave_executions"], 16 * 24)
        self.assertEqual(r["local_table_cases"], 4 ** 3)
        self.assertEqual(r["shared_key_collisions"], 2 * 4 * 2 * 4)

    def test_prefix_tree(self):
        self.assertTrue(w9.overlaps((), (1, 0)))
        self.assertFalse(w9.overlaps((1,), (10,)))
        self.assertEqual(w9.check_prefixes()["ordered_pairs"], 15 ** 2)

    def test_plan_independent_checks(self):
        self.assertEqual(w9.check_plan()["active_orders_at_zero"], [2, 1])
        a = w9.Node(0, True, (), ((),))
        b = w9.Node(1, False, (0,), ((0,),))
        self.assertEqual(w9.plan_checks((a, b)), (True, True, True))
        self.assertEqual(w9.plan_checks((w9.replace(a, needs=(1,)), b)), (False, True, True))


class GraphTests(unittest.TestCase):
    def test_all_loopless_graphs(self):
        r = w9.check_graphs()
        self.assertEqual(r["dags"], 543)
        self.assertEqual(r["topological_executions"], 1536)

    def test_reduction_diamond_and_self_loop(self):
        diamond = {(0, 1), (0, 2), (1, 3), (2, 3)}
        self.assertEqual(w9.reduce_dag(range(4), diamond | {(0, 3)}), diamond)
        self.assertTrue(w9.dfs_cycle([0], {(0, 0)}))
        with self.assertRaises(ValueError):
            w9.reduce_dag([0], {(0, 0)})

    def test_funnel_bound_is_one_sided(self):
        self.assertTrue(w9.no_skip({(0, 1), (1, 2)}, (5, 0, 1)))
        self.assertFalse(w9.no_skip({(2, 0)}, (5, 0, 1)))
        self.assertGreater(w9.check_phases()["intermediate_visits"], 0)


class CASTests(unittest.TestCase):
    def test_idempotent_payload_is_not_a_fresh_claim(self):
        l = w9.Log((9,), 3, 2)
        c = w9.claim(l, 0, 0)
        nxt = w9.cas(l, c)
        self.assertEqual(nxt, w9.Log((9,), 4, 2))
        self.assertIsNone(w9.cas(nxt, c))
        self.assertIsNone(w9.cas(w9.deliver(l, 3, False), c))
        self.assertIsNone(w9.cas(w9.deliver(l, 2, True), c))

    def test_message_orders(self):
        self.assertEqual(w9.check_messages(), {"orders": 120, "prefixes": 600})
        l = w9.Log((), epoch=6)
        self.assertEqual(w9.deliver(l, 5, True), l)

    def test_rebase_pair(self):
        self.assertEqual(w9.rebase_pair(w9.Log((7, -6), 4, 8), 1, 0, 4, 5),
                         w9.Log((12, -2), 6, 8))
        with self.assertRaises(ValueError):
            w9.rebase_pair(w9.Log((1,)), 0, 0, 1, 2)

    def test_concurrency(self):
        result = w9.check_concurrency()
        self.assertGreaterEqual(result["traces"], 2400)
        self.assertEqual(len(set(result["seeds"])), 12)
        self.assertEqual(result["lost_updates"], 0)
        self.assertEqual(result["accepted"], 6 * result["traces"])


class BoundaryTests(unittest.TestCase):
    def test_scaling_boundaries(self):
        self.assertTrue(w9.retry_ok(0, 0, 0))
        self.assertFalse(w9.retry_ok(2, 3, 0))
        self.assertFalse(w9.retry_ok(2, 0, 17))
        for a in (19, 20, 21):
            self.assertEqual(w9.work(a, 1, 128) <= 9 * w9.work(a, 1, 16), a >= 20)
        self.assertEqual(w9.check_scaling()["quadratic_factor"], 64)

    def test_all_adversaries(self):
        self.assertEqual(w9.check_controls(), dict.fromkeys((
            "prefix_equality_bypass", "unframed_read", "hidden_three_cycle",
            "identical_content_replay", "head_without_claim_epoch",
            "same_epoch_last_resume_wins", "one_extra_retry", "acyclic_phase_skip",
            "same_level_only"), "rejected"))


class AuditTests(unittest.TestCase):
    source = "namespace W9\n/- /-nested-/ theorem fake -/\ntheorem real : True := True.intro\nend W9\n"
    prints = "import DAGGuardCert\n#print axioms W9.real\n"
    log = "'W9.real' does not depend on any axioms\n"

    def test_actual_coverage(self):
        r = w9.audit_text(*(w9.read_local(f) for f in
                            ("DAGGuardCert.lean", "VerifyAxioms.lean", "axioms.log")))
        self.assertEqual(r["public_theorems"], r["logged"])
        self.assertEqual(r["private_theorems"], 0)

    def test_allowed_sets(self):
        self.assertEqual(w9.audit_text(self.source, self.prints, self.log)["axiom_sets"], {"[]": 1})
        log = "'W9.real' depends on axioms: [propext, Quot.sound]\n"
        self.assertEqual(w9.audit_text(self.source, self.prints, log)["logged"], 1)

    def test_fails_closed_on_evidence_gaps(self):
        for prints, log in ((self.prints, ""), ("import DAGGuardCert\n", self.log),
                            (self.prints + "#print axioms W9.real\n", self.log),
                            (self.prints, self.log * 2), (self.prints, self.log + "warning: gap\n"),
                            (self.prints.replace("W9.real", "W9.fake"), self.log),
                            (self.prints, "'W9.real' depends on axioms: [Other.hidden]\n"),
                            (self.prints + "import Std\n", self.log)):
            with self.subTest(prints=prints, log=log), self.assertRaises(ValueError):
                w9.audit_text(self.source, prints, log)

    def test_fails_closed_on_source_changes(self):
        for prefix in ("private\n", "import Init\n", "axiom a : False\n",
                       "lemma new : True := True.intro\n", "private "):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                w9.audit_text(self.source.replace("\ntheorem real", "\n" + prefix + "theorem real"),
                              self.prints, self.log)
        for token in ("sorry", "admit", "native_decide", "partial", "unsafe", "implemented_by",
                      "extern", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"):
            with self.subTest(token=token), self.assertRaises(ValueError):
                w9.audit_text(self.source.replace("True.intro", token), self.prints, self.log)


if __name__ == "__main__":
    unittest.main(testRunner=unittest.TextTestRunner(stream=sys.stdout, verbosity=2))
