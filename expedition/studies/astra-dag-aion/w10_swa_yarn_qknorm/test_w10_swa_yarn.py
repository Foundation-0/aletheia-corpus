"""W10 regression and adversarial tests, including the artifact trust boundary."""

import importlib
import json
import math
from pathlib import Path
import sys
import unittest


ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
try:
    w = importlib.import_module("verify_w10_swa_yarn")
finally:
    sys.path.pop(0)


class Certificate(unittest.TestCase):
    def test_control_reasons(self):
        self.assertEqual(set(w.controls()), {
            "cauchy_schwarz", "normalized_ceiling", "layers", "memory_saving",
            "sym_crossover", "visibility", "output_bound",
        })
        self.assertEqual(w.vector_checks(), 72)

    def test_exact_witnesses(self):
        w.cs(-25, (3, 4), (-3, -4))
        w.simplex_output((3, 0), (0, 3), (2, -2), (3, -3), 3)
        self.assertEqual(abs(w.inner((0, 3), (3, -3))-w.inner((3, 0), (2, -2))), 15)
        with self.assertRaises(ValueError):
            w.inner((1, 2), (1,))

    def test_window_edges(self):
        self.assertTrue(w.visible(False, 16, 32, 17))
        self.assertFalse(w.visible(False, 16, 32, 16))
        self.assertFalse(w.visible(True, 16, 32, 33))
        self.assertFalse(w.visible(False, 0, 32, 32))
        self.assertTrue(w.visible(True, 0, 32, 32))

    def test_bits_and_parameters(self):
        self.assertEqual(w.architecture()["embedding_plus_blocks"], 2288829440)
        for l, sign in ((0, 0), (1, -1), (47, -1), (48, 0), (49, 1), (256, 1)):
            diff = w.bits_used("mixed44_22", l, 16)-w.bits_used("uniform33", l, 16)
            self.assertEqual((diff > 0)-(diff < 0), sign)
        self.assertEqual(w.bits_used("mixed42_22", 256, 16), 42*256+84*16)

    def test_audit_rejects_mutants(self):
        cert = "namespace W10\ntheorem foo : True := True.intro\nend W10\n"
        driver = "import SWAYaRNQKNormCert\n#print axioms W10.foo\n"
        log = "'W10.foo' does not depend on any axioms\n"
        self.assertEqual(w.audit(cert, driver, log)["axiom_free"], 1)
        for c, d, a in (
            (cert.replace("theorem", "private theorem"), driver, log),
            (cert.replace("True.intro", "sorry"), driver, log),
            (cert.replace("end W10", "lemma extra : True := True.intro\nend W10"), driver, log),
            (cert, driver.replace("#print", "-- #print"), log),
            (cert, driver, ""),
            (cert, driver, log+log),
            (cert, driver, "'W10.foo' depends on axioms: [Classical.choice]\n"),
            (cert, driver, log+"'W10.extra' does not depend on any axioms\n"),
        ):
            with self.subTest(c=c, d=d, a=a), self.assertRaises(w.Rejected):
                w.audit(c, d, a)
        self.assertGreaterEqual(w.coverage()["public_theorems"], 60)


class Proxy(unittest.TestCase):
    def test_quantization(self):
        rows = [(-3., -1., 0., 1., 3.), (0.,)*5]
        self.assertEqual(w.quant(rows, 2, 1), [(-3., -1., 1., 1., 3.), (0.,)*5])
        self.assertEqual(w.rms((3., 4.)), w.rms((6., 8.)))

    def test_kl_at_underflow_and_fractional_ties(self):
        ref_logits, approx = [1000., -1000.], [0., 0.]
        cols = [(-1., 1.)]
        ref = w.attention(ref_logits, cols)
        trial = w.attention(approx, cols)
        obs = w.observation(ref_logits, ref, approx, trial, 0)
        self.assertAlmostEqual(obs[4], math.log(2))
        self.assertEqual((obs[3], obs[-1]), (.5, .5))
        rev = w.observation(approx, trial, ref_logits, ref, -1)
        self.assertAlmostEqual(rev[4], 1000-math.log(2))
        self.assertEqual(rev[-1], 0)

    def test_result_population(self):
        data = json.loads((ROOT / "w10_results.json").read_bytes())
        self.assertEqual({int(k) for k in data["exp_b_seed_L128"]}, set(w.SEEDS))
        for l in w.CONTEXTS:
            for task in ("prefix", "local"):
                groups = data["exp_b"][str(l)][task]
                for group, n in (("all", 28), ("global", 7), ("swa", 21)):
                    self.assertEqual(set(groups[group]), set(w.POLICIES))
                    fp = groups[group]["FP64"]
                    self.assertEqual(fp["queries"], n*len(w.SEEDS))
                    self.assertIsNone(fp["output_sqnr_db"])
                    self.assertEqual(fp["max_logit_error"], 0.)
                if task == "prefix" and l > w.WINDOW:
                    self.assertEqual(groups["swa"]["FP64"]["top1"], 0.)
                    self.assertEqual(groups["all"]["FP64"]["top1"], .25)
            for m in ("1", "10", "50", "200"):
                for state in ("rms", "raw"):
                    for mode in ("weight", "kv", "joint"):
                        for bits in ("2", "3", "4"):
                            cell = data["exp_a"][str(l)][m][state][mode][bits]
                            self.assertEqual(cell["queries"], 28*len(w.SEEDS))
                            self.assertEqual(cell["logits"], (7*l+21*min(l, 16))*len(w.SEEDS))


if __name__ == "__main__":
    unittest.main(testRunner=unittest.TextTestRunner(stream=sys.stdout, verbosity=2))
