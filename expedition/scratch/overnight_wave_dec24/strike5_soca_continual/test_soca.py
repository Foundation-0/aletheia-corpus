"""CPU checks of the actual implementation, independent of the rational examples."""
import itertools
import math
import runpy
import unittest
from pathlib import Path
from types import SimpleNamespace

import torch
from torch import nn

b = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("gpu_bench_soca_continual.py"))))
torch.set_num_threads(2)


class AdapterTests(unittest.TestCase):
    def setUp(self):
        torch.manual_seed(7)

    def test_trajectory_splits_and_prefix(self):
        tasks = ("task0_mod_affine", "task1_xor_shift", "task2_dyck_state", "task3_cayley_walk")
        for i, task in enumerate(tasks):
            parts = b.synthetic_splits(task, 48, 1700 + i, False)
            b.check_splits(parts)
            self.assertEqual([len(x) for x in parts], [2048, 128, 512])
            for x in parts:
                self.assertTrue(torch.all(x[:, 0] == 95))
            with self.assertRaises(RuntimeError):
                b.check_splits([parts[0], parts[0][:1]])

    def test_dihedral_relation(self):
        # Reflection, rotation, reflection must act like the inverse rotation.
        x = b.generate_track_a_dataset("task3_cayley_walk", 256, 48, 77)
        found = 0
        for row in x.tolist():
            for i in range(1, 42, 2):
                if row[i+1:i+7:2] == [123, 121, 123]:
                    f, r = divmod(row[i], 16)
                    self.assertEqual(row[i+6], 16*f + (r + (1 if f else -1)) % 16)
                    found += 1
        self.assertGreater(found, 0)

    def test_ewc_matches_dense_sum_in_value_and_gradient(self):
        ad = b.SOCALinearAdapter(nn.Linear(3, 2), 2, 3)
        nn.init.normal_(ad.lora_B)
        e = b.EWCKroneckerDiag()
        fisher = torch.zeros(2, 3)
        for f, c in [([1., 9.], [2., 3., 1.]), ([2., 1.], [4., 2., 7.])]:
            f, c = torch.tensor(f), torch.tensor(c)
            e.accumulate({"x": f}, {"x": c})
            fisher += torch.outer(f / f.mean(), c / c.mean())
        dense = 500 * (fisher * ((ad.lora_B @ ad.lora_A) * ad.scale).square()).mean()
        got = e.penalty({"x": ad})
        torch.testing.assert_close(got, dense)
        params = (ad.lora_A, ad.lora_B)
        torch.testing.assert_close(torch.autograd.grad(got, params), torch.autograd.grad(dense, params))

    def test_tail_risk_and_random_spectrum(self):
        sk = b.CurvatureSketch(4, 1)
        C = torch.diag(torch.tensor([10., 8., 0., 0.]))
        sk.update_from_gram(C)
        self.assertAlmostEqual(sk.rho, 8 / 3)
        self.assertEqual(sk.tail_max, 8)
        self.assertAlmostEqual(sk.hbar * 4, 18)
        kappa, risk = sk.schur_free_capacity(C, .02)
        self.assertLess(risk * sk.hbar, 8)
        self.assertAlmostEqual(sk.schur_free_capacity(C, .02, True)[1] * sk.hbar, 8)
        def matrix(rand):
            u, s = sk.projector_factors(.02, rand)
            return torch.eye(4) - (u * s) @ u.T
        P, R = matrix(False), matrix(True)
        torch.testing.assert_close(torch.linalg.eigvalsh(P), torch.linalg.eigvalsh(R))
        self.assertFalse(torch.allclose(P, R))
        self.assertAlmostEqual(kappa, float(torch.trace(P @ C) / C.trace()), places=6)
        self.assertAlmostEqual(float((P @ C @ P)[1, 1]), 8)

    def test_budget_dp_against_exhaustive_search(self):
        ks, risks = [.8, .7, .3, .2], [.5, .2, .2, .1]
        alphabet = (0, 4, 8, 12, 16)
        schedule, score = b.viterbi_allocate_ranks(ks, risks, alphabet, 32, 8)
        def cost(ranks):
            total = 0.
            for i, r in enumerate(ranks):
                depth = 1.8 ** ((3 - i) / 3)
                total += .35 * depth * risks[i] * 4 * r / 8 - ks[i] * 2 * math.sqrt(r / 8)
                if i:
                    total += .15 * depth * risks[i-1] * 4 * math.sqrt(r * ranks[i-1]) / 8
            return total
        best = min(cost(r) for r in itertools.product(alphabet, repeat=4) if sum(r) == 32)
        self.assertAlmostEqual(best, score)
        self.assertAlmostEqual(cost(schedule), best)
        with self.assertRaises(RuntimeError):
            b.viterbi_allocate_ranks(ks, risks, alphabet, 31, 8)

    def test_merge_and_evaluation_guard(self):
        m = b.MiniWorldTransformer(seq_len=8, n_layers=2, d_model=16, d_ff=32).requires_grad_(False)
        specs = b.get_layer_module_specs(m, "A")
        ads, count = b.attach_adapters(m, specs, [0, 8], 8., {})
        self.assertEqual(count, 8 * 14 * 16)
        for ad in ads.values():
            if ad.rank:
                nn.init.normal_(ad.lora_B, std=.01)
        x = torch.randint(0, 128, (4, 8))
        with self.assertRaises(RuntimeError):
            b.evaluate(m, [x], "cpu", 4, False)
        expected = m(x).detach()
        b.merge_and_detach_adapters(m, specs, ads)
        torch.testing.assert_close(expected, m(x), atol=2e-6, rtol=1e-5)
        b.evaluate(m, [x], "cpu", 4, False)

    def test_bf16_round_once(self):
        base = nn.Linear(1, 1, bias=False, dtype=torch.bfloat16)
        ad = b.SOCALinearAdapter(base, 1, 1.)
        with torch.no_grad():
            base.weight.fill_(1.)
            ad.lora_A.fill_(1.)
            ad.lora_B.fill_(.00391)
        change = ad.merge_into_base()
        self.assertEqual(change.item(), 1/128)
        self.assertEqual(base.weight.item(), 1 + change.item())

    def test_invalid_plasticity_denominator_fails(self):
        rows = {a: [dict.fromkeys(("mean_forgetting_pos", "mean_forgetting_raw", "final_avg_loss",
                                    "final_task_loss", "final_task_gain", "mean_abs_curvature_cos"), 0.)]
                for a in b.CORE}
        gates = b.aggregate_and_grade(rows, 1)["kill_gates"]
        self.assertFalse(gates["gate4_plasticity_retention_ge_60pct"]["pass"])
        self.assertFalse(gates["gate2_beats_ewc_diag_paired"]["pass"])


if __name__ == "__main__":
    unittest.main()
