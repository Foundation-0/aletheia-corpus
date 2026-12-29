import unittest

import torch

import centroids
import fisher
import lut4
import ridge
from march import rounded


class Strike19(unittest.TestCase):
    def setUp(self):
        torch.manual_seed(19)

    def test_token_gram(self):
        x = torch.randn(3, 8, 192)
        t = torch.rand(3, 8)
        w = torch.randn(5, 192)
        y = torch.randn(3, 8, 5)
        gram, cross, sse = ridge.stats(x, w, y, t)
        z = torch.einsum(
            "bsgi,rgi->rbsg", x.reshape(3, 8, 3, 64), w.reshape(5, 3, 64)
        ).reshape(5, 24, 3)
        e = y.flatten(0, 1).T - z.sum(2)
        root = t.flatten().sqrt()
        design = z * root[None, :, None]
        target = e * root[None, :]
        torch.testing.assert_close(gram, design.mT @ design, rtol=1e-5, atol=0.003)
        torch.testing.assert_close(
            cross, (design.mT @ target[:, :, None]).squeeze(2), rtol=1e-5, atol=0.003
        )
        torch.testing.assert_close(
            sse, target.double().square().sum(), rtol=1e-5, atol=0.001
        )

    def test_pooled_cost(self):
        x = torch.randn(48, 5, 128)
        y = torch.randn(48, 5, 4)
        p = lut4.Packed(4, 128, 1, "cpu")
        p.quantize(torch.randn(4, 128))
        plain = ridge.fit(p, x, y)
        weighted = ridge.fit(p, x, y, torch.ones(48, 5), torch.full((4,), 3.0))
        torch.testing.assert_close(plain[0], weighted[0])
        torch.testing.assert_close(3 * plain[1], weighted[1], rtol=1e-5, atol=0.001)

    def test_centroid_normal(self):
        x = torch.randn(2, 16, 128)
        y = torch.randn(2, 16, 5)
        p = lut4.Packed(5, 128, 1, "cpu")
        p.quantize(torch.randn(5, 128))
        token = torch.rand(2, 16)
        row = torch.rand(5)
        h, b = centroids.normal(p, x, y, token, row)
        # Explicit one-hot basis, including the cross terms between groups.
        codes = torch.stack((p.packed % 16, p.packed // 16), -1).reshape(5, 128)
        mats = []
        for j in range(16):
            w = (codes == j) * p.scales.float().repeat_interleave(64, dim=1)
            basis = lut4.fwht(w).reshape_as(w) * p.signs
            mats.append(x @ basis.T)
        z = torch.stack(mats, -1).flatten(0, 2).double()
        wt = (token[:, :, None] * row).flatten().double()
        torch.testing.assert_close(h, z.T @ (wt[:, None] * z), atol=0.001, rtol=5e-5)
        torch.testing.assert_close(
            b, z.T @ (wt * y.flatten().double()), atol=0.001, rtol=5e-5
        )
        c, audit = centroids.solve(h, b, 1.0)
        self.assertLess(audit["max_residual"], 1.0e-8)
        self.assertTrue(c.isfinite().all())

    def test_causal_attention_gradient(self):
        q = torch.randn(2, 4, 8, 16, requires_grad=True)
        k = torch.randn(2, 2, 8, 16, requires_grad=True)
        v = torch.randn_like(k, requires_grad=True)
        g = torch.randn_like(q)
        for masked in (True, False):
            opts = dict(
                is_causal=not masked,
                enable_gqa=True,
                attn_mask=torch.ones(8, 8, dtype=torch.bool).tril() if masked else None,
            )
            a = fisher.sdpa(q, k, v, **opts)
            b = fisher.self_attention(q, k, v, **opts)
            self.assertTrue(torch.equal(a, b))
            grads = torch.autograd.grad(b, (q, k, v), g)
            for t in range(8):
                full = torch.autograd.grad(
                    a[:, :, t], (q, k, v), g[:, :, t], retain_graph=True
                )
                for actual, expected in zip(grads, full):
                    torch.testing.assert_close(actual[:, :, t], expected[:, :, t])

    def test_causal_conv_gradient(self):
        x = torch.randn(3, 4, 8, requires_grad=True)
        w = torch.randn(4, 3)
        a = fisher.conv(x, w, None)
        b = fisher.self_conv(x, w, None)
        self.assertTrue(torch.equal(a, b))
        grad = torch.autograd.grad(b.sum(), x)[0]
        for i in range(8):
            full = torch.autograd.grad(a[:, :, i].sum(), x, retain_graph=True)[0]
            torch.testing.assert_close(full[:, :, i], grad[:, :, i])

    def test_cumulative_bounds(self):
        a = torch.rand(8192).half()
        new = rounded(a, torch.rand_like(a))
        d = new.double() - a.double()
        self.assertTrue((d.abs() <= a.double() / 4).all())
        self.assertTrue(torch.equal(a.double() - d, (a.double() - d).half().double()))

    def test_table_order(self):
        m = torch.nn.ModuleDict({k: lut4.Packed(2, 64, 19, "cpu") for k in ["z", "a"]})
        d = {
            k + ".lut": torch.arange(16, dtype=torch.half) + j for j, k in enumerate(m)
        }
        raw = lut4.table_bytes(d)
        self.assertEqual(len(raw), 64)
        lut4.unpack_tables(m, raw)
        for k, p in m.items():
            self.assertTrue(torch.equal(p.lut, d[k + ".lut"]))
        with self.assertRaises(ValueError):
            lut4.unpack_tables(m, raw[:-1])

    def test_quality_threshold(self):
        from checks import KEYS, verdict

        numbers = {
            "A": 1.0,
            "S1": 0.82,
            "N_S1": 1.9,
            "F1": 0.78,
            "N_F1": 1.6,
            "BEST": 0.75,
            "N_BEST": 1.55,
            "S+R": 0.79,
        }
        arms = {
            k: {s: {"kl": v} for s in KEYS} | {"wins24": 0} for k, v in numbers.items()
        }
        output = verdict(arms, "BEST")
        self.assertTrue(output["quality_pass"])
        self.assertEqual(output["w3"], "W3_CONFIRMED")
        arms["BEST"]["long"]["kl"] = 0.760001
        self.assertFalse(verdict(arms, "BEST")["quality_pass"])
        arms["BEST"]["long"]["kl"] = 0.75
        arms["N_BEST"]["wins24"] = 1
        self.assertFalse(verdict(arms, "BEST")["quality_pass"])
        arms["F1"]["arc"]["kl"] = 0.83
        self.assertEqual(verdict(arms, "BEST")["w3"], "W3_FALSIFIED")

    def test_line_search_nonidentifiability(self):
        # A pure overstep and an orthogonal deviation can have identical R and minimiser.
        import math

        ratio = 1.35
        examples = [(ratio, 0.0), (1.0, math.sqrt(ratio - 1))]
        for eta, v in examples:
            curvature = eta**2 + v**2
            self.assertAlmostEqual(eta / curvature, 1 / ratio)
            self.assertAlmostEqual(
                (2 * eta + curvature) / (2 * eta - curvature), (2 + ratio) / (2 - ratio)
            )

    def test_selection_uses_strict_improvements(self):
        from choose import families

        losses = dict(
            S1=1.0,
            F1=1.0,
            S_damp=0.97,
            M2=0.95,
            M3=0.96,
            C1_global=1.02,
            C1_perproj=1.03,
        )
        self.assertEqual(families(losses), ["M2", "S_damp"])

    def test_saved_measurements(self):
        from audit import summary
        from checks import verdict
        from choose import families, tested
        from common import HERE, RES, read, sha

        selected = read(RES / "selection.json")["result"]
        evaluation = read(RES / "evaluation.json")["result"]
        saved = read(RES / "audit.json")
        self.assertEqual(evaluation["freeze"], sha(RES / "selection.json"))
        self.assertEqual(selected["use"], families(selected["selection"]))
        self.assertEqual(
            (HERE / "PROTOCOL.md").read_text().split(),
            (RES / "registration/PROTOCOL.txt").read_text().split(),
        )
        beta = read(RES / "fisher.json")["result"]["beta"]
        self.assertEqual(tuple(selected["arms"]), tested(beta))
        self.assertEqual(evaluation["packed"], 153)
        self.assertEqual(evaluation["identical"], len(selected["arms"]))
        base = read(RES / "A.json")
        arms = {}
        for name, record in selected["arms"].items():
            file = RES / (name + ".json")
            self.assertEqual(sha(file), evaluation["files"][name])
            arms[name] = summary(read(file), base, evaluation["teacher"])
            self.assertEqual(record["extra_flops"], 0)
            self.assertEqual(
                record["delta_bytes"], 4896 if record["lut"] == "perproj" else 0
            )
        self.assertEqual(arms, saved["arms"])
        for k, v in verdict(arms, selected["winner"]).items():
            self.assertEqual(v, saved[k])
        for stage, metrics in saved["cleanup"].items():
            self.assertEqual(metrics["cleanup_bytes"], 0, stage)
            self.assertLess(metrics["post_exit_mib"], 50, stage)

    def test_runtime_evidence(self):
        from statistics import median
        from common import RES, KEYS, read
        from telemetry import Sample, energy

        p = read(RES / "parity.json")
        reload = read(RES / "reload.json")["result"]
        best = read(RES / "BEST.json")
        self.assertEqual(sum(len(reload[k]["blocks"]) for k in KEYS), 176)
        for k in KEYS:
            self.assertEqual(reload[k]["max_abs_logit_diff"], 0.0)
            self.assertEqual(reload[k]["blocks"], best[k]["blocks"])
        for arm in ("A", "BEST"):
            for i in range(3):
                t = read(RES / f"decode_{i + 1}_{arm}.json")["result"]
                metrics = energy(
                    [Sample(*s) for s in t["trace"]],
                    t["start"],
                    t["end"],
                    128,
                    t["source"],
                )
                self.assertEqual(metrics["nvml_avg_power_w"], t["nvml_avg_power_w"])
                self.assertEqual(t["tok_s"], p["speed"][arm]["trials"][i])
        ratios = [
            b / a
            for b, a in zip(p["speed"]["BEST"]["trials"], p["speed"]["A"]["trials"])
        ]
        self.assertEqual(median(ratios), p["retention"])
        for record in p["cleanup"].values():
            self.assertEqual(record["cleanup_bytes"], 0)
            self.assertLess(record["post_exit_mib"], 50)
