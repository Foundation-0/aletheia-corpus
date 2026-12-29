import sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import *
import torch, ridge
from freeze import reflect


class Invariants(unittest.TestCase):
    def test_layout(self):
        obj = read(RES / "inventory.json")
        for k, v in inventory().items():
            self.assertEqual(v, obj[k])
        self.assertEqual((obj["W8"], obj["LUT4"]), (248, 95))
        self.assertEqual(
            obj["sharing"], {str(i): (23 if i % 6 == 5 else 22) for i in range(24, 42)}
        )

    def test_overlap(self):
        report = read(RES / "overlap.json")
        self.assertEqual(report["tokens"], 16384)
        self.assertEqual(
            [w["kind"] for w in report["windows"]], (["prose"] * 3 + ["code"]) * 16
        )
        self.assertEqual(set(report["tests"]), {"wiki", "math", "arc"})
        for t in report["tests"].values():
            self.assertEqual((t["common_8grams"], t["common_64chars"]), (0, 0))
        self.assertEqual(
            report["tests"]["wiki"]["ids_sha256"],
            reference["dataset"]["ids_json_sha256"],
        )

    def test_groups(self):
        torch.manual_seed(17)
        x = torch.randn(4, 8, 256)
        w = torch.randn(5, 256)
        y = torch.randn(4, 8, 5)
        g, r, energy = ridge.stats(x, w, y)
        z = torch.einsum(
            "ntgk,cgk->cntg", x.view(4, 8, 4, 64), w.view(5, 4, 64)
        ).reshape(5, 32, 4)
        residual = y.flatten(0, 1).T - z.sum(-1)
        torch.testing.assert_close(g, z.mT @ z, rtol=2e-5, atol=0.002)
        torch.testing.assert_close(
            r, (z.mT @ residual[:, :, None]).squeeze(-1), rtol=2e-5, atol=0.002
        )
        torch.testing.assert_close(
            energy, residual.square().sum(dtype=torch.float64), rtol=2e-5, atol=0.002
        )

    def test_folds(self):
        t = torch.arange(4 * 2 * 3, dtype=torch.float).reshape(4, 2, 3)
        z = ridge.folds(t).view(5, 2, 3)
        self.assertTrue(torch.equal(z[-1], t.sum(0)))
        self.assertTrue(torch.equal(z[:-1], t.sum(0) - t))

    def test_ridge(self):
        torch.manual_seed(17)
        for g in (4, 40, 160):
            x = torch.randn(2, 12, g, dtype=torch.double)
            gram = x.mT @ x
            cross = torch.randn(2, g, dtype=torch.double)
            d = ridge.solve(gram, cross)
            for i, (a, b) in enumerate(ridge.grid(g)):
                for j in range(2):
                    G = gram[j]
                    c = cross[j]
                    tau = G.sum()
                    one = torch.ones(g, dtype=c.dtype)
                    if b is None:
                        ref = one * 0 if a is None else one * c.sum() / ((1 + a) * tau)
                    else:
                        H = G + torch.eye(g, dtype=c.dtype) * b * tau / g
                        if a is None:
                            aug = torch.zeros(g + 1, g + 1, dtype=c.dtype)
                            aug[:g, :g] = H
                            aug[-1, :g] = aug[:g, -1] = one
                            ref = torch.linalg.solve(
                                aug, torch.cat([c, c.new_zeros(1)])
                            )[:g]
                        else:
                            ref = torch.linalg.solve(H + (a - b) * tau / (g * g), c)
                    torch.testing.assert_close(d[j, :, i], ref, rtol=1e-8, atol=1e-10)

    def test_null(self):
        a = torch.linspace(0.000001, 2, 1000).half()
        b = (a.float() * torch.linspace(0.75, 1.25, 1000)).half()
        n, r = reflect(a, b)
        self.assertGreater(r["flipped"], 500)
        self.assertTrue(torch.equal((n.double() - a).abs(), (b.double() - a).abs()))

    def test_audit(self):
        from audit import audit

        self.assertEqual(audit(), read(RES / "audit.json"))

    def test_disk(self):
        v = read(RES / "storage.json")
        self.assertEqual(v["delta_bytes"], 0)
        self.assertEqual(len(v["null"]), 343)
        self.assertTrue(v["raw_header_identical"])
        self.assertGreater(sum(r["flipped"] for r in v["null"].values()), 0)

    def test_energy(self):
        from telemetry import energy, Sample

        for p in RES.glob("decode_*.json"):
            r = read(p)["result"]
            e = energy(
                [Sample(*t) for t in r["trace"]], r["start"], r["end"], 128, r["source"]
            )
            for k, x in e.items():
                self.assertEqual(x, r[k])
            self.assertAlmostEqual(128 / (r["end"] - r["start"]), r["tok_s"])

    def test_hygiene(self):
        for p in HERE.rglob("*"):
            self.assertNotIn(p.suffix, {".bin", ".pt", ".safetensors", ".pyc"})
            self.assertNotEqual(p.name, "__pycache__")


if __name__ == "__main__":
    torch.set_num_threads(2)
    unittest.main(verbosity=2)
