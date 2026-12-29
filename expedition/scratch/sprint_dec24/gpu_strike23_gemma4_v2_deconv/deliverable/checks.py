"""CPU-only invariants for decisions, shape, transforms and calibration records."""

import sys, unittest, copy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import *


class Checks(unittest.TestCase):
    def test_architecture(self):
        inv = read(RES / "inputs.json")
        self.assertEqual(list(inv["sharing"].values()).count(22), 15)
        self.assertEqual(list(inv["sharing"].values()).count(23), 3)
        slots = inv["slots"]
        self.assertEqual(sum(v["codec"] == "LUT4" for v in slots.values()), 95)
        self.assertEqual(sum(v["codec"] == "W8" for v in slots.values()), 248)
        for i in range(42):
            active = [name for name in slots if name.startswith(f"model.layers.{i}.")]
            self.assertEqual(len(active), 9 if i < 24 else 7)
            for k in ["k", "v"]:
                self.assertEqual(
                    f"model.layers.{i}.self_attn.{k}_proj" in active, i < 24
                )
        self.assertTrue(
            all(v["width"] == 64 and v["scale_dtype"] == "F16" for v in slots.values())
        )

    def test_folds(self):
        import torch, ridge

        x = torch.arange(24.0).view(4, 2, 3)
        self.assertTrue(torch.equal(ridge.folds(x).view(5, 2, 3)[:4], x.sum(0) - x))
        for n in [8, 40, 160]:
            self.assertEqual(len(ridge.grid(n)), 12)

    def test_levels(self):
        import torch, levels

        x = torch.arange(128.0).reshape(2, 64)
        self.assertTrue(torch.equal(levels.fwht(levels.fwht(x)).reshape_as(x), x))
        c = torch.tensor(levels.GAUSSIAN, dtype=torch.double)
        for sym in [True, False]:
            result, _ = levels.solve(torch.eye(16, dtype=torch.double), c, 0.01, sym)
            self.assertTrue(torch.equal(result.double(), c))

    def test_decisions(self):
        tags = ["A", "B3"] + flat(SCALE) + flat(LUT) + ["plus_R", "null_A", "null_B3"]
        parent = "J_local_90"
        sel = dict(
            tags=tags,
            primary=parent,
            BEST=parent,
            readout_wins=False,
            choices={k: v[0] for k, v in (SCALE | LUT).items()},
            hyper={k: dict(kl=2 if k == "B3" else 1) for k in tags},
            selection={k: dict(loss=1) for k in tags},
        )
        r = {}
        for k in tags:
            kl = {"A": 3, "B3": 2, "null_A": 4, "null_B3": 3}.get(k, 1)
            r[k] = {
                s: dict(
                    kl=kl, ppl=1, targets=n, windows=[dict(kl=kl) for _ in range(count)]
                )
                for s, n, count in zip(SPLITS, [2048, 16384, 2048, 2048], [8, 32, 8, 8])
            }
        c = {
            s: {k: dict(layers=[dict(mse=1, relative=1)] * 42) for k in tags}
            for s in SPLITS
        }

        def gates():
            return summarize(sel, r, c)["gates"]

        self.assertTrue(all(gates().values()))
        for i in range(8):
            r[parent]["wiki"]["windows"][i]["kl"] = 2
        self.assertTrue(gates()["wins_B3"])
        r[parent]["arc"]["windows"][0]["kl"] = 2
        self.assertFalse(gates()["wins_B3"])
        r["null_A"]["long"]["windows"][0]["kl"] = 2.99
        self.assertFalse(gates()["null_A"])
        r[parent]["arc"]["ppl"] += 1e-10
        self.assertFalse(gates()["split_ppl"])
        sel["BEST"] = "plus_R"
        self.assertFalse(gates()["norm"])
        sel["readout_wins"] = True
        self.assertTrue(gates()["norm"])
        r["plus_R"]["long"]["kl"] = 1.021
        self.assertFalse(gates()["norm"])

    def test_seal_if_present(self):
        if FREEZE.exists():
            sel = verify()
            self.assertEqual(sel["choices"], choices())
            self.assertEqual(sel["primary"], selection()[0])
            self.assertEqual(sel["source"], source())
            self.assertEqual(sel["hyper"]["B3"]["kl"], 0.04411234635470919)


if __name__ == "__main__":
    unittest.main()
