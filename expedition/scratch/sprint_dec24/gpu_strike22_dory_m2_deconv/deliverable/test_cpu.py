"""Verify archived decisions without local model files, a GPU or network access."""

import sys, os, hashlib, math, unittest, json, ast
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from decision import compute, drift, load, result, splits, stages, R
from meter import integrate


def check_hashes(file):
    names = set()
    for line in file.read_text().splitlines():
        h, name = line.split("  ")
        p = HERE / name
        if (
            name in names
            or p.is_symlink()
            or not p.resolve().is_relative_to(HERE)
            or hashlib.sha256(p.read_bytes()).hexdigest() != h
        ):
            raise ValueError(name)
        names.add(name)
    return names


class Checks(unittest.TestCase):
    def test_files(self):
        for p in HERE.rglob("*"):
            self.assertFalse(p.is_symlink())
            self.assertNotEqual(p.name, "__pycache__")
            if p.is_file():
                self.assertIn(
                    p.suffix,
                    (".md", ".py", ".sh", ".json", ".sha256", ".post_exit_mib", ""),
                )
            if p.suffix == ".py":
                ast.parse(p.read_text())
        files = check_hashes(HERE / "SHA256SUMS")
        self.assertEqual(
            files,
            {
                str(p.relative_to(HERE))
                for p in HERE.rglob("*")
                if p.is_file() and p.name != "SHA256SUMS"
            },
        )

    def test_seal(self):
        locked = check_hashes(R / "freeze.sha256")
        for name in (
            "PROTOCOL.md",
            "pins.json",
            "results/select.json",
            "fit.py",
            "ridge.py",
        ):
            self.assertIn(name, locked)
        h = hashlib.sha256((R / "freeze.sha256").read_bytes()).hexdigest()
        for name in ("candidate", "overlap", "decision"):
            self.assertEqual(load(name)["freeze"], h)

    def test_data(self):
        p = json.loads((HERE / "pins.json").read_text())
        self.assertEqual(load("inputs")["corpus_sha256"], p["sha256"])
        self.assertEqual(p["fit"], p["mixed"][:48])
        self.assertEqual(len(set(p["mixed"] + p["hyper"] + p["selection"])), 104)
        self.assertEqual(
            [len(p[k]) for k in ["mixed", "hyper", "selection"]], [64, 8, 32]
        )
        for k, pin in zip(splits, p["samples"], strict=True):
            split = load("overlap")["splits"][k]
            self.assertEqual(split["ids_sha256"], pin["ids_sha256"])
            for group in ["sample", "full"]:
                for v in split[group].values():
                    self.assertEqual(v, [0, 0])

    def test_grid(self):
        for name in ["jacobi", "gs90", "gs100"]:
            grid = result(name)["grid"]
            self.assertEqual(len(grid), 231)
            self.assertEqual(len(set(k.split(".")[2] for k in grid)), 52)
            for k, g in grid.items():
                self.assertEqual(
                    g["visits"], 4 if 14 <= int(k.split(".")[2]) < 38 else 1
                )
                self.assertEqual(len(g["cv_sse"]), 12)
                self.assertTrue(all(math.isfinite(v) for v in g["cv_sse"]))

    def test_selection(self):
        s = result("select")
        q = s["scores"]
        for tag, pair in [("M2_damp", ["J85", "J90"]), ("GS_S1", ["G90", "G100"])]:
            self.assertEqual(s[tag], min(pair, key=lambda k: q[k]["hyper"]["kl"]))
        for row in q.values():
            for k, n in [("selection", 32), ("hyper", 8)]:
                v = row[k]
                self.assertEqual(len(v["windows"]), n)
                for j, m in enumerate(["kl", "nll"]):
                    self.assertAlmostEqual(
                        v[m], math.fsum(t[j] for t in v["windows"]) / n, places=12
                    )
                self.assertAlmostEqual(v["objective"], v["kl"] + 0.05 * v["nll"])
                self.assertAlmostEqual(v["ppl"], math.exp(v["nll"]))
        pool = ["M2", s["M2_damp"], s["GS_S1"]]
        v = {k: r["selection"] for k, r in q.items()}
        winner = min(
            pool, key=lambda k: (v[k]["ppl"] > v["v1"]["ppl"], v[k]["objective"])
        )
        self.assertEqual(winner, s["BEST_scale"])
        if (
            v["Refit"]["ppl"] <= v[winner]["ppl"]
            and v["Refit"]["objective"] < v[winner]["objective"]
        ):
            winner = "Refit"
        self.assertEqual(s["BEST"], winner)
        self.assertEqual(
            s["readout"]["diagonal"],
            min(range(4, 13), key=lambda i: s["readout"]["loss"][i]),
        )

    def test_scores(self):
        scores = result("parity")["scores"] | result("arms")["scores"]
        self.assertLess(max(result("parity")["errors"].values()), 1e-6)
        self.assertEqual(
            set(scores),
            {"BF16", *result("select")["scores"]}
            | {"N_" + k for k in result("select")["scores"] if k != "A"},
        )
        for tag, d in scores.items():
            for k in splits:
                rows = d[k]["windows"]
                self.assertEqual(len(rows), 8)
                self.assertAlmostEqual(
                    math.exp(math.fsum(r[0] for r in rows) / 8), d[k]["ppl"], places=10
                )
                self.assertAlmostEqual(
                    math.fsum(r[1] for r in rows) / 8, d[k]["kl"], places=12
                )
                self.assertAlmostEqual(
                    100 * math.fsum(r[2] for r in rows) / 8, d[k]["top1_pct"]
                )
                if tag != "BF16":
                    self.assertEqual(len(d[k]["drift"]), 124)
        for tag, e in result("arms")["rounding"].items():
            if tag != "v1":
                self.assertEqual(e["scale"]["rounded"], 0)

    def test_reload(self):
        c = load("candidate")
        self.assertEqual(c["BEST"], result("select")["BEST"])
        self.assertEqual((c["bytes"], c["keys"], c["packed"]), (2949579424, 1008, 231))
        for k in c["changed"]:
            self.assertTrue(
                k == "model.norm_f.weight"
                or (".mixer." in k and k.endswith(".scales_f16"))
            )
        for k, row in result("cold")["scores"].items():
            first = result("arms")["scores"][c["BEST"]][k]
            for key in row:
                self.assertEqual(first[key], row[key])

    def test_power(self):
        rows = result("decode")["trials"]
        self.assertEqual(
            [v["arm"] for v in rows], ["A", "BEST", "BEST", "A", "A", "BEST"]
        )
        for row in rows:
            replay = integrate(row["samples"], row["start"], row["end"], 64)
            for key, v in replay.items():
                self.assertAlmostEqual(row[key], v)
            self.assertAlmostEqual(64000 / row["event_ms"], row["event_tps"])
        for tag in stages:
            self.assertEqual(load(tag)["cleanup_bytes"], 0)
            self.assertLess(int((R / (tag + ".post_exit_mib")).read_text()), 50)

    def test_decision(self):
        self.assertEqual(compute(), load("decision"))
        self.assertEqual(json.loads(json.dumps(drift())), load("drift"))


if __name__ == "__main__":
    unittest.main()
