"""CPU fixtures only. These tests never certify model fidelity or GPU performance."""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import copy

import torch
from transformers import AutoModelForCausalLM, Lfm3Config

import factorial
import lut4
import ridge

torch.set_num_threads(2)


import ast
import io
from contextlib import redirect_stdout, ExitStack
from unittest.mock import patch
import checks
import sequential
from choose import reflect, ELIGIBLE, ARMS, recipes
from freeze import verify, RES
from preflight import sha
from audit import summary
from telemetry import Sample, energy


def read(name):
    return json.loads((RES / (name + ".json")).read_text())


class Fixture(unittest.TestCase):
    def setUp(self):
        torch.manual_seed(18)

    def test_transform(self):
        x = torch.randn(10, 64, dtype=torch.float64)
        torch.testing.assert_close(x, lut4.fwht(lut4.fwht(x)))

    def test_rounded_pair(self):
        a = torch.arange(0, 0x7C00, dtype=torch.int16).view(torch.float16)
        for gain in (
            torch.rand_like(a, dtype=torch.float32) - 0.5,
            0.25 * torch.ones_like(a),
        ):
            s, n = lut4.fold_pair(a, gain)
            d = s.double() - a.double()
            self.assertTrue(torch.equal(d, a.double() - n.double()))
            self.assertTrue((d.abs() <= 0.25 * a.double()).all())
            self.assertTrue((d * gain >= 0).all())
        with self.assertRaises(ValueError):
            lut4.fold_pair(a, torch.full_like(a, float("nan")))

    def test_ridge(self):
        z = torch.randn(4, 160, 7, dtype=torch.float64)
        e = torch.randn(4, 160, 1, dtype=torch.float64)
        gram = z.mT @ z
        cross = (z.mT @ e).squeeze(-1)
        sols = ridge.solve(gram, cross)
        self.assertEqual(sols.shape, (4, 7, 12))
        eye = torch.eye(7, dtype=z.dtype)
        avg = torch.ones_like(eye) / 7
        tau = gram.sum((1, 2))[:, None, None]
        for i, (a, b) in enumerate(ridge.grid(7)):
            d = sols[:, :, i]
            if b is None:
                self.assertTrue(
                    torch.equal(d, d.mean(1, True).expand_as(d))
                    or torch.allclose(d, d.mean(1, True))
                )
                if a is None:
                    self.assertEqual(d.abs().max(), 0)
                else:
                    torch.testing.assert_close(
                        d[:, 0], cross.sum(1) / ((1 + a) * tau.flatten())
                    )
            else:
                normal = gram + tau * (b * (eye - avg) + (a or 0) * avg) / 7
                resid = (normal @ d.unsqueeze(-1)).squeeze(-1) - cross
                if a is None:
                    torch.testing.assert_close(d.sum(1), torch.zeros(4, dtype=z.dtype))
                    resid = resid - resid.mean(1, True)
                torch.testing.assert_close(resid, torch.zeros_like(resid))

    def test_folds(self):
        x = torch.randn(48, 5, 128)
        p = lut4.Packed(4, 128, 100, "cpu")
        w = torch.randn(4, 128)
        p.quantize(w)
        y = x @ w.T
        d, cost, base = ridge.fit(p, x, y)
        self.assertEqual(tuple(d.shape), (4, 2, 12))
        self.assertEqual(tuple(cost.shape), (4, 12))
        torch.testing.assert_close(cost[:, 0], torch.zeros_like(base))
        torch.testing.assert_close(
            base,
            (p(x) - y).double().square().reshape(4, -1).sum(1),
            rtol=1e-5,
            atol=1e-5,
        )

    @torch.no_grad()
    def test_tiny_local_roundtrip(self):
        c = Lfm3Config(
            vocab_size=128,
            hidden_size=128,
            intermediate_size=256,
            num_hidden_layers=3,
            layer_types=["conv", "full_attention", "sliding_attention"],
            num_attention_heads=4,
            num_key_value_heads=2,
            head_dim=32,
            bos_token_id=1,
            pad_token_id=0,
            eos_token_id=2,
            sliding_window=8,
        )
        model = AutoModelForCausalLM.from_config(c, dtype=torch.bfloat16).eval()
        frozen = {
            k: v.clone()
            for k, v in model.state_dict().items()
            if v.ndim != 2 or k in ("lm_head.weight", "model.embed_tokens.weight")
        }
        teacher = copy.deepcopy(model)
        lut4.replace(model, True)
        self.assertEqual(sum(isinstance(m, lut4.Packed) for m in model.modules()), 21)
        for k, v in frozen.items():
            self.assertTrue(torch.equal(v, model.state_dict()[k]))
        ids = torch.arange(16).unsqueeze(0)
        first = model(ids, use_cache=False).logits
        self.assertTrue(torch.isfinite(first).all())
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "fixture.safetensors"
            lut4.serialize(model, path)
            restored = lut4.load_packed(c, path)
            self.assertIs(restored.model.embed_tokens.weight, restored.lm_head.weight)
            self.assertTrue(torch.equal(first, restored(ids, use_cache=False).logits))

        labels = torch.randint(0, c.vocab_size, (64, 8))
        arms, selection = factorial.calibrate(teacher, model, labels)
        self.assertEqual(len(selection["ridge"]), 21)
        self.assertEqual(len(selection["R"]["cv"]), 9)
        self.assertEqual(len(selection["SR"]["cv"]), 27)
        self.assertIn(selection["winner"], ("S", "S+R"))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "fixture.safetensors"
            records = []
            for changes in arms.values():
                state = model.state_dict()
                for k, v in changes.items():
                    state[k].copy_(v)
                lut4.serialize(model, path)
                with path.open("rb") as f:
                    prefix = f.read(8)
                    records.append(
                        (
                            path.stat().st_size,
                            prefix,
                            f.read(int.from_bytes(prefix, "little")),
                        )
                    )
                self.assertTrue(
                    torch.isfinite(model(ids, use_cache=False).logits).all()
                )
            self.assertEqual(len(set(records)), 1)
        for k in arms["A"]:
            a, s, n, r, sr = [arms[t][k] for t in ("A", "S", "N_scale", "R", "S+R")]
            if k == lut4.NORM:
                self.assertTrue(torch.equal(a, s) and torch.equal(a, n))
            else:
                self.assertTrue(torch.equal(r, a) and torch.equal(sr, s))
                self.assertTrue(
                    torch.equal(n.double() - a.double(), a.double() - s.double())
                )

    def test_contrasts(self):
        c = factorial.contrasts({"A": 13, "S": 10, "R": 9, "S+R": 5, "N_scale": 17})
        self.assertEqual(c["interaction"], -1)
        self.assertEqual(c["total"], c["scale"] + c["readout"] + c["interaction"])

    def test_no_weights(self):
        self.assertFalse(
            [
                p
                for p in HERE.rglob("*")
                if p.suffix
                in {
                    ".safetensors",
                    ".pt",
                    ".bin",
                    ".slqi",
                    ".slqw",
                    ".slhs",
                    ".slgb",
                    ".gguf",
                }
            ]
        )

    def test_centroid_gram(self):
        import centroids

        p = lut4.Packed(5, 128, 17, "cpu")
        p.quantize(torch.randn(5, 128))
        x, y = torch.randn(48, 3, 128), torch.randn(48, 3, 5)
        h, b = centroids.normal(p, x, y)
        columns = []
        original = p.lut.clone()
        for vector in torch.eye(16):
            p.lut.copy_(vector)
            columns.append(p(x).flatten().double())
        z = torch.stack(columns, 1)
        torch.testing.assert_close(h, z.T @ z, rtol=3e-5, atol=1e-2)
        torch.testing.assert_close(b, z.T @ y.flatten().double(), rtol=1e-5, atol=1e-3)
        for sym in (True, False):
            c, info = centroids.solve(h, h @ original.double(), 0.01, sym)
            self.assertTrue(torch.equal(c, original))
            self.assertEqual(info["changed"], 0)

    def test_joint_mirror(self):
        scale = torch.tensor([[0.125, 0.25]], dtype=torch.half)
        a = {lut4.NORM: torch.tensor([1.0]), "p.scales_f16": scale}
        levels = torch.tensor(lut4.GAUSSIAN, dtype=torch.half)
        d = {
            lut4.NORM: torch.tensor([1.1]),
            "p.scales_f16": scale * 1.125,
            "p.lut": levels + 0.015625,
        }
        n = reflect(a, d)
        self.assertTrue(
            torch.equal(n["p.lut"].double() + d["p.lut"], 2 * levels.double())
        )
        self.assertTrue(torch.equal(n[lut4.NORM], a[lut4.NORM]))
        self.assertEqual(len(lut4.table_bytes(d)), 32)
        self.assertTrue(torch.equal(n["p.scales_f16"], scale * 0.875))
        self.assertTrue(
            torch.equal(
                sequential.commit(scale, scale, torch.full_like(scale, 0.125)),
                d["p.scales_f16"],
            )
        )

    @torch.no_grad()
    def test_replayed_layers(self):
        # A small student with the full projection count checks commit order directly.
        kinds = ["conv"] * 13 + ["full_attention"] * 6 + ["sliding_attention"] * 5
        cfg = Lfm3Config(
            vocab_size=128,
            hidden_size=128,
            intermediate_size=128,
            num_hidden_layers=24,
            layer_types=kinds,
            num_attention_heads=4,
            num_key_value_heads=2,
            head_dim=32,
            bos_token_id=1,
            pad_token_id=0,
            eos_token_id=2,
            sliding_window=8,
        )
        teacher = AutoModelForCausalLM.from_config(cfg, dtype=torch.bfloat16).eval()
        initial = lut4.replace(copy.deepcopy(teacher), True)
        base = {
            k: v.clone()
            for k, v in initial.state_dict().items()
            if k == lut4.NORM or k.endswith(".scales_f16")
        }
        ids = torch.randint(0, 128, (64, 4))
        captures = {}
        for mode in ("layer", "jacobi"):
            model = copy.deepcopy(initial)
            seen = []

            def record(layer, args):
                seen.append(args[0].clone())

            with ExitStack() as stack:
                for layer in model.model.layers:
                    stack.enter_context(layer.register_forward_pre_hook(record))
                with (
                    patch.object(sequential, "slots", return_value=base),
                    redirect_stdout(io.StringIO()),
                ):
                    slots, trace = sequential.sweep(
                        teacher, model, ids, (1.0,), sequential=mode == "layer"
                    )
                self.assertEqual(len(seen), 24)
                model.model(ids, use_cache=False)
                for x, y in zip(seen[:24], seen[24:], strict=True):
                    self.assertTrue(torch.equal(x, y))
            slots = slots[1.0]
            self.assertEqual(sum(trace["commits"]), 153 if mode == "layer" else 0)
            self.assertEqual(len(reflect(base, slots)), 154)
            for k, v in (base if mode == "jacobi" else slots).items():
                self.assertTrue(torch.equal(model.state_dict()[k], v))
            captures[mode] = seen[1]
        self.assertFalse(torch.equal(captures["layer"], captures["jacobi"]))

    def test_thresholds(self):
        gains = dict(wiki=3.5, long=3.5, math=3, arc=3)
        self.assertTrue(checks.quality(gains, 54, 48, 0, 0))
        for k in gains:
            self.assertFalse(
                checks.quality(gains | {k: gains[k] - 0.00001}, 54, 48, 0, 0)
            )
        for counts in ((53, 48, 0, 0), (54, 47, 0, 0), (54, 48, 1, 0), (54, 48, 0, 1)):
            self.assertFalse(checks.quality(gains, *counts))
        self.assertEqual(
            checks.compare({"windows": [{"kl": 1}]}, {"windows": [{"kl": 1}]}), [False]
        )
        layout = dict(
            bytes=1304068752,
            packed=153,
            scales_changed=153,
            delta_bytes=0,
            extra_flops=0,
            nonfinite=0,
        )
        self.assertTrue(checks.promote(True, layout, 176, 22528, 0, [0.5, 0.95, 1.5]))
        self.assertFalse(checks.promote(True, layout, 176, 22528, 0, [0.5, 0.949, 1.5]))
        for k in layout:
            self.assertFalse(
                checks.promote(
                    True, layout | {k: layout[k] + 1}, 176, 22528, 0, [1] * 3
                )
            )
        self.assertFalse(checks.promote(True, layout, 176, 22528, 1e-10, [1] * 3))

    def test_sources(self):
        for p in HERE.rglob("*.py"):
            tree = ast.parse(p.read_text())
            self.assertFalse(
                any(isinstance(n, ast.Assert) for n in ast.walk(tree)), p.name
            )
        self.assertFalse(list(HERE.rglob("__pycache__")))


class Receipts(unittest.TestCase):
    def test_calibration(self):
        sel = read("selection")["result"]
        self.assertEqual(list(sel["candidates"]), list(ELIGIBLE))
        from choose import choose

        for k, v in choose(sel["metrics"]).items():
            self.assertEqual(sel[k], v)
        self.assertEqual(
            read("second")["result"]["trials"]["M2_damp_1.0"]["sha256"],
            sel["arms"]["M2"]["sha256"],
        )
        self.assertEqual(len(sel["readout"]["cv"]), 27)
        self.assertEqual(
            sel["readout"]["best"],
            min(range(27), key=lambda i: sel["readout"]["cv"][i]["loss"]),
        )
        self.assertEqual(sel["arms"]["LUT_global"]["delta_bytes"], 0)
        self.assertEqual(sel["arms"]["LUT_per_proj"]["delta_bytes"], 4896)
        for stage in ("gs", "second", "third"):
            for trace in read(stage)["result"]["traces"]:
                self.assertEqual(sum(trace["commits"]), 153 if stage == "gs" else 0)
                self.assertEqual(len(trace["grid"]), 153)
                for v in trace["grid"].values():
                    self.assertEqual(len(v["sse"]), 12)

        for name, row in recipes().items():
            self.assertEqual(row, sel["hyper"][name])
        self.assertEqual(sel["arms"]["BEST"], sel["arms"][sel["best"]])
        self.assertEqual(verify(), read("evaluation")["result"]["freeze"])
        ab = read("ablation")["result"]
        self.assertEqual(len(ab["by_projection"]), 153)
        for n, sse in ab["hyper_sse"].items():
            self.assertEqual(sse, sum(v[n] for v in ab["by_projection"].values()))
        for k in (
            "gs",
            "second",
            "third",
            "lut_global",
            "lut_per_proj",
            "ablation",
            "start",
            "selection",
            "evaluation",
        ):
            self.assertEqual(read(k)["cleanup_bytes"], 0)
        for stage in ("lut_global", "lut_per_proj"):
            r = read(stage)["result"]
            self.assertEqual(r["source"], ab["source"])
            self.assertEqual(
                [trial["lam"] for trial in r["trials"].values()], [0.01, 1.0]
            )
            for trial in r["trials"].values():
                self.assertEqual(len(trial["scale"]["grid"]), 153)
                self.assertEqual(sum(trial["scale"]["commits"]), 0)
        self.assertEqual(sel["arms"]["N_M2+R"], sel["arms"]["N_M2"])
        self.assertEqual(sel["arms"]["N_v1"], sel["arms"]["N_S1"])

    def test_all_windows(self):
        ev = read("evaluation")["result"]
        audit = read("audit")
        self.assertEqual(set(ev["files"]), set(ARMS))
        self.assertEqual(ev["packed"], 153)
        self.assertEqual(ev["identical"], len(ARMS))
        for x in ev["overlap"].values():
            self.assertEqual((x["common_8grams"], x["common_64chars"]), (0, 0))
        for arm in ARMS:
            self.assertEqual(sha(RES / (arm + ".json")), ev["files"][arm])
            row = summary(read(arm), read("A"), read("v1"), ev["teacher"], read("M2"))
            self.assertEqual(audit["arms"][arm], row)
            drift = read("drift")[arm]
            self.assertEqual([r["layer"] for r in drift], list(range(24)))
            self.assertEqual(sum(r["scales"] for r in drift), 22910464)
            self.assertLessEqual(max(r["max_abs_relative"] for r in drift), 0.25)
        for name, row in audit["reflection"].items():
            for k, v in row.items():
                a = read("A")[k]["kl"]
                self.assertEqual(
                    v, (read("N_" + name)[k]["kl"] - a) / abs(read(name)[k]["kl"] - a)
                )
        refs = json.loads((HERE / "reference.json").read_text())
        for name in ("A", "v1", "M2"):
            for k in checks.KEYS:
                self.assertLess(abs(read(name)[k]["kl"] - refs[name][k]), 1e-9)

    def test_decision(self):
        a = read("audit")
        for name in ("BEST", "M2+R"):
            gate = a["gates"][name]
            for k in checks.KEYS:
                base = read("A")[k]["kl"]
                self.assertEqual(
                    (base - read(name)[k]["kl"]) / (base - read("M2")[k]["kl"]),
                    gate["retention"][k],
                )
            base, ref, row, null = (
                a["arms"][key] for key in ("A", "M2", name, "N_" + name)
            )

            def reduction(arm):
                return sum(
                    read("A")[k]["targets"] * (base[k]["kl"] - arm[k]["kl"])
                    for k in checks.KEYS
                )

            self.assertEqual(gate["pooled"], reduction(row) / reduction(ref))
            self.assertEqual(
                gate["base_pass"],
                checks.quality(
                    {k: row[k]["gain_pp"] for k in checks.KEYS},
                    row["wins_A"],
                    row["wins_v1"],
                    null["wins_A"] - null["long"]["wins_A"],
                    null["long"]["wins_A"],
                ),
            )
            m = read("selection")["result"]["metrics"]
            best = a["best"]
            self.assertEqual(
                gate["primary"],
                name == "BEST"
                and m[best]["kl"] < m["M2"]["kl"]
                and all(
                    row[k]["kl"] < ref[k]["kl"] and row[k]["ppl"] <= ref[k]["ppl"]
                    for k in checks.KEYS
                ),
            )
            self.assertEqual(
                gate["readout"],
                name == "M2+R"
                and m[name]["loss"] < m["M2"]["loss"]
                and all(row[k]["ppl"] < ref[k]["ppl"] for k in checks.KEYS)
                and sum(row[k]["ppl"] <= a["arms"]["v1"][k]["ppl"] for k in checks.KEYS)
                >= 3
                and min(gate["retention"].values()) >= 0.99
                and gate["pooled"] >= 0.993,
            )
            self.assertEqual(
                gate["quality_pass"],
                gate["base_pass"] and (gate["primary"] or gate["readout"]),
            )
        for name in ARMS:
            if name.startswith("N_"):
                self.assertEqual(a["arms"][name]["wins_A"], 0)
        self.assertEqual(
            a["winner"],
            next((n for n, g in a["gates"].items() if g["quality_pass"]), None),
        )
        if not a["quality_pass"]:
            self.assertIsNone(a["winner"])
            return
        p = read("parity")
        winner = a["winner"]
        b, n = a["arms"][winner], a["arms"]["N_" + winner]
        gains = {k: b[k]["gain_pp"] for k in checks.KEYS}
        passed = checks.quality(
            gains,
            b["wins_A"],
            b["wins_v1"],
            n["wins_A"] - n["long"]["wins_A"],
            n["long"]["wins_A"],
        )
        self.assertEqual(passed, a["quality_pass"])
        cold = read("reload")["result"]
        for k, r in cold.items():
            self.assertEqual(r["blocks"], read(winner)[k]["blocks"])
            self.assertEqual(r["sha256"], read(winner)[k]["sha256"])
            self.assertEqual(r["max_abs_logit_diff"], 0)
        self.assertEqual(sum(r["targets"] for r in cold.values()), 22528)
        self.assertEqual(sum(len(r["blocks"]) for r in cold.values()), 176)
        ratios = []
        for i in range(1, 4):
            rates = []
            for arm in ("A", "BEST"):
                trial = read(f"decode_{i}_{arm}")["result"]
                rec = energy(
                    [Sample(*s) for s in trial["trace"]],
                    trial["start"],
                    trial["end"],
                    128,
                    trial["source"],
                )
                for k, v in rec.items():
                    self.assertEqual(v, trial[k])
                rates.append(128 / (trial["end"] - trial["start"]))
            ratios.append(rates[1] / rates[0])
        self.assertEqual(ratios, p["paired"])
        ok = checks.promote(passed, read("storage"), 176, 22528, 0, ratios)
        self.assertEqual(p["verdict"], "PROMOTE_V3" if ok else "KEEP_M2_V2")


if __name__ == "__main__":
    unittest.main(verbosity=2)
