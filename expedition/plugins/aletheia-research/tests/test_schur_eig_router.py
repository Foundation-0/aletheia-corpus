#!/usr/bin/env python3
"""Schur-EIG router: exact scores against an independent oracle, ordering, noise handling, strict input (R4-safe)."""
from __future__ import annotations

from fractions import Fraction as F
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "schur_eig_router.py"
sys.path.insert(0, str(SCRIPT.parent))
import schur_eig_router as ser


def equal(actual, expected, note="") -> None:
    if actual != expected:
        raise AssertionError(f"{note}: expected {expected!r}, got {actual!r}")


def det(m):
    m, out = [r[:] for r in m], F(1)
    for k in range(len(m)):
        p = next((i for i in range(k, len(m)) if m[i][k]), None)
        if p is None:
            return F(0)
        if p != k:
            m[k], m[p], out = m[p], m[k], -out
        out *= m[k][k]
        for i in range(k + 1, len(m)):
            factor = m[i][k] / m[k][k]
            m[i] = [x - factor * y for x, y in zip(m[i], m[k])]
    return out


def random_request(rng, sensors=4, latents=5, targets=2, probes=6):
    names = [f"s{i}" for i in range(sensors)]
    lat = {f"l{k}": {"var": str(F(rng.randint(1, 40), rng.randint(1, 5))), "target": k < targets} for k in range(latents)}
    return {
        "latents": lat,
        "sensors": {s: {k: rng.randint(-4, 4) for k in lat} for s in names},
        "candidates": [{"id": f"p{i}", "probe": {**{s: rng.randint(-3, 3) for s in names}, "s0": rng.randint(1, 3)},
                        "noise": str(F(1, rng.randint(1, 9))), "cost": str(F(rng.randint(1, 6), rng.randint(1, 3)))}
                       for i in range(probes)],
    }


def oracle_volume(req, ids):
    """det Cov(Y) before / after probes `ids`, from the joint covariance of latents and observations alone."""
    lat, sen = req["latents"], req["sensors"]
    cand = {c["id"]: c for c in req["candidates"]}
    load = [[sum(F(w) * F(sen[s][k]) for s, w in cand[i]["probe"].items()) for k in lat] for i in ids]
    var = [F(v["var"]) for v in lat.values()]
    noise = [F(cand[i]["noise"]) for i in ids]
    target = [j for j, v in enumerate(lat.values()) if v["target"]]
    # Information form: precision of all latents after the data; then marginalise the nuisances out.
    n = len(var)
    prec = [[(1 / var[i] if i == j else F(0)) + sum(r[i] * r[j] / s for r, s in zip(load, noise)) for j in range(n)] for i in range(n)]
    rest = [j for j in range(n) if j not in target]
    det_cov_y = det([[prec[i][j] for j in rest] for i in rest]) / det(prec)
    prior = F(1)
    for j in target:
        prior *= var[j]
    return prior / det_cov_y


class RouterTests(unittest.TestCase):
    def test_scores_and_plans_match_a_joint_gaussian_oracle(self):
        rng = random.Random(318)
        for trial in range(60):
            req = random_request(rng)
            out = ser.route({**req, "steps": 3})
            for row in out["ranking"]:
                equal(1 + F(row["snr"]), oracle_volume(req, [row["id"]]), f"trial {trial} {row['id']}")
            if out["plan_target_volume_ratio"] is not None:
                equal(F(out["plan_target_volume_ratio"]), oracle_volume(req, [p["id"] for p in out["plan"]]), f"trial {trial} plan")

    def test_completed_probes_equal_the_same_probes_planned(self):
        rng = random.Random(7)
        for _ in range(20):
            req = random_request(rng)
            plan = [p["id"] for p in ser.route({**req, "steps": 3})["plan"]]
            for k in range(1, len(plan)):
                equal(ser.route({**req, "completed": plan[:k][::-1]})["recommended"], plan[k], "next probe")

    def test_rate_order_matches_integer_powers(self):
        rng = random.Random(11)
        ties = 0
        for _ in range(3000):
            sa, sb = (F(rng.randint(0, 30), rng.randint(1, 6)) for _ in range(2))
            ca, cb = (F(rng.randint(1, 6), rng.randint(1, 4)) for _ in range(2))
            if rng.random() < 0.3:  # Plant an exact tie: (t**p, cost p) against (t**q, cost q).
                t, p, q = F(rng.randint(2, 9), rng.randint(1, 2)), rng.randint(1, 5), rng.randint(1, 5)
                if t > 1:
                    sa, sb, ca, cb = t**p - 1, t**q - 1, F(p, 3), F(q, 3)
            e = (cb / ca).as_integer_ratio()
            left, right = (1 + sa) ** e[0], (1 + sb) ** e[1]
            ties += left == right
            equal(ser.compare_rates(sa, ca, sb, cb), (left > right) - (left < right), f"{sa} {ca} {sb} {cb}")
        if ties < 300:
            raise AssertionError(f"only {ties} ties exercised")

    def test_more_nuisance_never_raises_a_score(self):
        rng = random.Random(3)
        for _ in range(40):
            req = random_request(rng)
            before = {r["id"]: F(r["snr"]) for r in ser.route(req)["ranking"]}
            louder = json.loads(json.dumps(req))
            louder["latents"]["l3"]["var"] = str(F(req["latents"]["l3"]["var"]) * 1000)
            for row in ser.route(louder)["ranking"]:
                if F(row["snr"]) > before[row["id"]]:
                    raise AssertionError(f"nuisance raised the score of {row['id']}")

    def test_ranking_ignores_units_of_the_target_and_reverses_with_the_question(self):
        base = {"sensors": {"loss": {"y": 1, "u": 1}, "aux": {"u": 1}}, "noise": "1/10",
                "candidates": [{"id": "contrast", "probe": {"loss": 1, "aux": -1}}, {"id": "aux", "probe": {"aux": 1}}]}
        for scale in (F(1), F(-7, 3)):
            sensors = {"loss": {"y": str(1 / scale), "u": 1}, "aux": {"u": 1}}
            out = ser.route({**base, "sensors": sensors, "latents": {"y": {"var": str(scale**2), "target": True}, "u": {"var": 100}}})
            equal([(r["id"], r["snr"]) for r in out["ranking"]], [("contrast", "10"), ("aux", "0")], "ask y")
        out = ser.route({**base, "latents": {"y": {}, "u": {"var": 100, "target": True}}})
        equal([(r["id"], r["snr"]) for r in out["ranking"]], [("aux", "1000"), ("contrast", "0")], "ask u")

    def test_noise_range(self):
        deck = {"latents": {"y": {"target": True}, "n": {}}, "sensors": {"weak": {"y": "1/10"}, "strong": {"y": 1, "n": 1}},
                "candidates": [{"id": "A", "probe": {"weak": 1}}, {"id": "B", "probe": {"strong": 1}}]}
        # Underestimated noise alone misleads a fixed list of candidates (A keeps 2% of B's signal)...
        equal(ser.route({**deck, "noise": "1/10000"})["recommended"], "A", "point estimate")
        equal(ser.route({**deck, "noise": 1})["recommended"], "B", "true noise")
        # ...so a range that spans the change is flagged, and the pick keeps the most at its worst end.
        out = ser.route({**deck, "noise": ["1/10000", 1]})
        equal((out["decision"], out["recommended"]), ("noise_sensitive", "B"), "range")
        kept = {r["id"]: r["kept_worst_case"] for r in out["ranking"]}
        if not kept["A"] < 0.03 < 0.1 < kept["B"]:
            raise AssertionError(f"kept {kept}")
        equal(ser.route({**deck, "noise": ["1/2", 1]})["decision"], "stable", "narrow range")

    def test_worst_case_over_models(self):
        # Unknown cross-correlation c in [0, 24/25] (SEIG-5): the naive pair loses to one sensor.
        def model(c):
            r1, r2 = F(4, 5), F(3, 5)
            return {"sensors": ["x1", "x2"], "cov_xx": [[1, str(c)], [str(c), 1]],
                    "cov_x_given_y": [[str(1 - r1 * r1), str(c - r1 * r2)], [str(c - r1 * r2), str(1 - r2 * r2)]]}
        probes = [{"id": "pair", "probe": {"x1": 1, "x2": 1}, "noise": "2/25"}, {"id": "single", "probe": {"x1": 1}, "noise": "1/25"},
                  {"id": "tilted", "probe": {"x1": 83, "x2": 50}, "noise": str(F(83**2 + 50**2, 25))}]
        wide = ser.route({"models": [model(F(0)), model(F(24, 25))], "candidates": probes[:2]})
        equal([(r["id"], r["snr"]) for r in wide["ranking"]], [("single", "8/5"), ("pair", "49/51")], "wide")
        tight = ser.route({"models": [model(F(0)), model(F(7, 25))], "candidates": probes})
        equal((tight["ranking"][0]["id"], tight["ranking"][0]["snr"]), ("tilted", "482/145"), "tight")
        equal(ser.route({**model(F(0)), "candidates": probes[:2]})["recommended"], "pair", "plug-in c=0")

    def test_budget_ties_and_nothing_to_learn(self):
        req = {"latents": {"y": {"target": True}, "n": {}}, "sensors": {"a": {"y": 1}, "z": {"n": 1}}, "noise": 1,
               "candidates": [{"id": "b", "probe": {"a": 1}}, {"id": "a", "probe": {"a": 1}}, {"id": "junk", "probe": {"z": 1}}]}
        equal(ser.route(req)["recommended"], "a", "tie goes to the smaller id")
        out = ser.route({**req, "steps": 9})
        equal(([p["id"] for p in out["plan"]], out["plan_stop"]), (["a", "b"], "no_remaining_candidate_informs_the_target"), "stop")
        out = ser.route({**req, "steps": 9, "budget": 1})
        equal(([p["id"] for p in out["plan"]], out["plan_stop"]), (["a"], "budget_reached"), "budget")
        out = ser.route({**req, "completed": ["a", "b"]})
        equal((out["recommended"], out["decision"]), (None, "no_information"), "only junk left")
        equal(ser.route({**req, "completed": ["a", "b", "junk"]})["plan_stop"], "no_candidates_left", "empty")

    def test_invalid_input_is_refused(self):
        ok = json.dumps(ser.EXAMPLE)
        matrix = {"sensors": ["x"], "cov_xx": [[1]], "cov_x_given_y": [[2]], "noise": 1, "candidates": [{"id": "p", "probe": {"x": 1}}]}
        bad = [
            "", "[]", "{", ok.replace('"1/10"', "0"), ok.replace('"1/10"', '"1/0"'), ok.replace('"1/10"', "-1"), ok.replace('"1/10"', "NaN"),
            ok.replace('"1/10"', "1e999999999"), ok.replace('"1/10"', "[2, 1]"), ok.replace('"1/10"', "true"), ok.replace('"1/10"', "null"),
            ok.replace('"target": true', '"target": false'), ok.replace('"target": true', '"target": 1'), ok.replace('"steps": 2', '"steps": 0'),
            ok.replace('"steps": 2', '"stepz": 2'), ok.replace('"cost": 2', '"cost": 0'), ok.replace('"loss_only"', '"seed_metric_only"'),
            ok.replace('"steps": 2', '"steps": 2, "steps": 3'), ok.replace('{"seed_metric": 1}}]', '{"typo": 1}}]'),
            ok.replace('{"seed_metric": 1}}]', '{"seed_metric": 0}}]'), ok.replace('"steps": 2', '"completed": ["nope"]'),
            json.dumps(matrix), json.dumps({**matrix, "cov_x_given_y": [[-1]]}), json.dumps({**matrix, "cov_xx": [[1, 2]]}),
        ]
        for text in bad:
            if text == ok:
                raise AssertionError("a bad case equals the valid example")
            proc = subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), "--input", "-"], input=text, capture_output=True, text=True, timeout=30)
            equal((proc.returncode, "error" in json.loads(proc.stdout), proc.stderr), (2, True, ""), text[:80])

    def test_cli_is_deterministic_and_decimals_are_exact(self):
        text = json.dumps(ser.EXAMPLE).replace('"1/10"', "0.1")
        runs = {subprocess.run([sys.executable, *flags, str(SCRIPT), "--input", "-"], input=text, capture_output=True, text=True,
                               timeout=30, check=True).stdout for flags in (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))}
        equal(len(runs), 1, "modes")
        equal(json.loads(runs.pop()), ser.route(ser.EXAMPLE), "0.1 reads as 1/10")


if __name__ == "__main__":
    unittest.main()
