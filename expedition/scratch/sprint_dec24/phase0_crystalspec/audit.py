"""Replay the stored gate decisions and inject exact faults without opening a CUDA context."""

import json
import math
from pathlib import Path
from statistics import median
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from logic import ROOT, sha, compare, gate_b
import search


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def safety(d):
    need(d["allocated_exit"] == 0, "allocation")
    need(d["xids"] == d["nvml_xids"] == [], "Xid")
    need(d["peaks"] == [max(x[i] for x in d["samples"]) for i in range(1, 4)], "NVML peaks")
    need("error" not in d, "worker exception")


def quality(d):
    for arm in d["quality"].values():
        for split, n in (("c4", 600), ("wiki", 4)):
            row = arm[split]
            need(len(row["nll"]) == n, "window count")
            need(math.exp(math.fsum(row["nll"]) / n) == row["ppl"], "PPL")


def timing(samples, items, batch):
    for val in items.values():
        for field in ("ms", "watts", "j_tok"):
            need(median(r[field] for r in val["rounds"]) == val[field], "median")
        for r in val["rounds"]:
            a, z, n = r["start"], r["stop"], r["replays"]
            need((z - a) * 1e-6 / n == r["ms"], "wall time")
            need(not any(row[-1] & 0xC8 for row in samples if a <= row[0] <= z), "throttle")
            area = []
            for left, right in zip(samples, samples[1:]):
                t, u = left[0], right[0]
                lo, hi = max(t, a), min(u, z)
                if hi <= lo:
                    continue
                slope = (right[2] - left[2]) / (u - t)
                area.append((hi - lo) * (left[2] + slope * ((hi - t) + (lo - t)) / 2))
            j = math.fsum(area) / 1e9
            need(math.isclose(j, r["joules"], rel_tol=1e-10), "integration")
            need(math.isclose(j / (batch * n), r["j_tok"], rel_tol=1e-10), "energy")
            need(math.isclose(j * 1e9 / (z - a), r["watts"], rel_tol=1e-10), "power")


def audit_b(b):
    need(len(b["matrices"]) == 196 and all(m["v5_hash_match"] for m in b["matrices"]), "V5 hashes")
    need(b["probe"] == json.loads((ROOT / "cpu.json").read_bytes())["probe"], "unpack")
    need(
        len(b["relative_l2"]) == 448 and max(t[-1] for t in b["relative_l2"]) < 0.002, "projection"
    )
    need(set(b["bench"]) == {"1", "4", "8", "32"}, "batches")
    for batch, items in b["bench"].items():
        timing(b["samples"], items, int(batch))
    w, q = (b["bench"]["1"][name] for name in ("w4", "q2"))
    speed, energy = w["ms"] / q["ms"], q["j_tok"] / w["j_tok"]
    need(speed == b["speed"] and energy == b["energy_ratio"], "ratios")
    for split in ("wiki", "c4"):
        pairs = [("q2", x) for x in ("w4", "ternary", "all", "rtn")]
        rows = compare({k: v[split] for k, v in b["quality"].items()}, pairs)
        need(rows == b["tests"][split], "B sign")
        need(
            gate_b(b["probe"]["max_error"], rows, speed, energy) == b["checks"][split],
            "B threshold",
        )
    need(
        (b["verdict"] == "PASS") == all(all(r.values()) for r in b["checks"].values()), "B verdict"
    )


def audit_a(a):
    timing(a["samples"], a["timing"], 1)
    u = a["unary"]
    joint = {(i, j): kl for i, j, kl, _ in a["pairs"]}
    interaction = search.effects(u, joint)
    need(
        len(a["pairs"]) == 378 and all(interaction[i, j] == z for i, j, _, z in a["pairs"]),
        "interaction",
    )
    real, shuffled = search.design(u)
    need(
        a["candidates"] == list(map(list, real)) and a["scrambled"] == list(map(list, shuffled)),
        "design",
    )
    controls = {"scrambled": max(abs(interaction[p]) for p in shuffled)}
    for k, row in a["decoys"].items():
        need(
            len(row["pairs"]) == len(real)
            and all(t == kl - row["unary"][i] - row["unary"][j] for i, j, kl, t in row["pairs"]),
            "identity",
        )
        controls[k] = max(abs(v[-1]) for v in row["pairs"])
    value = max(abs(interaction[p]) for p in real)
    passed = search.collapse(value, max(controls.values()))
    need(a["collapse"] == dict(real=value, controls=controls, passed=passed), "decoy predicate")
    need(json.loads(json.dumps(search.select(u, interaction))) == a["search"], "Bees replay")
    for size in ("3", "5"):
        methods = a["search"][size]
        need(a["sets"]["greedy" + size] == sorted(search.ranking(u)[: int(size)]), "greedy")
        for name in ("pinned", "first", "free"):
            row = methods[name]
            chosen = set(row["layers"])
            need(len(chosen) == int(size) and set(row["pins"]) <= chosen, "budget")
            need(a["sets"][name + size] == sorted(chosen), "island assignment")
            direct = math.fsum(
                [u[i] for i in chosen]
                + [z for (i, j), z in interaction.items() if i in chosen or j in chosen]
            )
            need(direct == row["gain"], "pair objective")
    for key, alias in a["aliases"].items():
        need(a["sets"][key] == a["sets"][alias], "alias")
    pairs = [
        (name, key)
        for name in a["aliases"]
        if name not in ("hand", "greedy3", "greedy5")
        for key in ("hand", "greedy" + name[-1])
    ]
    rows = compare({k: a["quality"][v]["c4"] for k, v in a["aliases"].items()}, pairs)
    need(rows == a["tests"], "A sign")
    wall = {name: a["timing"][key]["ms"] for name, key in a["aliases"].items()}
    need(all(a[k] == v for k, v in search.verdict(rows, wall, passed).items()), "A verdict")


def replay():
    b, a = [json.loads((ROOT / f"gate{gate}.json").read_bytes()) for gate in "BA"]
    need(a["start"] >= b["start"] + b["seconds"], "overlap")
    need(a["checkpoint"] == b["checkpoint"] == sha(ROOT / "packed.pt"), "checkpoint")
    need(a["corpus"] == b["corpus"] and a["c4"] == b["c4"], "split")
    need(a["quality"]["hand"] == b["quality"]["q2"], "held-out replication")
    for d in (b, a):
        safety(d)
        quality(d)
    audit_b(b)
    audit_a(a)
    faults = []

    def fault(reason, fn, *args):
        try:
            fn(*args)
        except RuntimeError as exc:
            need(str(exc) == reason, "wrong exception")
            faults.append(reason)
            return
        raise RuntimeError("missed " + reason)

    for key, value, reason in (
        ("allocated_exit", 1, "allocation"),
        ("xids", [1], "Xid"),
        ("nvml_xids", [1], "Xid"),
        ("peaks", [0] * 3, "NVML peaks"),
    ):
        fault(reason, safety, b | {key: value})
    fault("unpack", audit_b, b | {"probe": {}})
    fault("projection", audit_b, b | {"relative_l2": []})
    fault("interaction", audit_a, a | {"pairs": a["pairs"][:-1] + [a["pairs"][-1][:3] + [1e5]]})
    fault("decoy predicate", audit_a, a | {"collapse": {}})
    fault("greedy", audit_a, a | {"sets": a["sets"] | {"greedy3": []}})
    fault("island assignment", audit_a, a | {"sets": a["sets"] | {"first3": []}})
    fault("A verdict", audit_a, a | {"verdict": "invalid"})
    fault(
        "wall time",
        timing,
        [],
        {
            "test": dict(
                ms=0.0,
                watts=1.0,
                j_tok=1.0,
                rounds=[dict(ms=0.0, watts=1.0, j_tok=1.0, start=0, stop=1, replays=1)],
            )
        },
        1,
    )
    print(
        json.dumps(
            dict(
                status="verified",
                faults=faults,
                gates=[sha(ROOT / f"gate{gate}.json") for gate in "BA"],
            ),
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    replay()
