"""Summarize immutable trial outputs. The CPU audit rederives the decisions separately."""

import csv
from pathlib import Path
from statistics import mean
from collections import Counter
from certificates import oracle
from protocol import ONE, TWO, SEEDS, T, need, read, write, sha, plan
from fixtures import TASKS, DEPTHS, MODES


def table(name, rows):
    with open(name + ".csv", "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def decision(b):
    return "PASS" if b else "FALSIFIED"


def telemetry():
    rows = []
    meters = {}
    for phase in ["NUM", "E1", "E2", "E3"]:
        runs = [read(p) for p in sorted(Path(".").glob(phase + ".*.run.json"))]
        recorded = [r for r in runs if r["state"] == "RECORDED"]
        need(len(recorded) == 1, phase)
        for run in runs:
            name = run["attempt"]
            spans = read(name + ".power.json")["meters"]
            if run["state"] != "RECORDED":
                continue
            meters[phase] = spans
            for k, m in sorted(spans.items(), key=lambda x: x[1]["start"][0]):
                rows.append(
                    dict(
                        attempt=name,
                        key=k,
                        reps=m["reps"],
                        units=m["units"],
                        samples=m["samples"],
                        seconds=m["s"],
                        joules=m["j"],
                        mean_W=m["j"] / m["s"],
                        units_per_J=m["units"] / m["j"],
                        Wh=m["j"] / 3600,
                    )
                )
    table("POWER", rows)
    return meters


def e1(m):
    numeric = read("NUM.json")
    errors = [max(max(r["err"][j]) for r in numeric) for j in range(4)]
    n_ok = (
        errors[0] < 1e-5
        and max(errors[1:]) < 1e-4
        and all(s["spills"] == s["shared"] == 0 for r in numeric for s in r["stats"])
    )
    rows = []
    for r in read("E1.json"):
        k = r["key"]
        tr, dec = m[k], m[k + "/decode"]
        rows.append(
            dict(
                t=r["t"],
                seed=r["seed"],
                arm=r["arm"],
                params=r["params"],
                test=mean(r["test"]),
                validation=mean(r["valid"]),
                ms_step=tr["s"] * 1000 / 128,
                tok_J=tr["units"] / tr["j"],
                ms_byte=dec["s"] * 1000 / dec["units"],
                J_byte=dec["j"] / dec["units"],
            )
        )
    table("E1", rows)
    by = {(v["t"], v["seed"], v["arm"]): v for v in rows}
    cells = []
    for t in T:
        for seed in SEEDS:
            a, b, c, d = [by[t, seed, k] for k in ONE]
            speed = a["ms_step"] / b["ms_step"]
            energy = b["tok_J"] / a["tok_J"]
            gap = b["test"] - a["test"]
            wins = [
                c["test"] < d["test"],
                c["ms_step"] < d["ms_step"],
                c["tok_J"] > d["tok_J"],
                c["ms_byte"] < d["ms_byte"],
            ]
            cells.append(
                dict(
                    t=t,
                    seed=seed,
                    speed=speed,
                    energy=energy,
                    gap=gap,
                    promote=speed >= 2 and energy >= 1.8 and abs(gap) < 0.005,
                    attention_wins=wins,
                )
            )
    return dict(
        errors=errors,
        numeric=decision(n_ok),
        kernel=decision(n_ok and all(x["promote"] for x in cells)),
        beat_attention=decision(all(all(x["attention_wins"]) for x in cells)),
        cells=cells,
    )


def e2(m):
    rows = []
    for r in read("E2.json"):
        tr = m[r["key"]]
        row = dict(
            seed=r["seed"],
            arm=r["arm"],
            params=r["params"],
            ratio=mean(v[0] for v in r["diag"]),
            opt_abs=mean(v[1] for v in r["diag"]),
            ms_step=tr["s"] * 1000 / 512,
            tok_J=tr["units"] / tr["j"],
        )
        for d in ["forward", "adjoint"]:
            row[d] = sum(k for k, _ in r["train"][d])
            row[d + "_worst"] = max((e for k, e in r["train"][d] if k), default=0.0)
        row["ticks"] = row["forward"] + row["adjoint"]
        for key in sorted(r["test"]):
            row[key] = mean(r["test"][key])
            row[key + "_direct"] = mean(r["rescore"][key])
        rows.append(row)
    table("E2", rows)
    cells = []
    for seed in SEEDS:
        by = {v["arm"]: v for v in rows if v["seed"] == seed}
        for arm, base in [
            (TWO[1], TWO[0]),
            (TWO[2], TWO[0]),
            (TWO[3], TWO[0]),
            (TWO[5], TWO[4]),
        ]:
            a, b = by[arm], by[base]
            signed = {
                k: a[k] - b[k]
                for k in sorted(a)
                if k.startswith(("wiki", "osc")) and not k.endswith("_direct")
            }
            drift = max(map(abs, signed.values()))
            frac = a["ms_step"] / b["ms_step"]
            gain = a["tok_J"] / b["tok_J"]
            ticks = a["ticks"] / b["ticks"]
            strict = arm == TWO[1]
            success = (
                drift < 0.005
                and ticks < 1
                and (frac <= 0.8 and gain >= 1.2 if strict else gain > 1)
            )
            cells.append(
                dict(
                    seed=seed,
                    arm=arm,
                    tick_ratio=ticks,
                    time_ratio=frac,
                    energy_ratio=gain,
                    max_drift=drift,
                    deltas=signed,
                    criteria=success if arm in (TWO[1], TWO[5]) else None,
                )
            )

    def passed(arm):
        return decision(all(r["criteria"] for r in cells if r["arm"] == arm))

    def direct(seed):
        a, b = [
            next(r for r in rows if r["seed"] == seed and r["arm"] == k)
            for k in (TWO[2], TWO[1])
        ]
        return a["ms_step"] < b["ms_step"] and a["tok_J"] > b["tok_J"]

    return dict(
        paired=passed(TWO[1]),
        coupled=passed(TWO[5]),
        direct_speed=decision(all(direct(s) for s in SEEDS)),
        direct_quality=decision(
            all(x["max_drift"] < 0.005 for x in cells if x["arm"] == TWO[2])
        ),
        cells=cells,
    )


def e3(m):
    data = read("E3.json")
    for row in data["rows"]:
        row["gold"] = oracle(row["raw"].encode(), row["witness"])
    for row in data["fuzz"]:
        if row["typed"]:
            oracle(bytes.fromhex(row["raw"]), row["witness"])
    checks = sum(data["text"].values(), [])
    text = {k: sum(r[k] for r in checks) for k in ["elements", "mismatch"]}
    total = lambda arm, tag: sum(
        x["s"]
        for key, x in m.items()
        if key.startswith(tag + "/") and key.endswith("/" + arm)
    )
    times = {
        tag: [total(arm, tag) for arm in ["base", "routed"]]
        for tag in ["wiki", "python"]
    }
    base, routed = map(sum, zip(*times.values()))
    overhead = routed / base - 1
    stable = text["mismatch"] == 0 and all(
        v["base"] == v["routed"] and v["finite"] for v in checks
    )
    text.update(times=times, overhead=overhead, stretch=stable and overhead < 0.01)
    a = "FALSIFIED" if not stable else "PASS" if overhead < 0.02 else "PARTIAL"

    def summarize(rs):
        counts = Counter()
        for i in range(0, len(rs), 8):
            block = rs[i : i + 8]
            for arm in ["base", "router"]:
                pred = [
                    v["base"]["pred"] if arm == "base" else v["witness"]["answer"]
                    for v in block
                ]
                correct = [y == v["gold"] for y, v in zip(pred, block)]
                counts[arm + "_ok"] += sum(correct)
                counts[arm + "_flips"] += sum(
                    y != pred[j % 2] for j, y in enumerate(pred) if j >= 2
                )
                counts[arm + "_contrasts"] += sum(
                    all(correct[j : j + 2]) for j in range(0, 8, 2)
                )
        return dict(
            n=len(rs), invalid=sum(v["base"]["pred"] is None for v in rs), **counts
        )

    rows = []
    for task in TASKS:
        for d in DEPTHS:
            values = [r for r in data["rows"] if r["task"] == task and r["depth"] == d]
            rows.append(dict(task=task, depth=d, **summarize(values)))
    table("E3", rows)
    s = summarize(data["rows"])
    for arm in ("base", "routed"):
        met = m["structured/" + arm]
        s[arm + "_ms"] = met["s"] * 1000 / met["units"]
        s[arm + "_J"] = met["j"] / met["units"]
        s[arm + "_qWh"] = 3600 / s[arm + "_J"]
    s["lift"] = (s["router_ok"] - s["base_ok"]) / s["n"]
    s["energy_ratio"] = s["base_J"] / s["routed_J"]
    b = decision(
        s["router_ok"] == s["n"]
        and s["router_flips"] == 0
        and s["router_contrasts"] == s["n"] // 2
        and s["lift"] >= 0.30
        and s["energy_ratio"] >= 20
    )
    fallback = [r["logits"] for r in data["fuzz"] if not r["typed"]]
    fs = dict(
        n=len(data["fuzz"]),
        fallback=len(fallback),
        elements=sum(x["elements"] for x in fallback),
        mismatch=sum(x["mismatch"] for x in fallback),
        wrong_dispatch=sum(
            x["typed"] != (x["kind"] in ["empty", "loop"]) for x in data["fuzz"]
        ),
    )
    c = decision(
        fs["n"] == 512
        and not fs["mismatch"]
        and not fs["wrong_dispatch"]
        and all(x["base"] == x["routed"] and x["finite"] for x in fallback)
    )
    return dict(text=text, structured=s, fuzz=fs, gate3a=a, gate3b=b, gate3c=c)


def main():
    # Publication is conditional on the independent replay of every witness in run_r4.py.
    _, h = plan()
    meters = telemetry()
    result = dict(seal=h, E1=e1(meters["E1"]), E2=e2(meters["E2"]), E3=e3(meters["E3"]))
    write("VERDICTS.json", result, True)
    files = sorted(
        [p for p in Path(".").iterdir() if p.suffix in (".json", ".csv", ".post_mib")]
        + [Path("PREREGISTRATION.sha256")]
    )
    Path("RECEIPTS.sha256").write_text("".join(f"{sha(f)}  {f}\n" for f in files))


if __name__ == "__main__":
    main()
