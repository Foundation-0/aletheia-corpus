"""Independent numerical, resource, and training checks. Never imports torch."""

from collections import Counter
from pathlib import Path
from statistics import fmean
import bisect, math, random, re, struct
from protocol import need, read, sha, ONE, TWO, SEEDS, T, D, ENV, C

SEAL = "973a49793203341ffda38835990cb7f6fdaf7a774ed5de4a0dad3e86af4c270e"


def same(a, b):
    if isinstance(b, dict):
        need(isinstance(a, dict) and set(a) == set(b), ("keys", str(list(b))[:150]))
        for k, v in b.items():
            same(a[k], v)
    elif isinstance(b, list):
        need(isinstance(a, list) and len(a) == len(b), "length")
        for u, v in zip(a, b):
            same(u, v)
    elif type(b) == float:
        need(
            type(a) in (float, int)
            and math.isclose(a, b, rel_tol=2e-12, abs_tol=2e-14),
            (a, b),
        )
    else:
        need(type(a) == type(b) and a == b, (a, b))


def csvcheck(a, b):
    need(set(a) == set(b), "csv fields")
    for k, v in b.items():
        same(
            float(a[k]) if type(v) == float else a[k], v if type(v) == float else str(v)
        )


def check_seal(h):
    need(h == SEAL, "registered protocol")


def checksum(s):
    return isinstance(s, str) and re.fullmatch("[a-f0-9]{64}", s)


def audit_meta(r, name, post, p):
    phase = name.split(".")[0]
    cap = (5 if phase == "E3" else 6.5) * 2**30
    check_seal(r["seal"])
    need(
        r["attempt"] == name and r["guard"] is True and r["env"] == ENV == p["env"],
        "guard",
    )
    need(
        r["torch"] == "2.15.0+cu132"
        and r["triton"] == "3.9.0"
        and r["device"] == "NVIDIA GeForce RTX 3080 Laptop GPU"
        and r["tf32"] is False,
        "hardware",
    )
    need(
        0 < r["allocated"] <= r["reserved"] < cap
        and 0 < r["peak_nvml"] < cap
        and 0 < r["peak_rss"] < 4 * 2**30,
        "resource limits",
    )
    need(r["cleanup_bytes"] == 0 and 0 <= post[2] <= 50, "zero leak")
    need(p["sealed_ns"] < r["begin"] < r["end"] <= post[0], "clock")
    need(
        (post[1] == 0 and r["state"] == "RECORDED")
        or (post[1] != 0 and r["state"] == "ERROR" and r["error"]),
        "exit",
    )
    need(
        set(r["code"]) >= {"guard.sh", "worker.py"}
        and all(sha(k) == v for k, v in r["code"].items()),
        "run sources",
    )


def sample(x, cap):
    need(
        len(x) == 3
        and all(type(v) == int and v > 0 for v in x)
        and x[2] < cap
        and x[1] < 500000,
        "NVML sample",
    )


def span(m, trace, cap):
    a, b = m["start"], m["end"]
    sample(a, cap)
    sample(b, cap)
    i = bisect.bisect_right(trace, [a[0], math.inf])
    j = bisect.bisect_left(trace, [b[0]])
    inner = trace[i:j]
    segment = [a] + inner + [b]
    seconds = (b[0] - a[0]) * 1e-9
    need(m["samples"] == len(segment) >= 20 and seconds >= 0.25, "meter minimum")
    need(all(u[0] < v[0] for u, v in zip(segment, segment[1:])), "meter order")
    area = sum((v[0] - u[0]) * (u[1] + v[1]) for u, v in zip(segment, segment[1:]))
    same(m["s"], seconds)
    same(m["j"], area * 0.5e-12)
    need(
        type(m["reps"]) == type(m["units"]) == int and m["units"] >= m["reps"] > 0,
        "units",
    )


def units(phase, k, m):
    if phase == "E1":
        n = 16 if k.endswith("/decode") else 128 * 2048
    elif phase == "E2":
        n = 512 * 2048
    else:
        n = 1120 if k.startswith("structured/") else 48
    need(
        m["units"] == n * m["reps"]
        and (m["reps"] == 1 or k.endswith("/decode") or k == "structured/routed"),
        "repetition",
    )
    if k.endswith("/decode") or k == "structured/routed":
        need(m["s"] >= 0.32 and m["samples"] >= 26, "fast interval")


def audit_power(r, power, csvs):
    name = r["attempt"]
    phase = name.split(".")[0]
    cap = (5 if phase == "E3" else 6.5) * 2**30
    trace = power["trace"]
    for v in trace:
        sample(v, cap)
    need(
        all(v[0] > u[0] for u, v in zip(trace, trace[1:]))
        and max(v[2] for v in trace) == r["peak_nvml"],
        "continuous NVML",
    )
    meters = power["meters"]
    need(r["intervals"] == len(meters), "interval count")
    last = trace[0][0]
    for k, m in sorted(meters.items(), key=lambda kv: kv[1]["start"][0]):
        span(m, trace, cap)
        units(phase, k, m)
        need(last <= m["start"][0], "overlap")
        last = m["end"][0]
        if r["state"] == "RECORDED":
            row = csvs.pop(0)
            csvcheck(
                row,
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
                ),
            )
    return meters


def fp32(x):
    return struct.unpack("f", struct.pack("f", x))[0]


def numeric(r, t, d):
    need([r["t"], r["d"]] == [t, d] and len(r["stats"]) == 2, "numeric grid")
    for info in r["stats"]:
        need(
            0 < info["registers"] <= 255
            and info["spills"] == 0
            and info["shared"] == 0,
            "register solve",
        )
    rng = random.Random(180001 + 100 * t + d)
    y, a, b, g = [
        [[fp32(rng.uniform(lo, hi)) for _ in range(t)] for _ in range(4)]
        for lo, hi in [(-1, 1), (0.6, 1.4), (-0.8, 0.8), (-1, 1)]
    ]
    need(
        all(
            len(r[k]) == 4 and all(len(x) == 4 for x in r[k])
            for k in ["ref", "got", "err"]
        ),
        "numeric axes",
    )
    maxima = [0.0] * 4
    for i in range(4):
        x = [0.0] * t
        z = [0.0] * t
        for j in range(t):
            x[j] = (y[i][j] + (C * b[i][j] * x[j - d] if j >= d else 0)) / (
                1 + C * a[i][j]
            )
        for j in reversed(range(t)):
            z[j] = (g[i][j] + (C * b[i][j + d] * z[j + d] if j + d < t else 0)) / (
                1 + C * a[i][j]
            )
        da = [-C * x[j] * z[j] for j in range(t)]
        db = [C * x[j - d] * z[j] if j >= d else 0.0 for j in range(t)]
        for h, exact in enumerate([x, z, da, db]):
            ref = r["ref"][h][i]
            got = r["got"][h][i]
            same(ref, exact)
            need(
                len(got) == t and all(math.isfinite(v) and fp32(v) == v for v in got),
                "triton samples",
            )
            err = max(abs(u - v) for u, v in zip(ref, got)) / max(map(abs, ref))
            same(r["err"][h][i], err)
            maxima[h] = max(maxima[h], err)
    return maxima


def train(r, pin, seed, arm, init, which):
    rows = 128 if which == 1 else 512
    params = 464384 if which == 1 else 471584
    need(
        r["data"] == pin
        and r["arm"] == arm
        and r["seed"] == seed
        and r["params"] == params,
        "paired config",
    )
    need(
        r["initial"] == init
        and checksum(init)
        and checksum(r["final"])
        and init != r["final"],
        "state hashes",
    )
    need(
        len(r["losses"]) == rows
        and all(
            len(v) == which and all(math.isfinite(x) and 0 <= x < 100 for x in v)
            for v in r["losses"]
        ),
        "training loss",
    )


def losses(v, n):
    need(len(v) == n and all(math.isfinite(x) and 0 <= x < 100 for x in v), "heldout")
    return fmean(v)


def e1row(r, t, m, csv):
    key = f"{t}/{r['seed']}/{r['arm']}"
    need(
        r["key"] == key
        and r["t"] == t
        and len(r["decoded"]) == 16
        and all(type(v) == int and 0 <= v <= 255 for v in r["decoded"]),
        "decode",
    )
    tr, dec = m[key], m[key + "/decode"]
    values = dict(
        t=t,
        seed=r["seed"],
        arm=r["arm"],
        params=464384,
        test=losses(r["test"], 64),
        validation=losses(r["valid"], 32),
        ms_step=tr["s"] * 1000 / 128,
        tok_J=262144 / tr["j"],
        ms_byte=dec["s"] * 1000 / dec["units"],
        J_byte=dec["j"] / dec["units"],
    )
    csvcheck(csv, values)
    return values


def decision(ok):
    return "PASS" if ok else "FALSIFIED"


def first(raw, pins, meters, csv, err):
    need(len(raw) == len(csv) == 48 and len(meters) == 96, "full E1")
    rows = {}
    order = iter(zip(raw, csv))
    for t in T:
        for i, seed in enumerate(SEEDS):
            for arm in ONE[i:] + ONE[:i]:
                r, c = next(order)
                init = next(v["initial"] for v in raw if v["seed"] == seed)
                train(r, pins[t, seed], seed, arm, init, 1)
                rows[t, seed, arm] = e1row(r, t, meters, c)
    ok = err[0] < 1e-5 and max(err[1:]) < 1e-4
    cells = []
    for t in T:
        for seed in SEEDS:
            p, f, m, a = [rows[t, seed, k] for k in ONE]
            delta = f["test"] - p["test"]
            speed = p["ms_step"] / f["ms_step"]
            gain = f["tok_J"] / p["tok_J"]
            wins = [
                m["test"] < a["test"],
                m["ms_step"] < a["ms_step"],
                m["tok_J"] > a["tok_J"],
                m["ms_byte"] < a["ms_byte"],
            ]
            promote = abs(delta) < 0.005 and speed >= 2.0 and gain >= 1.8
            cells.append(
                dict(
                    seed=seed,
                    t=t,
                    gap=delta,
                    speed=speed,
                    energy=gain,
                    promote=promote,
                    attention_wins=wins,
                )
            )
    return dict(
        errors=err,
        numeric=decision(ok),
        kernel=decision(ok and sum(c["promote"] for c in cells) == 12),
        beat_attention=decision(sum(sum(c["attention_wins"]) for c in cells) == 48),
        cells=cells,
    )


def residual(r):
    tol = 1e-6 if r["arm"] in [TWO[1], TWO[5]] else 1e-4
    for kind in ["forward", "adjoint"]:
        for split, n in [("train", 2048), ("eval", 240 if kind == "forward" else 0)]:
            records = r[split][kind]
            need(len(records) == n, "solve count")
            for tick, ratio in records:
                if r["arm"] == TWO[2]:
                    need(tick == 0 and ratio is None, "direct ticks")
                else:
                    need(
                        type(tick) == int and 1 <= tick <= 64 and 0 <= ratio < tol,
                        "true residual",
                    )


def e2row(r, m, csv):
    key = f"{r['seed']}/{r['arm']}"
    need(r["key"] == key, "E2 key")
    tr = m[key]
    residual(r)
    d = r["diag"]
    need(
        len(d) == 4
        and all(0.59 < x < 2.51 and 0 < h < 4 and -4 < l <= u < 4 for x, h, l, u in d),
        "high skew",
    )
    out = dict(
        seed=r["seed"],
        arm=r["arm"],
        params=471584,
        ratio=fmean(x[0] for x in d),
        opt_abs=fmean(x[1] for x in d),
        ms_step=tr["s"] * 1000 / 512,
        tok_J=1048576 / tr["j"],
    )
    for kind in ["forward", "adjoint"]:
        out[kind] = sum(k for k, _ in r["train"][kind])
        out[kind + "_worst"] = max((err or 0.0) for _, err in r["train"][kind])
    out["ticks"] = out["forward"] + out["adjoint"]
    sizes = dict(wiki64=256, wiki128=64, wiki256=64, osc64=512, osc128=512, osc256=512)
    need(set(r["test"]) == set(r["rescore"]) == set(sizes), "E2 lengths")
    for field, n in sizes.items():
        out[field] = losses(r["test"][field], n)
        out[field + "_direct"] = losses(r["rescore"][field], n)
        if r["arm"] == TWO[2]:
            same(r["rescore"][field], r["test"][field])
    csvcheck(csv, out)
    return out


def second(raw, pins, meters, csv):
    need(len(raw) == len(csv) == len(meters) == 18, "full E2")
    stream = iter(zip(raw, csv))
    paired = coupled = direct = quality = True
    cells = []
    for i, seed in enumerate(SEEDS):
        rows = {}
        init = raw[6 * i]["initial"]
        for arm in TWO[i:] + TWO[:i]:
            r, c = next(stream)
            train(r, pins[seed], seed, arm, init, 2)
            rows[arm] = e2row(r, meters, c)
        for j, k in [(1, 0), (2, 0), (3, 0), (5, 4)]:
            x, y = rows[TWO[j]], rows[TWO[k]]
            deltas = {
                f"{typ}{t}": x[f"{typ}{t}"] - y[f"{typ}{t}"]
                for typ in ["osc", "wiki"]
                for t in T[:3]
            }
            drift = max(map(abs, deltas.values()))
            tr = x["ms_step"] / y["ms_step"]
            er = x["tok_J"] / y["tok_J"]
            tick = x["ticks"] / y["ticks"]
            verdict = None
            if j == 1:
                verdict = tr <= 0.8 and er >= 1.2 and drift < 0.005 and tick < 1
                paired &= verdict
            if j == 2:
                direct &= (
                    x["ms_step"] < rows[TWO[1]]["ms_step"]
                    and x["tok_J"] > rows[TWO[1]]["tok_J"]
                )
                quality &= drift < 0.005
            if j == 5:
                verdict = tick < 1 and er > 1 and drift < 0.005
                coupled &= verdict
            cells.append(
                dict(
                    seed=seed,
                    arm=TWO[j],
                    deltas=deltas,
                    max_drift=drift,
                    time_ratio=tr,
                    energy_ratio=er,
                    tick_ratio=tick,
                    criteria=verdict,
                )
            )
    return dict(
        paired=decision(paired),
        coupled=decision(coupled),
        direct_speed=decision(direct),
        direct_quality=decision(quality),
        cells=cells,
    )
