"""Offline evidence reduction. All checks here also run with Python -O."""

import ast
import csv
import io
import re
from bisect import bisect_left, bisect_right
from collections import Counter
from pathlib import Path
from statistics import mean

from common import (
    EPS,
    GYROS,
    LIMIT,
    SEEDS,
    STEPS,
    TIMES,
    WAVES,
    digest,
    encode,
    filehash,
    fraction_law,
    integrate,
    need,
    provenance,
    read,
    sealed,
)
from graph_fixture import GROUP, TASKS, best, fixtures, oracle
from law import decide

SEAL = "860f36c7c41f94bae254f97582e08fcd73d7746d65be2ab0d9d02e14aee1e7d6"
DRIVERS = {
    "FAULT": "fault_probe.py",
    "E1": "exp1_operator_matched_wave.py",
    "E2": "exp2_adaptive_gamma.py",
    "E3": "exp3_presync_mixed_graph.py",
}
DISCLAIMER = (
    "NVML device 0 board power on one RTX 3080 Laptop GPU. Polling can repeat hardware-averaged readings. "
    "Trapezoidal integration includes idle board draw during intervals. Excludes CPU, system and wall-plug losses. "
    "Phase Wh covers metered work only. Mixed serialized tokens, training positions and greedy decoded bytes differ."
)


def is_sha(x):
    return isinstance(x, str) and bool(re.fullmatch("[0-9a-f]{64}", x))


def source_ok(name, body, expected):
    import hashlib

    need(hashlib.sha256(body).hexdigest() == expected, "source " + name)
    if name.endswith(".py"):
        no_asserts(body)


def no_asserts(body):
    need(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(body))),
        "bare assert",
    )


def check_sources():
    pre, pin = sealed()
    need(
        pin == SEAL and pre["seeds"] == SEEDS and not set(pre["excluded"]) & set(SEEDS),
        "registration",
    )
    need(
        fraction_law() == pre["E2"]["exact"] == {"nonzero": 144, "zero": 16}, "algebra"
    )
    need(provenance(True) == pre["sources"], "parquet")
    for f in Path(".").glob("*.py"):
        no_asserts(f.read_bytes())
    return pre


def lifecycle(name, m, pre, post, after):
    t, rc, mib = map(int, post.split())
    need(
        m["prereg"] == SEAL and m["script"] == pre["files"][DRIVERS[name]], "stage pins"
    )
    need(
        after < m["started_ns"] < m["flushed_ns"] < m["teardown_ns"] < t,
        "launch/flush/cleanup order",
    )
    need(
        m["env"] == pre["env"] and m["device"] == pre["device"] and m["tf32"] is False,
        "host",
    )
    need(
        m["cleanup_bytes"] == 0
        and 0 < m["peak_allocated"] <= m["peak_reserved"] < LIMIT
        and 0 < m["peak_nvml"] < LIMIT,
        "allocations",
    )
    need(rc == 0 and 0 <= mib < 50, "post-exit")
    need(
        m["failed_intervals"] == 0
        and m["intervals"] == {"FAULT": 0, "E1": 24, "E2": 48, "E3": 54}[name],
        "interval count",
    )
    if name == "FAULT":
        need(
            m["state"] == "EXPECTED_FAULT"
            and "InjectedFault" in m["error"]
            and m["peak_allocated"] >= 2**24,
            "fault",
        )
    else:
        need(m["state"] == "RECORDED" and "error" not in m, "unclean experiment")
    return t, mib


def validate_meter(m, tokens):
    raw = m["trace_ns_mW_bytes"]
    derived = integrate(raw, tokens)
    need(
        {k: v for k, v in m.items() if k != "trace_ns_mW_bytes"} == derived,
        "integration",
    )
    return derived


def telemetry(stage, pre):
    need(stage["prereg"] == SEAL and set(stage["runs"]) == set(DRIVERS), "attempts")
    energy = []
    previous = pre["sealed_ns"]
    meta = {}
    for name in DRIVERS:
        m = stage["runs"][name]
        post = Path(name + ".post_mib").read_text()
        previous, mib = lifecycle(name, m, pre, post, previous)
        log = Path(name + ".log").read_text()
        need(
            log.startswith("PREREGISTRATION.json: OK\n" + name + " K06 ")
            and log.endswith(f"post_exit_mib={mib} rc=0\n"),
            "guard log",
        )
        p = name + ".power.json"
        need(filehash(p) == m["trace"], "power pin")
        raw = read(p)
        track = raw["continuous_ns_mW_bytes"]
        stamps = [v[0] for v in track]
        need(
            len(track) >= 1 and all(t < u for t, u in zip(stamps, stamps[1:])),
            "sampler clock",
        )
        need(
            max(v[2] for v in track) == m["peak_nvml"]
            and all(0 < v[1] < 500000 and v[2] > 0 for v in track),
            "continuous",
        )
        meters = raw["meters"]
        need(len(meters) == m["intervals"], "missing interval")
        finish = 0
        for key, x in sorted(
            meters.items(), key=lambda item: item[1]["trace_ns_mW_bytes"][0][0]
        ):
            trace = x["trace_ns_mW_bytes"]
            start, end = trace[0][0], trace[-1][0]
            need(start > finish, "overlapping meters")
            finish = end
            need(
                trace[1:-1]
                == track[bisect_right(stamps, start) : bisect_left(stamps, end)],
                "sample splice",
            )
            energy.append(
                dict(experiment=name, key=key, **validate_meter(x, x["tokens"]))
            )
        if name != "FAULT":
            need(filehash(name + ".json") == m["result"], "experiment pin")
        meta[name] = dict(
            post_exit_mib=mib,
            continuous_samples=len(track),
            trace_sha=m["trace"],
            cleanup_bytes=m["cleanup_bytes"],
            peak_board_bytes=m["peak_nvml"],
        )
    need(len(energy) == 126, "total interval count")
    return dict(
        prereg=SEAL,
        hardware=pre["device"],
        disclaimer=DISCLAIMER,
        failed_intervals=0,
        intervals=len(energy),
        runs=meta,
        measurements=energy,
    )


def profile(x, count, rescue=False, fixed=False):
    hist = x["hist"]
    need(
        x["solves"] == count == sum(hist.values())
        and all(
            1 <= int(k) <= 64 and type(n) is int and n > 0 for k, n in hist.items()
        ),
        "solve count",
    )
    need(x["ticks"] == sum(int(k) * n for k, n in hist.items()), "ticks")
    need(x["rescued"] == (count if rescue else 0), "rescued")
    if rescue or fixed:
        need(hist == {str(2 if rescue else 32): count}, "fixed steps")
    need(
        len(x["max_ratio"]) == len(x["max_residual"]) == max(map(int, hist)),
        "profile length",
    )
    need(
        all(0 <= v < 4 for tag in ("max_ratio", "max_residual") for v in x[tag]),
        "tick norms",
    )
    need(
        0 <= x["worst_exit"] < EPS and x["max_residual"][-1] <= x["worst_exit"],
        "residual",
    )
    if rescue:
        need(x["max_residual"][0] > 1, "raw wrong sign failure")


def loss_check(z, count):
    need(
        len(z["windows"]) == count and all(0 < v < 100 for v in z["windows"]), "windows"
    )
    need(mean(z["windows"]) == z["nll"], "window NLL")
    return z["nll"]


def binary(z, t):
    need(
        len(z["per_position"]) == t
        and z["total"] == 512
        and all(type(v) is int and 0 <= v <= 512 for v in z["per_position"]),
        "binary rows",
    )
    need(
        z["per_position"][-1] == z["terminal"] and z["accuracy"] == z["terminal"] / 512,
        "terminal",
    )
    return z["accuracy"]


def solver_row(r, meters, data_pin, errors):
    seed, arm, regime = (r[k] for k in ("seed", "arm", "regime"))
    wave = regime == "wave"
    rescue = regime == "H" and arm == "WrongSign"
    need(r["parameters"] == (464130 if wave else 471584), "parameters")
    need(
        r["data_sha"] == data_pin
        and is_sha(r["state_sha"])
        and is_sha(r["decode"]["output_sha"]),
        "model/input hashes",
    )
    need(r["vjp"] == errors and len(errors) == 3 and max(errors) < 0.001, "VJP")
    need(
        r["status"] == ("REJECTED_DIRECT_RESCUE" if rescue else "CONVERGED"),
        "control status",
    )
    need(
        len(r["losses"]) == STEPS
        and all(len(x) == 2 and all(0 <= v < 100 for v in x) for x in r["losses"]),
        "loss trace",
    )
    ev = r["evaluation"]
    train = r["train"]
    need(
        set(train) == {"forward", "adjoint"}
        and set(ev["solves"]) == set(r["decode"]["solves"]) == {"forward"},
        "directions",
    )
    for x in train.values():
        profile(x, 4 * STEPS, rescue)
    profile(r["decode"]["solves"]["forward"], 4 * 256, rescue)
    # 16 Wiki minibatches and 96 (E1) or 48 (E2) auxiliary minibatches.
    profile(ev["solves"]["forward"], 4 * (16 + (96 if wave else 48)), rescue, True)
    prefix = f"{seed}/{regime}/{arm}/"
    m = meters[prefix + "train"]
    dm = meters[prefix + "decode"]
    need(m["tokens"] == STEPS * 2048 and dm["tokens"] == 256, "token denominator")
    need(
        m["wall_s"] * 1000 / STEPS == r["train_ms_step"]
        and dm["wall_s"] * 1000 / 256 == r["decode_ms_tok"],
        "timing",
    )
    row = dict(
        seed=seed,
        regime=regime,
        arm=arm,
        status=r["status"],
        parameters=r["parameters"],
    )
    scores = ev["scores"]
    row["val"] = loss_check(scores["wiki_validation"], 128)
    for t in TIMES:
        s = str(t)
        row["nll" + s] = loss_check(
            scores["wiki_test" + ("" if t == 64 else s)], 256 if t == 64 else 64
        )
        if wave:
            for k in ("parity", "chain"):
                row[k + s] = binary(scores[k + s], t)
                row[k + "_all" + s] = sum(scores[k + s]["per_position"]) / (512 * t)
        else:
            row["osc" + s] = loss_check(scores["osc" + s], 512)
            row["osc_acc" + s] = scores["osc" + s]["accuracy"]
            need(0 <= row["osc_acc" + s] <= 1, "oscillator")
    diag = ev["learned"]
    need(len(diag) == 4, "layers")
    for z in diag:
        need(
            0.94999 <= z["a"] <= 1.05001 and z["low"] <= z["ratio"] <= z["high"],
            "coefficients",
        )
        if regime == "H":
            need(0.59999 <= z["low"] and z["high"] <= 2.50001, "high skew")
        else:
            need(
                0.11999 <= z["b"] <= 0.26001
                and 0.114 <= z["low"] <= z["high"] <= 0.274,
                "low skew",
            )
        if not wave or arm == "BlockBase":
            g = z["gamma"]
            need(
                (
                    g == 0
                    if arm in ("Base", "BlockBase")
                    else g == -2
                    if arm == "Fixed"
                    else g < 0
                    if arm == "Adaptive"
                    else g > 0
                ),
                "gamma",
            )
            need(
                0 <= z["rho"] <= z["rho_max"]
                and (
                    z["noncontracting"] > 0 and z["rho_max"] > 1
                    if rescue
                    else z["noncontracting"] == 0 and z["rho_max"] < 1
                ),
                "contraction",
            )
    row.update(
        ratio=mean(z["ratio"] for z in diag),
        gamma=mean(z["gamma"] for z in diag) if "gamma" in diag[0] else "",
        rho=mean(z["rho"] for z in diag) if "rho" in diag[0] else "",
        noncontracting=mean(z["noncontracting"] for z in diag)
        if "rho" in diag[0]
        else "",
        forward=train["forward"]["ticks"],
        adjoint=train["adjoint"]["ticks"],
        ticks=sum(x["ticks"] for x in train.values()),
        decode_ticks=r["decode"]["solves"]["forward"]["ticks"],
        eval_ticks=ev["solves"]["forward"]["ticks"],
        train_ms_step=r["train_ms_step"],
        decode_ms_tok=r["decode_ms_tok"],
        max_state=max(max(x["max_ratio"]) for x in train.values()),
        worst_exit=max(x["worst_exit"] for x in train.values()),
        max_vjp=max(r["vjp"]),
    )
    for prefix, energy in [("", m), ("decode_", dm)]:
        for key in (
            "nvml_avg_power_w",
            "energy_j_per_tok",
            "energy_tok_per_j",
            "energy_wh_run",
        ):
            row[prefix + key] = energy[key]
    return row


def solver_rows(records, meters, wave):
    from study import audit, data_for

    arms = WAVES if wave else GYROS
    expected = [
        (seed, regime, arms[(i + j) % 4])
        for i, seed in enumerate(SEEDS)
        for regime in (["wave"] if wave else ["L", "H"])
        for j in range(4)
    ]
    need(
        expected == [(r["seed"], r["regime"], r["arm"]) for r in records], "solver grid"
    )
    pins = {s: data_for(s, wave, "cpu")[1] for s in SEEDS}
    errors = {(a, r): audit(a, r) for a, r in set((a, r) for _, r, a in expected)}
    return [
        solver_row(r, meters, pins[r["seed"]], errors[r["arm"], r["regime"]])
        for r in records
    ]


def verify_logits(pair, count):
    need(
        pair["values"] == count * 64 * 256
        and is_sha(pair["standalone"])
        and pair["standalone"] == pair["routed"],
        "float32 logit hash",
    )


def parse_graph(task, tokens, h, mode):
    need(tokens[0] == 256 + TASKS.index(task) and tokens[-1] == 600, "typed query")
    s, t = tokens[1] - 260, tokens[2] - 260
    raw = [x for x in tokens[3:-1] if x >= 260]
    edges = [
        (u - 260, v - 260, w - 340) for u, v, w in zip(raw[::3], raw[1::3], raw[2::3])
    ]
    n = h + 1 if task == "S4" else 2 * h + int(task == "reach") + 1
    need(
        len(edges) == (h if task == "S4" else 2 * h + int(task == "distance"))
        and len(raw) == 3 * len(edges),
        "edges",
    )
    need({z for u, v, w in edges for z in (u, v)} == set(range(n)), "vertex set")
    need((s != 0) == (mode in ("S_relabel", "S_mixed_batch")), "relabel")
    need(
        len(tokens)
        == 4 + len(edges) * (4 if mode in ("S_interleave", "S_mixed_batch") else 3),
        "payload count",
    )
    if mode == "S_perm":
        need(edges != sorted(edges), "identity permutation")
    return s, t, n, edges


def verify_witness(task, parsed, pred, witness):
    s, t, n, edges = parsed
    need(len(witness) == 66 and all(type(w) is int for w in witness), "witness type")
    gold = oracle(task, edges, s, t, n)
    need(type(pred) is int and pred == gold, "CPU oracle")
    if task == "S4":
        cur = s
        path = []
        visited = set()
        links = {u: (v, w) for u, v, w in edges}
        while cur != t:
            need(cur not in visited and cur in links, "invalid word")
            visited.add(cur)
            cur, w = links[cur]
            path.append(w)
        need(
            len(path) == len(edges) and witness == path + [-1] * (66 - len(path)),
            "word witness",
        )
        # Undo from the asserted product to identity using inverse factors.
        p = GROUP[pred]
        for w in reversed(path):
            p = tuple(GROUP[w].index(i) for i in p)
        need(p == GROUP[0], "word inverse")
    else:
        # Verify a primal path by descent on tight incoming edges, and a
        # feasible dual potential on every edge including disconnected lanes.
        inf = 10**6
        need(witness[s] == 0 and witness[n:] == [inf] * (66 - n), "source potential")
        incoming = set()
        for u, v, w in edges:
            weight = 1 if task == "reach" else w
            need(weight > 0 and witness[v] <= witness[u] + weight, "dual inequality")
            if witness[v] == witness[u] + weight:
                incoming.add(v)
        need(
            all(
                v == s or cost == inf or (0 < cost < inf and v in incoming)
                for v, cost in enumerate(witness)
            ),
            "tight descent",
        )
        need(
            pred == (int(witness[t] < inf) if task == "reach" else witness[t]),
            "readout",
        )


def verify_pair(task, x, y, parsed1, parsed2, p, q):
    need(p != q and Counter(x) == Counter(y), "paired token histogram")
    need(parsed1[:3] == parsed2[:3], "paired endpoints")
    e1, e2 = parsed1[3], parsed2[3]
    need(
        all(Counter(a) == Counter(b) for a, b in zip(zip(*e1), zip(*e2))),
        "in/out degrees or weights",
    )
    if task != "S4":
        u, v = sorted(set(e1) - set(e2))
        need(len({u[0], u[1], v[0], v[1]}) == 4, "degenerate switch")
        need(
            set(e2) - set(e1) == {(u[0], v[1], u[2]), (v[0], u[1], v[2])},
            "targeted two-switch",
        )
        if task == "distance":
            need(p % 2 != q % 2, "distance contrast")
    else:
        need(
            {(a, b) for a, b, _ in e1} == {(a, b) for a, b, _ in e2}
            and len(set(e1) - set(e2)) == 2,
            "factor swap",
        )


def graph_cell(m, expected, rows, h, mode):
    need(all(m[k] == v for k, v in expected.items()), "regenerated fixture")
    task = m["task"]
    need(
        len(rows) == 32
        and all(
            len(m[k]) == 32 for k in ("gold", "pred", "verified", "witness", "bag")
        ),
        "cell size",
    )
    need(all(v is True for v in m["verified"]), "unverified GPU witness")
    parsed = []
    for row, pred, proof in zip(rows, m["pred"], m["witness"]):
        info = parse_graph(task, row, h, mode)
        verify_witness(task, info, pred, proof)
        parsed.append(info)
    for i in range(0, 32, 2):
        verify_pair(
            task, rows[i], rows[i + 1], parsed[i], parsed[i + 1], *m["gold"][i : i + 2]
        )
        need(m["bag"][i] == m["bag"][i + 1], "non-quotient null")
    ok = [p == g for p, g in zip(m["pred"], m["gold"])]
    return dict(
        task=task,
        correct=sum(ok),
        total=len(ok),
        both=sum(a and b for a, b in zip(ok[::2], ok[1::2])),
        pairs=16,
        verified=sum(m["verified"]),
        bag_correct=sum(p == g for p, g in zip(m["bag"], m["gold"])),
    )


def graph_rows(records, e1, meters):
    selected = best(e1)
    windows = read("windows.json")
    need([r["seed"] for r in records] == SEEDS, "E3 seed order")
    out = []
    for r in records:
        seed = r["seed"]
        ref = next(z for z in e1 if z["seed"] == seed and z["arm"] == selected)
        need(
            r["arm"] == selected and r["state_sha"] == ref["state_sha"],
            "selected model replay",
        )
        need(len(r["pure"]) == 10, "pure batches")
        for pair in r["pure"]:
            verify_logits(pair, 32)
        times = r["times"]
        for mode in ("standalone", "routed"):
            need(len(times[mode]) == 8, "latency blocks")
            for i, s in enumerate(times[mode]):
                m = meters[f"{seed}/{mode}/{i}"]
                need(
                    m["wall_s"] == s and m["tokens"] == 80 * 32 * 64, "latency pairing"
                )
        base, route = [sum(times[k]) for k in ("standalone", "routed")]
        batches = {(b["depth"], b["mode"]): b for b in r["batches"]}
        need(len(batches) == len(r["batches"]) == 16, "batch count")
        tokens = Counter()
        for h, mode, rows, order, expected in fixtures(seed, windows):
            batch = batches[h, mode]
            mixed = mode == "S_mixed_batch"
            label = "mixed" if mixed else "structured"
            tokens[label] += sum(map(len, rows)) * 36
            need(
                digest(rows) == batch["slab"]
                and batch["order"] == order
                and len(batch["cells"]) == 3,
                "GPU slab",
            )
            if mixed:
                need(
                    len(rows) == 192 and sum(row[0] == 259 for row in rows) == 96,
                    "mixed count",
                )
                verify_logits(batch["bitwise"], 96)
            else:
                need(batch["bitwise"] is None and len(rows) == 96, "non-mixed count")
            ordered = [rows[order.index(i)] for i in range(96)]
            for j, (cell, e) in enumerate(zip(batch["cells"], expected)):
                counts = graph_cell(cell, e, ordered[j * 32 : j * 32 + 32], h, mode)
                out.append(
                    dict(
                        seed=seed,
                        backbone=selected,
                        stress=mode,
                        depth=h,
                        **counts,
                        bitwise=True,
                        standalone_ms=base * 1000 / 640,
                        routed_ms=route * 1000 / 640,
                        overhead=route / base - 1,
                    )
                )
        for k, v in tokens.items():
            need(meters[f"{seed}/{k}"]["tokens"] == v, "serialized tokens")
    return out


def csv_bytes(rows):
    s = io.StringIO()
    writer = csv.DictWriter(s, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return s.getvalue().encode()


def reduce_all(stage, pre):
    tel = telemetry(stage, pre)
    meters = {m["key"]: m for m in tel["measurements"]}
    need(len(meters) == tel["intervals"], "unique labels")
    raw = read("E1.json")
    e1 = solver_rows(raw, meters, True)
    e2 = solver_rows(read("E2.json"), meters, False)
    e3 = graph_rows(read("E3.json"), raw, meters)
    verdict = decide(e1, e2, e3)
    verdict["E3"]["backbone"] = best(raw)
    outputs = {
        "E1.csv": csv_bytes(e1),
        "E2.csv": csv_bytes(e2),
        "E3.csv": csv_bytes(e3),
        "ENERGY.csv": csv_bytes(tel["measurements"]),
        "NVML_TELEMETRY.json": encode(tel) + b"\n",
    }
    return verdict, outputs
