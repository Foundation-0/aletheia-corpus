"""Adversarial checks on in-memory copies. No GPU or artifact rewriting."""

import copy
from pathlib import Path

from common import EPS, SEEDS, STEPS, need, read
from graph_fixture import fixtures
from law import decide
from replay import (
    binary,
    graph_cell,
    lifecycle,
    loss_check,
    no_asserts,
    profile,
    solver_row,
    source_ok,
    validate_meter,
    verify_logits,
)


def tests(pre, stage):
    killed = {}

    def reject(name, check):
        need(name not in killed, "duplicate mutant")
        try:
            check()
        except ValueError as e:
            killed[name] = str(e)
            return
        raise RuntimeError("survived " + name)

    def mutate(name, obj, changes, validate):
        validate(obj)
        for label, path, value in changes:
            alt = copy.deepcopy(obj)
            where = alt
            for k in path[:-1]:
                where = where[k]
            need(where[path[-1]] != value, "inert mutant " + label)
            where[path[-1]] = value
            reject(name + "/" + label, lambda: validate(alt))

    m = stage["runs"]["E1"]
    post = Path("E1.post_mib").read_text()
    start = stage["runs"]["FAULT"]["teardown_ns"]
    mutate(
        "lifecycle",
        m,
        [
            ("seal", ["prereg"], "0" * 64),
            ("device", ["device"], "CPU"),
            ("offline", ["env", "HF_HUB_OFFLINE"], "0"),
            ("weights", ["env", "WEIGHTS"], "1"),
            ("tf32", ["tf32"], True),
            ("leak", ["cleanup_bytes"], 1),
            ("launch", ["started_ns"], start),
            ("late-flush", ["flushed_ns"], m["teardown_ns"]),
            ("memory", ["peak_reserved"], 8 * 2**30),
            ("NVML-error", ["failed_intervals"], 1),
            ("meter-missing", ["intervals"], 23),
            ("unplanned-error", ["state"], "ERROR"),
        ],
        lambda x: lifecycle("E1", x, pre, post, start),
    )
    t = post.split()[0]
    for label, bad in [("board-mib", t + " 0 50"), ("guard-failure", t + " 1 2")]:
        reject("lifecycle/" + label, lambda: lifecycle("E1", m, pre, bad, start))

    meters = read("E1.power.json")["meters"]
    item = next(v for k, v in meters.items() if k.endswith("/decode"))
    key = "trace_ns_mW_bytes"
    tr = item[key]
    mutate(
        "nvml",
        item,
        [
            ("empty", [key], []),
            ("19-samples", [key], tr[:19]),
            (
                "under-250ms",
                [key],
                [[tr[0][0] + 10**7 * i, x[1], x[2]] for i, x in enumerate(tr[:23])],
            ),
            ("backwards", [key, 1, 0], tr[0][0] - 1),
            ("zero-power", [key, 2, 1], 0),
            ("fabricated-power", [key, 3, 1], tr[3][1] + 100),
            ("memory", [key, 4, 2], 8 * 2**30),
            ("tokens", ["tokens"], 1),
            ("samples", ["samples"], 17),
            ("avg-power", ["nvml_avg_power_w"], 0),
            ("efficiency", ["energy_tok_per_j"], 0),
            ("J-per-token", ["energy_j_per_tok"], 0),
            ("Wh", ["energy_wh_run"], 0),
            ("wall", ["wall_s"], 0.1),
        ],
        lambda x: validate_meter(x, 256),
    )
    e1 = read("E1.json")
    r = e1[0]
    p = r["train"]["forward"]
    mutate(
        "solve",
        p,
        [
            ("ticks", ["ticks"], p["ticks"] - 1),
            ("exits", ["solves"], 1),
            ("censored", ["hist"], {"65": 4 * STEPS}),
            ("norm", ["max_ratio", 0], 4),
            ("profile", ["max_ratio"], []),
            ("negative-residual", ["max_residual", 0], -0.1),
            ("early-exit", ["worst_exit"], EPS),
            ("hidden-correction", ["rescued"], 1),
        ],
        lambda x: profile(x, 4 * STEPS),
    )
    mutate(
        "arm",
        r,
        [
            ("extra-parameters", ["parameters"], r["parameters"] + 1),
            ("mismatched-data", ["data_sha"], "0" * 64),
            ("gradient", ["vjp", 0], 0.01),
            ("empty-training", ["losses"], []),
            ("nan-loss", ["losses", 0, 0], float("nan")),
            ("wrong-step-time", ["train_ms_step"], 0),
            ("wrong-decode-time", ["decode_ms_tok"], 0),
            ("skew", ["evaluation", "learned", 0, "b"], 1),
            ("wrong-sign", ["evaluation", "learned", 0, "gamma"], 2),
            ("unstable", ["evaluation", "learned", 0, "rho_max"], 1.2),
        ],
        lambda x: solver_row(x, meters, r["data_sha"], r["vjp"]),
    )
    scores = r["evaluation"]["scores"]
    mutate(
        "nll",
        scores["wiki_test128"],
        [
            ("fabricated-mean", ["nll"], 0.5),
            ("window-count", ["windows"], []),
            ("wrong-window", ["windows", 0], -1),
        ],
        lambda x: loss_check(x, 64),
    )
    mutate(
        "parity",
        scores["parity256"],
        [
            ("terminal", ["terminal"], -1),
            ("count", ["total"], 1),
            ("positions", ["per_position"], []),
        ],
        lambda x: binary(x, 256),
    )

    gyro = read("E2.json")
    gmeters = read("E2.power.json")["meters"]
    high = next(v for v in gyro if v["arm"] == "Adaptive" and v["regime"] == "H")
    wrong = next(v for v in gyro if v["arm"] == "WrongSign" and v["regime"] == "H")
    mutate(
        "adaptive",
        high,
        [
            ("positive-gamma", ["evaluation", "learned", 0, "gamma"], 0.5),
            ("low-out-of-range", ["evaluation", "learned", 0, "low"], 0.1),
            ("high-out-of-range", ["evaluation", "learned", 1, "high"], 2.6),
            ("noncontracting", ["evaluation", "learned", 2, "noncontracting"], 0.75),
            ("oscillator-nll", ["evaluation", "scores", "osc256", "nll"], -1),
        ],
        lambda x: solver_row(x, gmeters, high["data_sha"], high["vjp"]),
    )
    mutate(
        "rejected-control",
        wrong,
        [
            ("wrong-credit", ["status"], "CONVERGED"),
            ("hidden-rescue", ["train", "forward", "rescued"], 0),
            ("hidden-instability", ["evaluation", "learned", 0, "noncontracting"], 0.0),
            ("false-convergence", ["train", "adjoint", "max_residual", 0], 0.0),
        ],
        lambda x: solver_row(x, gmeters, wrong["data_sha"], wrong["vjp"]),
    )
    e3 = read("E3.json")[0]
    mixes = [x for x in e3["batches"] if x["mode"] == "S_mixed_batch"]
    mutate(
        "text",
        mixes[0]["bitwise"],
        [("bit-flip", ["routed"], "1" * 64), ("truncated", ["values"], 1)],
        lambda x: verify_logits(x, 96),
    )
    cases = next(
        x for x in fixtures(SEEDS[0], read("windows.json")) if x[1] == "S_mixed_batch"
    )
    h, mode, rows, order, meta = cases
    ordered = [rows[order.index(i)] for i in range(96)]
    for j, task in enumerate(("reach", "distance", "S4")):
        cell = mixes[0]["cells"][j]
        cases = ordered[j * 32 : j * 32 + 32]
        mutate(
            "graph-" + task,
            cell,
            [
                ("answer", ["pred", 0], -1),
                ("reference", ["gold", 1], -1),
                ("witness", ["witness", 0, 0], -2),
                ("flag", ["verified", 2], False),
                ("histogram-null", ["bag", 0], -1),
                ("fixture", ["fixture"], "x"),
            ],
            lambda x: graph_cell(x, meta[j], cases, h, mode),
        )

    edits = [
        ("guard.sh", "--min-mem-gib 10", "--min-mem-gib 1"),
        ("guard.sh", "--require-gpu-idle", ""),
        ("guard.sh", "--timeout-seconds 900", "--timeout-seconds 9000"),
        ("nvml_meter.py", "release_exception(exc)", "pass"),
        ("nvml_meter.py", "torch.cuda.empty_cache()", "pass"),
        ("common.py", "len(trace) >= 20", "len(trace) >= 1"),
        ("equilibrium.py", "return -b * u", "return b * u"),
        ("equilibrium.py", "d *= 2", "d += 1"),
        ("equilibrium.py", "x = u - x", "x = u + x"),
        ("equilibrium.py", "v = drag * v", "v = v"),
        ("equilibrium.py", "-grad.real", "grad.real"),
        ("study.py", "x.cumsum(1) % 2", "x"),
        ("graph_fixture.py", "r.shuffle(perm)", "perm.reverse()"),
        (
            "exp3_presync_mixed_graph.py",
            "all(h[0] == 259 for h in headers)",
            "bool((slab[:,0]==259).all())",
        ),
        ("exp3_presync_mixed_graph.py", "torch.where(ok, a, -1)", "a"),
        ("law.py", "latency < 0.05", "latency < 0.15"),
        ("law.py", "drift <= 0.005", "drift <= 0.05"),
        ("law.py", "<= -0.02", "<= -0.002"),
    ]
    for i, (name, old, new) in enumerate(edits):
        original = Path(name).read_text()
        need(old in original, old)
        source_ok(name, original.encode(), pre["files"][name])
        mutant = original.replace(old, new, 1).encode()
        if name.endswith(".py"):
            compile(mutant, name, "exec")
        reject(
            "source/" + str(i) + "/" + name,
            lambda: source_ok(name, mutant, pre["files"][name]),
        )
    reject("source/optimization-bypass", lambda: no_asserts("assert" + " False"))
    need(len(killed) >= 40, "mutation count")
    return killed


def boundaries():
    """Independent gate fixtures at both sides of the registered inequalities."""
    a = [
        dict(
            seed=s,
            arm=arm,
            ticks=100,
            train_ms_step=100,
            **{
                k + str(t): v
                for t in (64, 128, 256)
                for k, v in [
                    ("nll", 2.2 if arm == "BlockBase" else 2.0),
                    ("parity", 0.5),
                    ("chain", 0.5),
                ]
            },
        )
        for s in SEEDS
        for arm in ("BlockBase", "DilatedDiff", "DilatedInertial", "DilatedUnderdamped")
    ]
    b = [
        dict(
            seed=s,
            arm=arm,
            regime=reg,
            ticks=100,
            train_ms_step=100 if arm == "Base" else (101 if reg == "L" else 79),
            energy_tok_per_j=100 if arm == "Base" else 121,
            **{p + str(t): 1.0 for p in ("nll", "osc") for t in (64, 128, 256)},
        )
        for s in SEEDS
        for reg in ("L", "H")
        for arm in ("Base", "Adaptive")
    ]
    c = [
        dict(
            seed=s,
            overhead=0.049,
            correct=32,
            bag_correct=16,
            both=16,
            verified=32,
            bitwise=True,
        )
        for s in SEEDS
        for _ in range(48)
    ]
    v = decide(a, b, c)
    need(
        v["E1"]["operator"] == "PASS"
        and v["E1"]["inertia"] == "FALSIFIED"
        and v["E2"]["verdict"] == v["E3"]["verdict"] == "PASS",
        "positive gates",
    )
    for key, new in [
        ("ticks", 84),
        ("train_ms_step", 84),
        ("nll", 1.979),
        ("parity", 0.551),
    ]:
        alt = copy.deepcopy(a)
        for i in (2, 6, 10):
            for field in (
                [key]
                if key in ("ticks", "train_ms_step")
                else [key + "128", key + "256"]
            ):
                alt[i][field] = new
        need(decide(alt, b, c)["E1"]["inertia"] == "PASS", "pass " + key)
        alt[10] = a[10]
        need(decide(alt, b, c)["E1"]["inertia"] != "PASS", "partial " + key)
    for i, k, new in [
        (-1, "train_ms_step", 81),
        (-1, "energy_tok_per_j", 119),
        (-1, "osc256", 1.006),
        (-1, "nll64", 1.006),
        (-3, "train_ms_step", 103),
    ]:
        alt = copy.deepcopy(b)
        alt[i][k] = new
        need(decide(a, alt, c)["E2"]["verdict"] == "FALSIFIED", "adaptive " + k)
    for k, new in [
        ("overhead", 0.05),
        ("correct", 31),
        ("bag_correct", 17),
        ("both", 15),
        ("verified", 31),
        ("bitwise", False),
    ]:
        alt = copy.deepcopy(c)
        alt[-48][k] = new
        need(decide(a, b, alt)["E3"]["verdict"] != "PASS", "graph " + k)
