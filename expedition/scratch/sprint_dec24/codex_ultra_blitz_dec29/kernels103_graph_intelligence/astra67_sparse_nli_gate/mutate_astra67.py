"""Memory-only fault injection. Exercise the same validators as verify_astra67, without editing evidence."""

import sys, os, json, copy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cpu67 import offline

offline()
from audit67 import *
from telemetry67 import match_query, one_meter, frame
from diagnostics67 import read_csv


def inject(name, check, source, edits):
    check(source)
    for desc, keys, value in edits:
        mutant = copy.deepcopy(source)
        parent = mutant
        for keyname in keys[:-1]:
            parent = parent[keyname]
        parent[keys[-1]] = value
        need(mutant != source, "vacuous mutation " + desc)
        outcome = name + " / " + desc
        try:
            check(mutant)
        except ValueError as err:
            yield (outcome, "kill", str(err))
        except Exception as err:
            yield (outcome, "crash", str(err))
        else:
            yield (outcome, "survive", "")


def faults():
    seed = SEEDS[0]
    k = str(seed)
    bad = "0" * 64
    rows = pairs(seed, 2)
    yield from inject(
        "design",
        crossing,
        rows,
        [
            ("length balance", [0, "length"], 8192),
            ("group index", [0, "group"], 8),
            ("class order", [1, "cls"], 6),
            ("live contrast", [0, "live"], 1),
            ("prior key", [1, "prior", 0], "Other"),
            ("correction conflict", [3, "prior", 2], rows[3]["gold"][2]),
            ("revocation object", [5, "prior", 2], "Other"),
            ("triple pairing", [1, "gold", 2], "Other"),
            ("frame pairing", [1, "text"], "Other."),
        ],
    )
    tape = restore(tape_name(seed, 2))
    text = rows[0]["text"]
    yield from inject(
        "score",
        lambda x: schema(x, text),
        tape[text],
        [
            ("zero tokens", [0], 0),
            ("clause cap", [0], 257),
            ("invented subject", [1, 0], "Another"),
            ("invented object", [1, 2], "Another"),
            ("missing relation", [1, 1], []),
            ("out of schema", [1, 1, 0], 3),
            ("negative priority", [1, 3], -1),
            ("NaN", [2, "cal", 0, 0], math.nan),
            ("infinite", [2, "fusion", 2, 2], math.inf),
            ("missing state", [2, "zero"], []),
            ("off dimension", [2, "fusion", 1], [0, 1, 2]),
            ("probe flag leak", [2, "probe", 1, 0], 1000),
            ("no ledger flag leak", [2, "zero", 2, 2], 1000),
        ],
    )
    from calls67 import reconstruct, validate_call
    from register67 import plan

    plan_ref = plan()
    yield from inject(
        "protocol",
        lambda x: same(x, plan_ref, "preregistration drift"),
        plan_ref,
        [
            ("answer token", ["ids", 0, 0], 1),
            ("probe fit", ["fit"], "fit on validation"),
            ("T3 seed", ["audit", "fixtures", "T3_24043", "seed"], 24043),
            ("T3 syntax", ["audit", "T3_templates", 2, 0], "Seen."),
            ("pointer overlap", ["audit", "overlap", "pointer"], 1),
            ("OOD overlap", ["audit", "overlap", "OOD-58"], 1),
            ("name bank", ["audit", "entities"], bad),
            ("neutral prose", ["audit", "prose"], bad),
            ("priority", ["precedence", 0], "Z2"),
            *[(axis + " edit", ["prompts", axis], "Only say yes.") for axis in AXES],
        ],
    )
    tr = restore(tape_name(seed, 0))
    req = reconstruct(list(tr), list(tr.values()))
    call = read("NLI_CALLS.json")[0]
    yield from inject(
        "routing",
        lambda x: validate_call(x, req),
        call,
        [(name, [name], bad if type(val) == str else 0) for name, val in call.items()],
    )
    dec = tape[text]
    yield from inject(
        "odds",
        lambda x: schema(x, text),
        dec,
        [
            ("margin", [2, "ptr", 4], 3212836864),
            ("query substitution", [2, "ptr", 2], 0),
            ("wrong alias set", [2, "answer", 1], dec[2]["answer"][1][:10]),
            ("omitted axis", [2, "answer"], dec[2]["answer"][:-1]),
            *[(name, [2, "answer", axis, 0], 1000.0) for axis, name in enumerate(AXES)],
        ],
    )
    f = fillers(2)[0]
    yield from inject(
        "filler",
        lambda x: schema(x, f),
        tape[f],
        [
            ("spurious prompts", [2, "answer"], dec[2]["answer"]),
            ("forced write", [2, "zero", 0, 0], 100.0),
        ],
    )
    lock = read("LOCK.json")
    val = read("VALIDATION.json")[k]
    state = [lock["parameters"][k], lock["entries"][k]]

    def check(x):
        check_lock(x[0], seed, x[1], val)

    edits = [
        ("training", [0, "training"], bad),
        ("order", [0, "order"], bad),
        ("steps", [0, "steps"], 383),
        ("batch", [0, "batch"], 63),
        ("distinct clauses", [0, "unique"], 1567),
    ]
    edits += [
        ("pointer " + q, [0, "pointer", q], v)
        for q, v in [
            ("operands", 383),
            ("identical", 383),
            ("replay", bad),
            ("reference", bad),
            ("sha256", ""),
        ]
    ]
    edits += [("budget " + h, [0, "models", h, "parameters"], 7) for h in HEADS]
    edits += [("fit " + h, [0, "models", h, "final"], bad) for h in HEADS]
    edits += [
        ("gradient", [0, "models", "cal", "max_grad"], 1.0),
        ("missing observations", [0, "training_tape"], bad),
    ]
    edits += [("cut seal " + a, [1, a, "cut_sha"], bad) for a in ARMS]
    edits += [("cut substitution " + a, [1, a, "cut"], [1.7, 9.3]) for a in ARMS[1:-1]]
    edits += [
        ("guard weights", [1, ARMS[3], "model_sha"], bad),
        (
            "forged feasibility",
            [1, ARMS[2], "feasible"],
            not state[1][ARMS[2]]["feasible"],
        ),
        ("probe cut", [1, "0a", "cut"], [5, 0]),
    ]
    yield from inject("lock", check, state, edits)
    data = read("CAUSALITY.json")[key(seed, 2)]
    controls = restore("controls_T1_24017.json.gz")
    yield from inject(
        "causality",
        lambda obj: control_check(seed, 2, tape, *obj),
        [controls, data],
        [
            ("future shift", [0, "prefix", 1, 0, 0], 2),
            ("common prefix", [0, "prefix", 0, 1, 1, 0], "Other"),
            ("alias provenance", [0, "changes", 1, 1, 2], "Other"),
            ("flag dependence", [0, "changes", 1, 2, "zero", 2, 0], 1000),
            ("missing rename", [0, "changes"], controls["changes"][:-1]),
        ]
        + [(name, [1, name], False) for name in sorted(data)],
    )
    v = read("STAGE1_VERDICT.json")
    edits = [
        ("early escalation", ["stage2"], ["Z0"]),
        ("forced pass", ["verdict"], "SHORT_GATE_PASS"),
        ("forged qualifier", ["qualifying"], ["Z1"]),
        (
            "single battery",
            ["batteries"],
            {n: r for n, r in v["batteries"].items() if n.startswith("T1")},
        ),
    ]
    node = ["batteries", key(seed, 2), "arms", "Z1"]
    d = v["batteries"][key(seed, 2)]["arms"]["Z1"]
    edits += [("G" + str(i + 1), node + ["G", i], not b) for i, b in enumerate(d["G"])]
    edits += [
        ("inconsistent hops", node + ["hops", 2], 19),
        ("forged total", node + ["correct"], 72),
    ]
    yield from inject("verdict", verdict_ok, v, edits)
    # Exercise positive branch precedence, both-model rule and hop/ceiling constraints.
    synthetic = copy.deepcopy(v)
    for rec in synthetic["batteries"].values():
        for arm in ("Z0", "Z1", "Z1_ObjGuard"):
            rec["arms"][arm].update(
                validation=True,
                counts=[130, 11, 8, 62, 62, 7] + [0] * 8,
                hops=[18] * 4,
                correct=72,
                G=[True] * 6,
            )
    synthetic.update(
        qualifying=["Z1_ObjGuard", "Z1", "Z0"],
        stage2=["Z1_ObjGuard", "Z0"],
        verdict="SHORT_GATE_PASS",
    )
    yield from inject(
        "conditional",
        verdict_ok,
        synthetic,
        [
            ("drop baseline", ["stage2"], ["Z1_ObjGuard"]),
            ("wrong priority", ["stage2"], ["Z1", "Z0"]),
            ("extra run", ["stage2"], synthetic["qualifying"]),
            ("invalid validation", node + ["validation"], False),
            ("extra hop", node + ["hops"], [18, 18, 18, 6, 0]),
        ],
    )

    yield from inject(
        "gate boundary",
        lambda x: need(all(gates(x, [18] * 4, 71, 72, True)), "G1-G4 threshold"),
        [130, 11, 8, 62, 62, 7],
        [(str(k), [k], value) for k, value in enumerate((129, 12, 9, 61, 61, 8))],
    )

    def g5positive(obj):
        hops, base, ceiling = obj
        need(
            gates([130, 11, 8, 62, 62, 7], hops, base, ceiling, True)[4],
            "retrieval constraint",
        )

    yield from inject(
        "G5",
        g5positive,
        [[12] * 4, 47, 60],
        [
            ("tie with baseline", [1], 48),
            ("below ceiling fraction", [2], 61),
            ("no two hop hit", [0], [16, 0, 16, 16]),
            ("no three hop hit", [0], [16, 16, 0, 16]),
            ("no four hop hit", [0], [16, 16, 16, 0]),
        ],
    )
    # Independently reconstruct validation on actual logits, then corrupt specific optimality claims.
    tv = restore(tape_name(seed, 1))
    vr = pairs(seed, 1)
    reference = independent_sweep(vr, values(vr, tv, "probe"))
    yield from inject(
        "validation",
        lambda x: same(x, reference, "independent grid"),
        val["heads"]["probe"],
        [
            ("activity count", ["grid", 0], 0),
            ("feasible cells", ["feasible"], -1),
            ("optimum", ["optimal"], 0),
            ("false deficit", ["deficit"], 1),
            ("conservative", ["points", "conservative", "cut"], [9999.0, 0.0]),
            ("min L1", ["points", "original", "cut"], [0.1, 0.1]),
            ("argmax labels", ["points", "argmax", "labels"], -1),
        ],
    )
    # Corrupt a stored slot trace. Compare with the independent dictionary transaction replay.
    case = cases(seed, 2)[0]
    _, seqs = contexts(seed, 2, tape)
    event = restore("paths_T1_24017_Z1.json.gz")[0]
    expected = path(case, seqs[0], tape, 2, state[1]["Z1"]["cut"])
    yield from inject(
        "retrieval",
        lambda x: same(x, expected, "event trace"),
        event,
        [
            ("answer", ["answer"], "Other"),
            ("slot image", ["ledger"], bad),
            ("hit", ["hit"], 1 - expected["hit"]),
            ("first break", ["first"], 99),
            ("query parser", ["query_ok"], not expected["query_ok"]),
            ("prior flag", ["events", 0, 1], 8),
            ("raw action", ["events", 0, 2], 8),
            ("key mask", ["events", 0, 3], 8),
            ("object guard", ["events", 0, 4], 8),
            ("slot id", ["events", 0, 5], 99),
        ],
    )
    source = (ROOT / "models67.py").read_text()
    patterns = [
        ("unconditional NLI", "if op[2]]", "if True]"),
        ("no final norm", "enc.net.norm(", "fake_norm("),
        ("mismatched answer head", "enc.answer_ids).float()", "enc.other_ids).float()"),
        ("decoding", "enc.layers(cuda(buf))", "enc.generate(cuda(buf))"),
        ("dictionary", "def nli(enc, ss, vals):", "def nli(enc, ss, vals, names):"),
        (
            "labels",
            "def infer(enc, ptr, nets, ss, arm=None):",
            "def infer(enc, ptr, nets, ss, arm=None, gold=None):",
        ),
        ("cut off layers", "enc.layers(cuda(buf))", "enc.layers(cuda(buf),22)"),
        ("pointer bypass", "op = unpack(v)", "op = true_operand(v)"),
        ("optimizer clip", "net.parameters(), 1.0", "net.parameters(), 2.0"),
        ("wd", "weight_decay=0.01", "weight_decay=0.1"),
    ]
    yield from inject(
        "source",
        lambda x: source_contract(x[0]),
        [source],
        [(tag, [0], source.replace(a, b)) for tag, a, b in patterns],
    )
    q = read_csv("QUERIES")
    t = read("TIMINGS.json")[0]
    ref = next(
        r
        for r in q
        if (r["arm"], r["seed"], r["case"], r["split"])
        == (t["arm"], str(t["seed"]), str(t["ci"]), t["split"])
    )
    yield from inject(
        "timings",
        lambda row: match_query(row, ref),
        t,
        [
            (n, [n], value)
            for n, value in [
                ("replay", bad),
                ("correct", 1 - t["correct"]),
                ("length", 50),
                ("condition", "wrong"),
                ("hop", 0),
                ("clauses", 0),
                ("peak", 0),
                ("reserved", 0),
            ]
        ],
    )
    w = read("GPU_TEARDOWN.json")
    yield from inject(
        "hardware",
        cleanup,
        w,
        [
            (n, [n], value)
            for n, value in [
                ("guard", False),
                ("offline", False),
                ("frozen", False),
                ("success", False),
                ("device", "CPU"),
                ("allocated_bytes", 1),
                ("reserved_bytes", 1),
                ("initial_bytes", 1),
                ("post_mib", 50),
                ("exit_code", 1),
                ("WEIGHTS", 1),
                ("post_ns", 1),
            ]
        ],
    )
    yield from inject(
        "time",
        lambda x: check_chronology(*x),
        [read("PREREGISTRATION.json"), lock, read("TEST_OPEN.json"), w],
        [
            ("late registration", [0, "registered_ns"], w["end_ns"]),
            ("early opening", [2, "opened_ns"], w["start_ns"]),
            ("changed validation", [1, "validation"], bad),
            ("encoder drift", [3, "encoder_close"], bad),
            ("missing battery", [2, "batteries"], ["T1"]),
            ("forged seal", [2, "lock"], bad),
        ],
    )
    board = restore("NVML.json.gz")
    trace = board["trace"]
    times = frame(trace)
    meter = board["meters"][t["tag"]]
    yield from inject(
        "power",
        lambda x: one_meter(x, t["length"], trace, times),
        meter,
        [
            (key, [key], -1)
            for key in (
                "tokens",
                "samples",
                "seconds",
                "joules",
                "nvml_avg_power_w",
                "energy_wh_run",
                "energy_tok_per_j",
                "energy_j_per_tok",
            )
        ]
        + [("boundary power", ["intervals", 0, 0, 1], 0)],
    )


def main():
    cases = list(faults())
    bad = [a for a in cases if a[1] != "kill"]
    need(
        len(cases) == len(set(a for a, b, c in cases)) >= 60 and not bad,
        "mutation failures " + str(bad),
    )
    print(
        json.dumps(
            dict(
                total=len(cases),
                killed=len(cases),
                crashes=0,
                survivors=0,
                tests={a: c for a, b, c in cases},
            ),
            sort_keys=True,
            allow_nan=False,
        )
    )


if __name__ == "__main__":
    main()
