"""CPU independent recomputation of typed and pure-text gates."""

from collections import Counter
import math, re
from audit import same, csvcheck, decision, checksum
from protocol import need, LF, HOME
from router import HoloGraphRouter
from fixtures import TASKS, MODES, DEPTHS, corpus, fuzz
from certificates import unpack, contrast, oracle


def check_logits(row):
    shape = row["shape"]
    need(
        len(shape) == 3
        and shape[-1] == 128000
        and all(type(k) == int and k > 0 for k in shape),
        "vocabulary",
    )
    need(
        row["elements"] == math.prod(shape) and row["finite"] is True, "logit coverage"
    )
    need(
        row["mismatch"] == 0 and checksum(row["base"]) and row["base"] == row["routed"],
        "bit identity",
    )
    return row["elements"]


def fuzzrow(row, fixture):
    kind, raw, expected = fixture
    need(
        row["kind"] == kind and row["raw"] == raw.hex() and row["typed"] is expected,
        "dispatch",
    )
    result = HoloGraphRouter(lambda source, inputs: source[0])(raw)
    if expected:
        need(
            "logits" not in row and result == row["witness"],
            "replayed fuzz certificate",
        )
        oracle(raw, result)
        return 0
    need(result == raw and "witness" not in row, "fallback unchanged")
    return check_logits(row["logits"])


def fuzzsuite(rows):
    cases = list(fuzz())
    need(
        len(rows) == len(cases) == len(set(v for _, v, _ in cases)) == 512, "fuzz size"
    )
    need(
        len(set(k for k, _, _ in cases)) == 16
        and set(Counter(k for k, _, _ in cases).values()) == {32},
        "families",
    )
    covered = sum(fuzzrow(row, case) for row, case in zip(rows, cases))
    return dict(
        n=512,
        fallback=sum(not typed for _, _, typed in cases),
        elements=covered,
        mismatch=0,
        wrong_dispatch=0,
    )


def prediction(b, task):
    x = b["text"].strip()
    if task in ["reach", "cycle"]:
        valid = x in ["0", "1"]
    if task == "distance":
        valid = x == "-1" or (x.isascii() and x.isdigit() and str(int(x)) == x)
    if task == "S4":
        valid = len(x) == 4 and set(x) == set("1234")
    need(b["pred"] == (x if valid else None), "base parser")
    return b["pred"]


def graphrow(r, case):
    task, h, j, mode, k, raw = case
    need(
        (r["task"], r["depth"], r["pair"], r["mode"], r["side"], r["raw"].encode())
        == case,
        "fixture pin",
    )
    proof = r["witness"]
    gold = oracle(raw, proof)
    replay = HoloGraphRouter(lambda *_: None)(raw)
    same(replay, proof)
    if task == "S4":
        need(len(proof["products"]) == h + 1, "composition depth")
    elif task == "cycle":
        if gold == "1":
            need(len(proof["cycle"]) == h + 1, "cycle depth")
    elif "path" in proof:
        need(len(proof["path"]) == h + 1, "traversal depth")
    return gold, prediction(r["base"], task), proof["answer"]


def graphs(rows, csv):
    cases = corpus()
    need(
        len(cases) == len(rows) == 1120
        and len(csv) == 20
        and len(set(v[-1] for v in cases)) == 1120,
        "corpus",
    )
    gold = {}
    predictions = {}
    allscores = Counter()
    for row, case in zip(rows, cases):
        task, h, j, mode, k, _ = case
        val, bpred, pred = graphrow(row, case)
        need(gold.setdefault((task, h, j, k), val) == val, "serialization label")
        predictions[task, h, j, mode, k] = (bpred, pred)
    for i in range(0, len(rows), 2):
        contrast(rows[i], rows[i + 1])
    need(len(gold) == 280 and len(predictions) == 1120, "unique keys")
    for task in TASKS:
        for h in DEPTHS:
            count = Counter(
                n=56,
                invalid=0,
                base_ok=0,
                router_ok=0,
                base_contrasts=0,
                router_contrasts=0,
                base_flips=0,
                router_flips=0,
            )
            for j in range(7):
                answers = [gold[task, h, j, k] for k in [0, 1]]
                for mode in MODES:
                    pair = [predictions[task, h, j, mode, k] for k in [0, 1]]
                    for idx, arm in enumerate(["base", "router"]):
                        current = [p[idx] for p in pair]
                        count[arm + "_ok"] += sum(
                            v == w for v, w in zip(current, answers)
                        )
                        count[arm + "_contrasts"] += int(current == answers)
                        count[arm + "_flips"] += sum(
                            v != predictions[task, h, j, "canonical", k][idx]
                            for k, v in enumerate(current)
                        )
                        if not idx:
                            count["invalid"] += current.count(None)
            csvcheck(csv.pop(0), dict(task=task, depth=h, **count))
            allscores.update(count)
    return dict(allscores)


def modelinfo(model, p):
    need(
        model["params"] == 1728801536
        and model["tensors"] == 286
        and model["tied"] is True,
        "model coverage",
    )
    need(
        model["snapshot"] == LF.name
        and model["sha"]
        == p["sources"][str((LF / "model.safetensors").relative_to(HOME))]
        and model["dtype"] == "bfloat16"
        and model["attention"] == "sdpa",
        "model identity",
    )
    f = model["rope"]
    need(
        len(f) == 64
        and f[32:] == [0] * 32
        and all(
            math.isclose(v, 1e6 ** (-j / 64), rel_tol=3e-7)
            for j, v in enumerate(f[:32])
        ),
        "RoPE",
    )


def third(data, p, meters, csv):
    modelinfo(data["model"], p)
    need(set(data["text"]) == {"wiki", "python"}, "pure corpora")
    ordered = sorted(meters, key=lambda k: meters[k]["start"][0])
    expected = []
    total = 0
    times = {}
    for dataset in ["wiki", "python"]:
        total += sum(map(check_logits, data["text"][dataset]))
        for j in range(16):
            for name in ("base", "routed") if j % 2 == 0 else ("routed", "base"):
                key = f"{dataset}/{j}/{name}"
                expected.append(key)
                need(meters[key]["units"] == 48, "equal calls")
        times[dataset] = [
            math.fsum(meters[f"{dataset}/{j}/{name}"]["s"] for j in range(16))
            for name in ["base", "routed"]
        ]
    need(ordered == expected + ["structured/base", "structured/routed"], "paired order")
    overhead = (times["wiki"][1] + times["python"][1]) / (
        times["wiki"][0] + times["python"][0]
    ) - 1
    text = dict(
        elements=total,
        mismatch=0,
        times=times,
        overhead=overhead,
        stretch=overhead < 0.01,
    )
    fz = fuzzsuite(data["fuzz"])
    structured = graphs(data["rows"], csv)
    for name in ["base", "routed"]:
        m = meters["structured/" + name]
        n = 1120 * m["reps"]
        structured[name + "_ms"] = m["s"] * 1000 / n
        structured[name + "_J"] = m["j"] / n
        structured[name + "_qWh"] = n * 3600 / m["j"]
    s = structured
    s["lift"] = s["router_ok"] / 1120 - s["base_ok"] / 1120
    s["energy_ratio"] = s["routed_qWh"] / s["base_qWh"]
    b = decision(
        s["router_ok"] == 1120
        and s["router_flips"] == 0
        and s["router_contrasts"] == 560
        and s["lift"] >= 0.30
        and s["energy_ratio"] >= 20
    )
    return dict(
        text=text,
        structured=s,
        fuzz=fz,
        gate3a="PASS" if overhead < 0.02 else "PARTIAL",
        gate3b=b,
        gate3c=decision(fz["n"] == 512 and fz["wrong_dispatch"] == fz["mismatch"] == 0),
    )
