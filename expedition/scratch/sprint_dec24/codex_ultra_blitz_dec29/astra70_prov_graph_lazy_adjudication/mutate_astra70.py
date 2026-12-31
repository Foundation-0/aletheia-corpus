"""Mutate real observations in RAM. Require the same checker to accept the
unmodified observation before each family, and explicit ValueError on mutation.
"""

import os, sys, copy

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_astra70 import *


def main():
    checks = []

    def family(name, real, verify):
        verify(real)

        def trial(tag, path, value):
            edited = copy.deepcopy(real)
            at = edited
            for k in path[:-1]:
                at = at[k]
            old = at[path[-1]]
            at[path[-1]] = value
            need(old != value and edited != real, "vacuous edit " + tag)
            why = ""
            try:
                verify(edited)
            except ValueError as e:
                why = str(e).splitlines()[0][:88]
            checks.append(
                dict(
                    id=name + "/" + tag,
                    changed=True,
                    field=".".join(map(str, path)),
                    before=pin(old),
                    after=pin(value),
                    killed=bool(why),
                    reason=why,
                )
            )

        return trial

    outputs = restore("OUTPUTS.json.gz")
    by_key = {v["key"]: v for v in outputs}
    chosen = {}
    for f in contexts():
        c = f[0]
        if c["test"] in chosen:
            continue
        r = Reference(*f)
        a = by_key[r.key]
        if r.ok and c["h"] >= 2 and all(v["trace"] for v in a["arms"].values()):
            chosen[c["test"]] = r, a
        if len(chosen) == 5:
            break
    same(len(chosen), 5, "mutation strata")
    for suite, (ref, a) in chosen.items():
        trial = family(suite + "/ingest", a, ref.preflight)
        trial("wrong-case", ["key"], a["key"] + "x")
        trial("wrong-entity", ["query", 0], "Q")
        trial("bpe", ["bpe"], "0" * 64)
        trial("drop-edge", ["edges"], a["edges"] - 1)
        trial("edge-digest", ["graph"], "0" * 64)
        trial("size-underreport", ["graph_bytes"], a["graph_bytes"] - 1)
        trial("suffix-drift", ["prefix", 3], "1" * 64)
        trial("cut-moved", ["prefix", 0], a["prefix"][0] + 1)
        trial(
            "missing-flat", ["arms"], {k: v for k, v in a["arms"].items() if k != FLAT}
        )
        trial("invalid-index-time", ["bm25_index_ns"], -1)

    def attacks(label, r, arm, obs):
        trial = family(label, obs, lambda x: r.review(arm, x))
        s = obs["trace"][0]

        def step(name, path, v):
            trial(name, ["trace", 0] + path, v)

        step("wrong-key", ["x"], "999")
        step("path-rewrite", ["rs", 0], (s["rs"][0] + 1) % 3)
        step("prompt-substitution", ["input_sha"], "f" * 64)
        step("context-trim", ["body"], s["body"] + 1)
        step("token-trim", ["tokens"], s["tokens"] - 1)
        step("evidence-injection", ["offsets"], s["offsets"] + [1234])
        step("answer-injection", ["options", 0], "XYZ")
        step("tied-logit-change", ["logits", 0], s["logits"][0] + 0.125)
        step("probability-change", ["logp", 0], s["logp"][0] - 0.25)
        step("bad-partition", ["logZ"], s["logZ"] + 0.125)
        step("negative-lookup", ["lookup_ns"], -1)
        step("wrong-choice", ["choice"], "XYZ")
        trial("wrong-answer", ["answer"], "XYZ")
        trial("fast-clock", ["ns"], 0)
        trial("premature-stop", ["trace"], [])
        trial("extra-forward", ["trace"], obs["trace"] + [s])
        if len(s["options"]) > 1:
            # Keep logits and log probabilities internally consistent but reverse the decision.
            t = copy.deepcopy(s)
            pick = t["options"].index(t["choice"])
            j = (pick + 1) % len(t["options"])
            for col in ["logits", "logp"]:
                t[col][j], t[col][pick] = t[col][pick], t[col][j]
            trial("consistent-score-swap", ["trace", 0], t)

    for suite, arms in [
        (OOD, ["P1", "P2", SLIDE]),
        ("T2", [FLAT, NULL]),
        (DOC, [PREV, CLAUSE, "diagnostic"]),
    ]:
        ref, a = chosen[suite]
        for arm in arms:
            attacks(
                suite + "/" + arm,
                ref,
                arm,
                a["diagnostic"] if arm == "diagnostic" else a["arms"][arm],
            )
    # Hit the decisive last step where opposite preceding frames compete.
    ref, a = chosen[DOC]
    run = a["arms"][PREV]
    if len(run["trace"]) > 1:
        f = family("late-context", run, lambda r: ref.review(PREV, r))
        f("suffix-swapped", ["trace", -1, "input_sha"], "a" * 64)
        f("insert-future", ["trace", -1, "offsets"], [ref.n + 1])
    tear = load(ROOT / "GPU_TEARDOWN.json")
    trial = family("guard", tear, check_teardown)
    for col in [
        "allocated_bytes",
        "reserved_bytes",
        "initial_bytes",
        "WEIGHTS",
        "ooms",
        "exit_code",
    ]:
        trial(col, [col], 1)
    for col in ["guard", "offline", "success"]:
        trial(col, [col], False)
    for col in ["encoder_close", "encoder_open", "registered", "device"]:
        trial(col, [col], "corrupt")
    trial("post-boundary", ["post_mib"], 50)
    trial("extractor", ["pointers", "24043", "operands"], 383)

    meter = restore("NVML.json.gz")
    times, _ = trace_check(meter)
    segment = meter["meters"]["live/524288/ingest"]
    trial = family(
        "telemetry", segment, lambda m: check_meter(meter["trace"], times, m, 524288, 0)
    )
    for col in [
        "tokens",
        "seconds",
        "samples",
        "joules",
        "nvml_avg_power_w",
        "energy_wh_run",
        "energy_tok_per_j",
        "energy_j_per_tok",
    ]:
        trial(col, [col], segment[col] + 1)
    trial("cuda-tare", ["allocated"], 0)
    trial("reservation", ["reserved"], 0)
    trial("unbracketed", ["intervals", 0, 0, 0], times[0] - 1)
    trial("negative-power", ["intervals", 0, 1, 1], -1)
    trial("clock-reversed", ["intervals", 0, 1, 0], segment["intervals"][0][0][0] - 1)
    trial(
        "energy-endpoint", ["intervals", 0, 1, 1], segment["intervals"][0][1][1] + 5000
    )

    rows = csvrows("QUERIES.csv")
    scale = csvrows("SCALING_512K.csv")
    v = load(ROOT / "STAGE1_VERDICT.json")
    f = family("decisions", v, lambda x: check_verdict(x, rows, scale, tear))
    for k, actual in v["gates"].items():
        f(k, ["gates", k], not actual)
    for arm in ["P1", "P2", FLAT]:
        for k in ["short", "ood512", "deep", "deep_gain_pp"]:
            f(arm + "-" + k, ["K1", arm, k], v["K1"][arm][k] + 1)
    f("vram", ["K2", "end_MiB"], 0.0)
    f("false-acceptance", ["K3", "draft_diagnostic"], v["K3"]["draft_diagnostic"] + 1)
    f("null", ["null", DOC, 0], v["null"][DOC][0] + 1)
    f(
        "promotion",
        ["decision"],
        "PROMOTE" if v["decision"] != "PROMOTE" else "DO_NOT_PROMOTE",
    )
    cell = next(
        r
        for r in csvrows("BY_HOP.csv")
        if r["suite"] == OOD
        and r["length"] == "524288"
        and r["arm"] == "P1"
        and r["hops"] == "4"
    )
    group = [
        r
        for r in rows
        if all(r[k] == cell[k] for k in ["suite", "length", "hops", "arm"])
    ]
    f = family("hop-4", cell, lambda x: check_metric(x, group))
    for col in [
        "correct",
        "n",
        "accuracy",
        "none",
        "calls",
        "prompt_tokens",
        "record_tokens",
        "compression",
        "record_compression",
        "mean_latency_ms",
        "mean_lookup_ms",
    ]:
        f(col, [col], str(float(cell[col]) + 1.0))
    failed = [z["id"] for z in checks if not z["killed"]]
    result = dict(
        attempted=len(checks),
        killed=len(checks) - len(failed),
        survivors=failed,
        results=checks,
        registered=DESIGN,
    )
    check_mutations(result)
    if sys.argv[1:] == ["--record"]:
        save("MUTATIONS.json", result)
    else:
        same(sys.argv[1:], [], "args")
        same(result, load(ROOT / "MUTATIONS.json"), "mutation reproducibility")
    print(f"PASS {result['killed']}/{len(checks)} " + pin(result))


if __name__ == "__main__":
    main()
