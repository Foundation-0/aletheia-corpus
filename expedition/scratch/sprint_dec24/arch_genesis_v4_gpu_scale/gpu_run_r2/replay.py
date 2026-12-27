"""Standard-library R2 replay. Input integrity and scientific gates are distinct."""

import ast
from fractions import Fraction
from functools import lru_cache
import json
import math
import re
import sys
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from cdqi_1m_protocol import (
    ALL,
    ARMS,
    TASKS,
    COUNTS,
    SEEDS,
    PARAMS,
    LENGTHS,
    canonical,
    digest,
    require,
    rows,
)
from validate_cdqi_1m import (
    energy,
    certificate,
    GPU,
    match,
    integer,
    real,
    load,
    fields,
    labels,
    unique,
    number,
)


def read(name):
    return load(ROOT / name)


def accuracy(r, size):
    fields(r, [t + "_128" for t in TASKS] + ["non_state_macro_128"])
    for t in TASKS:
        v = real(r[t + "_128"], 0, 1)
        n = COUNTS[t] * size
        require(abs(v - round(v * n) / n) < 4e-8, "discrete rate")
    match(r["non_state_macro_128"], sum(r[t + "_128"] for t in TASKS if t != "state") / 3)
    return r["non_state_macro_128"]


def trajectory(r, streams):
    path = ROOT / (r["tag"] + ".jsonl")
    require(digest(path.read_bytes()) == r["trajectory_sha256"], "trajectory checksum")
    limit = r["limit"]
    steps = integer(r["steps"], 64, limit)
    require(limit == (6144 if r["tag"] == "pilot" else 8192) and steps % 64 == 0, "budget")
    require(streams[str(r["seed"])][str(steps)] == r["data_sha256"], "training stream")
    first = None
    streak = 0
    clipped = 0
    with path.open() as f:
        for i, line in enumerate(f, 1):
            require(i <= steps and streak < 2, "early stop")
            v = json.loads(line, object_pairs_hook=unique, parse_float=number, parse_constant=number)
            integer(v.pop("step"), i, i)
            expected = (
                r["peak"]
                * min(i / 64, 1)
                * (0.55 + 0.45 * math.cos(math.pi * max(0, i - 64) / (limit - 64)))
            )
            match(v.pop("lr"), expected)
            loss = real(v.pop("loss"))
            clipped += real(v.pop("grad_norm")) > 1
            if i % 64 == 0:
                full = v.pop("full")
                hit = accuracy(full, 64) >= 0.90
                if hit and first is None:
                    first = i
                streak = streak + 1 if hit else 0
            accuracy(v, 4)
    require(
        i == steps and r["confirmed"] is (streak == 2) and (i == limit or streak == 2), "stop receipt"
    )
    require(
        r["steps_to_90pct"] == first
        and r["tokens_to_90pct"] == (first * 2048 if first else None)
        and full == r["full"],
        "crossing receipt",
    )
    return dict(
        tag=r["tag"],
        steps=i,
        steps_to_90pct=first,
        tokens_to_90pct=r["tokens_to_90pct"],
        confirmed=r["confirmed"],
        muon=r.get("muon", False),
        peak=r["peak"],
        decay=r.get("decay", 0.1),
        last_loss=loss,
        non_state_macro_128=full["non_state_macro_128"],
        clipped_steps=clipped,
    )


def scores(r, seed, n, dense=None):
    fields(
        r,
        ["tasks", "macro", "non_state_macro"]
        + ([] if dense is None else ["signal", "noise", "sqnr_db", "drop_pp", "non_state_drop_pp"]),
    )
    fields(r["tasks"], TASKS)
    acc = {}
    null = {}
    for t in TASKS:
        v = r["tasks"][t]
        fields(v, ["pred", "accuracy", "shuffled"])
        pred = v["pred"]
        truth = labels(seed, n, t)
        require(len(pred) == 64 and all(len(row) == COUNTS[t] for row in pred), "supervised coverage")
        for shift, key in enumerate(("accuracy", "shuffled")):
            hits = sum(
                integer(p, 0, 31) == truth[i - shift][j]
                for i, row in enumerate(pred)
                for j, p in enumerate(row)
            )
            match(v[key], hits / (64 * COUNTS[t]))
        acc[t] = v["accuracy"]
        null[t] = v["shuffled"]
    match(r["macro"], sum(acc.values()) / 4)
    match(r["non_state_macro"], sum(acc[t] for t in TASKS if t != "state") / 3)
    out = dict(**acc, shuffled=null, non_state_macro=r["non_state_macro"], macro=r["macro"])
    if dense is not None:
        for key, metric in [("drop_pp", "macro"), ("non_state_drop_pp", "non_state_macro")]:
            match(r[key], 100 * (dense[metric] - r[metric]))
            out[key] = r[key]
        match(r["sqnr_db"], 10 * math.log10(real(r["signal"], 1e-20) / real(r["noise"], 1e-20)))
        out["sqnr_db"] = r["sqnr_db"]
    return out


@lru_cache(None)
def wd_prompts(seed, n):
    return rows(seed, n + 1, "overwrite", index=32)[:32]


def sparse(arm, seed, n, results):
    require(len(results) == 32, "WD count")
    prompts = wd_prompts(seed, n)
    require(len(set(r["prompt_sha256"] for r in results)) == 32, "WD independence")
    dense = sparse_ms = prep = err = 0.0
    pruned = total = bad = flips = 0
    for r, (tokens, _) in zip(results, prompts, strict=True):
        require(r["prompt_sha256"] == digest(canonical(tokens).encode()), "WD prompt")
        for key in ("dense_ms", "sparse_ms"):
            require(len(r[key]) == 5 and all(real(t, 1e-9) for t in r[key]), "WD time")
        dense += median(r["dense_ms"])
        sparse_ms += median(r["sparse_ms"])
        prep += real(r["index_ms"], 1e-9)
        a, b = r["ref"], r["sp"]
        require(len(a) == len(b) == 32, "WD logits")
        delta = max(abs(real(x, -1e12) - real(y, -1e12)) for x, y in zip(a, b, strict=True))
        require(math.isclose(delta, r["max_logit_error"], abs_tol=1e-12, rel_tol=1e-7), "WD error")
        err = max(err, r["max_logit_error"])
        same = a.index(max(a)) == b.index(max(b))
        require(r["same_argmax"] is same, "WD argmax")
        flips += not same
        require(len(r["checks"]) == (1 if arm == "qwen4_hd" else 5), "WD layers")
        for check in r["checks"]:
            fields(check, ["clusters", "pruned", "violations"])
            total += integer(check["clusters"], n // 4, n // 4)
            pruned += integer(check["pruned"], 0, n // 4)
            bad += integer(check["violations"], 0, n // 2 + 4)
    return dict(
        queries=32,
        clusters=total,
        pruned=pruned,
        pruned_pct=100 * pruned / total,
        violations=bad,
        same_argmax=flips == 0,
        flips=flips,
        max_logit_error=err,
        speedup=dense / sparse_ms,
        dense_ms=dense / 32,
        sparse_ms=sparse_ms / 32,
        index_ms=prep / 32,
        with_build_speedup=dense / (sparse_ms + prep),
    )


def job(r, uuid):
    post = read(r["tag"] + ".post.json")
    require(
        r["schema"] == "cdqi-1m-r2" and r["gpu"] == GPU and r["uuid"] == uuid and r["WEIGHTS"] == 0,
        "worker",
    )
    require(post["guard_rc"] == 0 and energy(r["energy"], r["steps"] * 2048), "guard or telemetry")
    return integer(post["POST_EXIT_VRAM_MIB"], 0, 100000)


def aggregate(jobs, tokens):
    parts = [j["energy"] for j in jobs]
    seconds = math.fsum(e["seconds"] for e in parts)
    wh = math.fsum(e["energy_wh_run"] for e in parts)
    return dict(
        tokens=tokens,
        seconds=seconds,
        samples=sum(e["samples"] for e in parts),
        nvml_avg_power_w=wh * 3600 / seconds,
        energy_j_per_tok=wh * 3600 / tokens,
        energy_tok_per_j=tokens / (wh * 3600),
        energy_wh_run=wh,
        max_gap_s=max(e["max_gap_s"] for e in parts),
        peak_vram_mib=max(e["peak_mib"] for e in parts),
        POST_EXIT_VRAM_MIB=max(read(j["tag"] + ".post.json")["POST_EXIT_VRAM_MIB"] for j in jobs),
        WEIGHTS=0,
    )


def decision(r):
    return (r["confirmed"], -r["steps"] if r["confirmed"] else 0, r["full"]["non_state_macro_128"])


def manifest():
    sources = [
        p
        for p in ROOT.iterdir()
        if p.suffix in {".py", ".sh", ".json", ".jsonl", ".md"} and p.name != "SUMMARY_R2.json"
    ]
    return "".join(digest(p.read_bytes()) + "  " + p.name + "\n" for p in sorted(sources))


def replay():
    require((ROOT / "SHA256SUMS").read_text() == manifest(), "R2 manifest mismatch")
    for path in ROOT.glob("*.py"):
        require(
            not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))),
            "bare assertion",
        )
    for line in (ROOT.parent / "SHA256SUMS").read_text().splitlines():
        sha, name = line.split()
        require(sha == digest((ROOT.parent / name).read_bytes()), "R1 source change")
    require(
        digest((ROOT / "streams.json").read_bytes())
        == "c10a5b963af47343f6143abfd18cb633930fe7bd4bbd9d183adf1ac1bc6bbe04",
        "data digest ledger",
    )
    streams = read("streams.json")
    plan = read("runs.json")
    fields(plan, ALL)
    uuid = read("pilot.json")["uuid"]
    require(re.fullmatch("GPU-[0-9a-fA-F-]{36}", uuid), "uuid")
    gates = dict.fromkeys(
        [
            "baseline_fit",
            "causal",
            "shuffled_null",
            "ane",
            "wd",
            "resource",
            "advantage",
            "w4",
            "mechanisms",
        ],
        True,
    )
    jobs = []
    search = []
    training = []
    traces = {}
    results = {}

    def inspect(tag, arm, seed, peak, decay, muon=False):
        require(tag not in traces, "duplicate training job")
        r = read(tag + ".json")
        require(
            (r["tag"], r["arm"], r["seed"], r["parameters"], r["peak"], r.get("decay", 0.1))
            == (tag, arm, seed, PARAMS[arm], peak, decay),
            "plan",
        )
        require(r.get("muon", False) is muon, "optimizer")
        job(r, uuid)
        traces[tag] = trajectory(r, streams)
        return r

    search.append(inspect("pilot", "llama_rope", 370, 0.0025, 0.1))
    for arm in ALL:
        trials = [
            inspect(tag, arm, 370, peak, decay, tag.endswith("370c")) for tag, peak, decay in plan[arm]
        ]
        chosen = max(trials, key=decision)
        search.extend(x for x in trials if x is not chosen)
        if arm == "alibi" and (ROOT / "alibi_370_repeat.json").exists():
            original = trials[0]
            again = inspect("alibi_370_repeat", arm, 370, original["peak"], original.get("decay", 0.1))
            require(
                all(
                    original[k] == again[k]
                    for k in ("trajectory_sha256", "weights_sha256", "data_sha256")
                ),
                "ALiBi repeat differs",
            )
            if chosen is original:
                search.append(original)
                chosen = again
            else:
                search.append(again)
        second = inspect(
            arm + "_371", arm, 371, chosen["peak"], chosen.get("decay", 0.1), chosen.get("muon", False)
        )
        for tr, seed in zip([chosen, second], SEEDS, strict=True):
            tag = tr["tag"].removesuffix("_repeat")
            r = read(tag + ".eval.json")
            require(
                r["source"] == tag
                and r["tag"] == tag + ".eval"
                and r["arm"] == arm
                and r["seed"] == seed
                and tr["steps"] == r["steps"]
                and re.fullmatch("[0-9a-f]{64}", tr["weights_sha256"])
                and r["weights_sha256"] == tr["weights_sha256"],
                "evaluation binding",
            )
            training.append(tr)
            jobs.extend([tr, r])
            for doc in (tr, r):
                gates["resource"] &= (
                    job(doc, uuid) < 50
                    and real(doc["peak_reserved_mib"]) <= 4608
                    and doc["residual_bytes"] == 0
                )
            require(len(r["leaks"]) == 3, "causal coverage")
            gates["causal"] &= all(real(v) == 0 for v in r["leaks"])
            fields(r["dense"], map(str, LENGTHS))
            dense = {n: scores(rec, seed, int(n)) for n, rec in r["dense"].items()}
            for d in dense.values():
                gates["shuffled_null"] &= all(
                    x <= (0.35 if t == "state" else 0.1) for t, x in d["shuffled"].items()
                )
            for t in TASKS:
                require(
                    abs(tr["full"][t + "_128"] - dense["128"][t]) < 4e-8, "full panel vs terminal dense"
                )
            confirmed = tr["confirmed"] and dense["128"]["non_state_macro"] >= 0.9
            if arm in ARMS:
                gates["baseline_fit"] &= confirmed
            workers = [tr, r]
            if arm == "qwen4_hd" and "128" not in r["ptq"]["W4-H64"]:
                extra = read(tag + ".ptq128.json")
                require(extra["tag"] == tag + ".ptq128" and extra["source"] == tag
                        and extra["steps"] == tr["steps"]
                        and extra["weights_sha256"] == tr["weights_sha256"], "PTQ supplement")
                fields(extra["ptq"], ["W4-H64", "IH-4"])
                gates["resource"] &= (job(extra, uuid) < 50 and extra["residual_bytes"] == 0
                                      and real(extra["peak_reserved_mib"]) <= 4608)
                jobs.append(extra)
                workers.append(extra)
                for mode, v in extra["ptq"].items():
                    fields(r["ptq"][mode], ["1024", "2048"])
                    acc = scores(v, seed, 128)
                    for key, metric in [("drop_pp", "macro"), ("non_state_drop_pp", "non_state_macro")]:
                        acc[key] = 100 * (dense["128"][metric] - acc[metric])
                    r["ptq"][mode]["128"] = acc
            out = dict(train=traces[tag], dense=dense, fit=confirmed,
                       weights_sha256=tr["weights_sha256"], residual_bytes=tr["residual_bytes"],
                       energy=aggregate(workers, tr["steps"] * 2048),
                       telemetry={w["tag"]: w["energy"] for w in workers})
            results.setdefault(str(seed), {})[arm] = out
            if arm in ALL:
                cert_ok = certificate(r["ane"], arm if arm in ARMS else "cdqi")
                if arm == "cdqi":
                    gates["ane"] &= cert_ok
                out["ane"] = {
                    k: sum(c[k] for c in r["ane"].values())
                    for k in ["l1_fails", "l2_fails", "uncertified"]
                }
                out["ane"]["stress"] = sum(
                    c["stress"]["overflow_rows"] for c in r["ane"].values() if "stress" in c
                )
                stress = [c["stress"] for c in r["ane"].values() if "stress" in c]
                peak = max(c["peak_q16"] for c in stress)
                out["ane"].update(overflow_rows=out["ane"]["stress"], rows_tested=640,
                                  peak_q16=peak, stress_max_abs=peak / 65536,
                                  max_abs_l1_bound=float(max(Fraction(c["s_l1"]) for c in r["ane"].values())),
                                  max_abs_l2_bound=max(math.sqrt(Fraction(c["l2_sq"])) + c["k"]/131072
                                                       for c in r["ane"].values()),
                                  per_layer_stress=stress)
                fields(r["ptq"], ["W4-H64", "IH-4"])
                out["ptq"] = {}
                for mode, ptq in r["ptq"].items():
                    fields(ptq, ["128", "1024", "2048"])
                    out["ptq"][mode] = {}
                    for n, rec in ptq.items():
                        if n == "128" and len(workers) == 3:
                            out["ptq"][mode][n] = rec
                            continue
                        out["ptq"][mode][n] = scores(rec, seed, int(n), dense[n])
                        match(rec["signal"], r["ptq"]["W4-H64"][n]["signal"])
                        if arm == "cdqi" and mode == "W4-H64" and n != "128":
                            gates["w4"] &= rec["drop_pp"] < 2 and rec["macro"] > 0.98 * dense[n]["macro"]
            if arm in ARMS:
                fields(r["wd"], ["1024", "4096"])
                out["wd"] = {n: sparse(arm, seed, int(n), v) for n, v in r["wd"].items()}
                for d in out["wd"].values():
                    gates["wd"] &= (
                        d["violations"] == 0
                        and d["same_argmax"]
                        and d["max_logit_error"] <= 0.5
                        and (arm != "cdqi" or d["pruned"] > 0)
                    )
            else:
                out["wd"] = None
    tuning = []
    for tr in search:
        if tr["tag"] == "pilot" or tr["tag"].endswith("_repeat") or tr in training:
            continue
        tag = tr["tag"]
        r = read(tag + ".eval.json")
        require(r["tag"] == tag + ".eval" and r["source"] == tag and job(r, uuid) < 50
                and all(r[k] == tr[k] for k in ("weights_sha256", "arm", "seed", "steps"))
                and r["leaks"] == [0, 0, 0], "tuning evaluation")
        fields(r["dense"], ["128"])
        traces[tag]["diagnostic_dense"] = {n: scores(v, tr["seed"], int(n)) for n, v in r["dense"].items()}
        tuning.append(r)
    require({p.stem for p in ROOT.glob("*.jsonl")} == set(traces), "unaccounted trials")
    require(
        {p.name for p in ROOT.glob("*.eval.json")} == {j["tag"] + ".eval.json" for j in training + search if j["tag"] != "pilot" and not j["tag"].endswith("_repeat")},
        "evaluation coverage",
    )
    for group in results.values():
        cd = group["cdqi"]
        for rec in group.values():
            rec["ratio_to_cdqi"] = (
                rec["train"]["steps_to_90pct"] / cd["train"]["steps_to_90pct"]
                if rec["fit"] and cd["fit"]
                else None
            )
        for n in ("1024", "2048"):
            ref = cd["dense"][n]
            best = max(group[a]["dense"][n]["macro"] for a in ARMS[:-1])
            gates["advantage"] &= gates["baseline_fit"] and ref["macro"] - best >= 0.10 - 1e-12
            for ctrl, t in [("no_csot", "overwrite"), ("no_delay", "induction")]:
                gates["mechanisms"] &= (
                    cd["fit"] and group[ctrl]["fit"] and ref[t] > group[ctrl]["dense"][n][t]
                )
    tokens = sum(j["steps"] * 2048 for j in training)
    summary = dict(
        schema="cdqi-1m-r2",
        gates=gates,
        energy_power_status="UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        fit_rule="First full non_state_macro >= 0.90 at 128, confirmed on consecutive panels. Ratio = arm/CDQI tokens for same seed. Null if unfit.",
        ptq_convention="Drop in percentage points, dense minus quantized. Positive is worse.",
        wd_method="Primary arms only (controls null). Key-only recursive PCA, 32 paired overwrite queries per seed and prefix, 16 keys/cluster. Speedup excludes index build.",
        selection_lengths=[128], ood_lengths=[512, 1024, 2048],
        gpu=GPU,
        status="PASS" if all(gates.values()) else "KILL",
        energy=aggregate(jobs, tokens),
        training_energy=aggregate(training, tokens),
        results=results,
        calibration=[traces[j["tag"]] for j in search],
        calibration_energy=aggregate(search + tuning, sum(j["steps"] * 2048 for j in search)),
    )
    return summary


if __name__ == "__main__":
    print(canonical(replay()))
