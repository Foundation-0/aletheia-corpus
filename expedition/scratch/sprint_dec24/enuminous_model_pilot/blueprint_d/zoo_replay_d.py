"""Offline Post156 CAT, TURTLE and lineage replay for Blueprint D."""
import argparse
from dataclasses import replace
import math
import os
import statistics
import subprocess
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import pilot_d_stage1 as p

GATE = p.GATES
ZOO = p.CFG["zoo"]
STUDIES = p.DATA["heldout"]
CONTROLS = (p.SHORT, p.FAMILY_UNI, p.L2)
ENDPOINTS = (p.DET, p.FAMILY_RSI)
METRICS = ("KL", "NLL", "L_eval")


def pinned_zoo():
    clone = (HERE / ZOO["clone"]).resolve()
    actual = subprocess.check_output(["git", "-C", clone, "rev-parse", "HEAD"], text=True).strip()
    p.require(actual == ZOO["revision"], "Post156 revision drift")
    for name, expected in ZOO["files"].items():
        committed = subprocess.check_output(["git", "-C", clone, "show", f"{actual}:{name}"])
        p.require(p.digest(committed) == expected, f"Post156 commit pin mismatch: {name}")
        p.verify_file(clone / name, expected)
    gate_path = (HERE / ZOO["lineage"]).resolve()
    p.verify_file(gate_path, ZOO["gate_sha256"])
    sys.path[:0] = [str(clone), str(gate_path.parent)]
    import lineage_applicability_gate as gate
    from research_engine.kernels import evaluate

    return gate, evaluate


def metric_arrays(data):
    p.require(set(data) == set(STUDIES), "held-out study key drift")
    studies = {}
    for name in STUDIES:
        expected_arms = {p.TEACHER, *p.ARMS}
        p.require(set(data[name]) == expected_arms, f"{name}: missing or extra arms")
        rows = {}
        for arm in expected_arms:
            pair = np.asarray(data[name][arm], dtype=np.float64)
            p.require(pair.shape == (p.DATA["selected"][name]["rows"], 2) and np.isfinite(pair).all()
                      and pair[:, 1].min() >= 0, f"{name}/{arm}: invalid KL/NLL rows")
            rows[arm] = np.column_stack((pair, pair.mean(axis=1)))
        for family in (p.FAMILY_RSI, p.FAMILY_UNI, p.FAMILY_MASK):
            rows[family] = np.stack([rows[f"{family}_{seed}"] for seed in p.SEEDS]).mean(axis=0)
        studies[name] = rows
    return studies


def combined_means(values):
    return dict(zip(METRICS, map(float, values.mean(axis=0)), strict=True))


def paired_bootstrap(deltas, seed):
    rng = np.random.Generator(np.random.PCG64(seed))
    indices = rng.integers(len(deltas), size=(GATE["bootstrap_reps"], len(deltas)))
    draws = np.sort(deltas[indices].mean(axis=1))
    return float(draws[GATE["bootstrap_sorted_index"]])


def study_contrasts(studies, arm, control):
    results = {}
    for study, rows in studies.items():
        difference = rows[control] - rows[arm]
        means = combined_means(difference)
        boot = paired_bootstrap(difference[:, 2], p.DATA["selected"][study]["bootstrap_seed"])
        results[study] = dict(delta=means, bootstrap_lower=boot,
                              full=float(rows[arm][:, 2].mean()), ablated=float(rows[control][:, 2].mean()))
    return results


def comparison_zoo(contrast, gate, evaluate):
    cats, evidence, premises = {}, [], {}
    for name in STUDIES:
        result = contrast[name]
        gain = result["delta"]["L_eval"]
        cat = evaluate("CAT", dict(full=result["full"], ablated=result["ablated"]))
        p.require(abs(cat["penalty"] - gain) <= 1e-12, f"{name}: CAT penalty sign or arithmetic drift")
        cats[name] = cat
        lock = p.DATA["selected"][name]
        src = lock["sources"][0]
        p.require(len(lock["sources"]) == 1, f"{name}: expected one pinned source")
        source = gate.Source(src["root"], src["sha256"], lock["bootstrap_seed"],
                             p.CFG["base"]["sha256"]["tokenizer.json"], Path(src["path"]).name,
                             f"Blueprint D {name}")
        premise = lock["lock_sha256"]
        premises[premise] = "verified"
        evidence.append(gate.Evidence(name, source, str(gain), True, ((premise,),)))
    lineage = gate.assess(evidence, premises, scope="study")
    groups = []
    for group_id, members in lineage.groups:
        gain = min(contrast[name]["delta"]["L_eval"] for name in members)
        groups.append(dict(id=group_id, applicable=True, veto_on_failure=True,
                           polarity="positive" if gain > 0 else "negative" if gain < 0 else "neutral"))
    effects = [math.tanh(contrast[name]["delta"]["L_eval"] / ZOO["turtle_scale_nats"]) for name in STUDIES]
    score = statistics.mean(effects) * (1.0 - min(1.0, statistics.pstdev(effects)))
    turtle_input = dict(evidence_groups=groups, invariant_score=score, minimum_groups=GATE["lineages"],
                        support_threshold=GATE["turtle_min"])
    turtle = evaluate("TURTLE", turtle_input)
    passed = (score >= GATE["turtle_min"] and turtle["groups"] == GATE["lineages"]
              and turtle["positive_groups"] == GATE["lineages"]
              and turtle["negative_groups"] == GATE["vetoes"] and not turtle["veto"]
              and turtle["label"] == GATE["label"] and lineage.status == GATE["lineage_status"]
              and lineage.effective_lineages == lineage.qualifying_lineages == GATE["lineages"]
              and not lineage.unresolved_splits)
    return dict(passed=passed, CAT=cats, TURTLE=turtle, turtle_input=turtle_input, score=score,
                lineage_status=lineage.status, effective_lineages=lineage.effective_lineages,
                qualifying_lineages=lineage.qualifying_lineages, lineage_groups=lineage.groups,
                unresolved_splits=lineage.unresolved_splits, vetoes=turtle["negative_groups"]), evidence, premises


def evaluate_quality(data, gate, evaluate):
    studies = metric_arrays(data)
    endpoints, records = {}, {}
    for arm in ENDPOINTS:
        controls = {}
        for control in CONTROLS:
            result = study_contrasts(studies, arm, control)
            macro = {metric: statistics.mean(study["delta"][metric] for study in result.values())
                     for metric in METRICS}
            dominance = all(value > GATE["per_study_strict_min"] for study in result.values()
                            for value in study["delta"].values())
            passed = dominance and all(value > 0 for value in macro.values())
            post156 = None
            if control != p.L2:
                threshold = GATE["shortgpt_macro_min"] if control == p.SHORT else GATE["uniform_macro_min"]
                post156, evidence, premises = comparison_zoo(result, gate, evaluate)
                records[arm, control] = evidence, premises
                passed = (passed and macro["L_eval"] >= threshold and post156["passed"]
                          and all(study["bootstrap_lower"] > GATE["bootstrap_strict_min"] for study in result.values()))
            controls[control] = dict(passed=passed, macro_delta=macro, studies=result, Post156=post156)
        endpoints[arm] = dict(passed=all(result["passed"] for result in controls.values()), comparisons=controls)

    seed_effects, wins = {}, {}
    for control in (p.SHORT, p.FAMILY_UNI):
        baselines = [p.SHORT] * len(p.SEEDS) if control == p.SHORT else [f"{p.FAMILY_UNI}_{s}" for s in p.SEEDS]
        effects = [statistics.mean(float((rows[baseline] - rows[f"{p.FAMILY_RSI}_{s}"])[:, 2].mean())
                                   for rows in studies.values())
                   for s, baseline in zip(p.SEEDS, baselines, strict=True)]
        wins[control] = sum(x > 0 for x in effects)
        seed_effects[control] = effects
    joint = sum(a > 0 and b > 0 for a, b in zip(*seed_effects.values(), strict=True))
    numeric = all(v["passed"] for v in endpoints.values()) and min(wins.values()) >= GATE["minimum_paired_wins"]
    metrics = {study: {arm: combined_means(rows) for arm, rows in arms.items()}
               for study, arms in studies.items()}
    metrics["macro"] = {arm: {metric: statistics.mean(metrics[study][arm][metric] for study in STUDIES)
                              for metric in METRICS} for arm in metrics[STUDIES[0]]}
    diagnostics = {
        "det_gains_vs_det_mask": study_contrasts(studies, p.DET, p.DET_MASK),
        "det_vs_greedy": study_contrasts(studies, p.DET, p.GREEDY),
        "seeded_gains_vs_seeded_mask": study_contrasts(studies, p.FAMILY_RSI, p.FAMILY_MASK),
    }
    return dict(passed=numeric, endpoints=endpoints, paired_seed_macro_deltas=seed_effects, paired_wins=wins,
                paired_joint_wins=joint, metrics=metrics, diagnostics=diagnostics), records


def replay_search(frozen):
    timeline = iter(frozen["trace"])

    def next_score(candidate):
        entry = next(timeline)
        p.require(p.canonical(candidate) == p.canonical([entry["mask"], entry["gains"]]), "search proposal drift")
        return entry["loss"]

    importance = np.asarray(frozen["importance"], dtype=np.float64)
    p.require(importance.shape == (p.MODEL["depth"], 2) and np.isfinite(importance).all(),
              "invalid calibration importance receipt")
    result = p.calibrate(next_score, importance[:, 0], importance[:, 1])
    p.require(next(timeline, None) is None
              and all(p.canonical(value) == p.canonical(frozen[key]) for key, value in result.items()),
              "calibration trajectory drift")
    timing = np.asarray(frozen["timing_seconds"])
    p.require(timing.shape == (result["total_score_calls"],) and np.isfinite(timing).all()
              and timing.min() > 0, "invalid per-evaluation timing receipt")


def operational_gates(evidence, cold):
    fp32 = p.folding_check(check_synthetic=False)
    bf16 = evidence["folding_runtime_max_abs_diff"]
    p.require(math.isfinite(bf16) and bf16 >= 0, "invalid BF16 folding diagnostic")
    teacher, student = evidence["teacher"], cold["metrics"]
    teacher_depth, student_depth = p.MODEL["depth"], p.MODEL["pruned_depth"]
    prefill = student["median_prefill_tok_per_second"] / teacher["median_prefill_tok_per_second"]
    decode = student["median_decode_tok_per_second"] / teacher["median_decode_tok_per_second"]
    reduction = 1 - student["parameters"] / teacher["parameters"]
    expected_context = p.HW["prefill_sequence"] + p.HW["decode_tokens"]
    per_layer = 2 * p.HW["decode_batch"] * expected_context * p.MODEL["kv_heads"] * p.MODEL["head_dim"] * 2
    gates = dict(
        hardware=evidence["device"] == cold["device"]
        and p.HW["require_device_name"] in evidence["device"]["name"]
        and evidence["device"]["total_bytes"] >= p.HW["min_total_gib"] * p.GIB,
        vanilla=(cold["num_hidden_layers"] == student_depth and cold["architecture"] == p.MODEL["architecture"]
                 and cold["trust_remote_code"] is False),
        folding_fp32=0 <= fp32 <= GATE["folding_fp32_max_abs"],
        cold_reload=0 <= cold["max_abs_logit_diff"] <= GATE["cold_reload_max_abs"],
        prefill_speedup=math.isfinite(prefill) and prefill >= GATE["prefill_speedup_min"],
        decode_speedup=math.isfinite(decode) and decode >= GATE["decode_speedup_min"],
        parameter_reduction=(reduction >= GATE["parameter_reduction_min"]
                             and teacher["parameters"] == p.CFG["base"]["parameters"]
                             and student["parameters"] == p.CFG["base"]["pruned_parameters"]),
        kv_cache=teacher["kv_cache_bytes"] == teacher_depth * per_layer
        and student["kv_cache_bytes"] == student_depth * per_layer,
        elapsed=0 < evidence["seconds"] < p.HW["elapsed_strict_max_seconds"],
        reserved_vram=(0 < max(teacher["peak_reserved_bytes"], student["peak_reserved_bytes"],
                               cold["reload_peak_reserved_bytes"], evidence["search_peak_reserved_bytes"])
                       <= evidence["peak_reserved_bytes"] <= p.HW["max_reserved_gib"] * p.GIB),
        finite=evidence["finite"] is True,
        overlap=evidence["overlap_64bytes"] == GATE["overlap_64bytes"],
        workspace_weights=len(evidence["new_weights"]) == GATE["new_weights"],
    )
    return dict(passed=all(gates.values()), gates=gates, prefill_speedup=prefill, decode_speedup=decode,
                parameter_reduction=reduction, peak_reserved_bytes=evidence["peak_reserved_bytes"],
                folding_fp32_max_abs_diff=fp32, folding_runtime_max_abs_diff=bf16,
                cold_reload_max_abs_diff=cold["max_abs_logit_diff"], teacher_28l=teacher,
                model_rsi_det_22l=student, seconds_through_gpu_and_ledger=evidence["seconds"])


def verify_benchmark(metrics):
    for phase, tokens in (("prefill", p.HW["prefill_batch"] * p.HW["prefill_sequence"]),
                          ("decode", p.HW["decode_batch"] * p.HW["decode_tokens"])):
        samples = np.asarray(metrics[f"{phase}_seconds"], dtype=np.float64)
        throughput = metrics[f"median_{phase}_tok_per_second"]
        p.require(samples.shape == (p.HW[f"{phase}_trials"],) and np.isfinite(samples).all()
                  and samples.min() > 0 and math.isclose(throughput, tokens / statistics.median(samples),
                                                         rel_tol=1e-12), f"{phase}: benchmark receipt drift")


def fixture_rows(*, rsi=(0.2, 2.0), det=None, losing_seeds=0):
    data = {}
    for study in STUDIES:
        count = p.DATA["selected"][study]["rows"]
        rows = {arm: [(0.35, 2.2)] * count for arm in p.ARMS}
        rows[p.TEACHER] = [(0.0, 1.9)] * count
        rows[p.DET] = [rsi if det is None else det] * count
        for seed in p.SEEDS:
            rows[f"{p.FAMILY_RSI}_{seed}"] = [(0.35, 2.2) if seed < losing_seeds else rsi] * count
        data[study] = rows
    return data


def operational_fixture():
    device = dict(name="NVIDIA GeForce RTX 3080 Laptop GPU", total_bytes=8 * p.GIB)
    context = p.HW["prefill_sequence"] + p.HW["decode_tokens"]
    per_layer = 2 * context * p.MODEL["kv_heads"] * p.MODEL["head_dim"] * 2
    teacher = dict(median_prefill_tok_per_second=100, median_decode_tok_per_second=100,
                   parameters=p.CFG["base"]["parameters"], kv_cache_bytes=p.MODEL["depth"] * per_layer,
                   peak_reserved_bytes=3 * p.GIB)
    student = dict(median_prefill_tok_per_second=120, median_decode_tok_per_second=120,
                   parameters=p.CFG["base"]["pruned_parameters"], kv_cache_bytes=p.MODEL["pruned_depth"] * per_layer,
                   peak_reserved_bytes=3 * p.GIB)
    cold = dict(metrics=student, device=device, architecture=p.MODEL["architecture"],
                num_hidden_layers=p.MODEL["pruned_depth"], trust_remote_code=False,
                max_abs_logit_diff=0.0, reload_peak_reserved_bytes=3 * p.GIB)
    evidence = dict(teacher=teacher, device=device, folding_runtime_max_abs_diff=0.0, seconds=600,
                    peak_reserved_bytes=4 * p.GIB, search_peak_reserved_bytes=4 * p.GIB,
                    finite=True, overlap_64bytes=0, new_weights=[])
    p.require(operational_gates(evidence, cold)["passed"], "positive operational fixture failed")
    diagnostic = operational_gates(dict(evidence, folding_runtime_max_abs_diff=0.001953125), cold)
    p.require(diagnostic["passed"] and diagnostic["folding_runtime_max_abs_diff"] == 0.001953125,
              "BF16 rounding must be recorded without a magnitude gate")
    for key, value in (("seconds", 2100),
                       ("peak_reserved_bytes", 7 * p.GIB), ("overlap_64bytes", 1), ("new_weights", ["x"])):
        p.require(not operational_gates(dict(evidence, **{key: value}), cold)["passed"], f"{key} gate bypass")
    for bad in (dict(cold, max_abs_logit_diff=1e-3), dict(cold, num_hidden_layers=28),
                dict(cold, metrics=dict(student, median_decode_tok_per_second=110)),
                dict(cold, metrics=dict(student, median_prefill_tok_per_second=110))):
        p.require(not operational_gates(evidence, bad)["passed"], "cold reload or speed gate bypass")


def fixtures():
    gate, evaluate = pinned_zoo()
    good, records = evaluate_quality(fixture_rows(losing_seeds=1), gate, evaluate)
    p.require(good["passed"] and good["paired_joint_wins"] == 4, "four-win boundary fixture failed")
    contrast = good["endpoints"][p.DET]["comparisons"][p.FAMILY_UNI]["Post156"]
    p.require(contrast["effective_lineages"] == 3 and contrast["TURTLE"]["label"] == "supported",
              "positive Zoo lineage fixture failed")
    evidence, premises = records[p.DET, p.FAMILY_UNI]
    shared = replace(evidence[1].source, root=evidence[0].source.root, study=evidence[2].source.study)
    aliases = [evidence[0], replace(evidence[1], source=shared), evidence[2]]
    p.require(gate.assess(aliases, premises).status == "vetoed_single_lineage", "lineage alias bypass")
    p.require(gate.assess(evidence, {}).status == "proposed", "unverified lineages promoted")
    turtle_input = contrast["turtle_input"]
    duplicate = dict(turtle_input, evidence_groups=turtle_input["evidence_groups"][:1] * 3)
    p.require(evaluate("TURTLE", duplicate)["label"] == "insufficient", "duplicate votes bypassed lineage")
    cases = {
        "tie": fixture_rows(rsi=(0.35, 2.2)),
        "nll_regression": fixture_rows(rsi=(0.001, 2.21)),
        "kl_regression": fixture_rows(rsi=(0.36, 1.8)),
        "macro_threshold": fixture_rows(rsi=(0.32, 2.17)),
        "deployable_failure": fixture_rows(det=(0.36, 2.3)),
        "seed_count": fixture_rows(losing_seeds=2),
    }
    unstable = fixture_rows()
    count = p.DATA["selected"][STUDIES[0]]["rows"]
    unstable[STUDIES[0]][p.DET] = [(0.0, 0.0)] * (count // 2) + [(0.66, 4.36)] * (count // 2)
    cases["bootstrap"] = unstable
    for name, data in cases.items():
        bad, _ = evaluate_quality(data, gate, evaluate)
        p.require(not bad["passed"], f"{name}: quality failure bypass")
        if name == "bootstrap":
            result = bad["endpoints"][p.DET]["comparisons"][p.SHORT]["studies"][STUDIES[0]]
            p.require(result["delta"]["L_eval"] > 0 > result["bootstrap_lower"], "bootstrap fixture setup drift")
        if name == "deployable_failure":
            turtle = bad["endpoints"][p.DET]["comparisons"][p.FAMILY_UNI]["Post156"]["TURTLE"]
            p.require(turtle["veto"], "negative TURTLE fixture bypass")
    operational_fixture()
    return dict(status="PASS", mode="CPU_FIXTURES", measured=False, zoo_revision=ZOO["revision"],
                CAT_TURTLE_lineage="PASS", positive_lineages=contrast["effective_lineages"],
                lineage_alias_duplicate_and_unverified="PASS", paired_wins_boundary=4,
                quality_negative_cases=sorted(cases), operational_gates="PASS")


def replay_measured(*, require_completion):
    gate, evaluate = pinned_zoo()
    evidence_path, freeze_path, cold_path = (p.ROOT / name for name in ("evidence.json", "freeze.json", "cold_reload.json"))
    evidence = p.read_json(evidence_path)
    p.require(evidence["mode"] == "MEASURED", "expected measured Stage 1 receipt")
    p.verify_file(freeze_path, evidence["freeze_sha256"])
    p.verify_file(cold_path, evidence["cold_receipt_sha256"])
    frozen, cold = p.read_json(freeze_path), p.read_json(cold_path)
    p.require(frozen["preflight"] == evidence["preregistration"] == p.freeze_hashes()
              and frozen["device"] == evidence["device"], "measured receipt binding drift")
    base = p.verify_base(full=True)
    tokens, inputs = p.verify_inputs()
    p.require(frozen["base"] == base and frozen["inputs"] == inputs
              and evidence["overlap_64bytes"] == inputs["overlap_64bytes"], "measured input receipt drift")
    request = p.ROOT / "cold_request.json"
    p.verify_file(request, cold["request_sha256"])
    request_body = p.read_json(request)
    p.require(request_body["checkpoints"] == frozen["export_hashes"]
              and request_body["prompts"] == tokens["cal"][:p.HW["prefill_batch"]].tolist()
              and request_body["preregistration"] == evidence["preregistration"], "cold export binding drift")
    p.verify_file(p.ROOT / "cold_reference.f32", request_body["reference_sha256"])
    for name, expected in frozen["export_hashes"].items():
        p.verify_file(p.ROOT / p.CFG["export"] / name, expected)
    weights = p.ROOT / p.CFG["export"] / p.CFG["base"]["weight_file"]
    size = weights.stat().st_size
    p.require(cold["metrics"]["safetensors_bytes"] == size, "cold export size drift")
    verify_benchmark(evidence["teacher"])
    verify_benchmark(cold["metrics"])
    replay_search(frozen)
    quality, _ = evaluate_quality(evidence["rows"], gate, evaluate)
    operational = operational_gates(evidence, cold)
    result = dict(status="MEASURED", quality=quality, operational=operational,
                  zoo_revision=ZOO["revision"], evidence_sha256=p.file_hash(evidence_path),
                  freeze_sha256=evidence["freeze_sha256"], preregistration=evidence["preregistration"],
                  outcome=GATE["promote"] if quality["passed"] and operational["passed"] else GATE["kill"])
    existing = p.ROOT / "decision.json"
    if existing.exists():
        p.require(p.canonical(p.read_json(existing)) == p.canonical(result), "measured decision replay differs")
    completion = p.ROOT / "completion.json"
    p.require(not require_completion or completion.exists(), "Stage 1 completion receipt is missing")
    if completion.exists():
        final = p.read_json(completion)
        p.require(final["decision_sha256"] == p.file_hash(existing)
                  and evidence["seconds"] <= final["total_seconds"] < p.HW["elapsed_strict_max_seconds"],
                  "whole-run completion receipt drift")
    return result


def main():
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--fixtures", action="store_true")
    modes.add_argument("--measured", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    pending = args.output == p.ROOT / ".decision.pending.json"
    result = fixtures() if args.fixtures else replay_measured(require_completion=not pending)
    p.require("torch" not in sys.modules, "offline Zoo replay imported Torch")
    if args.output is not None:
        p.emit(args.output, result)
    else:
        print(p.canonical(result), end="")


if __name__ == "__main__":
    main()
