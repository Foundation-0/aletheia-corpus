"""Offline replay against the pinned Post156 CAT/TURTLE and applicability gate."""
import argparse
from dataclasses import replace
import os
import math
import statistics
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORTAL = HERE.parent.parent / "portal_enuminous"
ZOO = PORTAL / "clones/EFMW_Post156_Zoo_Audit"
sys.path.insert(0, str(HERE))
import pilot_a2_stage1_v1_1 as p


def external_modules():
    revision = p.CFG["zoo"]["revision"]
    actual = subprocess.check_output(["git", "-C", ZOO, "rev-parse", "HEAD"], text=True).strip()
    p.require(actual == revision, "Zoo revision drift")
    for name in ("__init__.py", "kernels.py", "catalog.py"):
        path = f"research_engine/{name}"
        pinned = subprocess.check_output(["git", "-C", ZOO, "show", f"{revision}:{path}"])
        p.require((ZOO / path).read_bytes() == pinned, f"Zoo source drift: {path}")
    subprocess.run(["git", "-C", ZOO, "diff", "--exit-code", "--quiet", revision, "--",
                    "research_engine/data"], check=True)
    gate_path = PORTAL / "inbound_upgrades/lineage_applicability_gate.py"
    p.require(p.file_hash(gate_path) == p.CFG["zoo"]["gate_sha256"], "lineage gate source drift")
    sys.path[:0] = [str(gate_path.parent), str(ZOO)]
    import lineage_applicability_gate as gate
    from research_engine.kernels import evaluate

    return gate, evaluate


def evaluate_studies(results, gate, evaluate):
    p.require(set(results) == set(p.STUDIES), "incomplete A2 studies")
    endpoints, fixtures = {}, {}
    for arm in p.ENDPOINTS:
        per_study = {name: result["comparisons"][arm] for name, result in results.items()}
        macros = {control: statistics.mean(row[control]["gain"] for row in per_study.values())
                  for control in p.COMPARATORS}
        numeric = (macros[p.GRAD] >= p.GATE["min_macro"]
                   and macros[p.UNIFORM] >= p.GATE["min_macro"] and macros[p.FROZEN] > 0)
        cats, rows, premises = {}, [], {}
        for name, lock in p.STUDIES.items():
            comparison = per_study[name]
            cats[name] = {}
            for control, result in comparison.items():
                cat = evaluate("CAT", result["CAT"])
                p.require(abs(cat["penalty"] - result["gain"]) < 1e-12, f"{name}: CAT arithmetic drift")
                cats[name][control] = cat
                numeric &= result["gain"] > 0 and result["lower"] > 0
            uniform = comparison[p.UNIFORM]
            numeric &= (uniform["delta_false"] <= p.GATE["max_delta_false"]
                        and uniform["delta_coverage"] >= p.GATE["min_delta_coverage"]
                        and comparison[p.GRAD]["delta_false"] <= p.GATE["max_delta_false_grad"])
            source = gate.Source(lock["root"], lock["artifact"], lock["seed"],
                                 p.CFG["base"]["sha256"]["tokenizer.json"],
                                 p.read_plan(name)["cut"], lock["study"])
            premise = lock["lock"]
            premises[premise] = "verified"
            rows.append(gate.Evidence(name, source, str(uniform["gain"]), True, ((premise,),)))
        lineage = gate.assess(rows, premises, scope="study")
        groups = []
        for group_id, members in lineage.groups:
            gain = min(per_study[name][p.UNIFORM]["gain"] for name in members)
            polarity = "positive" if gain > 0 else "negative" if gain < 0 else "neutral"
            groups.append(dict(id=group_id, applicable=True, veto_on_failure=True, polarity=polarity))
        effects = [math.tanh(pair[p.UNIFORM]["gain"] / p.GATE["turtle_scale"]) for pair in per_study.values()]
        invariant = statistics.mean(effects) * (1 - min(1.0, statistics.pstdev(effects)))
        minimum = p.GATE["min_applicable_positives"]
        turtle_input = dict(evidence_groups=groups, invariant_score=invariant, minimum_groups=minimum,
                            support_threshold=p.GATE["min_turtle"])
        turtle = evaluate("TURTLE", turtle_input)
        vetoes = sum(group["polarity"] == "negative" for group in groups)
        passed = (numeric and turtle["label"] == p.GATE["turtle_label"]
                  and turtle["positive_groups"] >= minimum and invariant >= p.GATE["min_turtle"]
                  and not turtle["veto"] and vetoes <= p.GATE["max_vetoes"]
                  and lineage.status == p.GATE["lineage_status"]
                  and lineage.effective_lineages >= minimum and lineage.qualifying_lineages >= minimum)
        endpoints[arm] = dict(passed=passed, numeric_pass=numeric, macro_gain=macros, CAT=cats,
                              TURTLE=turtle, turtle_input=turtle_input, vetoes=vetoes,
                              lineage_status=lineage.status, effective_lineages=lineage.effective_lineages,
                              qualifying_lineages=lineage.qualifying_lineages, lineage_groups=lineage.groups)
        fixtures[arm] = rows, premises
    paired = {}
    for control in (p.GRAD, p.UNIFORM):
        totals = [sum(result["seed_gain_points"][control][s] for result in results.values())
                  for s in range(len(p.SEEDS))]
        paired[control] = [value / (sum(lock["count"] for lock in p.STUDIES.values()) * p.M["context"])
                           for value in totals]
    wins = sum(a > 0 and b > 0 for a, b in zip(paired[p.GRAD], paired[p.UNIFORM], strict=True))
    passed = all(record["passed"] for record in endpoints.values()) and wins >= p.GATE["min_paired_seeds"]
    return dict(endpoints=endpoints, paired_macro_gains=paired, paired_joint_positive=wins,
                zoo_revision=p.CFG["zoo"]["revision"],
                outcome="REVIEW_FOR_PROMOTION" if passed else "KILL"), fixtures


def fixtures():
    gate, evaluate = external_modules()

    def make(treatment, uniform, grad, det=None, bad_seeds=0):
        results = {}
        for name, lock in p.STUDIES.items():
            counts = {arm: [treatment] * lock["count"] for arm in p.ARM_NAMES}
            counts[p.DET] = [treatment if det is None else det] * lock["count"]
            counts[p.GRAD] = [grad] * lock["count"]
            counts[p.FROZEN] = [[0, 0]] * lock["count"]
            for seed in p.SEEDS:
                counts[f"{p.UNIFORM}_{seed:02d}"] = [uniform] * lock["count"]
                if seed < bad_seeds:
                    counts[f"{p.TREATMENT}_{seed:02d}"] = [uniform] * lock["count"]
            results[name] = p.contrasts(lock, counts)
        return evaluate_studies(results, gate, evaluate)

    good, evidence = make([4, 0], [0, 0], [0, 0])
    p.require(good["outcome"] == "REVIEW_FOR_PROMOTION"
              and good["paired_joint_positive"] == 20
              and all(v["effective_lineages"] == 3 for v in good["endpoints"].values()),
              "positive fixture failed")
    rows, premises = evidence[p.TREATMENT]
    bridge = replace(rows[1].source, artifact_sha256=rows[0].source.artifact_sha256,
                     study=rows[2].source.study)
    aliases = [rows[0], replace(rows[1], source=bridge), rows[2]]
    p.require(gate.assess(aliases, premises).status == "vetoed_single_lineage", "alias bypass")
    p.require(gate.assess(rows, {}).status == "proposed", "unverified premise bypass")
    original = good["endpoints"][p.TREATMENT]["turtle_input"]
    cloned = dict(original, evidence_groups=original["evidence_groups"][:1] * 3)
    p.require(evaluate("TURTLE", cloned)["label"] == "insufficient", "clone vote bypass")
    bad, _ = make([0, 0], [2, 0], [0, 0])
    p.require(bad["endpoints"][p.TREATMENT]["TURTLE"]["veto"], "negative veto bypass")
    for example in (
        make([1, 0], [1, 0], [0, 0]),                    # tie
        make([12, 1], [0, 0], [0, 0]),                   # false bound against both
        make([12, 1], [0, 1], [0, 0]),                   # grad-only false bound
        make([3, 0], [0, 7], [0, 0]),                    # coverage bound
        make([4, 0], [0, 0], [0, 0], det=[0, 0]),        # deployable gate
        make([4, 0], [0, 0], [0, 0], bad_seeds=5),        # 15 joint wins
        (bad, None),
    ):
        p.require(example[0]["outcome"] == "KILL", "gates bypassed")
    p.require(make([4, 0], [0, 0], [0, 0], bad_seeds=4)[0]["outcome"] == "REVIEW_FOR_PROMOTION",
              "16/20 boundary drift")
    return dict(status="PASS", mode="CPU_SYNTHETIC", measured=False, groups=3,
                zoo_revision=good["zoo_revision"], cat_turtle="PASS", lineage_alias="PASS",
                duplicate_vote="PASS", unresolved_premise="PASS", tie_negative_safety_coverage="PASS",
                joint_seeds="PASS", deployable_gate="PASS")


def replay_measured(check_decision=True):
    from safetensors.numpy import load_file

    p.check_packages()
    gate, evaluate = external_modules()
    parts, inputs = p.verify_inputs()
    base = p.verify_base(full=True)
    frozen = p.read_json(p.ROOT / "freeze.json")
    start = dict(inputs=inputs, base=base, preregistration=p.preregistration())
    p.require(p.read_json(p.ROOT / "start.json") == start
              and all(frozen[key] == value for key, value in start.items()), "preflight drift")
    p.validate_peak(frozen["peak_reserved_gib"])
    p.require(frozen["device"]["total_bytes"] >= p.CFG["hardware"]["min_total_bytes"]
              and bool(frozen["device"]["name"]) and frozen["optimizer_steps"] == 128, "runtime contract drift")
    loaded = p.load_models(frozen)
    a, b = loaded[p.GRAD]["A"], loaded[p.GRAD]["B_folded"]
    fixed = p.fixed_projection(p.byte_ids())
    path = p.feature_path("cal")
    p.require(p.file_hash(path) == frozen["calibration_sha256"], "calibration features hash mismatch")
    cal_labels = p.bytes_xy(parts["wiki_calibration"])[1]
    cal = load_file(str(path))
    p.verify_calibration_payload(cal, cal_labels)
    terms = p.readout_terms(cal["hidden"].reshape(-1, p.M["hidden"]), fixed, a)
    model_plan = p.calibrate(terms, b, cal_labels, p.SEARCH["cpu_workers"])
    p.require(model_plan == frozen["models"] and p.parity_check(terms, b) == frozen["incremental_max_abs_diff"],
              "calibration replay drift")
    for arm, state in loaded.items():
        replay = p.state_for(a, b, model_plan[arm])
        p.require(all(p.np.array_equal(state[key], replay[key]) for key in state),
                  f"{arm}: serialized adapter differs from calibrated state")
    cal_diffs = frozen["calibration_cold_reload_max_abs_diff"]
    p.require(set(cal_diffs) == set(p.FILES) and all(0 <= v <= p.GATE["max_abs_diff"] for v in cal_diffs.values()),
              "calibration reload drift")
    del terms, cal

    results, pre_refit, peaks, diffs, hashes = {}, {}, {}, list(cal_diffs.values()), {}
    for name in p.CFG["selection_order"]:
        path = p.ROOT / f"{name}.json"
        receipt = p.read_json(path)
        hashes[name] = p.file_hash(path)
        features_path = p.feature_path(name)
        p.require(p.file_hash(features_path) == receipt["features_sha256"], "held-out feature hash mismatch")
        labels = p.bytes_xy(parts[f"A2_{name}"])[1]
        features = load_file(str(features_path))
        p.verify_calibration_payload(features, labels)
        scored = p.score_study(features["hidden"], fixed, labels, a, b, model_plan, loaded)
        p.require(all(receipt[key] == value for key, value in scored.items())
                  and receipt["selected_sha256"] == p.STUDIES[name]["selected"]
                  and receipt["device"] == frozen["device"], f"{name}: cold study replay drift")
        p.validate_peak(receipt["peak_reserved_gib"])
        peaks[name] = receipt["peak_reserved_gib"]
        diffs.append(scored["cold_reload_max_abs_diff"])
        results[name] = p.contrasts(p.STUDIES[name], scored["rows"])
        pre_refit[name] = {arm: int(p.utility_counts(p.np.asarray(count)).sum()) / labels.size
                           for arm, count in scored["shared_temperature_rows"].items()}
        del features
    verdict, _ = evaluate_studies(results, gate, evaluate)
    verdict.update(mode="MEASURED", studies=results, shared_temperature_transfer_utility=pre_refit,
                   intersection_64grams=inputs["intersection_64grams"], study_peaks_gib=peaks,
                   cold_reload_max_abs_diff=max(diffs), receipts_sha256=hashes, device=frozen["device"],
                   freeze_sha256=p.file_hash(p.ROOT / "freeze.json"),
                   peak_reserved_gib=max(frozen["peak_reserved_gib"], *peaks.values()))
    if check_decision:
        decision = p.read_json(p.ROOT / "decision.json")
        p.require(all(p.canonical(decision[k]) == p.canonical(v) for k, v in verdict.items())
                  and 0 < decision["seconds"] < p.GATE["elapsed_strict_seconds"]
                  and decision["preregistration"] == p.preregistration(), "decision or resource drift")
    return verdict


if __name__ == "__main__":
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--fixtures", action="store_true")
    modes.add_argument("--measured", action="store_true")
    print(p.canonical(fixtures() if parser.parse_args().fixtures else replay_measured()))
