"""Offline replay against the pinned Post156 CAT/TURTLE and applicability gate."""
import argparse
from dataclasses import replace
import os
from pathlib import Path
import subprocess
import sys

os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1",
                  PYTHONDONTWRITEBYTECODE="1")
HERE = Path(__file__).resolve().parent
PORTAL = HERE.parent.parent / "portal_enuminous"
ZOO = PORTAL / "clones/EFMW_Post156_Zoo_Audit"
sys.path.insert(0, str(HERE))
import pilot_a_stage1 as p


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
    cats, rows, premises = {}, [], {}
    for name, lock in p.STUDIES.items():
        result = results[name]
        cat = evaluate("CAT", result["CAT"])
        p.require(abs(cat["penalty"] - result["gain"]) < 1e-12, f"{name}: CAT arithmetic drift")
        cats[name] = cat
        source = gate.Source(lock["root"], lock["artifact"], lock["seed"],
                             p.CFG["base"]["sha256"]["tokenizer.json"],
                             p.read_plan(name)["cut"], lock["study"])
        premise = lock["lock"]
        premises[premise] = "verified"
        rows.append(gate.Evidence(name, source, str(result["gain"]), True, ((premise,),)))
    lineage = gate.assess(rows, premises, scope="study")
    summary = p.summarize(results)
    groups = []
    for group_id, members in lineage.groups:
        worst_gain = min(results[name]["gain"] for name in members)
        polarity = "positive" if worst_gain > 0 else "negative" if worst_gain < 0 else "neutral"
        groups.append(dict(id=group_id, applicable=True, veto_on_failure=True, polarity=polarity))
    summary["TURTLE"]["evidence_groups"] = groups
    turtle = evaluate("TURTLE", summary["TURTLE"])
    positive = p.GATE["min_applicable_positives"]
    vetoes = sum(group["applicable"] and group["veto_on_failure"] and group["polarity"] == "negative"
                 for group in summary["TURTLE"]["evidence_groups"])
    passed = (summary["numeric_pass"] and turtle["label"] == p.GATE["turtle_label"]
              and turtle["positive_groups"] >= positive and not turtle["veto"]
              and vetoes <= p.GATE["max_vetoes"] and lineage.status == p.GATE["lineage_status"]
              and lineage.effective_lineages >= positive and lineage.qualifying_lineages >= positive)
    verdict = dict(summary, CAT=cats, zoo_verdict=turtle, vetoes=vetoes,
                   lineage_status=lineage.status, effective_lineages=lineage.effective_lineages,
                   qualifying_lineages=lineage.qualifying_lineages, lineage_groups=lineage.groups,
                   zoo_revision=p.CFG["zoo"]["revision"],
                   outcome="REVIEW_FOR_PROMOTION" if passed else "KILL")
    return verdict, rows, premises


def fixtures():
    gate, evaluate = external_modules()

    def make(treatment, control):
        return {
            name: p.contrasts(lock, {
                p.TREATMENT: [treatment] * lock["count"],
                p.CONTROL: [control] * lock["count"],
                p.DESCRIPTIVE: [[0, 0]] * lock["count"],
            })
            for name, lock in p.STUDIES.items()
        }

    good, rows, premises = evaluate_studies(make([4, 0], [0, 0]), gate, evaluate)
    p.require(good["outcome"] == "REVIEW_FOR_PROMOTION" and good["effective_lineages"] == 3,
              "positive fixture failed")
    bridge = replace(rows[1].source, artifact_sha256=rows[0].source.artifact_sha256,
                     study=rows[2].source.study)
    aliases = [rows[0], replace(rows[1], source=bridge), rows[2]]
    p.require(gate.assess(aliases, premises).status == "vetoed_single_lineage", "alias bypass")
    p.require(gate.assess(rows, {}).status == "proposed", "unverified premise bypass")
    cloned = dict(good["TURTLE"], evidence_groups=good["TURTLE"]["evidence_groups"][:1] * 3)
    p.require(evaluate("TURTLE", cloned)["label"] == "insufficient", "clone vote bypass")
    tied, _, _ = evaluate_studies(make([1, 0], [1, 0]), gate, evaluate)
    bad, _, _ = evaluate_studies(make([0, 0], [1, 0]), gate, evaluate)
    unsafe, _, _ = evaluate_studies(make([12, 1], [0, 0]), gate, evaluate)
    low_coverage, _, _ = evaluate_studies(make([0, 0], [0, 2]), gate, evaluate)
    p.require(tied["outcome"] == bad["outcome"] == unsafe["outcome"] == low_coverage["outcome"]
              == "KILL" and bad["zoo_verdict"]["veto"], "promotion gate bypass")
    return dict(status="PASS", mode="CPU_SYNTHETIC", measured=False, groups=good["effective_lineages"],
                zoo_revision=good["zoo_revision"], cat_turtle="PASS", lineage_alias="PASS",
                duplicate_vote="PASS", unresolved_premise="PASS", tie_negative_safety_coverage="PASS")


def verify_budget(frozen):
    p.require(frozen["optimizer_steps"] == 128
              and set(frozen["calibration"]) == {p.TREATMENT, p.CONTROL}
              and set(frozen["gains"]) == set(p.ARMS)
              and frozen["gains"][p.DESCRIPTIVE] == p.SEARCH["initial"], "fit/search budget drift")
    scores = {}
    for arm in (p.TREATMENT, p.CONTROL):
        trace = frozen["calibration"][arm]
        p.require(trace["evaluations"] == p.SEARCH["proposals"] + 1
                  and len(trace["proposals"]) == p.SEARCH["proposals"], "calibration calls drift")
        scores[arm] = iter([trace["initial"], *(r["utility"] for r in trace["proposals"])])
    p.require(frozen["calibration"][p.TREATMENT]["initial"] == frozen["calibration"][p.CONTROL]["initial"],
              "initial calibration mismatch")
    ordered = iter((scores[p.TREATMENT], scores[p.CONTROL]))
    current = next(ordered)
    remaining = p.SEARCH["proposals"] + 1

    def logged_score(_):
        nonlocal current, remaining
        if remaining == 0:
            current = next(ordered)
            remaining = p.SEARCH["proposals"] + 1
        remaining -= 1
        return next(current)

    gains, traces = p.gain_search(logged_score)
    p.require(traces == frozen["calibration"]
              and {arm: g.tolist() for arm, g in gains.items()} == frozen["gains"],
              "calibration schedule, acceptance or champion drift")


def replay_measured(check_decision=True):
    p.check_packages()
    frozen = p.load_freeze()
    inputs, base = p.verify_inputs(), p.verify_base()
    start = p.read_json(p.ROOT / "start.json")
    p.require(start == dict(inputs=inputs, base=base, preregistration=p.preregistration())
              and frozen["inputs"] == inputs and frozen["base"] == base, "preflight drift")
    p.validate_peak(frozen["peak_reserved_gib"])
    verify_budget(frozen)
    parity = frozen["calibration_cold_reload_max_abs_diff"]
    p.require(set(parity) == set(p.ARMS) and all(
        v == p.GATE["expected_abs_diff"] and v <= p.GATE["max_abs_diff"] for v in parity.values()),
        "calibration cold reload drift")
    studies = {name: p.study_replay(name, base_verified=True) for name in p.STUDIES}
    results = {name: receipt["contrasts"] for name, receipt in studies.items()}
    gate, evaluate = external_modules()
    verdict, _, _ = evaluate_studies(results, gate, evaluate)
    verdict.update(
        mode="MEASURED", studies=results, intersection_64grams=inputs["intersection_64grams"],
        study_peaks_gib={n: study["peak_reserved_gib"] for n, study in studies.items()},
        cold_reload_max_abs_diff=max(study["cold_reload_max_abs_diff"] for study in studies.values()),
        receipts_sha256={n: p.file_hash(p.ROOT / f"{n}.json") for n in studies})
    if check_decision:
        decision = p.read_json(p.ROOT / "decision.json")
        peak = max(frozen["peak_reserved_gib"], *verdict["study_peaks_gib"].values())
        p.require(all(p.canonical(decision[k]) == p.canonical(v) for k, v in verdict.items())
                  and 0 < decision["seconds"] < p.GATE["elapsed_strict_seconds"]
                  and decision["peak_reserved_gib"] == peak
                  and decision["freeze_sha256"] == p.file_hash(p.ROOT / "freeze.json")
                  and decision["preregistration"] == p.preregistration(), "decision or resource drift")
    return verdict


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--fixtures", action="store_true")
    modes.add_argument("--measured", action="store_true")
    print(p.canonical(fixtures() if parser.parse_args().fixtures else replay_measured()))
