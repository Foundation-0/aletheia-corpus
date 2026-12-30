"""Offline replay of Blueprint C receipts through pinned Post156 and inbound lineage."""
import argparse
from dataclasses import replace
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pilot_c_stage1_v1_1 as p

PORTAL = p.HERE.parent.parent / "portal_enuminous"
ZOO = PORTAL / "clones" / "EFMW_Post156_Zoo_Audit"
REV = "12907c58c851b70be7a4d9c62547b9feacfb6bfe"
GATE_HASH = "25dc2e74cad381168fed9a630c48f62e9756aa82022c70742ea08c0fc0863753"


def external():
    revision = subprocess.check_output(["git", "-C", ZOO, "rev-parse", "HEAD"], text=True)
    p.require(revision.strip() == REV, "Post156 revision drift")
    for name in ("__init__.py", "kernels.py", "catalog.py"):
        rel = "research_engine/" + name
        pinned = subprocess.check_output(["git", "-C", ZOO, "show", REV + ":" + rel])
        p.require((ZOO / rel).read_bytes() == pinned, "Post156 source drift")
    subprocess.run(["git", "-C", ZOO, "diff", "--exit-code", "--quiet", REV, "--",
                    "research_engine/data"], check=True)
    gate_file = PORTAL / "inbound_upgrades" / "lineage_applicability_gate.py"
    p.require(p.sha(gate_file) == GATE_HASH, "inbound lineage gate drift")
    sys.path[:0] = [str(gate_file.parent), str(ZOO)]
    import lineage_applicability_gate as gate
    from research_engine.kernels import evaluate
    return gate, evaluate


def fixture_rows(name, random_offset=.001, unrotated_offset=.0014, nll_offset=.001):
    return [
        dict(index=index, tokens=21, arms={
            "rot_rsi": dict(kl=.01 + (i % 7) / 1e4, nll=2.0 + i / 1e4),
            "rot_random": dict(kl=.01 + (i % 9) / 1e4 + random_offset,
                               nll=2.0 + i / 1e4 + nll_offset),
            "unrotated_lut4": dict(kl=.01 + (i % 8) / 1e4 + unrotated_offset,
                                   nll=2.0 + i / 1e4 + nll_offset),
        })
        for i, index in enumerate(p.CFG["studies"][name]["indices"])
    ]


def evaluate_studies(reports):
    gate, evaluate = external()
    p.require(set(reports) == set(p.CFG["studies"]), "missing or extra studies")
    pairs, cats, rows, premises = {}, {}, [], {}
    for name, spec in p.CFG["studies"].items():
        report = reports[name]
        p.require(report["lock"] == spec["lock"] and report["name"] == name, "study receipt drift")
        pairs[name] = p.contrasts(name, report["rows"])
        cats[name] = {arm: evaluate("CAT", v["CAT"]) for arm, v in pairs[name].items()}
        for arm, item in pairs[name].items():
            p.require(abs(cats[name][arm]["penalty"] - item["gain"]) < 1e-12, "CAT drift")
        source = gate.Source(spec["root"], spec["artifact"], spec["seed"],
                             p.CFG["base"]["metadata_sha256"]["tokenizer.json"],
                             p.study_plan(name)["cut"], spec["study"])
        premises[spec["lock"]] = "verified"
        rows.append(gate.Evidence(name, source, str(min(v["gain"] for v in pairs[name].values())),
                                  True, ((spec["lock"],),)))
    summary = p.summarize(pairs)
    status = gate.assess(rows, premises, scope="study", min_lineages=p.GATE["turtle_positives_min"])
    groups = []
    for group_id, members in status.groups:
        gain = min(summary["gains"][name] for name in members)
        polarity = "positive" if gain > 0 else ("negative" if gain < 0 else "neutral")
        groups.append(dict(id=group_id, applicable=True, veto_on_failure=True, polarity=polarity))
    z = [math.tanh(g / p.GATE["turtle_scale"]) for g in summary["gains"].values()]
    score = statistics.mean(z) * (1 - min(1, statistics.pstdev(z)))
    turtle_input = dict(evidence_groups=groups, invariant_score=score,
                        minimum_groups=p.GATE["turtle_positives_min"],
                        support_threshold=p.GATE["turtle_score_min"])
    verdict = evaluate("TURTLE", turtle_input)
    passed = (summary["statistical_pass"] and score >= p.GATE["turtle_score_min"]
              and verdict["label"] == p.GATE["turtle_label"]
              and verdict["positive_groups"] >= p.GATE["turtle_positives_min"]
              and int(verdict["veto"]) == p.GATE["turtle_vetoes"]
              and status.status == p.GATE["lineage_status"])
    return dict(**summary, pairs=pairs, CAT=cats, TURTLE=verdict, turtle_input=turtle_input,
                study_gate=status.status, lineages=status.effective_lineages, zoo=REV,
                evidence_pass=passed)


def resource_checks(frozen, reports, peak, seconds):
    basis = frozen["basis_checks"]
    timing = frozen["timing"]
    p.require(set(basis) == set(p.ARMS[:2]), "basis checks missing")
    valid_timing = set(timing["samples"]) == {"forward_128", "cached_decode_1"}
    for mode, samples in timing["samples"].items():
        valid_timing &= set(samples) == set(p.ARMS)
        for arm, data in samples.items():
            valid_timing &= (len(data) == p.CFG["evaluation"]["timing_iters_per_arm"]
                             and all(math.isfinite(x) and x > 0 for x in data)
                             and statistics.median(data) == timing["medians_seconds"][mode][arm])
    fwd = timing["medians_seconds"]["forward_128"]
    decode = timing["medians_seconds"]["cached_decode_1"]
    valid_timing &= all(timing["forward_throughput_ratio"][arm] == fwd["unrotated_lut4"] / fwd[arm]
                        and timing["cached_decode_overhead_ratio"][arm]
                        == decode[arm] / decode["unrotated_lut4"] for arm in p.ARMS[:2])
    return dict(
        s16=(frozen["fiber_fixture"]["bitwise"] is True
             and frozen["fiber_fixture"]["max_abs_diff"] == p.GATE["s16_max_abs_diff"]
             and all(r["s16_max_abs_diff"] == p.GATE["s16_max_abs_diff"]
                     and r["bitwise_cold_reload"] is True for r in reports.values())),
        orthogonality=all(0 <= v["orthogonality_inf"] < p.GATE["orthogonality_inf_strict_max"]
                          for v in basis.values()),
        fp32_identity=all(0 <= v["fp32_normalized_error"] <= p.GATE["fp32_normalized_error_max"]
                          for v in basis.values()),
        foldability=all(0 <= v["dense_inverse_fold_normalized_error"]
                        <= p.GATE["fp32_normalized_error_max"]
                        and v["swiglu_noncommutation_max_abs"] > 0 for v in basis.values()),
        latency=(valid_timing and all(timing["forward_throughput_ratio"][a]
                                     >= p.GATE["throughput_ratio_min"] for a in p.ARMS[:2])),
        elapsed=0 < seconds < p.GATE["elapsed_seconds_strict_max"],
        vram=(peak == max(frozen["stage_peak_reserved_gib"],
                          *(r["peak_reserved_gib"] for r in reports.values()))
              and 0 < peak <= p.GATE["peak_reserved_gib_max"]),
        overlap=frozen["inputs"]["overlap_64grams"] == p.GATE["overlap_64grams"],
        finite=frozen["finite_teacher_parameters"] is True,
    )


def verify_search(frozen):
    trace = p.checked_json(p.ROOT / "search.json", frozen["search_sha256"])
    angles = p.checked_json(p.ROOT / "angles.json", frozen["angles_sha256"])
    arms = p.ARMS[:2]
    budget = p.CFG["search"]["proposals_per_rotated_arm"]
    p.require(set(trace["traces"]) == set(arms)
              and all(len(trace["traces"][a]) == budget + 1 for a in arms), "search budget drift")
    recorded = iter([row["kl"] for arm in arms for row in trace["traces"][arm]])
    initial = ([p.CFG["search"]["initial_coordinate"]]
               * (len(p.BASIS["linear_modules"]) * p.BASIS["angles_per_layer"]))
    champions, regenerated = p.search(initial, lambda _vector: next(recorded), budget)
    p.require(regenerated == trace["traces"] and dict(champions, unrotated_lut4=None) == angles,
              "search proposal, acceptance, or champion drift")
    p.require(math.isfinite(trace["unrotated_calibration_kl"]), "nonfinite baseline calibration")


def measured():
    p.require(p.ROOT.resolve() == Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1"),
              "unexpected output root")
    decision = json.loads((p.ROOT / "supplement.json").read_bytes())
    frozen = p.checked_json(p.ROOT / "freeze.json", decision["freeze_sha256"])
    _, inputs = p.load_inputs()
    expected_code = {name: p.sha(p.HERE / name) for name in
                     ("pilot_c_stage1_v1_1.py", "stage1_runtime_v1_1.py", "zoo_replay_c_v1_1.py", "stage1_c_v1_1.json")}
    p.require(inputs == frozen["inputs"] and frozen["files"] == expected_code, "freeze drift")
    p.require(set(frozen["models"]) == set(p.ARMS), "frozen arms drift")
    for arm, expected in frozen["models"].items():
        p.require(p.sha(p.ROOT / (arm + ".safetensors")) == expected, "frozen model drift")
    verify_search(frozen)
    p.require(frozen["fixed_angles"] == [0] * 16 and
              p.sha(p.ROOT / "fixed_hadamard_sign.safetensors") == frozen["fixed_sha256"],
              "fixed diagnostic drift")
    reports = {name: p.checked_json(p.ROOT / (name + ".json"), decision["receipts"][name])
               for name in p.CFG["studies"]}
    p.require(all(r["device"] == "cuda" and r["freeze_sha256"] == decision["freeze_sha256"]
                  for r in reports.values()), "study freeze or backend drift")
    p.require(frozen["gpu"] == decision["gpu"], "recorded hardware drift")
    for name, report in reports.items():
        p.require(len(report["fixed_hadamard_sign"]) == len(report["teacher_nll"])
                  == len(report["rows"]) and report["s16_all_rows"]
                  == dict(decode=0.0, logits=0.0, kl=0.0, nll=0.0), "diagnostic receipt drift")
        p.canonical(report)
    p.canonical(frozen)
    p.canonical(decision)
    result = evaluate_studies(reports)
    checks = resource_checks(frozen, reports, decision["peak_reserved_gib"], decision["seconds"])
    outcome = "REVIEW_FOR_PROMOTION" if result["evidence_pass"] and all(checks.values()) else "KILL"
    p.require(all(decision[k] == v for k, v in dict(**result, checks=checks, outcome=outcome).items()),
              "recorded decision drift")
    return dict(mode="measured_receipt_replay", **result, checks=checks, outcome=outcome)


def fixtures():
    _, inputs = p.load_inputs()
    gate, evaluate = external()
    reports = {name: dict(name=name, lock=spec["lock"], rows=fixture_rows(name))
               for name, spec in p.CFG["studies"].items()}
    good = evaluate_studies(reports)
    p.require(good["evidence_pass"] and good["lineages"] == 3, "positive fixture failed")
    premises, evidence = {}, []
    for name, spec in p.CFG["studies"].items():
        premises[spec["lock"]] = "verified"
        source = gate.Source(spec["root"], spec["artifact"], spec["seed"], "a" * 64,
                             name, spec["study"])
        evidence.append(gate.Evidence(name, source, "0.001", True, ((spec["lock"],),)))
    bridge = replace(evidence[1].source, artifact_sha256=evidence[0].source.artifact_sha256,
                     study=evidence[2].source.study)
    aliases = [evidence[0], replace(evidence[1], source=bridge), evidence[2]]
    p.require(gate.assess(aliases, premises).status == "vetoed_single_lineage", "alias bypass")
    p.require(gate.assess(evidence, {}).status == "proposed", "unresolved premise bypass")
    duplicated = dict(good["turtle_input"],
                      evidence_groups=good["turtle_input"]["evidence_groups"][:1] * 3)
    p.require(evaluate("TURTLE", duplicated)["label"] == "insufficient", "cloned vote bypass")
    name = "gsm"
    tied = fixture_rows(name)
    for row in tied:
        row["arms"]["rot_random"]["kl"] = row["arms"]["rot_rsi"]["kl"]
    reports[name]["rows"] = tied
    p.require(not evaluate_studies(reports)["evidence_pass"], "zero-gain bypass")
    reports[name]["rows"] = fixture_rows(name, random_offset=-.001)
    bad = evaluate_studies(reports)
    p.require(not bad["evidence_pass"] and bad["TURTLE"]["veto"], "negative-veto bypass")
    reports[name]["rows"] = fixture_rows(name, nll_offset=-.001)
    p.require(not evaluate_studies(reports)["evidence_pass"], "NLL-regression bypass")
    return dict(mode="synthetic_only", status="PASS", zoo=REV, lineages=good["lineages"],
                checks=["positive", "transitive_alias", "unresolved_premise", "duplicate_vote",
                        "zero_gain", "negative_veto", "nll_regression"],
                overlap_64grams=inputs["overlap_64grams"])


if __name__ == "__main__":
    os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--fixtures", action="store_true")
    modes.add_argument("--measured", action="store_true")
    print(p.canonical(fixtures() if parser.parse_args().fixtures else measured()))
