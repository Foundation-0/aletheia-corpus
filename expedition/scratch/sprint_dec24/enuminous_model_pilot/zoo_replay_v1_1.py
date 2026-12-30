"""External, local-only replay. No redistribution of Zoo or the source-aware gate."""
import argparse
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1")
HERE = Path(__file__).resolve().parent
PORTAL = HERE.parent / "portal_enuminous"
ZOO = PORTAL / "clones/EFMW_Post156_Zoo_Audit"
REV = "12907c58c851b70be7a4d9c62547b9feacfb6bfe"


def check(ok, error):
    if not ok:
        raise ValueError(error)


def hexdigest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def external_modules():
    revision = subprocess.check_output(["git", "-C", ZOO, "rev-parse", "HEAD"], text=True)
    check(revision.strip() == REV, "Zoo revision drift")
    for filename in ("__init__.py", "kernels.py", "catalog.py"):
        rel = "research_engine/" + filename
        pinned = subprocess.check_output(["git", "-C", ZOO, "show", REV + ":" + rel])
        check((ZOO / rel).read_bytes() == pinned, "Zoo code drift")
    subprocess.run(["git", "-C", ZOO, "diff", "--exit-code", "--quiet", REV, "--",
                    "research_engine/data"], check=True)
    gate = PORTAL / "inbound_upgrades/lineage_applicability_gate.py"
    check(hexdigest(gate) == "25dc2e74cad381168fed9a630c48f62e9756aa82022c70742ea08c0fc0863753",
          "gate source drift")
    sys.path[:0] = [str(HERE), str(gate.parent), str(ZOO)]
    import pilot_stage1_v1_1 as pilot
    import lineage_applicability_gate as gate_api
    from research_engine.kernels import evaluate
    return pilot, gate_api, evaluate


def replay(fixtures):
    p, gate, evaluate = external_modules()
    _, inputs = p.load_inputs()
    if not fixtures:
        frozen = json.loads((p.ROOT / "freeze.json").read_bytes())
        check(frozen["inputs"] == inputs and frozen["script"] == p.SCRIPT
              and frozen["spec"] == p.SPEC, "run drift")
        for arm in p.ARMS:
            check(hexdigest(p.ROOT / (arm + ".safetensors")) == frozen["models"][arm], arm)
    results, rows, premises, cats = {}, [], {}, {}
    for name, lock in p.LOCKS.items():
        plan = p.read_plan(name)
        if fixtures:
            per_row = {arm: [val] * plan["count"] for arm, val in
                       (("plain", 1.04), ("sham", 1.03), ("lag", 1.0))}
        else:
            receipt = json.loads((p.ROOT / (name + ".json")).read_bytes())
            check(receipt == p.score_study(name), "independent cold replay mismatch")
            per_row = receipt["rows"]
        pairs = p.contrasts(plan, per_row)
        results[name] = pairs
        cats[name] = {arm: evaluate("CAT", item["CAT"]) for arm, item in pairs.items()}
        for arm, item in pairs.items():
            check(abs(cats[name][arm]["penalty"] - item["gain"]) < 1e-12, "CAT arithmetic")
        source = gate.Source(plan["root"], plan["sha256"], plan["seed"],
                             hashlib.sha256(bytes(range(256))).hexdigest(), plan["cut"], lock)
        premises[lock] = "verified"
        rows.append(gate.Evidence(name, source, str(min(v["gain"] for v in pairs.values())),
                                  True, ((lock,),)))
    summary = p.summarize(results)
    verdict = evaluate("TURTLE", summary["TURTLE"])
    status = gate.assess(rows, premises, scope="study")
    check(status.effective_lineages == 3 and verdict["groups"] == 3, "lineage collapse")
    if fixtures:
        check(status.status == "accepted" and verdict["label"] == "supported", "positive fixture")
        # A aliases B by raw bytes and B aliases C by study. All three must merge.
        bridge = replace(rows[1].source, artifact_sha256=rows[0].source.artifact_sha256,
                         study=rows[2].source.study)
        clones = [rows[0], replace(rows[1], source=bridge), rows[2]]
        check(gate.assess(clones, premises).status == "vetoed_single_lineage", "alias bypass")
        check(gate.assess(rows, {}).status == "proposed", "unresolved premise bypass")
        one = dict(summary["TURTLE"], evidence_groups=summary["TURTLE"]["evidence_groups"][:1] * 3)
        check(evaluate("TURTLE", one)["label"] == "insufficient", "cloned votes")
        for val in (1.0, .99):
            per_row["plain"] = [val] * plan["count"]
            results[name] = p.contrasts(plan, per_row)
            bad = p.summarize(results)
            check(bad["outcome"] == "KILL", "nonpositive gain")
        check(evaluate("TURTLE", bad["TURTLE"])["veto"], "negative veto")
        return dict(mode="SYNTHETIC_ONLY", zoo=REV, positive_fixture="PASS", alias_veto="PASS",
                    duplicate_vote="PASS", zero_and_negative="PASS", unknown_premise="PASS",
                    groups=status.effective_lineages, measured=False)
    decision = json.loads((p.ROOT / "decision.json").read_bytes())
    check(all(decision[k] == v for k, v in summary.items()), "decision mismatch")
    check(decision["seconds"] < p.GATE["seconds"] and decision["peak_reserved_gib"]
          == frozen["peak_reserved_gib"] <= p.GATE["peak_gib"], "resource gate")
    ok = (summary["outcome"] == "REVIEW_FOR_PROMOTION" and status.status == "accepted"
          and verdict["label"] == "supported")
    return dict(mode="MEASURED", CAT=cats, TURTLE=verdict, study_gate=status.status, zoo=REV,
                outcome="REVIEW_FOR_PROMOTION" if ok else "KILL")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--fixtures", action="store_true")
    modes.add_argument("--measured", action="store_true")
    print(json.dumps(replay(parser.parse_args().fixtures), sort_keys=True))
