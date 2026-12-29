"""Replay measured SphereMap losses through the pinned Zoo arithmetic adapters."""
import argparse
import hashlib
import json
from decimal import Decimal
from pathlib import Path
import subprocess
import sys

ZOO_REV = "12907c58c851b70be7a4d9c62547b9feacfb6bfe"
SPLITS = ("wiki", "long", "math", "arc")
EVIDENCE_GROUP = "kernels-pr82-frozen-evaluation"


def write(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zoo", type=Path, required=True)
    parser.add_argument("--study", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    zoo, study, output = map(Path.resolve, (args.zoo, args.study, args.output))
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=zoo, text=True).strip()
    if revision != ZOO_REV or subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=zoo, text=True
    ):
        raise SystemExit("Use the clean, pinned EFMW_Post156_Zoo_Audit checkout.")
    output.mkdir(parents=True, exist_ok=False)
    ledger = output / "ledger.jsonl"

    def cli(*parts):
        command = [sys.executable, "-B", "-m", "research_engine", "--ledger", str(ledger)]
        return json.loads(subprocess.check_output(command + list(map(str, parts)), cwd=zoo, text=True))

    protocol = study / "PROTOCOL.md"
    results = study / "results"
    sources = [protocol, *(results / f"{arm}.json" for arm in ("A", "BEST", "GS1"))]
    # Validate the source files against the study's own recorded digests before computing.
    manifest_path = study / "SHA256SUMS"
    manifest = {}
    for line in manifest_path.read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        manifest[name.lstrip("*").removeprefix("./")] = digest
    source_hashes = {}
    for path in sources:
        name = str(path.relative_to(study))
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != manifest.get(name):
            raise SystemExit(f"Study checksum mismatch for {name}.")
        source_hashes[name] = digest
    measured = {
        arm: json.loads((results / f"{arm}.json").read_text(), parse_float=Decimal)
        for arm in ("A", "BEST", "GS1")
    }
    receipts = []
    source_label = "Moissanite-Labs/kernels PR 82, pinned study PROTOCOL.md and measured results"
    write(output / "provenance.json", {
        "study_revision": "37ff46f2466346297a2ef11310fb5e529bf3920d",
        "zoo_revision": revision, "study_source_sha256": source_hashes,
        "study": "https://github.com/Moissanite-Labs/kernels/pull/82",
    })

    def run(name, animal, data, hypothesis, falsifier, baseline, criterion=None):
        fixture = output / f"{name}-input.json"
        plan_file = output / f"{name}-plan.json"
        digest = write(fixture, data)
        plan = {
            "slot": f"ME-002/FS-EFM/{animal}", "mode": "synthetic", "hypothesis": hypothesis,
            "variables": "Published forward KL in nats per target, or evidence group bookkeeping",
            "assumptions": ["Same published teacher and evaluation split within each contrast"],
            "falsifier": falsifier, "baseline": baseline,
            "known_result": source_label, "evidence_group": EVIDENCE_GROUP,
            "context": {
                key: {"declared": False, "source": source_label + "; retrospective arithmetic replay"}
                for key in ("frozen_before_outcome", "no_target_leakage", "matched_information", "independent_outcome")
            },
            "limitations": [
                "ME-002 and FS-EFM are illustrative registry coordinates only.",
                "The evidence shares one teacher, protocol and run lineage.",
                "BEST versus GS1 changes the initial scales and ridge selection along with update order.",
                "Arithmetic replay does not rerun inference or establish a causal effect.",
            ],
            "criterion": criterion, "input_sha256": digest,
        }
        write(plan_file, plan)
        frozen = cli("freeze", plan_file)
        payload = cli("run", frozen["hash"], fixture)["payload"]
        if payload["status"] != "computed":
            raise RuntimeError(payload)
        receipts.append({"case": name, "output": payload["output"], "criterion": payload["criterion_outcome"]})
        return payload["output"]

    for split in SPLITS:
        for arm in ("A", "GS1"):
            control = measured[arm][split]
            best = measured["BEST"][split]
            if control["targets"] != best["targets"]:
                raise ValueError(f"Target count mismatch for {split}/{arm}.")
            expected = control["kl"] - best["kl"]
            result = run(
                f"{split}-{arm}", "CAT", {"full": float(best["kl"]), "ablated": float(control["kl"])},
                "The signed loss difference is reproducible from the existing measurements.",
                "A sign or value mismatch rejects the replay.", f"{arm}, same evaluation split",
            )
            if abs(Decimal(str(result["penalty"])) - expected) > Decimal("1e-12"):
                raise RuntimeError(f"Independent decimal check failed for {split}/{arm}.")
    group = {"id": EVIDENCE_GROUP, "applicable": True, "polarity": "positive", "veto_on_failure": False}
    result = run(
        "shared-lineage", "TURTLE", {"evidence_groups": [group] * len(SPLITS), "invariant_score": 0},
        "Four evaluation splits from one evidence lineage count once.",
        "Counting multiple groups or promoting the result rejects the replay.",
        "One declared evidence lineage, repeated for four splits",
        {"metric": "groups", "operator": "eq", "value": 1},
    )
    if result["groups"] != 1 or result["label"] != "insufficient":
        raise RuntimeError(result)
    write(output / "summary.json", {"cases": receipts, "registry": cli("verify")})
    print(output / "summary.json")


if __name__ == "__main__":
    main()
