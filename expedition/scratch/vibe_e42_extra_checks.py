#!/usr/bin/env python3
"""Check exact details of external_llm_b_022 vs trap_019, and verify all README numbers."""
import json
import os
from pathlib import Path

SNAP = Path(os.environ["HOME"]) / ".cache/aletheia-snaps/f0_pr90_audit"
STUDY = SNAP / "studies/popper-machine"

corpus = {r["id"]: r for r in (json.loads(l) for l in (STUDY / "corpus/conjectures_corpus.jsonl").read_text().splitlines() if l.strip())}
wits = {r["id"]: r for r in (json.loads(l) for l in (STUDY / "results/falsification_witnesses.jsonl").read_text().splitlines() if l.strip())}
rep = json.loads((STUDY / "results/popper_report.json").read_text())

print("external_llm_b_022 corpus:", json.dumps(corpus["external_llm_b_022"], indent=2))
print("trap_019 corpus:", json.dumps(corpus["trap_019"], indent=2))
print("external_llm_b_022 witness:", json.dumps(wits["external_llm_b_022"], indent=2))
print("trap_019 witness:", json.dumps(wits["trap_019"], indent=2))

# Check triage_env usage in popper_falsifier.py
pf = (STUDY / "popper_falsifier.py").read_text().splitlines()
triage_hits = [(i + 1, l) for i, l in enumerate(pf) if "triage" in l]
print("triage_hits:", triage_hits)

# Check nebius --dry-run with 9999 cents (offline, no network)
import subprocess
env = dict(os.environ, CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1")
r = subprocess.run(
    ["python3", "-I", "-B", str(STUDY / "nebius_batch_adapter.py"), "--dry-run", "--max-budget-cents", "9999"],
    capture_output=True, text=True, env=env
)
print("nebius_dry_run_9999:", {"rc": r.returncode, "stdout": r.stdout.strip(), "stderr": r.stderr.strip()})
