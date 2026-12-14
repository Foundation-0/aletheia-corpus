#!/usr/bin/env python3
"""Verify exact survivor tags, traps, README lines/examples/brackets, and line numbers."""
import collections
import json
import os
from pathlib import Path

SNAP = Path(os.environ["HOME"]) / ".cache/aletheia-snaps/f0_pr90_audit"
STUDY = SNAP / "studies/popper-machine"

corpus = [json.loads(l) for l in (STUDY / "corpus/conjectures_corpus.jsonl").read_text().splitlines() if l.strip()]
wits = [json.loads(l) for l in (STUDY / "results/falsification_witnesses.jsonl").read_text().splitlines() if l.strip()]
surv_obj = json.loads((STUDY / "results/survivors_queue.json").read_text())
surv = surv_obj["survivors"] if isinstance(surv_obj, dict) else surv_obj
rep = json.loads((STUDY / "results/popper_report.json").read_text())

wit_by_id = {w["id"]: w for w in wits}
corp_by_id = {c["id"]: c for c in corpus}
surv_by_id = {s["id"]: s for s in surv}

traps = [c for c in corpus if c.get("source") == "planted_false_trap"]
traps_killed = [t["id"] for t in traps if t["id"] in wit_by_id]

ver_status = collections.Counter(s.get("verification_status") for s in surv)
nov_tag = collections.Counter(s.get("novelty_tag") for s in surv)
lean_has_sorry = sum(1 for s in surv if "sorry" in str(s.get("lean4_36_obligation", "")))
lean_f2_lt = sum(1 for s in surv if "C.k < C.n" in str(s.get("lean4_36_obligation", "")))

# Check README exact lines and all IDs mentioned in README
readme_lines = (STUDY / "README.md").read_text().splitlines()
import re
readme_ids = sorted(set(re.findall(r"\b(?:external_llm_[ab]_\d+|sym_\d+|trap_\d+|gram_\d+|fwht_\d+|nt_\d+|code_\d+)\b", "\n".join(readme_lines))))
readme_id_info = {}
for rid in readme_ids:
    c = corp_by_id.get(rid)
    w = wit_by_id.get(rid)
    s = surv_by_id.get(rid)
    readme_id_info[rid] = {
        "in_corpus": c is not None,
        "domain": (c or {}).get("domain"),
        "expr": f"{(c or {}).get('lhs_expr')} {(c or {}).get('op')} {(c or {}).get('rhs_expr')}" if c else None,
        "confidence": (c or {}).get("confidence"),
        "status": "FALSIFIED" if w else ("SURVIVED" if s else "MISSING"),
        "wit_lhs": (w or {}).get("lhs_val"),
        "wit_rhs": (w or {}).get("rhs_val"),
        "wit_raw": (w or {}).get("witness_raw"),
        "pareto": (s or {}).get("is_pareto_sharp") if s else None,
    }

# Exact line numbers for key items
def grep_lines(relpath, substrs):
    lines = (SNAP / relpath).read_text().splitlines()
    hits = {}
    for s in substrs:
        hits[s] = [(i + 1, l) for i, l in enumerate(lines) if s in l]
    return hits

print(json.dumps({
    "traps_total": len(traps),
    "traps_killed": len(traps_killed),
    "survivor_verification_status": dict(ver_status),
    "survivor_novelty_tag": dict(nov_tag),
    "survivor_lean_has_sorry": lean_has_sorry,
    "survivor_lean_f2_k_lt_n": lean_f2_lt,
    "readme_ids": readme_id_info,
    "line_checks": {
        "workflow": grep_lines(".github/workflows/popper-machine.yml", ["checkout@", "setup-python@", "permissions", "persist-credentials"]),
        "check_sh": grep_lines("studies/popper-machine/check.sh", ["-lm", "gcc", "test_popper_mutations"]),
        "readme": grep_lines("studies/popper-machine/README.md", ["sym2_pd", "covering_mod", "kuramoto_3cycle", "high-confidence", "external_llm_a_054", "2,928", "unique"]),
        "pr_body": grep_lines("PR_90_BODY.md", ["2,928", "unique", "covering_mod", "kuramoto_3cycle"]),
        "run_py": grep_lines("studies/popper-machine/run_popper_machine.py", ["C.k < C.n", "re.compile", "float(", "f2_linear_code", "sidon_set"]),
        "popper_c": grep_lines("studies/popper-machine/src/popper_falsifier.c", ["q4_rel_mse_c", "build_env_fwht", "x_l4", "l1p", "rat_make(", "float", "double", "math.h"]),
        "nebius": grep_lines("studies/popper-machine/nebius_batch_adapter.py", ["HARD_MAX_BUDGET_CENTS", "dry_run", "NEBIUS_API_BASE", "max_budget_cents"]),
    }
}, indent=2))
