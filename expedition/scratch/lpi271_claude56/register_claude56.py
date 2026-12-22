#!/usr/bin/env python3
"""Register verified claude-opus-5-6 & claude-sonnet-5-6 into model_pareto_db.json and ext_worker_run.py."""

from __future__ import annotations

import json
from pathlib import Path

HOME = Path.home()
PLUGIN = HOME / ".gemini/config/plugins/aletheia-research"
PARETO = PLUGIN / "data/model_pareto_db.json"
RUNNER = PLUGIN / "scripts/ext_worker_run.py"

d = json.loads(PARETO.read_text(encoding="utf-8"))
models = d.get("models", [])
existing_ids = {m.get("id") for m in models}

new_entries = [
    {
        "id": "claude/opus-5-6",
        "cli": "claude",
        "model_arg": "claude-opus-5-6",
        "family": "claude",
        "region": "western",
        "lineage": "north_america",
        "pareto_tier": "P1_high_pareto_workhorse",
        "relative_cost_weight": 12.5,
        "quality_band": "S+",
        "h4_rl_allowed": False,
        "zdr_private_ok": True,
        "off_peak_preferred": False,
        "status": "active",
        "promo": "2x_usage_until_2027-01-03",
        "best_for": [
            "non_rl_systems",
            "pure_lean_init",
            "axiom_free_lean",
            "compiler_dag",
            "ui_web",
            "prose_latex",
            "full_audit",
        ],
        "avoid_for": ["rl_ml", "bio", "unverified_frontier_math_prose"],
        "ro_flags": "--read-only --thinking medium",
        "notes": "LPI-271 verified 13/13 ACCEPTED on claude 2.1.353; 0-axiom [] Lean 4 Cayley-Hamilton + det2_mul + first-shot lucas_pell; set --cwd to target root for RO.",
    },
    {
        "id": "claude/sonnet-5-6",
        "cli": "claude",
        "model_arg": "claude-sonnet-5-6",
        "family": "claude",
        "region": "western",
        "lineage": "north_america",
        "pareto_tier": "P1_high_pareto_workhorse",
        "relative_cost_weight": 1.5,
        "quality_band": "S",
        "h4_rl_allowed": False,
        "zdr_private_ok": True,
        "off_peak_preferred": False,
        "status": "active",
        "promo": "2x_usage_until_2027-01-03",
        "best_for": [
            "non_rl_systems",
            "pure_lean_init",
            "delta_audit",
            "ui_web",
            "prose_latex",
            "full_audit",
        ],
        "avoid_for": ["rl_ml", "bio", "unverified_frontier_math_prose"],
        "ro_flags": "--read-only --thinking low",
        "notes": "LPI-271 verified 13/13 ACCEPTED on claude 2.1.353; first-shot Lean 4 lucas_pell + [propext] Cayley-Hamilton; fast workhorse.",
    },
]

added = []
for entry in new_entries:
    if entry["id"] not in existing_ids:
        models.append(entry)
        added.append(entry["id"])

d["models"] = models
d["updated"] = "2026-12-21"
qs = d.get("quality_scores", {})
if isinstance(qs, dict):
    qs["claude/opus-5-6"] = max(qs.get("claude/opus-5-5", 95), 97)
    qs["claude/sonnet-5-6"] = max(qs.get("claude/sonnet-5-5", 90), 93)
    d["quality_scores"] = qs

PARETO.write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")

# Update default claude model in ext_worker_run.py
runner_src = RUNNER.read_text(encoding="utf-8")
old_def = '    "claude": "claude-opus-5-5",'
new_def = '    "claude": "claude-opus-5-6",'
runner_updated = False
if old_def in runner_src:
    RUNNER.write_text(runner_src.replace(old_def, new_def, 1), encoding="utf-8")
    runner_updated = True

print(f"ADDED_MODELS={added} RUNNER_DEFAULT_UPDATED={runner_updated}")
