#!/usr/bin/env python3
"""Inspect claude entries in model_pareto_db.json and COMPUTE_CREDITS.md (bounded <=20L)."""
import json
from pathlib import Path

HOME = Path.home()
p = HOME / ".gemini/config/plugins/aletheia-research/data/model_pareto_db.json"
d = json.loads(p.read_text(encoding="utf-8"))
print("TOP KEYS:", list(d.keys())[:10])
models = d.get("models", d) if isinstance(d, dict) else d
if isinstance(models, list):
    hits = [m for m in models if "claude" in json.dumps(m).lower() or "opus" in json.dumps(m).lower() or "sonnet" in json.dumps(m).lower()]
    for h in hits[:10]:
        print("MODEL:", h.get("id") or h.get("model"), "| cli:", h.get("cli"), "| tier:", h.get("tier"), "| note:", str(h.get("notes", ""))[:70])
elif isinstance(models, dict):
    for k, v in models.items():
        if any(x in k.lower() for x in ("claude", "opus", "sonnet", "fable")):
            print("KEY:", k, "->", str(v)[:100])
