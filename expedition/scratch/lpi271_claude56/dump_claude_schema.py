#!/usr/bin/env python3
"""Print exact JSON schema of claude/opus-5-5 in model_pareto_db.json."""
import json
from pathlib import Path

p = Path.home() / ".gemini/config/plugins/aletheia-research/data/model_pareto_db.json"
d = json.loads(p.read_text(encoding="utf-8"))
for m in d.get("models", []):
    if m.get("cli") == "claude":
        print(json.dumps(m, indent=2))
print("QUALITY_SCORES_CLAUDE:", {k: v for k, v in d.get("quality_scores", {}).items() if "claude" in k or "opus" in k or "sonnet" in k})
