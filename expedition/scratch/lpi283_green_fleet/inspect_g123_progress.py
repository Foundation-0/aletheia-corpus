#!/usr/bin/env python3
"""Summarize partial progress and saved work from G1-G3 Opus 5.6 runs."""
import json
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet")
for sub, logname in [
    ("erdos23_k5", "lpi283_g1_opus56.log"),
    ("brouwer_k3", "lpi283_g2_opus56.log"),
    ("frankl_frontier", "lpi283_g3_opus56.log"),
]:
    d = BASE / sub
    print(f"=== {sub} ===")
    files = sorted(str(p.relative_to(d)) for p in d.rglob("*") if p.is_file() and p.name != logname)
    print("files:", files[:12])
    texts = []
    for ln in (d / logname).read_text(encoding="utf-8", errors="replace").splitlines():
        if not ln.startswith("{"):
            continue
        try:
            obj = json.loads(ln)
        except json.JSONDecodeError:
            continue
        if obj.get("type") == "assistant":
            parts = [b.get("text", "") for b in obj.get("message", {}).get("content", []) if isinstance(b, dict) and b.get("type") == "text"]
            s = " ".join("".join(parts).split())
            if s:
                texts.append(s)
    print(f"assistant_text_turns={len(texts)}")
    for t in texts[-2:]:
        print("  LAST:", t[:240])
