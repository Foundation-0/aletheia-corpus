#!/usr/bin/env python3
import json, sys, re
HITS = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/transcript_keyword_hits.jsonl"
terms = [t.lower() for t in sys.argv[1].split(",")]
limit = int(sys.argv[2]) if len(sys.argv) > 2 else 60
mode = sys.argv[3] if len(sys.argv) > 3 else "any"
seen = set()
out = 0
with open(HITS, encoding="utf-8") as f:
    for line in f:
        h = json.loads(line)
        ht = set(h["terms"])
        if mode == "all" and not all(t in ht for t in terms):
            continue
        if mode == "any" and not any(t in ht for t in terms):
            continue
        key = (h["file"], h["step"])
        if key in seen:
            continue
        seen.add(key)
        wins = [w for w in h["windows"] if any(t in w["term"].lower() for t in terms)]
        if not wins:
            continue
        print(f"=== {h['file']}:{h['line']} step={h['step']} src={h['source']} type={h['type']} ts={h['created_at']} terms={sorted(ht)}")
        for w in wins[:4]:
            print(f"  [{w['term']}] {w['snippet'][:700]}")
        out += 1
        if out >= limit:
            break
print(f"-- matched {out} lines --")
