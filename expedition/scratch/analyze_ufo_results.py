#!/usr/bin/env python3
"""Analyze are-ufos-real reference_results.csv across all 18 treatments (144 runs)."""
import csv
from collections import defaultdict
from pathlib import Path

raw_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/122/output.txt")
lines = raw_path.read_text(encoding="utf-8").splitlines()
idx = next(i for i, l in enumerate(lines) if l.startswith("protocol,seed,"))
rows = list(csv.DictReader(lines[idx:]))

def km_median(obs):
    surv = 1.0
    for t in sorted({t for t, e in obs if e}):
        at_risk = sum(ot >= t for ot, _ in obs)
        ev = sum(ot == t and e for ot, e in obs)
        surv *= 1.0 - ev / at_risk
        if surv <= 0.5:
            return t
    return None

groups = defaultdict(list)
for r in rows:
    key = (r["weight_decay"], r["family"] or "-", r["modality"] or "-", r["treatment"])
    ev = bool(int(r["event"]))
    t = int(float(r["grok_step"] if ev else r["stop_step"]))
    groups[key].append((t, ev, int(r["seed"])))

print(f"Total rows: {len(rows)}, Treatments: {len(groups)}")
for key in sorted(groups.keys(), key=lambda k: (float(k[0]), k[1], k[2], k[3])):
    obs = [(t, e) for t, e, _ in groups[key]]
    grokked = sum(e for _, e in obs)
    med = km_median(obs)
    times = [f"{t}{'' if e else '*'}" for t, e, _ in sorted(groups[key], key=lambda x: x[2])]
    print(f"WD={key[0]:4s} | {key[1]:14s} | {key[2]:9s} | {key[3]:9s} | grok={grokked}/{len(obs)} | KM_med={str(med):>7s} | seeds={times}")
