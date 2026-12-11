import json
import os
import re
import subprocess

TEXT_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse2_texts"
PAPERS = [
    ("2610.27699", "E8-QAT: Efficient 2-Bit Quantization-Aware Training with Implicit Lattice Codebooks"),
    ("2611.08363", "StrataFlux: Memory-Hierarchy-Native Low-Bit LLM Inference"),
    ("2612.lean-hardware-verification-adversarial-audit", "Kernel Acceptance Is Not Enough: Adversarial Vacuity and Mutation Auditing for an Agentic Lean 4 Hardware-Verification Workflow"),
    ("2609.30362", "Informational and algebraic renormalization group"),
    ("2612.15239", "Constant sums of powered distances on a circle and the Nikolov-Rafailov conjecture"),
]

results = {}
for pid, title in PAPERS:
    fpath = os.path.join(TEXT_DIR, f"{pid}.txt")
    cmd = [
        "python3", "-I", "-B",
        "[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py",
        "--title", title,
        "--file", fpath,
        "--top-k", "8",
        "--json",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        print(f"ERR {pid}: rc={proc.returncode} stderr={proc.stderr[:300]}")
        continue
    data = json.loads(proc.stdout)
    results[pid] = data
    print("=" * 80)
    print(f"INTERPOSE: {pid} — {title}")
    print("  pillars:", data.get("pillar_hits") or data.get("pillars") or {k: v for k, v in data.items() if "pillar" in k})
    hits = data.get("rag_hits") or data.get("top_hits") or data.get("hits") or []
    print(f"  rag_hits ({len(hits)}):")
    for h in hits[:6]:
        if isinstance(h, dict):
            print("   ", {k: h[k] for k in list(h.keys())[:5] if k != "snippet"})
        else:
            print("   ", str(h)[:140])
    # Also print top-level keys once
    if pid == PAPERS[0][0]:
        print("  [JSON keys]:", list(data.keys()))

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse2_interpose_raw.json", "w") as f:
    json.dump(results, f, indent=2)
