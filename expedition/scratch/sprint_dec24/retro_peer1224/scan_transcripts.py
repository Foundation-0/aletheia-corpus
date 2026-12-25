#!/usr/bin/env python3
"""Read-only scanner for live session transcripts; writes only into retro_peer1224/."""
import json, re, sys, os, hashlib
from collections import Counter

LOGS = "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs"
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224"

TERMS = [
    "silc", "18109461", "39302", "12-24", "more/", "glial", "llg", "ewald",
    "othello", "edax", "q1.15", "r_stick", "d_4", "barrington", "spinor",
    "pingpong", "householder", "fp_loss", "w8a8", "looped", "symplectic",
    "c++20", "neon", "u(2)", "su(2)", "laplacian", "carrier", "jepa",
    "platonic", "q1_15", "81.92m", "2.108", "0.0008", "-0.183", "88.2%",
    "73%", "18.3", "s_act", "ket-bra", "ketbra", "descent", "sprint_dec24",
]
PAT = re.compile("|".join(re.escape(t) for t in TERMS), re.IGNORECASE)

def snippet(text, m, radius=320):
    a = max(0, m.start() - radius)
    b = min(len(text), m.end() + radius)
    return text[a:b].replace("\r", " ").replace("\n", "\\n")

def main():
    counts = Counter()
    per_file = Counter()
    hits = []
    for fn in ["transcript.jsonl", "transcript_full.jsonl"]:
        p = os.path.join(LOGS, fn)
        with open(p, "r", encoding="utf-8", errors="replace") as f:
            for lineno, line in enumerate(f, 1):
                if not PAT.search(line):
                    continue
                try:
                    obj = json.loads(line)
                except Exception:
                    continue
                content = obj.get("content")
                if isinstance(content, list):
                    content = json.dumps(content, ensure_ascii=False)
                if not isinstance(content, str):
                    content = json.dumps(obj, ensure_ascii=False)
                matches = list(PAT.finditer(content))
                if not matches:
                    continue
                per_file[fn] += 1
                terms_here = Counter(m.group(0).lower() for m in matches)
                counts.update(terms_here)
                # Only keep first 8 snippet windows per line to bound size
                windows = []
                used = set()
                for m in matches:
                    bucket = m.start() // 700
                    if bucket in used or len(windows) >= 8:
                        continue
                    used.add(bucket)
                    windows.append({"term": m.group(0), "snippet": snippet(content, m)})
                hits.append({
                    "file": fn, "line": lineno,
                    "step": obj.get("step_index"), "source": obj.get("source"),
                    "type": obj.get("type"), "created_at": obj.get("created_at"),
                    "len": len(content), "terms": dict(terms_here),
                    "windows": windows,
                })
    with open(os.path.join(OUT, "transcript_keyword_hits.jsonl"), "w", encoding="utf-8") as f:
        for h in hits:
            f.write(json.dumps(h, ensure_ascii=False) + "\n")
    summary = {"per_file_lines": dict(per_file), "total_hit_lines": len(hits), "term_counts": dict(counts)}
    with open(os.path.join(OUT, "transcript_scan_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print(json.dumps(summary, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
