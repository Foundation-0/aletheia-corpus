#!/usr/bin/env python3
"""W18-R3 step 2: scan the 67-card snapshot for residual stale patterns.

Reports, per repo: sili* hits (excluding heritage 'Silicon Concordat'),
transverse-interp hits, internal-ID hits and /home/ path hits, with short
contexts so the cleanup can be done deliberately rather than blindly.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
SNAP = CAMPAIGN / "W18R3_CARDS_SNAPSHOT.json"

SILI_RE = re.compile(r"(?i)\bsili(?!con\s*cordat)")
TRANSVERSE_RE = re.compile(r"(?i)transverse-interp")
INTERNAL_RE = re.compile(
    r"\b(LPI|SOP|CS|EXP-Q|KG|AUDIT|W18|W17|W16)-\d+\b|\bW1[0-9]-[A-Z]|\bTrack[ -]S\d|\bLPI-2\d\d\b"
)
HOME_RE = re.compile(r"/home/")


def contexts(text: str, rx: re.Pattern, width: int = 60) -> list[str]:
    out = []
    for m in rx.finditer(text):
        a, b = max(0, m.start() - width), min(len(text), m.end() + width)
        snippet = text[a:b].replace("\n", "\\n")
        out.append(snippet)
    return out


def main() -> None:
    snap = json.loads(SNAP.read_text())
    total = {"sili": 0, "transverse": 0, "internal": 0, "home": 0}
    flagged = []
    for r in snap["repos"]:
        text = r.get("readme") or ""
        hits = {
            "sili": contexts(text, SILI_RE),
            "transverse": contexts(text, TRANSVERSE_RE),
            "internal": contexts(text, INTERNAL_RE),
            "home": contexts(text, HOME_RE),
        }
        counts = {k: len(v) for k, v in hits.items()}
        for k, v in counts.items():
            total[k] += v
        if any(counts.values()):
            flagged.append((r["repo_id"], counts, hits))

    print(f"repos with any residual: {len(flagged)}/67")
    print(f"totals: {total}")
    for repo_id, counts, hits in flagged:
        print(f"\n=== {repo_id}  {counts}")
        for kind in ("sili", "transverse", "internal", "home"):
            for ctx in hits[kind][:12]:
                print(f"  [{kind}] ...{ctx}...")


if __name__ == "__main__":
    main()
