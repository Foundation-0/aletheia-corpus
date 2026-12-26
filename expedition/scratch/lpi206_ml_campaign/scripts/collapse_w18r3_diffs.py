#!/usr/bin/env python3
"""W18-R3 review helper: collapse the 67 card diffs into unique changed-line
pairs, and list structural hunks (unequal -/+ counts) for manual reading."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
WORK = CAMPAIGN / "w18r3_work"


def main() -> None:
    pairs: Counter[tuple[str, str]] = Counter()
    structural: list[str] = []
    for diff in sorted((WORK / "diffs").glob("*.diff")):
        minus: list[str] = []
        plus: list[str] = []
        hunks: list[tuple[list[str], list[str]]] = []
        for ln in diff.read_text().splitlines():
            if ln.startswith("---") or ln.startswith("+++"):
                continue
            if ln.startswith("-"):
                minus.append(ln[1:])
            elif ln.startswith("+"):
                plus.append(ln[1:])
            else:
                if minus or plus:
                    hunks.append((minus, plus))
                minus, plus = [], []
        if minus or plus:
            hunks.append((minus, plus))
        for m, p in hunks:
            if len(m) == len(p):
                for a, b in zip(m, p):
                    pairs[(a, b)] += 1
            else:
                structural.append(f"### {diff.stem}\n" + "\n".join(
                    ["- " + x for x in m] + ["+ " + x for x in p]))
    out = []
    out.append(f"UNIQUE CHANGED-LINE PAIRS: {len(pairs)}\n")
    for (a, b), n in pairs.most_common():
        out.append(f"[{n:3d}] {a}\n  ->  {b}\n")
    out.append(f"\nSTRUCTURAL HUNKS: {len(structural)}\n")
    out.extend(s + "\n" for s in structural)
    (WORK / "review_pairs.txt").write_text("\n".join(out))
    print(f"unique pairs: {len(pairs)}; structural hunks: {len(structural)}")
    print(f"written: {WORK / 'review_pairs.txt'}")


if __name__ == "__main__":
    main()
