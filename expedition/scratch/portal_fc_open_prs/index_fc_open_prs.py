#!/usr/bin/env python3
"""Classify all open PRs on google-deepmind/formal-conjectures.

Stdlib only. Run with: python3 -I -B index_fc_open_prs.py
Reads fc_open_prs_raw.jsonl, writes fc_open_prs.json + fc_maps.json.
"""
import json
import re
import sys
from collections import defaultdict

HERE = "fc_open_prs_raw.jsonl"

ERDOS_RE = re.compile(r"erd[oö]s", re.IGNORECASE)
ERDOS_NUM_RE = re.compile(r"ErdosProblems/(\d{1,4})", re.IGNORECASE)
TITLE_NUM_RE = re.compile(r"\bErdos\s+(\d{1,4})\b", re.IGNORECASE)

BELL_KW = ["bell", "oeis", "54767", "touchard", "stirling", "catalan",
           "modular form", "supercongruence", "p-adic", "padic", "bernoulli"]
GEO_KW = ["geometry", "lattice", "graph", "ramsey", "chromatic", "optimization",
          "physics", "convex", "polytope", "hypergraph", "planar", "kourovka"]
PROOF_TITLE_RE = re.compile(r"\b(prove|proof|solved|formal proof|complete)\b", re.IGNORECASE)
FIX_TITLE_RE = re.compile(r"^(fix|chore|revert|docs|style|refactor)\b|\b(fix|typo|lint)\(", re.IGNORECASE)

# Erdős problem numbers we track (our Neon swarm targets)
TARGET_ERDOS = {311, 1082, 361, 243, 273, 628, 151, 686, 352, 642}


def load_prs():
    prs = []
    with open(HERE, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                batch = json.loads(line)
                if isinstance(batch, list):
                    prs.extend(batch)
    seen = {}
    for pr in prs:
        seen.setdefault(pr["number"], pr)
    return list(seen.values())


def classify(pr):
    title = pr["title"]
    text = (title + " " + pr.get("body", "")).lower()
    tlow = title.lower()
    cats = set()
    erdos_nums = set()

    if ERDOS_RE.search(text):
        cats.add("erdos")
        for m in ERDOS_NUM_RE.finditer(title):
            erdos_nums.add(int(m.group(1)))
        for m in TITLE_NUM_RE.finditer(title):
            erdos_nums.add(int(m.group(1)))
    if any(k in text for k in BELL_KW):
        cats.add("bell_oeis_combinatorics")
    if any(k in tlow for k in GEO_KW):
        cats.add("geometry_graphs")
    if FIX_TITLE_RE.search(title):
        cats.add("bug_fix_chore")
    if PROOF_TITLE_RE.search(title):
        cats.add("proof_claim")
    else:
        cats.add("statement_or_other")
    if not (cats & {"erdos", "bell_oeis_combinatorics", "geometry_graphs"}):
        cats.add("other")
    return cats, erdos_nums


def main():
    prs = load_prs()
    with open("fc_open_prs.json", "w", encoding="utf-8") as f:
        json.dump(prs, f, indent=1)

    cat_count = defaultdict(int)
    erdos_map = defaultdict(list)
    bell_prs, proof_prs, fix_prs = [], [], []
    for pr in prs:
        cats, erdos_nums = classify(pr)
        for c in cats:
            cat_count[c] += 1
        for n in erdos_nums:
            erdos_map[n].append(pr["number"])
        if "bell_oeis_combinatorics" in cats:
            bell_prs.append(pr["number"])
        if "proof_claim" in cats:
            proof_prs.append(pr["number"])
        if "bug_fix_chore" in cats:
            fix_prs.append(pr["number"])

    hit_targets = {n: v for n, v in erdos_map.items() if n in TARGET_ERDOS}
    print(f"Total open PRs: {len(prs)}")
    print("Category counts:", dict(cat_count))
    print(f"Erdős problems referenced: {len(erdos_map)}")
    print(f"Erdős TARGET hits: {hit_targets}")
    print(f"Bell/OEIS PRs: {len(bell_prs)}")
    print(f"Proof-claim PRs: {len(proof_prs)}")
    print(f"Fix/chore PRs: {len(fix_prs)}")

    with open("fc_maps.json", "w", encoding="utf-8") as f:
        json.dump({
            "erdos_map": {str(k): v for k, v in sorted(erdos_map.items())},
            "bell_prs": bell_prs,
            "proof_prs": proof_prs,
            "fix_prs": fix_prs,
            "target_hits": {str(k): v for k, v in hit_targets.items()},
        }, f, indent=1)


if __name__ == "__main__":
    sys.exit(main())
