#!/usr/bin/env python3
"""E2: exhaustive labeled enumeration (V2 family: explicit cycle enumeration), independent of E1/V1."""
import sys
from itertools import combinations
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from v2_cycles import first_bad_cycle
n, k = int(sys.argv[1]), int(sys.argv[2])
shard, nshards = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
pairs = list(combinations(range(n), 2))
total = good = 0
for idx, es in enumerate(combinations(pairs, k)):
    if idx % nshards != shard:
        continue
    total += 1
    if first_bad_cycle(n, es) is None:
        good += 1
print(f"n={n} k={k} shard={shard}/{nshards} total={total} good={good}")
