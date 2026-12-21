#!/usr/bin/env python3
"""Seed-key check, extended (file seed_keys_check_a1.py).

The frozen script `seed_keys_check.py` and the file HASHES.txt are unchanged. This script enumerates
everything the frozen script enumerates and adds the tuples named in the build rulings:

- units A27-H1 and A27-H2 (the two halves of A27 net 1), net N1, nulls U and Z, run R
- units B04-K02 to B04-K20 (the B04 capacity pre-draws), nets N0 to N2, null S, run R
- units UNIV-F1 to UNIV-F7 (the chance-baseline universe), run MATCH, net NA, null M, draws are attempt numbers
  from 1 to MAX_UNIV_ATTEMPTS
- the sensitivity run labels S3 (A11 to A14) and S4 (every claim)
- the known-answer generation streams, which use draw numbers of 10,001 and above under the existing tuples

It checks that no test tuple repeats, that no field holds a bar, that no two seeds are equal in the runs that are
hashed in full, and that the generation draw ranges are disjoint from every test draw and from each other.

Standard library only. No record data is read. Run with: python3 -I -B seed_keys_check_a1.py
The output does not depend on the mode (-I -B, -I -O -B, -I -B -W error). No bare assert is used.
Exit status 0 means all checks passed. Exit status 1 means a repeat, a bar or an overlap.
"""
import hashlib
import sys
from collections import Counter

CLAIMS = ["A11", "A12", "A13", "A14", "A20", "A23", "A27", "A33", "A34", "A35",
          "A36", "A37", "A48", "A49", "A50", "B04", "B13"]
NETS = ["N0", "N1", "N2"]
FAMILY_VARIANTS = {1: "abcd", 2: "abc", 3: "abc", 4: "abc", 5: "abcd", 6: "ab", 7: "abc"}
SCENARIOS = ["0", "1", "2", "3", "3o", "4", "5", "5p", "6", "6p", "7", "8", "9"]
FOIL_SUFFIX = ["F", "F1", "F2"]
DRAWS = 9999


def units_for(claim):
    if claim == "B04":
        return ["B04-S%d" % i for i in range(1, 5)]
    return [claim]


def nulls_for(claim):
    if claim == "A13":
        return ["S", "T", "B"]
    if claim == "A27":
        return ["U", "Z"]
    if claim == "B13":
        return ["S", "T", "C"]
    return ["S", "T"]


def part2_tests(run, claims):
    out = []
    for c in claims:
        for u in units_for(c):
            for n in NETS:
                for nl in nulls_for(c):
                    out.append((run, u, n, nl))
    return out


tests = []
tests += part2_tests("R", CLAIMS)
tests += part2_tests("S1", ["A11", "A12", "A13", "A14"])
tests += part2_tests("S2", ["A33", "A34", "A35", "A36", "A37"])
for fam, letters in FAMILY_VARIANTS.items():
    for letter in letters:
        tests += part2_tests("ST%d%s" % (fam, letter), CLAIMS)
for sc in SCENARIOS:
    for rep in range(1, 201):
        tests += part2_tests("KA-%s-%03d" % (sc, rep), CLAIMS)
        for suf in FOIL_SUFFIX:
            tests += part2_tests("KA-%s%s-%03d" % (sc, suf, rep), CLAIMS)
for reader in ("H1", "H2"):
    for k in range(1, 6):
        pid = "P%02d" % k
        for n in ("N1", "N2"):
            for nl in ("S", "T"):
                tests.append((reader, pid, n, nl))
        for d in range(1, 101):
            did = "%s-D%03d" % (pid, d)
            for n in ("N1", "N2"):
                for nl in ("S", "T"):
                    tests.append((reader, did, n, nl))
            tests.append((reader, did, "NA", "G"))
            tests.append((reader, did, "NA", "H"))
for sc in ("6", "6p", "7"):
    for rep in range(1, 201):
        for reader in ("H1", "H2"):
            for k in range(1, 6):
                pid = "P%02d" % k
                run = "KA-%s-%03d-%s" % (sc, rep, reader)
                for n in ("N1", "N2"):
                    for nl in ("S", "T"):
                        tests.append((run, pid, n, nl))
                for d in range(1, 101):
                    did = "%s-D%03d" % (pid, d)
                    for n in ("N1", "N2"):
                        for nl in ("S", "T"):
                            tests.append((run, did, n, nl))
                    tests.append((run, did, "NA", "G"))
                    tests.append((run, did, "NA", "H"))
for u in ("CAR", "SUR"):
    tests.append(("MATCH", u, "NA", "M"))
for m in ("strict_cert_io", "dual_verifier_router", "pre_push_gate"):
    tests.append(("MUT", m, "NA", "M"))


MAX_UNIV_ATTEMPTS = 1000000
GEN_MAX_PER_CELL = 9999
GEN_MAX_6P = 5000

new_tests = []
for half in ("A27-H1", "A27-H2"):
    for nl in ("U", "Z"):
        new_tests.append(("R", half, "N1", nl))
for k in range(2, 21):
    for n in NETS:
        new_tests.append(("R", "B04-K%02d" % k, n, "S"))
for f in range(1, 8):
    new_tests.append(("MATCH", "UNIV-F%d" % f, "NA", "M"))
new_tests += part2_tests("S3", ["A11", "A12", "A13", "A14"])
new_tests += part2_tests("S4", CLAIMS)
frozen_count = len(tests)
tests += new_tests

failed = False
bad = [t for t in tests if any("|" in f for f in t)]
if bad:
    print("FAIL field with a bar", bad[:3])
    failed = True
if len(set(tests)) != len(tests):
    dup = [t for t, c in Counter(tests).items() if c > 1]
    print("FAIL repeated test tuples", len(dup), dup[:3])
    failed = True
if failed:
    sys.exit(1)
print("frozen test tuples:", frozen_count)
print("new test tuples:", len(new_tests))
print("test tuples in all:", len(tests), "all distinct, no bar in any field")

# generation streams: draw ranges
cell_ranges = [(10000 * (c + 1) + 1, 10000 * (c + 1) + GEN_MAX_PER_CELL) for c in range(7)]
f1_range = (10001, 10000 + GEN_MAX_6P)
f7_range = (15001, 15000 + GEN_MAX_6P)
ranges = cell_ranges
for a, b in zip(ranges, ranges[1:]):
    if a[1] >= b[0]:
        print("FAIL generation cell ranges overlap", a, b)
        sys.exit(1)
if f1_range[1] >= f7_range[0]:
    print("FAIL KA-6p generation ranges overlap", f1_range, f7_range)
    sys.exit(1)
max_test_draw = max(DRAWS, 201)
if min(cell_ranges[0][0], f1_range[0]) <= max_test_draw:
    print("FAIL generation draws reach test draws")
    sys.exit(1)
print("generation ranges:", len(cell_ranges), "cell ranges and the KA-6p pair, disjoint, all above", max_test_draw)

# hash every draw of the runs that are checked in full
full_runs = ("R", "H1", "H2", "MATCH", "MUT", "S1", "S2", "S3", "S4")
seeds = set()
count = 0
for (run, unit, net, null) in tests:
    if run in full_runs:
        if null in ("G", "H"):
            n_draws = 201
        elif run == "MUT":
            n_draws = 1
        elif unit.startswith("UNIV-F"):
            n_draws = MAX_UNIV_ATTEMPTS
        else:
            n_draws = DRAWS
        for d in range(1, n_draws + 1):
            key = "pulse-check|v1|%s|%s|%s|%s|%d" % (run, unit, net, null, d)
            seed = int.from_bytes(hashlib.sha256(key.encode("ascii")).digest()[:8], "big")
            if seed in seeds:
                print("FAIL repeated seed at", key)
                sys.exit(1)
            seeds.add(seed)
            count += 1
print("seeds hashed:", count, "all distinct")
sys.exit(0)
