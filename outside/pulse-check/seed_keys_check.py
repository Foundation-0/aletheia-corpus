#!/usr/bin/env python3
"""Decoy tuples (N1, N2, S, T) that no test uses are kept on purpose so that no test can collide with them.
The circular shift of a null decoy is draw 201 of null G.

Enumerates every seed-key test tuple named in PREREG.md section 5.1 and checks uniqueness.

No record data is read. Run with: python3 -I -B seed_keys_check.py
A test tuple is (run, unit, net, null). Each test then has draws 1..N.
Exit status 0 means all checks passed, 1 means a collision or a bar in a field.
"""
import hashlib
import sys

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

bad = [t for t in tests if any("|" in f for f in t)]
if bad:
    print("FAIL field with a bar", bad[:3])
    sys.exit(1)
if len(set(tests)) != len(tests):
    from collections import Counter
    dup = [t for t, c in Counter(tests).items() if c > 1]
    print("FAIL repeated test tuples", len(dup), dup[:3])
    sys.exit(1)
print("test tuples:", len(tests), "all distinct, no bar in any field")

# hash every draw of the main run, the held-out runs, MATCH and MUT
seeds = set()
count = 0
for (run, unit, net, null) in tests:
    if run in ("R", "H1", "H2", "MATCH", "MUT", "S1", "S2"):
        n_draws = 201 if null in ("G", "H") else (1 if run == "MUT" else DRAWS)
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
