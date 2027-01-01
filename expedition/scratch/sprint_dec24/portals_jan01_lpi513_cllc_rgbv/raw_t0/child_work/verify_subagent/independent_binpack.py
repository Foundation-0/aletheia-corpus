#!/usr/bin/env python3
"""INDEPENDENT verification of science/bin-packing claims.

Zero shared code with the repo's check.py / priority.py: the frozen rule is
re-implemented here in pure Python (int arithmetic only) from the semantics
documented in science/bin-packing/USAGE.md ("pass the item and an integer array
of feasible free capacities including an empty bin, then take the first
argmax"), and replayed on the ORIGINAL OR-Library streams downloaded from
https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files/binpack{1,2,3,4}.txt

Checks:
  A. My replay's bin counts == bins.csv 'Local' column, per instance (80 OR instances).
  B. My replay's placement sequence == placements.csv 'Local' row, exactly (all items).
  C. Feasibility of BOTH 'Local' and 'Fun' recorded placements (bin load <= capacity).
  D. Recorded distinct-bin counts == bins.csv counts for both methods.
  E. Family totals vs headline claims (OR4: Fun 8209 vs Local 8172 = 37 fewer;
     18 wins / 2 ties; OR1/OR2 FunSearch ahead by 2 and 1).
  F. U1000 internal consistency only (stream sizes are NOT bundled anywhere in
     the repo - flagged as unverifiable).

Every check prints PASS/FAIL; exit code nonzero if any FAIL.
"""
import csv
import sys
from pathlib import Path

HLA = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla")
DATA = Path(__file__).resolve().parent / "data"

failures = []


def report(ok, label, detail=""):
    print(("PASS " if ok else "FAIL ") + label + ((" | " + detail) if detail else ""))
    if not ok:
        failures.append(label)


# ---------------------------------------------------------------- OR-Library
def parse_orlib(path):
    toks = path.read_text().split()
    i = 0
    n_inst = int(toks[i]); i += 1
    insts = []
    for _ in range(n_inst):
        name = toks[i]; i += 1
        cap, n = int(toks[i]), int(toks[i + 1]); i += 3  # third header int unused
        sizes = [int(t) for t in toks[i:i + n]]; i += n
        insts.append((name, cap, sizes))
    return insts


OR = {}
for fam, k in [("OR1", 1), ("OR2", 2), ("OR3", 3), ("OR4", 4)]:
    for name, cap, sizes in parse_orlib(DATA / f"binpack{k}.txt"):
        OR[(fam, name)] = (cap, sizes)
report(len(OR) == 80, "parsed 80 OR-Library instances", f"got {len(OR)}")

# ------------------------------------------------- frozen rule, re-implemented
def convolve_same(h, k):
    """np.convolve(h, k, 'same') for len(h) >= len(k), odd len(k)."""
    n, m = len(h), len(k)
    full = [0] * (n + m - 1)
    for a in range(n):
        ha = h[a]
        if ha:
            for b in range(m):
                full[a + b] += ha * k[b]
    start = (m - 1) // 2
    return full[start:start + n]


def rule_scores(x, b):
    """Pure-Python re-implementation of the frozen 'Local' rule (priority.py).

    b: list of int free capacities (each >= x) plus one empty-bin entry == cap.
    Returns list of int scores; caller takes the FIRST argmax.
    """
    c = max(b)
    h = [0] * (c + 1)
    for v in b:
        h[v] += 1
    h[c] = 0
    if c == 100:
        # near() else-branch (c != 150): q = h
        q = h
        limit, tolerance, target, penalty, bonus, slope, own = 25, 0, 40, 800, 20, 1, 1
        out = []
        for v in b:
            g = v - x
            s = -10 * (abs(g - target) + slope * max(g - target, 0)) - penalty * q[g]
            s += -1000 if v == c else bonus * (q[v] - own)
            if g < limit:
                s = -300000 - g
            if g <= tolerance:
                s = 2000000 - 1000 * g
            out.append(s * 1000 - v)
        return out
    # local() main branch (c == 150 for OR4)
    q = convolve_same(h, [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1])
    t = (700 + 3 * (x - 60) - 5 * abs(x - 60)) // 100
    out = []
    for v in b:
        g = v - x
        s = -abs(g - 40) + (10 if (100 < v < c) else 0) - (10 if v == c else 0)
        s += 2 * ((0 if v == c else q[v] - 6) - q[g])
        if g < 22:
            s = -30000 - g
        if g <= t:
            s = 200000 - 100 * g
        out.append(s * 1000 - v)
    return out


def replay(sizes, cap):
    """Online replay. Caller semantics per USAGE.md: array of FEASIBLE free
    capacities (open bins that can fit the item, in bin order) plus one
    empty-bin entry appended last; first argmax wins."""
    free = []          # free capacity per open bin, index = bin number
    placement = []
    for x in sizes:
        entries = [(i, f) for i, f in enumerate(free) if f >= x]
        b = [f for _, f in entries] + [cap]
        s = rule_scores(x, b)
        best = 0
        for j in range(1, len(s)):
            if s[j] > s[best]:
                best = j
        if best == len(b) - 1:
            free.append(cap - x)
            placement.append(len(free) - 1)
        else:
            idx = entries[best][0]
            free[idx] -= x
            placement.append(idx)
    return placement


# ------------------------------------------------------------- repo recordings
def rows(name):
    with (HLA / "science/bin-packing" / name).open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


bins_rows = rows("bins.csv")
plac_rows = rows("placements.csv")
rec_bins = {(r["group"], r["instance"], r["method"]): int(r["bins"]) for r in bins_rows}
rec_plac = {(r["group"], r["instance"], r["method"]): [int(t) for t in r["placements"].split()]
            for r in plac_rows}

# ------------------------------------------- A/B: replay vs recorded (Local)
match_bins = match_plac = 0
mismatches = []
for (fam, name), (cap, sizes) in sorted(OR.items()):
    mine = replay(sizes, cap)
    nb = len(set(mine))
    rb = rec_bins.get((fam, name, "Local"))
    rp = rec_plac.get((fam, name, "Local"))
    if rb == nb:
        match_bins += 1
    else:
        mismatches.append((fam, name, "bins", nb, rb))
    if rp == mine:
        match_plac += 1
    else:
        mismatches.append((fam, name, "placements", None, None))
report(match_bins == 80, "A: replay bin count == bins.csv Local, all 80 OR instances",
       f"{match_bins}/80" + ("" if match_bins == 80 else f" e.g. {mismatches[:3]}"))
report(match_plac == 80, "B: replay placement sequence == placements.csv Local, exact, all 80",
       f"{match_plac}/80" + ("" if match_plac == 80 else f" e.g. {mismatches[:3]}"))

# --------------------------------- C/D: feasibility + counts of recorded rows
feas_ok = count_ok = 0
feas_bad = []
for (fam, name), (cap, sizes) in sorted(OR.items()):
    for method in ("Local", "Fun"):
        p = rec_plac.get((fam, name, method))
        if p is None:
            continue
        if len(p) != len(sizes):
            feas_bad.append((fam, name, method, "length"))
            continue
        loads = {}
        for x, b in zip(sizes, p):
            loads[b] = loads.get(b, 0) + x
        if all(v <= cap for v in loads.values()) and min(p) >= 0:
            feas_ok += 1
        else:
            feas_bad.append((fam, name, method, "overload"))
        if len(set(p)) == rec_bins[(fam, name, method)]:
            count_ok += 1
report(feas_ok == 160, "C: recorded Local+Fun placements feasible (load<=cap), 160 rows",
       f"{feas_ok}/160" + ("" if feas_ok == 160 else f" bad={feas_bad[:3]}"))
report(count_ok == 160, "D: recorded distinct-bin count == bins.csv, 160 rows",
       f"{count_ok}/160")

# ------------------------------------------------------- E: family totals
fams = {}
for (fam, name) in OR:
    f = rec_bins[(fam, name, "Fun")]
    l = rec_bins[(fam, name, "Local")]
    fams.setdefault(fam, []).append((f, l))
claims = {  # (sum Fun, sum Local, wins(Local<Fun), ties) from check.py goals
    "OR1": (1033, 1035, 2, 14), "OR2": (2116, 2117, 2, 14),
    "OR3": (4149, 4139, 11, 6), "OR4": (8209, 8172, 18, 2),
}
for fam, goal in claims.items():
    v = fams[fam]
    z = (sum(a for a, _ in v), sum(b for _, b in v),
         sum(1 for a, b in v if b < a), sum(1 for a, b in v if a == b))
    report(z == goal, f"E: {fam} totals (Fun,Local,wins,ties) == {goal}", f"got {z}")
or4 = fams["OR4"]
report(sum(a for a, _ in or4) - sum(b for _, b in or4) == 37,
       "E: OR4 headline '37 fewer bins than FunSearch'",
       f"diff={sum(a for a, _ in or4) - sum(b for _, b in or4)}")

# ------------------------------------------------- F: U1000 (not replayable)
u = [r for r in bins_rows if r["group"] == "U1000"]
methods = sorted({r["method"] for r in u})
u_fun = sum(int(r["bins"]) for r in u if r["method"] == "Fun")
u_loc = sum(int(r["bins"]) for r in u if r["method"] == "Local")
u_plac = [r for r in plac_rows if r["group"] == "U1000"]
u_consistent = all(len(set(int(t) for t in r["placements"].split())) ==
                   rec_bins[("U1000", r["instance"], r["method"])] for r in u_plac)
report(len(u) == 100 * len(methods) and u_fun - u_loc == 137 and u_consistent,
       "F: U1000 internal consistency + 137-bin headline (NOT independently replayable: "
       "stream item sizes are not bundled anywhere in the repo)",
       f"rows={len(u)} methods={methods} Fun={u_fun} Local={u_loc} diff={u_fun - u_loc} consistent={u_consistent}")

print()
if failures:
    print(f"RESULT: FAIL ({len(failures)} failing checks: {failures})")
    sys.exit(1)
print("RESULT: ALL CHECKS PASS")
