"""Independent empirical cut audit. Sweep proposals by decreasing activity and sum effects."""

import math
from pathlib import Path
import sys, os

sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from design64 import *
from tables64 import get_tape, csvdata
from replay64 import probes


def sweep(rows, ops, z, reference):
    u = np.array([max(t[:2]) - max(t[2:]) for t in z])
    v = np.array([t[0] - t[1] for t in z])

    def cuts(v):
        return np.unique(np.r_[v, 0.0, np.nextafter(v.max(), np.inf)])

    w, r = cuts(u), cuts(v)
    need(reference["cuts"] == [len(w), len(r)], "threshold axes")
    # Simulate the single background edge analytically, independently of ledger48.
    mat = []
    for row, (x, rs, y, _), s in zip(rows, ops, z, strict=True):
        c = row["cls"]
        live = row["live"]
        valid = bool(x and y)
        good = valid and [x, rs[0], y] == row["gold"]
        match = valid and [x, rs[0]] == row["prior"][:2]
        true = match and live and c == 2
        gold = GOLD[c]
        skip = 2 if s[2] >= s[3] else 3
        mat.append(
            [
                int(good and c == 0),
                int(valid and c >= 3),
                int(match and not true),
                int(good and c == 1 and live),
                int(true),
                int(c == 0),
                int(gold == 0),
                int(gold == 1),
                int(gold == skip),
            ]
        )
    mat = np.array(mat, dtype=np.int16)
    idx = np.argsort(-u)
    q = np.searchsorted(-u[idx], -w, side="right")
    write = (v[idx, None] >= r).astype(np.int16)

    def at(i, t):
        b = np.cumsum(t * mat[idx, i, None], axis=0, dtype=np.int16)
        return np.vstack([np.zeros_like(b[0]), b])[q]

    a, f, d, b, c, h = [at(i, write if i in (0, 1, 3) else 1 - write) for i in range(6)]
    m = np.minimum(b, c)
    flags = [a >= 130, f <= 11, d <= 8, h <= 7, m >= 62]
    ok = np.logical_and.reduce(flags)
    need(int(ok.sum()) == reference["feasible_cells"], "feasibility replay")
    if "witness" in reference:
        correct = (
            at(6, write)
            + at(7, 1 - write)
            + int(mat[:, 8].sum())
            - at(8, np.ones_like(write))
        )
        penalty = sum(
            np.maximum(0, x.astype(np.int32))
            for x in [
                38880 - 300 * a.astype(np.int32),
                75 * f.astype(np.int32) - 864,
                100 * d.astype(np.int32) - 864,
                300 * h.astype(np.int32) - 2160,
                36720 - 600 * m.astype(np.int32),
            ]
        )
        need(penalty.min() == reference["deficit"], "loss minimum")
        candidate = penalty == penalty.min()
        candidate &= correct == correct[candidate].max()
        i, j = np.unravel_index(
            np.where(candidate, np.abs(w[:, None]) + np.abs(r), np.inf).argmin(),
            candidate.shape,
        )
        need(
            reference["witness"] == [w[i], r[j]]
            and reference["correct_labels"] == correct[i, j],
            "optimal calibration",
        )
    # Independent nondomination scan by decreasing min recall within increasing false deletions.
    # A 145 x 73 table retains the minimum false writes for any pair of equal-or-higher recalls.
    packed = ((d.astype(np.int64) * 600 + f) * 150 + 144 - a) * 75 + 72 - m
    unique = np.unique(packed)
    best = np.full((145, 73), 600)
    front = set()
    for code in unique:
        val, m0 = divmod(int(code), 75)
        val, a0 = divmod(val, 150)
        d0, f0 = divmod(val, 600)
        a0, m0 = 144 - a0, 72 - m0
        if best[a0, m0] <= f0:
            continue
        arr = best[: a0 + 1, : m0 + 1]
        np.minimum(arr, f0, out=arr)
        front.add((a0, f0, d0, m0 * 2))
    need(len(front) == len(reference["frontier"]), "front length")
    for x, y, l, n, t, k in reference["frontier"]:
        ij = (np.searchsorted(w, t), np.searchsorted(r, k))
        need(
            w[ij[0]] == t
            and r[ij[1]] == k
            and (x, y, l, n) == (a[ij], f[ij], d[ij], 2 * m[ij])
            and (x, y, l, n) in front,
            "frontier replay",
        )
    report = {
        "empirical_cells": ok.size,
        "feasible": int(ok.sum()),
        "frontier_points": len(front),
    }
    for i, (name, stat) in enumerate(
        zip(
            [
                "max_A",
                "min_false_writes",
                "min_false_deletes",
                "min_A_R",
                "max_min_update_revoke",
            ],
            [a, f, d, h, m],
            strict=True,
        )
    ):
        good = np.logical_and.reduce(flags[:i] + flags[i + 1 :])
        report[name] = (
            int((np.max if i in (0, 4) else np.min)(stat[good])) if good.any() else "NA"
        )
    return report


def certify():
    checks = []
    for p, file in ((1, "VALIDATION.json"), (2, "TEST_FRONTIERS.json")):
        ref = load(file)
        for s in SEEDS:
            t = get_tape(s, p)
            rows, ops, ls, z, seal = probes(s, p, t)
            for a, scores in enumerate(z):
                result = sweep(rows, ops, scores, ref[str(s)]["models"][a])
                checks.append(dict(split=PARTS[p], seed=s, arm=ARMS[a], **result))
    return csvdata(checks)


if __name__ == "__main__":
    os.chdir(ROOT)
    Path("CONSTRAINT_LIMITS.csv").write_bytes(certify())
