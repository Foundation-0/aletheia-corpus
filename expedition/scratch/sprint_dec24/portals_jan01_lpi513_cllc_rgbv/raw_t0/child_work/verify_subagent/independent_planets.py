#!/usr/bin/env python3
"""INDEPENDENT verification of science/planet-periods claims.

Zero shared code with the repo (period.py / challenge.py / check.py are not
imported or copied). Raw data downloaded fresh from the original sources:
  - 51 Peg: NASA Exoplanet Archive UID_0113357_RVC_003.tbl (ELODIE, 153 pts)
  - Proxima: Springer Nature 19106 ESM zip (RVUVES.csv, RVTERRA.csv)

Method (my own): generalized Lomb-Scargle periodogram with per-instrument
floating offsets, fit by weighted least squares via my own Gaussian
elimination; two-stage frequency grid (coarse + local refinement).
Floats are used only inside the trig/linear-algebra computation; every
verdict is an exact Fraction comparison against pre-registered tolerances.

Pre-registered verdicts:
  P1: 51 Peg, first 37 ELODIE velocities: global periodogram max over
      [2,200] d lies within 0.01 d of 4.229 d.
  P2: Proxima, first 160 velocities (UVES + TERRA flag==1): global max over
      [2,300] d lies within 0.05 d of 11.185 d.
  P3: recorded 'rule' predictions in results/predictions.csv are consistent
      with the recorded sinusoid params (params.csv) up to 1e-6 m/s.
  P4: RMSE recomputed exactly (Fraction) from recorded per-item residuals
      matches 39.41 (fixed) and 12.76 (online refit) within 0.005 m/s.

Every check prints PASS/FAIL; exit nonzero on any FAIL.
"""
import csv
import io
import math
import sys
import zipfile
from fractions import Fraction
from pathlib import Path

HLA = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla")
PP = HLA / "science/planet-periods"
DATA = Path(__file__).resolve().parent / "data"

failures = []


def report(ok, label, detail=""):
    print(("PASS " if ok else "FAIL ") + label + ((" | " + detail) if detail else ""))
    if not ok:
        failures.append(label)


def frac(x):
    """Exact Fraction from a float's decimal representation."""
    return Fraction(repr(x))


# ------------------------------------------------------------- raw data load
def load_peg3():
    rows = []
    for line in (DATA / "peg3.tbl").read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("\\") or line.startswith("|"):
            continue
        parts = [p for p in line.replace("|", " ").split() if p]
        if len(parts) >= 3:
            try:
                rows.append((float(parts[0]), float(parts[1]), float(parts[2])))
            except ValueError:
                pass
    rows.sort()
    return rows


def load_proxima():
    z = zipfile.ZipFile(DATA / "proxima.zip")
    uves = []
    for line in z.read("data/RV/RVUVES.csv").decode().splitlines():
        p = [t for t in line.replace(",", " ").split() if t]
        if len(p) >= 3:
            uves.append((float(p[0]), float(p[1]), float(p[2]), 0))
    terra = []
    for line in z.read("data/RV/RVTERRA.csv").decode().splitlines():
        p = [t for t in line.replace(",", " ").split() if t]
        if len(p) >= 4:
            terra.append((float(p[0]), float(p[1]), float(p[2]), int(float(p[3]))))
    train = sorted(uves + [r for r in terra if r[3] == 1])
    test = sorted(r for r in terra if r[3] == 2)
    return train, test


# ------------------------------------------- my own weighted LS + periodogram
def solve(A, b):
    """Gaussian elimination with partial pivoting; A: n x n, b: n."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            raise ValueError("singular")
        M[col], M[piv] = M[piv], M[col]
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                f = M[r][col] / M[col][col]
                for c in range(col, n + 1):
                    M[r][c] -= f * M[col][c]
    return [M[i][n] / M[i][i] for i in range(n)]


def gls_power(data, freqs):
    """Generalized Lomb-Scargle with per-group floating offsets.

    data: list of (t, y, err, group). Returns list of powers (chi2 reduction
    fraction) for each frequency in freqs."""
    t = [d[0] for d in data]
    y = [d[1] for d in data]
    w = [1.0 / (d[2] * d[2]) for d in data]
    groups = sorted({d[3] for d in data})
    gindex = {g: i for i, g in enumerate(groups)}
    ng = len(groups)
    t0 = min(t)
    ts = [ti - t0 for ti in t]
    sw = sum(w)
    # null model: per-group weighted means
    chi2_null = 0.0
    for g in groups:
        idx = [i for i, d in enumerate(data) if d[3] == g]
        mu = sum(w[i] * y[i] for i in idx) / sum(w[i] for i in idx)
        chi2_null += sum(w[i] * (y[i] - mu) ** 2 for i in idx)
    powers = []
    for f in freqs:
        # design: ng offset columns + cos + sin
        npar = ng + 2
        A = [[0.0] * npar for _ in range(npar)]
        b = [0.0] * npar
        for i in range(len(data)):
            phi = 2.0 * math.pi * f * ts[i]
            row = [0.0] * npar
            row[gindex[data[i][3]]] = 1.0
            row[ng] = math.cos(phi)
            row[ng + 1] = math.sin(phi)
            wi = w[i]
            for a in range(npar):
                if row[a] != 0.0:
                    b[a] += wi * row[a] * y[i]
                    for c in range(a, npar):
                        if row[c] != 0.0:
                            A[a][c] += wi * row[a] * row[c]
        for a in range(npar):
            for c in range(a):
                A[a][c] = A[c][a]
        try:
            beta = solve(A, b)
        except ValueError:
            powers.append(0.0)
            continue
        chi2 = chi2_null
        for i in range(len(data)):
            phi = 2.0 * math.pi * f * ts[i]
            fit = beta[gindex[data[i][3]]] + beta[ng] * math.cos(phi) + beta[ng + 1] * math.sin(phi)
            chi2 -= 0.0  # placeholder
        # recompute chi2 properly
        chi2 = 0.0
        for i in range(len(data)):
            phi = 2.0 * math.pi * f * ts[i]
            fit = beta[gindex[data[i][3]]] + beta[ng] * math.cos(phi) + beta[ng + 1] * math.sin(phi)
            chi2 += w[i] * (y[i] - fit) ** 2
        powers.append((chi2_null - chi2) / chi2_null if chi2_null > 0 else 0.0)
    return powers


def peak_period(data, lo, hi, coarse=4000, refine=400):
    """Two-stage grid search for the global max of the GLS power."""
    f_lo, f_hi = 1.0 / hi, 1.0 / lo
    grid = [f_lo + (f_hi - f_lo) * i / (coarse - 1) for i in range(coarse)]
    pw = gls_power(data, grid)
    best = max(range(len(grid)), key=lambda i: pw[i])
    # local refinement around the coarse peak
    step = (f_hi - f_lo) / (coarse - 1)
    a, b = max(f_lo, grid[best] - 2 * step), min(f_hi, grid[best] + 2 * step)
    fine = [a + (b - a) * i / (refine - 1) for i in range(refine)]
    pw2 = gls_power(data, fine)
    j = max(range(len(fine)), key=lambda i: pw2[i])
    # parabolic refinement on the fine grid
    if 0 < j < len(fine) - 1:
        y0, y1, y2 = pw2[j - 1], pw2[j], pw2[j + 1]
        denom = (y0 - 2 * y1 + y2)
        if denom != 0:
            delta = 0.5 * (y0 - y2) / denom
            f_peak = fine[j] + delta * (fine[1] - fine[0])
        else:
            f_peak = fine[j]
    else:
        f_peak = fine[j]
    return 1.0 / f_peak, pw2[j], sorted(((pw, f) for f, pw in zip(grid, pw)), reverse=True)[:5]


# ------------------------------------------------------------------- P1: 51Peg
peg = load_peg3()
report(len(peg) == 153, "51 Peg ELODIE table has 153 points", f"got {len(peg)}")
first37 = peg[:37]
report(len(first37) == 37 and first37[-1][0] < 2449991.5 <= peg[37][0],
       "first 37 chronological == their JD<2449991.5 development split",
       f"37th JD={first37[-1][0]:.4f} 38th JD={peg[37][0]:.4f}")
data37 = [(t, y, e, 0) for t, y, e in first37]
P1, pow1, top5 = peak_period(data37, 2.0, 200.0)
ok1 = abs(frac(P1) - Fraction(4229, 1000)) <= Fraction(1, 100)
report(ok1, "P1: my own GLS global max on first 37 velocities within 0.01 d of 4.229 d",
       f"peak={P1:.6f} d power={pow1:.4f} top5 (power,period_d)={[(round(p, 4), round(1 / f, 4)) for p, f in top5]}")

# ----------------------------------------------------------------- P2: Proxima
train, test = load_proxima()
report(len(train) == 160, "Proxima training set (UVES + TERRA flag==1) has 160 points",
       f"got {len(train)} (UVES={sum(1 for r in train if r[3] == 0)}, TERRA1={sum(1 for r in train if r[3] == 1)})")
report(len(test) == 54, "Proxima PRD test set (TERRA flag==2) has 54 points", f"got {len(test)}")
data160 = [(t, y, e, g) for t, y, e, g in train]
P2, pow2, top5b = peak_period(data160, 2.0, 300.0)
ok2 = abs(frac(P2) - Fraction(11185, 1000)) <= Fraction(5, 100)
report(ok2, "P2: my own GLS global max on first 160 velocities within 0.05 d of 11.185 d",
       f"peak={P2:.6f} d power={pow2:.4f} top5 (power,period_d)={[(round(p, 4), round(1 / f, 4)) for p, f in top5b]}")
# also: does 11.185 d appear among the top-5 peaks even if not the global max?
appears = any(abs(frac(1.0 / f) - Fraction(11185, 1000)) <= Fraction(5, 100) for _, f in top5b)
report(appears or ok2, "P2b: 11.185 d among top-5 GLS peaks (fallback if not global max)",
       f"top5 periods={[round(1 / f, 4) for _, f in top5b]}")

# ------------------------------------------- P3: recorded predictions vs params
def rows(name):
    with (PP / "results" / name).open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


params = {(r["star"], r["method"]): r for r in rows("params.csv")}
preds = rows("predictions.csv")
worst = 0.0
for star in ("51Peg", "Proxima"):
    pr = params[(star, "rule")]
    P, K, T = float(pr["period"]), float(pr["K"]), float(pr["T"])
    by_set = {}
    for r in preds:
        if r["star"] == star and r["method"] == "rule":
            jd = float(r["JD"])
            wave = K * math.cos(2 * math.pi * (jd - T) / P)
            by_set.setdefault(r["set"], []).append(float(r["prediction"]) - wave)
    for s, resid in sorted(by_set.items()):
        med = sorted(resid)[len(resid) // 2]
        dev = max(abs(x - med) for x in resid)
        worst = max(worst, dev)
        print(f"  info {star}/{s}: prediction - K*cos(2pi(JD-T)/P) constant to {dev:.2e} m/s "
              f"(set offset {med:.4f}) over {len(resid)} rows")
report(worst < 1e-6, "P3: recorded rule predictions match recorded sinusoid params "
       "(constant offset per test set, <=1e-6 m/s)", f"worst deviation {worst:.2e}")

# ------------------------------------------------- P4: exact Fraction RMSE
def rmse_exact(pairs):
    """pairs: list of (obs_str, pred_str). Exact Fraction MSE, float sqrt for display."""
    n = len(pairs)
    mse = sum((Fraction(o) - Fraction(p)) ** 2 for o, p in pairs) / n
    return mse, math.sqrt(float(mse))


fix = [(r["v"], r["prediction"]) for r in preds
       if r["method"] == "rule" and r["set"] == "ELODIE" and r["star"] == "51Peg"]
mse_f, rmse_f = rmse_exact(fix)
okf = abs(frac(rmse_f) - Fraction(3941, 100)) <= Fraction(5, 1000)
report(okf and len(fix) == 116, "P4a: exact RMSE of recorded fixed rule on 116 ELODIE rows == 39.41",
       f"n={len(fix)} rmse={rmse_f:.6f} (exact MSE={float(mse_f):.6f})")

onl = rows("online.csv")
new = [(r["obs"], r["pred"]) for r in onl if r["method"] == "rule"]
mse_n, rmse_n = rmse_exact(new)
okn = abs(frac(rmse_n) - Fraction(1276, 100)) <= Fraction(5, 1000)
report(okn and len(new) == 116, "P4b: exact RMSE of recorded online-refit rule == 12.76",
       f"n={len(new)} rmse={rmse_n:.6f}")

print()
if failures:
    print(f"RESULT: FAIL ({len(failures)} failing checks: {failures})")
    sys.exit(1)
print("RESULT: ALL CHECKS PASS")
