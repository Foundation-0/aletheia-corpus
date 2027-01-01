#!/usr/bin/env python3
"""INDEPENDENT audit of inventions/moon (mechanically corrected lunar phase dial).

Exact int/Fraction arithmetic; explicit PASS/FAIL; nonzero exit on any FAIL.
No code imported from the repo.

Checks:
  C1. Exact Fraction gear-train identity: 63/20 * (1 + 89*37*103/(27*75*20))
      == 2657753/90000 (the claimed exact mean period), plus primality of
      379679 and 2657753 = 7*379679 (exact int arithmetic).
  C2. Mean period vs the accepted mean synodic month (29.530588853 d):
      per-month error and accumulated drift over 2026-2100.
  C3. Exact Fraction recomputation of mean absolute timing error for EVERY
      model column of future.csv (3,711 events) and past.csv (4,947 events);
      map to the headline 488.29 / 9.26 / 8.81 min (and 488.42/9.37/8.93 past).
  C4. Independent re-implementation of the Fourier phase model from
      revised.json; re-verify that every stored event time + stored error
      lands on the modeled quarter crossing (residual < 2e-8 deg), for all
      events x {mean, series5, five} -- replicating their cross-check with
      my own code.
  C5. Sanity bounds: event counts vs synodic arithmetic; constant-speed MAE
      vs the equation-of-center amplitude bound (e=0.0549); timestamps
      strictly increasing; quarters cycle 0,1,2,3.
"""
import csv, json, sys
from fractions import Fraction as F
from pathlib import Path
from datetime import datetime
from math import sin, cos, pi, tau, remainder

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla/inventions/moon")
failures = []
def report(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        failures.append(msg)

def frac(s):
    return F(s.strip())

# ---------------- C1: exact gear train ----------------
print("== C1: exact gear-train identity (Fraction/int) ==")
lhs = F(63, 20) * (1 + F(89 * 37 * 103, 27 * 75 * 20))
rhs = F(2657753, 90000)
report(lhs == rhs, f"63/20 * (1 + 89*37*103/(27*75*20)) == 2657753/90000 exactly: {lhs} == {rhs} -> {lhs==rhs}")
report(2657753 == 7 * 379679, "2657753 == 7 * 379679 (exact int)")
def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True
report(is_prime(379679), "379679 is prime (exact trial division)")
P = F(2657753, 90000)
print(f"INFO mean period = {float(P):.12f} days = {float(P)*24:.9f} h")

# ---------------- C2: vs accepted synodic month ----------------
print("== C2: mean period vs accepted mean synodic month ==")
accepted = F("29.530588853")  # IAU/mean synodic month, days
diff = P - accepted
report(abs(diff) < F(1, 10 ** 6), f"period difference = {float(diff):.3e} d ({float(diff)*86400:.4f} s per month)")
drift_75y = diff * (F(75 * 365.25) / P)
print(f"INFO accumulated phase drift over 75 years (2026-2100) = {float(drift_75y):.6f} days = {float(drift_75y)*86400:.2f} s")
report(abs(drift_75y * 86400) < 60, "accumulated drift over 75 yr < 60 s (negligible vs 8.81 min MAE)")

# ---------------- C3: exact MAE recomputation ----------------
print("== C3: exact Fraction MAE per model column ==")
def load(name):
    with (BASE / name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))

future = load("future.csv")
past = load("past.csv")
report(len(future) == 3711, f"future.csv has 3711 events (found {len(future)})")
report(len(past) == 4947, f"past.csv has 4947 events (found {len(past)})")

cols = [c for c in future[0].keys() if c not in ("NASA_UT", "quarter")]
mae_f, mae_p = {}, {}
for c in cols:
    mae_f[c] = sum(abs(frac(r[c])) for r in future) / len(future)
    mae_p[c] = sum(abs(frac(r[c])) for r in past) / len(past)
print("INFO future MAE (min), exact Fraction recomputation:")
for c in cols:
    print(f"INFO   {c:14s} future={float(mae_f[c]):10.6f}  past={float(mae_p[c]):10.6f}")

# headline mapping (from README/EXPERIMENTS): constant speed 488.29,
# classical five-term 9.26, fitted cams 8.81 (future); 488.42/9.37/8.93 (past)
def close_to(v, target, tol=0.006):
    return abs(v - F(str(target))) <= F(str(tol))
report(close_to(mae_f["mean"], 488.29), f"future constant-speed MAE = {float(mae_f['mean']):.6f} min vs claim 488.29")
# identify which columns match 9.26 and 8.81
m926 = [c for c in cols if close_to(mae_f[c], 9.26)]
m881 = [c for c in cols if close_to(mae_f[c], 8.81)]
report(len(m926) >= 1, f"future: column(s) matching classical 9.26 min: {m926}")
report(len(m881) >= 1, f"future: column(s) matching fitted-cam 8.81 min: {m881}")
report(close_to(mae_p["mean"], 488.42), f"past constant-speed MAE = {float(mae_p['mean']):.6f} min vs claim 488.42")
m937 = [c for c in cols if close_to(mae_p[c], 9.37)]
m893 = [c for c in cols if close_to(mae_p[c], 8.93)]
report(len(m937) >= 1 and len(m893) >= 1, f"past: columns matching 9.37/8.93: {m937} / {m893}")
# fitted cams must beat classical on BOTH future and past
best_fit = min(mae_f[c] for c in m881)
report(best_fit < min(mae_f[c] for c in m926), "future: fitted-cam MAE < classical five-term MAE")
report(min(mae_p[c] for c in m893) < min(mae_p[c] for c in m937), "past: fitted-cam MAE < classical five-term MAE")

# ---------------- C4: independent phase-model replay ----------------
print("== C4: independent Fourier phase-model replay vs stored event times ==")
models = json.loads((BASE / "revised.json").read_text(encoding="utf-8"))
EPOCH = datetime(2000, 1, 1, 12)

def my_phase(t_days, model):
    """My own implementation of the dial angle model:
    angle = 360 * t * 90000/2657753 + w0
            + sum over cams, over harmonic k=1..order:
              w_sin * sin(2*pi*t*k*f) + w_cos * cos(2*pi*t*k*f)"""
    w = iter(model["weights"])
    angle = 360.0 * t_days * 90000.0 / 2657753.0 + next(w)
    for cam in model["cams"]:
        for k in range(1, cam["order"] + 1):
            x = tau * t_days * k * cam["f"]
            angle += next(w) * sin(x) + next(w) * cos(x)
    return angle

worst = 0.0
n_checked = 0
for table, nm in ((future, "future"), (past, "past")):
    for row in table:
        t = (datetime.fromisoformat(row["NASA_UT"]) - EPOCH).total_seconds() / 86400.0
        q = int(row["quarter"])
        for key in ("mean", "series5", "five"):
            crossing = t + float(frac(row[key])) / 1440.0
            resid = remainder(my_phase(crossing, models[key]) - 90.0 * q, 360.0)
            worst = max(worst, abs(resid))
            n_checked += 1
report(worst < 2e-8, f"all {n_checked} event/model crossings land on modeled quarter phase "
                     f"(worst residual {worst:.3e} deg < 2e-8)")

# ---------------- C5: sanity bounds ----------------
print("== C5: sanity bounds ==")
# event count vs synodic arithmetic: 75 yr * 4 quarters * 365.25/29.5306
expected = 75 * 4 * 365.25 / float(P)
report(abs(len(future) - expected) < 2, f"future event count 3711 vs synodic expectation {expected:.1f}")
expected_p = 100 * 4 * 365.25 / float(P)
report(abs(len(past) - expected_p) < 2, f"past event count 4947 vs synodic expectation {expected_p:.1f}")
# timestamps strictly increasing, quarters cycle
ts = [datetime.fromisoformat(r["NASA_UT"]) for r in future]
report(all(a < b for a, b in zip(ts, ts[1:])), "future timestamps strictly increasing")
qs = [int(r["quarter"]) for r in future]
report(all((b - a) % 4 == 1 for a, b in zip(qs, qs[1:])), "quarters cycle +1 mod 4")
report(ts[0].year == 2026 and ts[-1].year == 2100, f"future span {ts[0]} .. {ts[-1]}")
# constant-speed MAE vs equation-of-center bound:
# max equation of center ~ 2e rad (e=0.0549) -> timing amplitude A = (2e/2pi)*P*1440 min
# MAE of |A sin| = 2A/pi; observed MAE must lie in [2A/pi, A] (extra terms only add)
e = 0.0549
A = (2 * e / tau) * float(P) * 1440.0
lo, hi = 2 * A / pi, A
obs = float(mae_f["mean"])
report(lo <= obs <= hi, f"constant-speed MAE {obs:.2f} min within equation-of-center bounds "
                        f"[{lo:.1f}, {hi:.1f}] min (e=0.0549)")
# first event plausibility: 2026-01-03T10:03 UT was a full moon (quarter index 2 -> 180 deg)
report(future[0]["NASA_UT"] == "2026-01-03T10:03" and int(future[0]["quarter"]) == 2,
       "first future event 2026-01-03T10:03 quarter=2 (full moon, 180 deg) - matches known ephemeris")

print()
if failures:
    print(f"RESULT: {len(failures)} FAILURES")
    sys.exit(1)
print("RESULT: ALL CHECKS PASSED")
sys.exit(0)
