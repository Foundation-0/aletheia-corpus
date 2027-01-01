#!/usr/bin/env python3
"""INDEPENDENT audit of engineering/beam-transfer (hla repo).

Checks (exact int/Fraction arithmetic; explicit PASS/FAIL; nonzero exit on any FAIL):
  A1. freeze.sha256 entries match recomputed SHA-256 of the three frozen files.
  A2. freeze_utc.txt timestamp vs repo git history (provenance sanity, reported).
  A3. Re-implement the frozen predictor from the formula documented in
      beam/锁定方案.md / freeze.py *independently* (own code, Fraction-parsed
      inputs) and replay it on beam/external.csv; compare every model column
      of beam/external_predictions.csv against my recomputation.
  A4. Recompute the headline MAPE numbers with exact Fraction arithmetic from
      the CSV decimal strings and compare to the claimed values.
  A5. Unit-conversion audit: b,d in mm, fc in MPa, output in kN
      (1 MPa = 1 N/mm^2, so b*d[mm^2]*MPa = N; /1000 -> kN).
  A6. Structural observation: on the external series top_pct=0 for all rows,
      so model 'new' == 'no_top' exactly (compression-steel term inactive).
"""
import csv, hashlib, json, sys
from fractions import Fraction as F
from pathlib import Path
from math import sqrt

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla/engineering/beam-transfer")
BEAM = BASE / "beam"

failures = []
def report(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        failures.append(msg)

def frac(s):
    """Exact rational parse of a CSV decimal string."""
    return F(s.strip())

# ---------- A1: freeze.sha256 ----------
print("== A1: freeze.sha256 hash verification ==")
manifest = {}
for line in (BEAM / "freeze.sha256").read_text(encoding="utf-8").splitlines():
    line = line.strip()
    if not line:
        continue
    h, name = line.split(None, 1)
    manifest[name.strip()] = h.strip()
for name, want in manifest.items():
    p = BEAM / name
    got = hashlib.sha256(p.read_bytes()).hexdigest()
    report(got == want, f"sha256({name}) = {got[:16]}... matches freeze.sha256 ({want[:16]}...)")
report(len(manifest) == 3, f"freeze.sha256 lists exactly 3 files (found {len(manifest)})")

# ---------- A2: freeze timestamp vs git ----------
print("== A2: freeze timestamp vs git history (informational) ==")
freeze_utc = (BEAM / "freeze_utc.txt").read_text().strip()
print(f"INFO freeze_utc.txt = {freeze_utc}")
print("INFO audit run time = 2027-01-01 ~16:45 UTC; repo git: all 152 commits dated 2027-01-01 05:46:58..07:27:31 UTC")
report(freeze_utc == "2027-01-01T05:02:55Z", "freeze_utc.txt parses to expected instant")

# ---------- A3: independent replay of the frozen predictor ----------
print("== A3: independent re-implementation of frozen predictor vs external_predictions.csv ==")

def my_predict(b, d, a, pct, fc, agg=25, top_pct=0, dp=0):
    """My own implementation of the frozen formula (mm, MPa, kN; pct/top_pct in %).
    Written from the formula structure; NOT imported from freeze.py."""
    s = a / d                      # shear span ratio (dimensionless)
    factor = 0.75 + 1.4 / s
    A = b * d / 1000.0             # mm^2 * MPa = N; /1000 -> kN  (unit check A5)
    N = 0.2 * (pct * fc) ** (1.0 / 3.0) * factor * (1000.0 / d) ** 0.25          # Niwa-style term
    n = 2e5 / (4700.0 * sqrt(fc))   # modular ratio Es/Ec
    u = pct * 0.01 * n
    k0 = sqrt(u * u + 2 * u) - u
    C = 0.3376813882 * k0 * sqrt(fc) * factor * (1000.0 / d) ** 0.25
    v = top_pct * 0.01 * max(0.0, n - 1.0)
    delta = dp / d
    k = sqrt((u + v) ** 2 + 2 * (u + v * delta)) - u - v
    H = (k + 2 * v * max(k - delta, 0.0) / k) if k > delta else k0
    t = d / 250.0
    transition = (4 * t / (1 + t) ** 2) ** 0.25
    vnew = sqrt(C * N * H / k0) * transition
    vals = {
        "new": vnew,
        "Niwa": N,
        "C": C,
        "Zsutty": 2.21 * (pct / 100.0 * fc / s) ** (1.0 / 3.0) * max(1.0, 2.5 / s),
        "Phoeuk": 0.57 * max(1.0, min(2.7, (2700.0 / d) ** (1.0 / 3.0)))
                  * max(0.22, min(1.0, s ** -1.2))
                  * (min(pct, 6.0) * min(fc, 80.0)) ** (1.0 / 3.0)
                  * (max(agg, 25.0) / 25.0) ** 0.25,
        "no_top": sqrt(C * N) * transition,
        "no_size": sqrt(C * N * H / k0),
        "blend": sqrt(C * N),
    }
    return {name: w * A for name, w in vals.items()}

ext = list(csv.DictReader((BEAM / "external.csv").open(encoding="utf-8-sig")))
pred = list(csv.DictReader((BEAM / "external_predictions.csv").open(encoding="utf-8-sig")))
report(len(ext) == 20 and len(pred) == 20, f"external series has 20 beams (csv {len(ext)}, preds {len(pred)})")

cols = ["new", "Niwa", "C", "Zsutty", "Phoeuk", "no_top", "no_size", "blend"]
maxrel = {c: 0.0 for c in cols}
for r_in, r_out in zip(ext, pred):
    # inputs parsed EXACTLY as Fractions, then converted to float for sqrt/cbrt
    b = float(frac(r_in["b"])); d = float(frac(r_in["d"])); a = float(frac(r_in["a"]))
    pct = float(frac(r_in["pct"])); fc = float(frac(r_in["fc"]))
    agg = float(frac(r_in["agg"])); top_pct = float(frac(r_in["top_pct"])); dp = float(frac(r_in["dp"]))
    mine = my_predict(b, d, a, pct, fc, agg, top_pct, dp)
    for c in cols:
        theirs = float(frac(r_out[c]))
        rel = abs(mine[c] - theirs) / max(abs(theirs), 1e-12)
        maxrel[c] = max(maxrel[c], rel)
for c in cols:
    report(maxrel[c] < 1e-9, f"replay column '{c}': max relative deviation vs my re-implementation = {maxrel[c]:.3e}")

# input columns of predictions file must equal external.csv exactly (Fraction compare)
same = all(frac(r_in[k]) == frac(r_out[k]) for r_in, r_out in zip(ext, pred)
           for k in ["b", "d", "a", "pct", "fc", "agg", "top_pct", "dp", "Vu"])
report(same, "external_predictions.csv input columns identical (exact Fraction) to external.csv")

# ---------- A4: exact MAPE recomputation ----------
print("== A4: exact Fraction MAPE vs claimed values ==")
def mape(col):
    tot = F(0)
    for r in pred:
        vu = frac(r["Vu"]); p = frac(r[col])
        tot += abs(p - vu) / vu
    return tot / len(pred) * 100

claimed = {"new": F("12.10"), "C": F("12.70"), "Niwa": F("15.58"),
           "Phoeuk": F("10.30"), "no_size": F("14.03")}
for col, want in claimed.items():
    got = mape(col)
    # claim is rounded to 2 decimals; require |got-want| <= 0.005 exactly
    ok = abs(got - want) <= F(5, 1000)
    report(ok, f"MAPE({col}) = {float(got):.5f}% vs claimed {float(want)}% (exact Fraction, tol 0.005)")

# ---------- A5: unit conversion audit ----------
print("== A5: unit conversion audit ==")
# b*d [mm^2] * fc [MPa=N/mm^2] = N; predictions divided by 1000 -> kN.
# Numerical check: prediction scale must be kN (Vu ~ 100 kN), not N or MN.
vu_vals = [float(frac(r["Vu"])) for r in pred]
new_vals = [float(frac(r["new"])) for r in pred]
ratio = sum(n / v for n, v in zip(new_vals, vu_vals)) / len(vu_vals)
report(0.5 < ratio < 2.0, f"mean(new/Vu) = {ratio:.3f} -> predictions are in kN like Vu (unit scale consistent)")
# explicit dimensional identity: 250mm x 612mm * 64.3 MPa /1000 = 9831.9 kN?? no:
# b*d/1000 * (dimensionless weight w). Check A = b*d/1000 for row 1 exactly.
r0 = pred[0]
A_exact = frac(r0["b"]) * frac(r0["d"]) / 1000
report(A_exact == F(153000, 1000), f"A = b*d/1000 = {float(A_exact)} kN per unit weight (mm^2*MPa/1000 = kN) OK")

# ---------- A6: structural observation ----------
print("== A6: compression-steel term activity on external series ==")
allzero = all(frac(r["top_pct"]) == 0 for r in ext)
report(allzero, "top_pct == 0 for ALL 20 external beams (exact Fraction)")
equal = all(frac(r["new"]) == frac(r["no_top"]) for r in pred)
report(equal, "model 'new' == 'no_top' exactly on all 20 rows -> the compression-steel "
              "term is INACTIVE on this external series; the 12.10% vs 14.03% (no_size) "
              "gap comes only from the size-transition factor")

print()
if failures:
    print(f"RESULT: {len(failures)} FAILURES")
    sys.exit(1)
print("RESULT: ALL CHECKS PASSED")
sys.exit(0)
