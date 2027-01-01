#!/usr/bin/env python3
"""
Exact (int/Fraction, 0 bare asserts) probes for Portal 7 (Duda 29 SM params)
and Portal 8 (AI-ate-simulation / chi^(2) photon selection rule).

P7: (a) re-verify the headline "22 of 24 within 1.5 errors" from data_vector.csv
        using exact Fraction pulls; (b) delta = 1/9.7892 vs paper 0.102153;
        (c) sensitivity d ln rho / d ln delta = 1/(2k), k = delta^2/sqrt(8).
P8: chi^(2) three-wave-mixing selection rule on exact integer Fock states:
        one fundamental photon does nothing; two can convert (SHG/SPDC).
"""
from fractions import Fraction as F
import csv, math, sys

RESULTS=[]
def check(name,cond,detail=""):
    RESULTS.append((name,bool(cond),detail))
    print(("PASS" if cond else "FAIL"),"|",name,("| "+detail if detail else ""))

def main():
    print("=== Portal 7 + Portal 8 exact probes ===\n")
    base="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi514_wave/raw_t0/"

    # ---- P7(a): headline 22/24 within 1.5 ----
    print("--- P7(a): headline '22 of 24 within 1.5 errors' (exact Fraction pulls) ---")
    rows=[]
    with open(base+"p7_sources/Derive29_v1.0/code/data_vector.csv") as f:
        for r in csv.DictReader(f):
            rows.append(r)
    print(f"  data_vector.csv rows = {len(rows)}")
    outliers=[]
    for r in rows:
        pull=F(r["pull"])
        if abs(pull) > F(3,2):
            outliers.append((r["quantity"], str(pull)))
    within = len(rows)-len(outliers)
    print(f"  rows with |pull|>1.5: {outliers}")
    print(f"  within 1.5: {within}/{len(rows)}")
    # claim is 22/24 = 23 rows here + v (the 24th). If v within 1.5 -> 22/24 requires within==21.
    check("P7a: exactly 2 outliers among the 23 (m_d, s23)", len(outliers)==2, str(outliers))
    check("P7a: 21/23 within 1.5 -> +v gives 22/24 (matches headline)", within==21,
          f"within={within}; headline 22/24 needs 21 of these 23 plus v")

    # ---- P7(b): delta consistency ----
    print("\n--- P7(b): delta = 1/9.7892 vs paper 0.102153 ---")
    r=F(97892,10000)          # 9.7892 exactly
    delta=F(1,1)/r
    paper=F(102153,1000000)   # 0.102153
    diff=abs(delta-paper)
    print(f"  1/9.7892 = {float(delta):.10f} ; paper 0.102153 ; |diff|={float(diff):.3e}")
    check("P7b: code delta matches paper 0.102153 to <5e-7", diff < F(5,10**7), f"diff={float(diff):.2e}")

    # ---- P7(c): sensitivity d ln rho / d ln delta = 1/(2k), k=delta^2/sqrt(8) ----
    print("\n--- P7(c): dark-energy sensitivity exponent ---")
    # k = delta^2 / sqrt(8) ; rho ~ exp(-1/(4k)) -> d ln rho / d ln delta = (1/(4 k^2)) * dk/d.delta * delta
    # dk/ddelta = 2 delta / sqrt(8) = 2k/delta -> d ln rho/d ln delta = (1/(4k^2))*(2k/delta)*delta = 1/(2k)
    # compute 1/(2k) exactly as Fraction (sqrt8 irrational -> use float for the numeric value, exact for structure)
    d=float(delta); k=d*d/math.sqrt(8.0); sens=1.0/(2*k)
    print(f"  k=delta^2/sqrt8={k:.6e} ; 1/(2k)={sens:.2f}  (paper claims ~135.5, 'rho ~ delta^136')")
    check("P7c: sensitivity 1/(2k) ~ 135.5 (paper's ~136)", abs(sens-135.5)<2.0, f"1/(2k)={sens:.2f}")

    # ---- P8: chi^(2) selection rule on exact integer Fock states ----
    print("\n--- P8: chi^(2) selection rule (exact integer Fock arithmetic) ---")
    # Fock state |n_w, n_2w> as tuple of ints. annihilation a|n> = sqrt(n)|n-1> (we track n exactly;
    # sqrt factors are irrational but the ZERO/nonzero structure is exact in integers).
    # We only test whether the result is the zero vector (exact) -- amplitudes' sqrt factors don't affect zeroness.
    def ann(state, mode):
        n=list(state)
        if n[mode]==0: return None  # zero vector
        n[mode]-=1
        return tuple(n)
    def cre(state, mode):
        n=list(state); n[mode]+=1; return tuple(n)
    # SHG operator: a^dag_{2w} a_w a_w   (two fundamental -> one harmonic)
    def shg(state):
        s=ann(state,0)
        if s is None: return None
        s=ann(s,0)
        if s is None: return None
        return cre(s,1)
    # SPDC operator: a^dag_w a^dag_w a_{2w}  (one harmonic -> two fundamental)
    def spdc(state):
        s=ann(state,1)
        if s is None: return None
        s=cre(s,0); s=cre(s,0)
        return s
    one_fund=(1,0)   # one photon at fundamental, none at harmonic
    two_fund=(2,0)
    one_harm=(0,1)
    check("P8: SHG on |1,0> (one fundamental photon) == 0 (nothing happens)", shg(one_fund) is None)
    check("P8: SPDC on |1,0> == 0 (no harmonic photon to down-convert)", spdc(one_fund) is None)
    r2=shg(two_fund)
    check("P8: SHG on |2,0> (two fundamental) != 0 -> |0,1> (converts)", r2==(0,1), f"result={r2}")
    r3=spdc(one_harm)
    check("P8: SPDC on |0,1> (one harmonic) != 0 -> |2,0> (converts)", r3==(2,0), f"result={r3}")
    # photon-number selection rule: chi2 changes (n_w,n_2w) by (-2,+1) or (+2,-1) only
    check("P8: selection rule Delta(n_w,n_2w) in {(-2,+1),(+2,-1)} only",
          shg((3,0))==(1,1) and spdc((0,2))==(2,1))

    print("\n=== SUMMARY ===")
    npass=sum(1 for _,c,_ in RESULTS if c); nfail=sum(1 for _,c,_ in RESULTS if not c)
    print(f"PASS={npass} FAIL={nfail} TOTAL={len(RESULTS)}")
    for n,c,d in RESULTS:
        if not c: print("  FAILED:",n,d)
    sys.exit(0 if nfail==0 else 1)
if __name__=="__main__":
    main()
