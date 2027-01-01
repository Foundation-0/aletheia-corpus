# CURVE389 DEEP — FINAL RECEIPT (independent oracle/falsifier/sealer)
Oracle verify_curve389_deep_independent.py: 285 exact int/Fraction checks, 0-shared-code
— 200 VERIFIED, 14 FALSIFIED, 64 NULL-CAUGHT, 7 BOUNDARY, 0 FAIL, 0 NULL-MISSED, exit 0.
Docs: SOP27_WHY_PEEL_CURVE389_DEEP.md (T1-T4 sieve) + SHA256SUMS.txt (sha256sum -c PASS).
Parity, all 3 scripts: -I -B / -I -O -B / -I -B -W error byte-identical stdout, 0B stderr,
exit 0, PYCACHE=0. T1 no-floats, T2 no-asserts PASS.
- XX: Weil + Frobenius charpoly VERIFIED p=3..23 (independent F_{p^2} counts, twist
  identities). NO_FORCED_LINK: Fraction interpolants R1!=R2 agree on all counted data
  yet poles differ (7 vs 11).
- XVIII: skew D1 disc -4/3<0 (no real eigenvalues); strict positivity FALSIFIED
  (P=(-3,1,-2) in ker D: ||P_±||^2=0, ||P||^2=14); height identity = Pythagoras +
  normalization (rescale null breaks it).
- V: Jordan block non-semisimple over all F_p; integrality VERIFIED with sharpness
  nulls (lambda/p not integral, coeff 1/p); grade bound + nulls.
- XII/XIII: ord(D)=1 vs ord(D^!)=0 exactly (A=diag(1,2), q=3) — Tate invariance not
  a finite-algebra identity; module lengths VERIFIED.
- I: 4 <= rank(<2,2,2>) <= 7 exact (flattening + Strassen 64-entry); site-map
  monotonicity + strict-decrease null; Hankel null.
Prover A: rev1 defects confirmed exactly (genus-2 singular p=3,7,23 ungated; circular
N2; toothless nulls) — REV2.1 accepted (F_{p^2} counts match my 3rd implementation
8/8; all counts 24/24 cross-validated).
Prover B: rev1 tautologies confirmed (check(True)/check(0==0)/check(1==1) behind
VERIFIED lines) — REV2 accepted, 3 residual notes (hand-annotated lengths; EC traces
untied to real counts, one comment wrong #E=4 vs actual 9; no sharpness nulls).
NO_FORCED_LINK enforced on all five parts: no finite shadow verified here promotes to any infinite arithmetic/analytic claim. [FINAL_SEAL]
