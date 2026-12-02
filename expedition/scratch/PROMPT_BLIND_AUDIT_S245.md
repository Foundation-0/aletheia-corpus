You are an independent adversarial mathematical and formal-verification auditor performing a strict, blinded audit of a self-contained Lean 4.36.0 + exact-Q(i) Python verification bundle located in `$HOME/.cache/aletheia-snaps/s245_audit/`.

Work strictly as ONE agent. Do NOT modify any files in the snapshot. Read all `.lean`, `lakefile.toml`, `lean-toolchain`, `verify_strike2.py`, and `STRIKE2_RECEIPT.md` files in `$HOME/.cache/aletheia-snaps/s245_audit/` using parallel read calls.

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, or Mathlib dependencies.
   - Verify `VerifyAxioms.lean` runs `#print axioms` on EVERY major exported theorem claimed in `STRIKE2_RECEIPT.md`.
   - Inspect every theorem signature for vacuity, tautology, degenerate hypotheses, or hidden weakening (e.g., `False -> P`, `x == x`, missing PSD/invertibility/range-inclusion/dimension hypotheses).
2. **Mathematical Exactness of Claims:**
   - Verify `GaussInt` / `RatQI` arithmetic, all-$d$ Lagrange SOS (un-conjugated Plücker minors) & saturation iff, all-$(m,k)$ cleared/singular Hermitian Schur congruence & Kähler strengthening, Banachiewicz–Schur defect + `DarkCrossZero`, and the $4\times 4$ $(3,1)$-Krein Berry-leakage witness ($\Delta g = 0, \Delta\Omega_{01} = -2$).
   - Verify universal all-$(n,r)$ `CholeskyDD` & Hermitian `HermCholeskyDD` PSD soundness (no hidden dimension caps or missing sign guards!).
   - Verify all-$n$ Krein conservation/orthogonality/broken-PT null-norm, all-$n$ EP2 null-norm + 2D EP2 cross-pairing $\ne 0$, and Gate-5 `PTKrein` Schur functor.
3. **Exact-Q(i) Python Verifier (`verify_strike2.py`) Rigor:**
   - Zero floats, zero bare `assert`s, zero tautologies; verify ALL 6 R5 must-fail controls are domain-valid inputs hitting the real verifier.
4. **Law-4 Prior-Art (Yongge Tian, Anderson–Trapp) & Public Hygiene:**
   - Honest `N0`/`N1`/`N2` tagging; zero raw unix home paths, internal tracking IDs, or license/attribution gaps.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
