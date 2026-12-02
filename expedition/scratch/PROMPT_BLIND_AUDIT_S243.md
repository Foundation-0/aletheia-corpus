You are an independent adversarial mathematical and formal-verification auditor performing a strict, blinded audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle located in `$HOME/.cache/aletheia-snaps/s243_audit/`.

Work strictly as ONE agent. Do NOT modify any files in the snapshot. Read all `.lean`, `lakefile.toml`, `lean-toolchain`, `verify_strike0.py`, and `STRIKE0_RECEIPT.md` files in `$HOME/.cache/aletheia-snaps/s243_audit/` using parallel read calls.

Audit EVERY single criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Are there ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, or Mathlib dependencies?
   - Does `VerifyAxioms.lean` actually `#print axioms` on EVERY major exported theorem claimed in `STRIKE0_RECEIPT.md` (no hidden/unchecked theorems)?
   - Inspect EVERY major theorem signature carefully for **vacuity, tautology, degenerate hypotheses, or hidden weakening** (e.g., `False -> P`, `x == x`, missing `N >= 2` / `Even N` / `N ≠ 0` bounds, claiming "all even N" while only proving finite cases, or claiming Niven–Chebyshev iff `N ∈ {2,4,6,8,12}` with an over-weakened definition of rationality!).
2. **Mathematical Exactness of Claims:**
   - Verify the exact all-even-N identity $\sum_{\text{odd } d} \csc^2(\pi d/N) = N^2/4$ and Schur weights $g_d$, the $N=12$ rational ring `[109/21, -8/7, -8/21, -2/7, -8/21, -8/7]`, and the exact iff classification $N \in \{2,4,6,8,12\}$ (and why $N=10$ fails!).
   - Verify the Steklov $2/(\pi^2 d^2)$ envelope and Archimedes / Euler $\pi^2/8$ sandwiches have genuinely tight, non-vacuous rational bounds.
   - Verify Part C: `A2` counterexample at $u=1$ ($w=0$) and repaired statement; `Ser7` 7-jet verification of `A12(a)` $O(a^7)$, $k_4$ at $a^7$, and cubic break at $a^5$.
3. **Exact-Q Python Verifier (`verify_strike0.py`) Rigor:**
   - Zero floats (`float`, `math.sin`, `math.pi`), zero bare `assert` statements, zero tautologies (`X - X == 0`).
   - Are ALL 9 R5 must-fail controls genuinely domain-valid inputs hitting the real verifier (NOT synthetic early range rejections or self-throws)?
4. **Prior-Art / Novelty (`N0`/`N1`/`N2`) & Public Hygiene:**
   - Are novelty tags honest and properly scoped? Any raw unix home paths, internal tracking IDs, or license/attribution gaps?

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
