# LPI-170 Strike S2 (Surgical Execution): Signed-Defect Curvature–Rigidity Calculus

Your previous pass spent all 600s reading `CatZero/Basic.lean`, `DazeConservedCurrent.lean`, and `DigitProfile/Window.lean` without writing deliverables. THIS RUN MUST WRITE CODE EARLY (within the first 3 turns!).

## Strict Execution Plan (Total <= 380s)
1. **Max 2 quick read commands** (<= 45s total) on ONLY:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeConservedCurrent.lean` (theorem signatures only)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeContinuumSeam.lean` (theorem signatures only)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Lib/CatZero/Basic.lean` (core inequality signature only)
2. **Immediately write & verify** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectCalculus.lean` (pinned Lean `v4.36.0`, `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`):
   - Formalize the **Signed-Defect Curvature–Rigidity Calculus** unifying:
     (a) CAT(0) non-positive curvature midpoint defect ($\Phi_{\text{CAT(0)}}(x,y,z) \le 0$ / parallelogram defect),
     (b) DAZE signed Schur / Krein defect current (`signedDefect`, conserved flux $\sum \Delta_i = 0$ forcing every offline defect to be balanced by an opposing signed flux), and
     (c) `continuum` / `HasFullNorm` isometric readout (`dμ/μ` / logarithmic scale invariance where classical Hilbert positivity is replaced by signed Krein/CAT(0) curvature bounds).
   - Prove **>= 5 substantive, non-vacuous theorems** (including exact cancellation/rigidity theorem, exact counterexample showing classical Euclidean/Hilbert positivity FAILS while signed-defect rigidity HOLDS, and composition/braid stability law).
   - Verify: `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, `leanchecker -v` exit 0, `#print axioms` strictly subset of `[propext, Classical.choice, Quot.sound]`.
3. **Write deliverables** (before 360s):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S2_SIGNED_DEFECT_REPORT.md` (exact symbolic framework, classical assumptions dropped, verbatim Lean signatures + `#print axioms`, `leanchecker -v` proof, exact bridge to `Foundation-0/continuum` & `Foundation-0/math0`, honest `N0/N1/N2` scope).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S2_SUMMARY.md` (`<=25` lines).
4. Clean up any `/tmp/lpi170_s2*` build dirs before exiting. Do NOT modify git repos or push to GitHub.
