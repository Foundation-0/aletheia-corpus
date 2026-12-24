# SOP-27 Why-Peel, Gap-Closure & Record Push: Erdős Problem #1082 (Astra Ultra)

## Objective
Follow up on our verified bound **$D(P) > \frac{1009}{3000} n$** ($n \ge 4$, no three collinear) for **Erdős Problem #1082** after the blinded V2 pure-math referee audit (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_1082_report.md`, `CRITICAL_GAPS_COUNT=0`, 4 minor fixable gaps).

## Step 0 — Read Prior Proof & Referee Report Completely
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082_astra/REPORT.md` and `hull/BOUND.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_1082_report.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_1082_receipt.txt`

## Step 1 — Close All 4 Minor Referee Gaps + Audit Upstream Input + Push the Record!
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_1082_astra/`.
1. **Fix All 4 Minor Referee Gaps (`G1`–`G4`):**
   - `G1`: Prove $n = 8$ on a real hyperbola directly and self-containedly (so the hyperbola $\lfloor n/2\rfloor$ theorem is 100% complete for ALL $n \ge 4$ with zero uncited small-case gaps!).
   - `G2`: Document the exact prior-art status honestly (Bhowmick HAL `hal-05864246` and Ágoston–Bhowmick `arXiv:2611.25148` — check whether `arXiv:2611.25148` PDF/LaTeX is readable so you can ALSO check the proof of Theorem 1 `3k >= n+1`, AND state clearly what unconditional constant holds directly without any unrefereed preprint!).
   - `G3`: Write out the full, step-by-step torsion descent for Section 5 of the two-concentric-circles theorem so every step is directly checkable.
   - `G4`: Use strictly portable relative paths in all Lean build scripts (zero absolute `[REDACTED_SECRET:unix_home_path]` paths!).
2. **SOP-27 Why-Peel & Record Push on $D(P)/n > 1009/3000$:**
   - Look closely at `hull/BOUND.md` (identity `(1)`, radial bounds `(2)-(3)`, weighted count `(4)-(6)`, finite test `(7)`): **WHY** did the optimal constant stop at `1009/3000 = 0.336333...`?
   - Formulate the EXACT minimax LP / rational-weight optimization problem over the incidence/radial/hull inequalities!
   - Can optimizing the weights, adding a second-order / chord-angle / diameter-graph / Pach–Sharir / triple-intersection inequality, or refining the small-order certificate table push the rigorously proved lower bound **strictly above `1009/3000`** (e.g. `> 17/50 = 0.34` or higher)?
   - Determine the **exact sharp ceiling** of the `(1)-(7)` linear-combination architecture (with an explicit dual witness showing why the linear family alone cannot pass $c_{\max}$) — and test if one new geometric inequality breaks $c_{\max}$!
3. **SOP-22 Neighbor Excavation:** Check whether the exact hull/radial/weighted-incidence operator immediately improves an adjacent Erdős distinct-distances problem (e.g., general position / no four cocircular / no three collinear variants like `#90`, `#93`, `#96`, `#1083`).
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-rational/integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0, strictly relative paths) certifying the sharpest new constant and tail table!

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/peel_1082_astra_receipt.txt` with exact fields `PROBLEM=#1082_PEEL`, `BASELINE_RECORD=1009/3000`, `NEW_RECORD_OR_SAME`, `MINOR_GAPS_FIXED`, `UPSTREAM_2611_25148_AUDIT`, `UNCONDITIONAL_WITHOUT_PREPRINT`, `WHY_PEEL_CEILING`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_1082_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
