# Track 2 Finishing Pass — Complete Generalized `quotient-lp-bounds` Oracle, Why-Peel, External Audit & Repo PR

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2_quotient_lp_gen/`
**Existing isolated worktree ALREADY built by your prior run:** `/tmp/wt_qlp_excursion` (branch `feat/l-excursion-deficit-composition`) containing `studies/excursion_deficit_composition/lean/` (`Walk.lean`, `Lift.lean`, `Dichotomy.lean`, `UniformBound.lean`, `Composition.lean`, `Sharpness.lean`, `Examples.lean`, `VerifyAxioms.lean`!).
**Mandatory writing gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing README/PR/assessment prose (`LPI-306` dual-layer plain-English + agent docs, zero internal IDs `Track S*`/`EXP-Q*`/`LPI-*`/`SOP-*`/`AUDIT-*`/`KG-*` in public repo files/PR body, zero `/home/<user>` paths, zero secrets, zero `__pycache__`).

## Exact Remaining Steps (Budget ~12 minutes — WRITE ALL DELIVERABLES EARLY!)
1. **Verify Existing Lean 4 Proof (`flock /tmp/aletheia_lean_build.lock`):**
   - Inspect `/tmp/wt_qlp_excursion/studies/excursion_deficit_composition/lean/` and confirm `lake build` + `leanchecker --fresh` exit 0 with `0 sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and that $L=0$ explicitly recovers `zeroSelfLoop_deficit_composition`! Fix any unfinished lemma if needed.
2. **Add Exact-$\mathbb{Q}$ R4 3-Mode Python Oracle (`KG-MLC-1`):**
   - In `/tmp/wt_qlp_excursion/studies/excursion_deficit_composition/verify_excursion_deficit.py` (zero floats, zero bare `assert`s, `fractions.Fraction`):
     - Test the 32-state / $|V_Q|=6$ system with a 2-step $-\delta$ dip ($L=0$ FAILS, $L=2$ CERTIFIES exact rational bound independent of $|S|$ and path length $n$).
     - Test the 3-cycle counterexample where the $L$-excursion LP is infeasible and the exact Farkas dual extracts the refuting cycle!
     - Run all 3 R4 modes via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` (all exit 0, byte-identical output!).
3. **Write Dual-Layer Study Docs & SOP-27 Why-Peel:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2_quotient_lp_gen/`:
     - **`SOP27_WHY_PEEL_QUOTIENT_LP_EXCURSION.md`:** Layers 1–4 Why-Peel + T1–T4 False-Bedrock Sieve (why local excursion $1+L$ + cycle-closure defeats global period $n$; exact obstruction as $L \to \infty$ — note connection to Collatz trailing-ones & parabolic cascades!; why dual cycle length is bounded by $|V_Q|$ not $|S|$).
     - **`EXTERNAL_SUBMISSION_ASSESSMENT.md`:** Honest Law-4 full-text prior-art audit (Karp 1978, Bellman–Ford, Howard policy iteration, ergodic optimization, `mathlib4` graph/LP/Farkas status, `1337isnot1337`, `Foundation-0/math0`), clear `N0`/`N1`/`N2` verdict distinguishing classical vs new formalization, and crisp **GO / HOLD / REFRAME** recommendation for external math repos (`mathlib4`, `1337isnot1337`, etc. — DO NOT open any 3rd-party PR yet!).
   - Inside `/tmp/wt_qlp_excursion/studies/excursion_deficit_composition/`:
     - Clean dual-layer `README.md` + `AGENT_CONTEXT.md` (`apros` prose, zero internal IDs/host paths) + clean public copy of the Why-Peel.
4. **Push & Open Clean PR on `Foundation-0/quotient-lp-bounds`:**
   - Commit cleanly on `feat/l-excursion-deficit-composition` (NO `.lake/` build artifacts committed!), push to `origin`, open PR on `Foundation-0/quotient-lp-bounds` (`apros` prose, dual-layer summary + exact `leanchecker --fresh` + R4 receipts), check if Breakthrough Tracker issue exists and update if so, and remove `/tmp/wt_qlp_excursion` cleanly!
5. **Write `SUMMARY_TRACK2_QLP.md` (STRICTLY <= 28 lines!):**
   - Exact Lean theorem names + `leanchecker --fresh RC=0` receipt, exact-$\mathbb{Q}$ R4 `KG-MLC-1` numbers, `Foundation-0/quotient-lp-bounds` PR URL, core SOP-27 Why-Peel bedrock, honest Law-4 tag (`N0`/`N1`/`N2`), and crisp External Math-Repo Submission verdict (GO/HOLD + exact targets).
