# Task: Produce Unified DAZE Deep Layer-Peel & Continuum Seam Synthesis + Ledger Updates

**ZERO LEAN COMPILING REQUIRED.** All Lean 4 modules (`DazeSchurDichotomy.lean`, `DazeContinuumSeam.lean`, `DazeCounting.lean`) are already compiled and verified by `verify_daze_compiled.sh`. Your job is pure scientific synthesis, strict Law 3/4/5 audit, writing the two clean synthesis markdown reports, and cleanly updating the living PI ledgers without duplicates.

## Required Reading
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DAZE_VERIFY_DUMP.txt` (exact `v4.36.0` `leanchecker -v`, `#print axioms`, forbidden token scan, `daze_w_selberg_probe.py` 3x R4 output).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/fable52_r2_extracted_text.md` (pre-extracted unified analysis text from the previous synthesis pass).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeSchurDichotomy.lean`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeContinuumSeam.lean`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/daze_w_selberg_probe.py` (and `daze_w_selberg_probe.out` if present)
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DAZE_COUNTING_SUMMARY.md`
7. Tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (check existing `LPI-164`..`LPI-168` entries so you add ZERO duplicates).

## Required Deliverables
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DAZE_DEEP_LAYER_PEEL_EMERGENCE.md`**
   A thorough, exact, Law 2/3/4/5 + SOP-27 synthesis covering:
   - **Verified Artifacts & Exact Scope Audit:** Exact `leanchecker -v` and `#print axioms` receipts for `DazeSchurDichotomy.lean`, `DazeContinuumSeam.lean`, and `DazeCounting.lean`, plus `daze_w_selberg_probe.py` 3x R4 results. Distinguish cleanly what is machine-checked unconditionally vs what remains an open analytic/number-theoretic bridge.
   - **Recursive SOP-27 Layer Peeling (Both What Worked & Every Obstruction):** Peel through T1–T4 false-bedrock sieves:
     - What genuinely works in DAZE (e.g., prime-cell Blaschke/Cayley geometry, exact conservation law $N - C = 2R + (N_0 - C)$ from the peer's counting pivot, exact inner/unitary boundary mechanics).
     - Exact obstructions & why they bite (Schur-inlet closed-state wall, dense prime crossings of `completedNativeABReturn` at $(\arg \omega_p + 2\pi k)/\log p$, Davenport–Heilbronn counterexample at $\approx 0.80851718 + 85.69934849i$, Henriksson degree-25 prime-varying construction, Selberg-class / Euler-product vs functional-equation rigidity).
     - **Puzzle-Artwork View (Zoomed-Out Structure):** What emerges when you assemble the working pieces and obstructions together instead of trying to force classical Hilbert-space bridges prematurely.
   - **Exact-Operator Intersection with `Foundation-0/continuum` (Law 5, Zero Vocabulary Smuggling):**
     - Map exact typed objects/operators between DAZE (`norm_eq_one_iff`, Schur/Cayley/Krein squares, prime-cell defect) and `Foundation-0/continuum` (PT–Krein / Kähler–Schur–Plücker / Schur-complement inertia AND the profile-inner defect identity `d² + 2δ = Haar² + ‖z‖² - 2(⟨x,z⟩ - ⟨y,z⟩)`, `δ ≥ 0`, `δ = 0` iff on-line).
     - State both exact matches (verified in `DazeContinuumSeam.lean`) AND where the transfer breaks / hits an obstruction.
   - **Post-`abc` Abstract Posture (`LPI-168`):** Concrete ways post-`abc` arithmetic-geometric rigidity loosens or reshapes classical Diophantine/analytic walls here, plus 2–3 crisp, falsifiable next experiments / Lean formalization targets (with kill gates).
   - **Candidate PR Target Note:** Clearly state whether `DazeSchurDichotomy.lean` + `DazeContinuumSeam.lean` + `DazeCounting.lean` are ready to be packaged as a follow-up PR to `Foundation-0/continuum` and/or `Foundation-0/math0`.

2. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SOP27_WHY_PEEL_DAZE_UNIFIED.md`**
   - Dedicated SOP-25 × SOP-27 recursive Why-Peel + explicit T1–T4 false-bedrock sieve (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT` open boundary) covering both DAZE's obstructions (`completedNativeABReturn` dense prime crossings, Schur-inlet closed-state wall, Davenport–Heilbronn / Henriksson counterexamples) and the continuum seam.

3. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DAZE_UNIFIED_EXEC_SUMMARY.md`**
   - **STRICTLY `<= 38` lines.** Crisp executive summary for the coordinator and PI with exact verified theorem names, key equations, obstructions, continuum seam identity, and recommended next strike.

3. **Living Ledger Sync (Zero Duplicates):**
   - Check `cartography/PI_IDEAS_LEDGER.md` and `cartography/PI_INBOX.jsonl`.
   - Ensure `LPI-165` (DAZE full SOP-27 layer-peel on successes + obstructions), `LPI-166` (DAZE × `Foundation-0/continuum` + profile-inner defect theorem intersection), and `LPI-168` (Post-`abc` abstract epistemic posture — dropping/reshaping classical barriers) are cleanly recorded in BOTH files (only add missing IDs or update status cleanly; never duplicate existing IDs). Also ensure `LPI-167` points to the unified synthesis if helpful.
   - Validate `PI_INBOX.jsonl` is 100% valid JSONL after editing (`python3 -I -B -c` is fine inside a worker, or a quick python check).
