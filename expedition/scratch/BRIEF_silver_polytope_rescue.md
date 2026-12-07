# Worker Brief: `silver-polytope-rescue` (`EXP-SILVER-POLYTOPE-RESCUE` + `EXP-SILVER-HYBRID-RVQ-VS-SIHLQ`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Work strictly inside `$HOME/Projects/expedition/studies/silver_polytope_rescue/` (0 local GPU; READ-ONLY inspection of `$HOME/Projects/expedition/scratch/WC_SHOWCASE_PR1_EXCAVATION.md`, `Foundation-0/wc-showcase` PR `#1` diff/files via `gh`/git fetch without merging PR `#1`, and `$HOME/Projects/wc-opti/round_05/`!). STRICTLY DO NOT MERGE `wc-showcase#1`!

## Goal
1. **Arm A — Clean Rescue & Hardening of `silver-polytope-lean/` (`212` Pure-`Init` Lean 4.36.0 Theorems):**
   - Extract the rescued `silver-polytope-lean/` (`10` Lean files, `290` decls / `212` theorems) cleanly into `$HOME/Projects/expedition/studies/silver_polytope_rescue/lean/`.
   - Scrub ALL `82` container paths, ALL `3` `CYA-GAP-05` issues, and replace any `dsimp` / audit-flagged constructs cleanly so `aletheia audit-check --safety-scan --lean-audit` returns **`0` findings**!
   - Build live with `lake build` (`RC=0`), verify `#print axioms ⊆ {propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`) via `VerifyAxioms.lean`, and verify **`leanchecker --fresh RC=0`**!
2. **Arm B — Exact $\mathbb{Q}(\sqrt{2})$ Oracle & `d=64` Silver-Polytope Incenter RVQ vs `BW_16^int` vs `U_64` (`EXP-SILVER-HYBRID-RVQ-VS-SIHLQ`):**
   - Build a zero-shared-code exact integer/`Fraction` oracle (`src/exact_qsqrt2_oracle.py`) verifying the **angle-halving law (`err <= 1e-16`)**, **Pell-Lucas parity**, **`Q(sqrt 2)` Farkas SOS**, and the `274,625`-cell `d=64, L=3` incenter census (`630.90x` `min_r` vs centroid, `2.43x` mean tradeoff, `diam=1.0` ceiling).
   - **HONEST HEAD-TO-HEAD QUANTIZATION BENCHMARK (`src/silver_rvq_bench.py`):** Test `d=64` Silver-Polytope Incenter RVQ (using real `wc-opti` Round 05 `14B/26B/31B` distribution regimes — bulk Gaussian, dual-outlier, and `L2_gate_proj` heavy spike!) directly against `U_64`, `BW_16^int`, and `Id` at **STRICTLY MATCHED BIT-RATE (bits-per-weight including ALL metadata/index overhead!)**. Report honest `PROMOTE` / `PARTIAL` / `FALSIFIED` with zero cheerleading!
3. **Arm C — Gates & Packaging:**
   - Full test suite `tests/test_silver_polytope_rescue.py` with domain-valid R5 controls, `3x -I -B` bit-identical (`0` bare `assert`s), `aletheia mutate` **`100.0%` (`0` survivors!)**, `audit-check --safety-scan --lean-audit` **`0` findings** (`PYCACHE=0`, `0` host/container paths, `0` secrets!).
   - Write concise `STUDY_REPORT.md` + `STAGE1_VERDICT.json` with exact SHAs.

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: rescued Pure-`Init` Lean theorem count + `leanchecker --fresh RC=0` (`0` `dsimp`/choice/sorry), exact `Q(sqrt 2)` oracle & `d=64` Silver-RVQ vs `U_64`/`BW_16^int` matched-bpw verdict, `3x -I` + `mutate` kill %, `audit-check` findings, and `STUDY_REPORT.md` & `STAGE1_VERDICT.json` SHAs. End final turn with `post_message` + `swarm_wait`.
