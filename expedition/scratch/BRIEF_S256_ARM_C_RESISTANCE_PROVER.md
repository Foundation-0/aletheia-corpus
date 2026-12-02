# Task: Build & Verify Track S256 / EXP-Q123 Arm C (Series-Parallel Resistance + Physarum Back-Pressure + M5 Lean 4 Prover)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
Target directory ONLY: `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/`.
Do NOT touch `arm_a_lean/`, `arm_bd_solg_physarum/`, `track-s254*`, `track-s255*`, `AUDIT_LOG.md`, or `EXPERIMENTATION_QUEUE.md`.

## Scientific Goal (Fusing Arm A + Arm D + M5 With Live Lean 4 Kernel Oracle!)
Read-only inputs:
- M5 (`aletheia-lean-triage`, `0.39 ms` INT8) artifacts in `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/` and inference code in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m5_lean_triage/` (strictly held-out `test` split ONLY — ZERO `train`/`val` theorems!).
- Arm A's verified Series-Parallel effective-resistance algebra (`AND`: series sum `R_and = sum R_i`, `OR`: harmonic parallel `R_or = 1 / sum (1/R_i)`).
- Arm D's *Physarum* adaptive conductance & reflected back-pressure update law.

## Exact Experimental Design (`resistance_lean_prover.py`)
1. **Strict Held-Out Benchmark Set (Zero Leakage!):**
   - Inspect `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/` to load the held-out `test` split of real pure-`Init` Lean 4 theorems (verify `group_id` / file disjointness from `train`!).
   - Deterministically select `N = 40..60` self-contained pure-`Init` test theorems (or standalone theorem slices from their original files whose preamble + statement compiles with `lean` in `< 1.5s`, stripping their original proof bodies to `sorry` during harness construction and verifying `0` ground-truth proof tokens leak into the goal prompt!). Log exact selected theorem IDs + SHA-256 of the benchmark manifest.
2. **Real Live `lean` Kernel Oracle (`KG-0` Hard Invariant):**
   - Every candidate tactic / proof script MUST be verified by live `lean` (with ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, `#print axioms` check on solved proofs!). Neural `M5` scores ONLY rank/prioritize search branches and NEVER certify proofs!
   - Define a clean, fair, structured tactic/decomposition search space of `K = 10..12` pure-`Init` tactic arms (covering `rfl`, `omega`, `decide`, `simp`, `simp_all`, `exact ...`, `intro; omega`, `intro; simp`, `constructor <;> omega`, `constructor <;> simp`, `cases ...`, `induction ...`) + 2-level AND-OR subgoal decomposition when `constructor`/`cases` splits a goal into parallel subgoals!
3. **4 Matched Policies on IDENTICAL Theorems & IDENTICAL Kernel Budget (`B_max = 10` live `lean` calls/theorem):**
   - `B0_bfs`: Fixed uniform tactic ordering (BFS baseline).
   - `B1_syntax_len`: Static heuristic ranked by goal syntax features (length, connectives, quantifiers).
   - `B2_m5_greedy`: Static greedy ordering using **live M5 INT8 (`aletheia-lean-triage`)** predicted `tactic_family` + `difficulty_tier` + `lines` cost `Phi_hat` (no Series-Parallel resistance aggregation, no online *Physarum* back-pressure).
   - `M_resistance_physarum`: Full **Series-Parallel Effective Resistance + *Physarum* Back-Pressure** policy initialized by live M5 INT8 `Phi_hat`:
     - Combines subgoals via Arm A's exact harmonic/series rules (`AND = sum`, `OR = harmonic parallel`).
     - Online *Physarum* reflected back-pressure: failed tactic calls spike channel resistance (`R_c <- alpha * R_c`, damped globally across error-matched channels); successful tactic / subgoal reduction erodes channel conductance (`G_c <- G_c + eta`).
4. **R5 Negative Controls (Mandatory!):**
   - `R5_scrambled_m5`: Randomly permuted M5 predictions (must degrade efficiency toward `B0`).
   - `R5_sorry_trap`: Inject a `sorry` tactic candidate with artificially zero resistance (`R = 1e-9`) — verify `KG-0` kernel verifier REJECTS it (`0` false-proved theorems!).
5. **Tests (`test_arm_c_prover.py`, `3x -I`, `0` bare `assert`s), Verdict, Report, & Safety Scan:**
   - Save `ARM_C_VERDICT.json` (solve rate, total & mean live `lean` calls, kernel-call savings `%` vs `B0`/`B1`/`B2`, wall time, M5 latency, R5 controls, `KG-0` `0` sorry/admit/native_decide, honest `PASS` / `PARTIAL` / `NULL_RESULT` against `KG-D4 >= 15%` kernel-call reduction!).
   - Write publication-grade `ARM_C_REPORT.md` (`0` raw home paths, honest Law-3/4 reporting — if `M_resistance_physarum` does not beat `B2_m5_greedy` by >=15%, report exact empirical numbers transparently without inflating!).
   - Pass **3x `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_arm_c_prover.py` (testing R5 controls, `KG-0` `sorry` rejection, `PosRat` resistance math parity, held-out split disjointness, and verdict JSON schema).
   - Clean any temp `.olean`/`__pycache__` so `ELF=0`, verify `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover" --safety-scan` PASSES!
   - Write `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_C_RECEIPT.md` with exact solve rates, mean `lean` calls across all 4 policies + R5, `KG-0`/`KG-D4` verdict, `3x -I` + `audit-check` PASS, and SHA-256 hashes.
