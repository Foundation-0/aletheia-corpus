# Task: Finish & Seal Pure Mathematical Analysis & Exact Operator Map of Avian Synchronization (Continuation)

You ALREADY wrote the monumental 160-theorem `deliverable/lean/AvianSyncPureMath.lean` (`146,529 B`, zero `sorry`!) and `deliverable/lean/check.sh` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/`. DO NOT rewrite `AvianSyncPureMath.lean` from scratch — verify/build it cleanly (fix only if any compile error appears) and finish sealing the remaining deliverable files!

## Hard Safety & Verification Rules
- **100% pure mathematics ONLY** (zero ML/RL/neural/transformer/tokenizer/LLM/inference vocabulary anywhere!).
- **NEVER** run `pkill` or `killall`.
- **NEVER** run `leanchecker --help` (loads full Mathlib and eats >14 GiB RAM).
- Cap every shell command (`timeout 90` max for `lake exe cache get` / `lake build` / `leanchecker --fresh`). Remember Mathlib v4.37.1 `.ltar` cache is already warm at `~/.cache/mathlib`, and your `work/proj/.lake` may already have built `.olean`s! Reuse existing build caches — NEVER recompile Mathlib from source!
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `PURE_MATH_OPERATOR_MAP.md`, `FINDINGS.md`, and `README.md`.
- ZERO bare `assert`s in `.py` files, ZERO em-dashes (U+2014), ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`), ZERO `/home/` or `shahid` paths, ZERO external model/vendor/CLI names inside `deliverable/`.

## Remaining Steps to Complete & Seal `deliverable/`
1. **Verify `deliverable/lean/AvianSyncPureMath.lean`:**
   - Run `check.sh` (or `lake build` + `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh --verbose` + `#print axioms` on EVERY one of the 160 named theorems) in `work/verify/` (not leaving `.lake/` inside `deliverable/lean/`!).
   - Confirm ZERO `sorryAx`, ZERO custom axioms, exit 0, and save the clean verification transcript to `deliverable/lean_replay.txt`.
2. **Exact-Rational Witness & Counterexample Oracle (`deliverable/verify_avian_sync_math.py`):**
   - Build a clean, zero-bare-assert exact Python oracle (`fractions.Fraction` / `int` / exact arithmetic, plus bounded floating-point residual checks where transcendental) verifying every exact algebraic identity, dispersion/second-sound crossover, symplectic/Hamiltonian conservation law, delay-Hopf bifurcation boundary, union-$k$ / topological graph symmetry/obstruction, multipole splitting residual, and negative controls.
   - Verify 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`) and save transcript to `deliverable/oracle_replay.txt`.
3. **Write the Pure Mathematical Operator Map & Executive Files:**
   - `deliverable/PURE_MATH_OPERATOR_MAP.md`: Complete, self-contained pure-math operator handbook mapping every proved theorem in `AvianSyncPureMath.lean` to its exact equations, hypotheses, invariants, stability thresholds, exact obstructions/counterexamples, and clean domain-free operator specifications (ready for downstream systems/algorithm engineers!).
   - `deliverable/FINDINGS.md` (`<= 35` lines): Crisp executive summary of key theorems, exact invariants, and obstructions.
   - `deliverable/README.md`: Scope, file inventory, and exact reproduction commands.
4. **Prose Gate & Sealing:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `PURE_MATH_OPERATOR_MAP.md` -> ALL MUST EXIT 0 (0 failures)!
   - Ensure ZERO `.lake/`, `*.olean`, `__pycache__/`, or temp files exist inside `deliverable/`.
   - Generate sorted `deliverable/SHA256SUMS` covering every file in `deliverable/` except itself, verify `sha256sum -c SHA256SUMS` exits 0, and return a concise completion receipt.
