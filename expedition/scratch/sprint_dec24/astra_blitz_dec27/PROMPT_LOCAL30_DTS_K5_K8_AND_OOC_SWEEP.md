# Wave-8 Local Frontier Strike #30 — Difference Triangle Sets `DTS(n, k)` Wave-2 (`k=5, 6, 7, 8, 9`) + Optical Orthogonal Codes / Packing Designs Record Smash + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local30_dts_wave2_and_ooc_records` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Smash 12+ MORE Published `DTS(n, k)` & Related Design Records Outside `local23`'s 12 Cells + Certify in Zero-Axiom Lean 4.37.1

A sibling strike (`local23_combinatorial_designs_records`) ALREADY smashed 12 `DTS(n, k)` records:
- `k=6`: `n = 6, 7, 8, 9, 10, 11, 13` (`143, 169, 194, 219, 245, 271, 320`)
- `k=7`: `n = 9, 10, 11, 13, 14` (`316, 350, 389, 460, 497`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/ASTRA_LOCAL23_RECEIPT.md` and `deliverable/FINDINGS.md` first so you have **ZERO overlap** with those 12 cells (unless you strictly beat one of `local23`'s own new values—in which case state that explicitly, AND prioritize untouched cells!).

Your mission: Target ALL remaining open cells in the *Journal of Combinatorial Designs* table (`doi:10.1002/jcd.22009`), `aixiv.online/pdf/2612.07819`, Shearer/Koukouvinos/Kravitz/Ling live DTS tables:
1. **`k = 6` remaining cells:** `n = 12, 14, 15, 16, 17, 18, 19, 20` (and check if any `n = 6..11, 13` drops by another unit!).
2. **`k = 7` remaining cells:** `n = 6, 7, 8, 12, 15, 16, 17, 18, 19, 20`.
3. **`k = 8` and `k = 9` cells:** `DTS(n, 8)` for `n = 3..15` and `DTS(n, 9)` for `n = 2..12` (often HUGE headroom in published scopes — reductions of `3..15+` units!!).
4. **`k = 5` larger `n` cells (`n >= 10..25`) OR Optical Orthogonal Codes `OOC(v, k, 1)` / Modular Golomb Rulers / Packing Designs $D(v, k, t)$** if you spot clean published table gaps.

**Honesty & Priority Rule (Law 4):**
- Check *Journal of Combinatorial Designs* (`10.1002/jcd.22009`), `aixiv.online/pdf/2612.07819`, and live DTS tables fetched on `2026-12-27`. Document every source URL and prior value in `deliverable/sources.json` and `deliverable/FINDINGS.md`. State scope honestly.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove EVERY claimed `DTS(n, k)` bound in `Init`-only Lean 4.37.1 with **ZERO axiom dependencies** (`#print axioms` empty for every theorem!).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) verifier + deterministic replay AND 2 independent Python verifiers across ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with exact parity + comprehensive tamper rejection tests (`>=100` damaged rulers/collisions/out-of-scope inputs must all be rejected!).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2`.
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage clean study under `deliverable/` (for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build artifacts, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after archive extraction.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em-dashes `—`, zero model/vendor/CLI names).
   - Write `WHY_PEEL.md` (structural mechanism behind the `DTS` scope compression and theoretical lower-bound gap).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local30_dts_wave2_and_ooc_records/ASTRA_LOCAL30_RECEIPT.md` (`<= 40 lines`) summarizing every certified record, baselines, Lean theorem count & axioms, oracle/tamper checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
