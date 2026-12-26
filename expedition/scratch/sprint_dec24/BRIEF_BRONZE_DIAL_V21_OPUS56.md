# Bronze Dial v2.1: Multi-Tile Bandwidth-Delay Theorem, 32-Bank Swizzle Proof, and Full-Drain Queue Refinement

- **Scope:** Strictly pure GPU hardware systems, asynchronous DMA queueing theory, 32-bank shared-memory address permutations, branchless C++20 `constexpr` PTX schedule synthesis, and pure-Core Lean 4 (`v4.37.1`, zero Mathlib).
- **Environment:** CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`). Zero GPU execution. Zero `git push`. Zero broad workspace searches — read ONLY files inside `$HOME/Projects/expedition/scratch/sprint_dec24/bronze_dial_compiler_v2/` (and read `scratch/sprint_dec24/frontier_adversarial_audit/ADVERSARIAL_FRONTIER_AUDIT.md` ONLY for the asymmetric drain-vs-issue latency constants `tau_r = 68.33, tau_w = 24.71, L = 318.94`).

## Context (Your v2 Achievements)
Your v2 work in `$HOME/Projects/expedition/scratch/sprint_dec24/bronze_dial_compiler_v2/` ALREADY passed:
- `G1`: held-out median error **0.938%** across 186 probes (down from 6.896%), leave-one-N-out 0.954%, permutation null `p = 0.0005`.
- `branchless_ptx_synth.hpp`: **1,518/1,518** recorded schedules reproduced, **576/576** mutants rejected, `sm_86` compile check passed.
- `BronzeDialQueueTheorem.lean`: compiled on the **FIRST SHOT in 1.341s** on Lean `4.37.1` with ZERO errors, ZERO `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only (only 1 minor deprecation warning: `if_neg -> ite_eq_right`).
- Two remaining empirical misses in v2:
  1. `G2`: **2/404** near-tie reversals (lag 5 vs lag 6 at `B=6`, `N=96, 120`: predicted gaps 0.02%/0.14%, measured 3.09%/3.23% the other way).
  2. `G3`: **843-kernel sweep median 2.354%** (target `< 2.0%`, `0/829` reversals), driven by full-drain batches.

## Deliverable Objectives (Write into `$HOME/Projects/expedition/scratch/sprint_dec24/bronze_dial_compiler_v21/`)
Do NOT overwrite v2 files; copy/import cleanly into `bronze_dial_compiler_v21/`.

1. **Exact Multi-Tile Bandwidth-Delay & Full-Drain Refinement (`Law S2`):**
   - Diagnose the physical mechanism behind BOTH the full-drain batch error (`G3: 2.354%`) AND the lag-5 vs lag-6 reversal at `B=6` (`G2: 2/404`) from the compiled `sm_86` SASS tapes (`sass_tapes_main.txt.gz`, `sass_tapes_iso.txt.gz`) and the 36 training rows ONLY (strictly zero fitting on the 186 holdout or 843 sweep!).
   - Test a preregistered physical model (`Law S2` — e.g., separating drain/barrier restart latency from steady-state pipeline refill + asymmetric read/write issue or per-batch drain penalty) fitted strictly on the 36 training rows (and verify leave-one-N-out and 2,000-trial permutation null!).
   - Honest Law-4 reporting: if a 36-row-fitted physical model achieves `G1 < 2%`, `G2 = 0/404`, AND `G3 < 2%` (`0/829`), prove it cleanly; if the 36 training rows lack identifiability for full-drain restart (an exact identifiability obstruction!), prove the exact Fisher/rank identifiability bound mathematically and quantify the minimal 1-parameter physical drain constant needed!

2. **Strengthen `BronzeDialQueueTheorem.lean` -> `BronzeDialQueueTheoremV21.lean` (Pure-Core Lean 4.37.1, ZERO `sorry`, ZERO warnings!):**
   - Fix the `if_neg -> ite_eq_right` deprecation warning so `lean` emits **ZERO warnings**.
   - Add **Theorem 3 (Multi-Tile Bandwidth-Delay Product Knee):** Parameterize transfer size `S` (bytes/tile) and memory drain rate `R` (bytes/cycle), proving the optimal pipeline depth knee scales inversely with tile size (`B_sat(S) = ceil(L * R / S)`), formally certifying why 1024-byte tiles saturate at `B = 6` while 512-byte tiles improve up to `B = 8`+!
   - Add **Theorem 4 (32-Bank Row-Swizzle Conflict Freedom):** Formally prove for `Fin 32` bank indices that the bitwise row-swizzle map `bank(row, col) = (col ^^^ row)` (for `row < 32`) is conflict-free across ALL 32 lanes of a warp at ANY power-of-two stride (including stride 32, where unswizzled access suffers maximal 32-way bank serialization!), AND prove exact transpose conflict-freedom for `32x32` shared-memory tiles under `(row, col) -> (row, col ^^^ row)`.
   - Add **Theorem 5 (Double-Buffer `[1, 2, 2, 2, 1]` Load-Vector Optimality):** Formally prove that a steady-state 2-stage ping-pong fetch/write DMA schedule (`b = 2` live buffers) achieves the exact `[1, 2, ..., 2, 1]` occupancy load vector with 0 read/write buffer hazard iff fetch lead `>= 1` and drain lag `<= b - 1`.
   - Verify directly using:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 12 --timeout-seconds 180 -- bash -lc 'cd /tmp/bd21_lean && lean -o BronzeDialQueueTheoremV21.olean BronzeDialQueueTheoremV21.lean && LEAN_PATH=. leanchecker --fresh BronzeDialQueueTheoremV21'`
     Include `#print axioms` on EVERY theorem confirming `[propext, Classical.choice, Quot.sound]` ONLY (zero `sorry`, zero custom axioms).

3. **Upgrade `branchless_ptx_synth.hpp` (v2.1):**
   - Add `constexpr` multi-tile `optimal_depth(tile_bytes, latency_cycles, drain_bytes_per_cycle)` + `constexpr` 32-bank swizzle index helper `swizzled_smem_col(row, col)` verified against 100% of `32x32` bank layouts (zero conflicts across both row and column warps!) + preserve `1,518/1,518` program reproduction and `576/576` mutant rejection + `g++ -std=c++20 -Wall -Wextra -Werror` clean pass.

4. **Verification & Receipt:**
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), zero bare `assert`s in Python, write `SHA256SUMS` covering all artifacts in `bronze_dial_compiler_v21/` and verify `sha256sum --check SHA256SUMS`.
   - Write a crisp `<=25L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/bronze_dial_compiler_v21/BRONZE_DIAL_V21_OPUS56_RECEIPT.md`.
