# Wave-8 Local Frontier Strike #28 — Radziszowski DS1 Rev. 18 Multi-Cell Small Ramsey Number Sweep + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local28_ramsey_ds1_multicolor_sweep` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Smash MULTIPLE Live Radziszowski `DS1` Rev. 18 Small Ramsey Lower Bounds & Certify Every Coloring in `Init`-Only Lean 4.37.1

Sibling strikes ALREADY raised Radziszowski's live survey (`DS1` Revision 18, `https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf`) §6.3.3(a) entry `R(C_4, C_4, C_4, K_4)` from published `34` -> `36` (`local15`) -> **`37`** (`local22`, explicit 36-vertex coloring!).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/ASTRA_LOCAL22_RECEIPT.md` first so you see what is already achieved and do NOT duplicate `37 <= R(C_4, C_4, C_4, K_4)`.

Your mission: Fetch and scan Radziszowski's **`DS1` Revision 18** (`ejcram18.pdf`) across **open small multicolor & graph Ramsey entries** (AND test whether `R(C_4, C_4, C_4, K_4) >= 38` is even reachable!) to produce **multiple NEW strict lower-bound improvements** certified in `Init`-only Lean 4.37.1! High-yield candidate tables in `DS1` Rev. 18:
1. **Multicolor cycle-and-clique Ramsey numbers (§6.3, §6.4):**
   - $R(C_4, C_4, C_4, K_4) \ge 38$ (pushing past `local22`'s 36-vertex witness to 37+ vertices if possible!),
   - $R(C_4, C_4, K_4, K_4)$, $R(C_4, C_4, K_5)$, $R(C_4, K_4, K_4)$, $R(C_4, C_4, C_4, C_4)$ (check exact `DS1` Rev. 18 bounds!),
   - $R(C_3, C_4, C_4, C_4)$, $R(C_3, C_3, C_4, C_4)$, $R(C_4, C_4, C_5)$, $R(C_5, C_5, K_4)$, $R(C_4, C_5, K_4)$, $R(C_6, C_6, K_4)$.
2. **2-color & 3-color graph Ramsey numbers (§3, §4, §6):**
   - Cycle-vs-clique $R(C_m, K_n)$, book/wheel/fan/complete-minus-edge $R(K_4 - e, K_4 - e, K_4 - e)$, $R(K_4 - e, K_5 - e)$, $R(W_m, W_n)$, $R(K_{2,s}, K_t)$, $R(K_{3,3}, K_n)$, $R(B_m, B_n)$, and 3-color/4-color $R(K_3, K_3, K_3, K_4)$, $R(K_3, K_4, K_4)$, $R(K_3, K_3, K_5)$, $R(K_4, K_4, K_3)$.
3. **Search Strategy:** Use fast bitboard C++17 (`g++ -O3`, `OMP_NUM_THREADS=2`) with **circulant / Cayley / block-circulant / Paley-perturbation warm starts + simulated annealing / tabu search** to rapidly probe 15–25 open `DS1` Rev. 18 cells, then lock in the strongest strict improvements (aim for **3 to 8 distinct DS1 Rev. 18 cells strictly beaten**!) with 100% exhaustive zero-violation verification!

**Honesty & Priority Rule (Law 4):**
- Quote exact `DS1` Rev. 18 section, page, and published lower/upper bounds for every improved cell, and check recent arXiv updates (2024–2026) so you never claim an already-published lower bound as new. State exact scope honestly.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove EVERY claimed lower bound in `Init`-only Lean 4.37.1 (target ZERO axioms; print `#print axioms` for every public theorem).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) exhaustive verifier + independent Python verifier(s) tested across ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout + tamper/corruption rejection tests (`>=6` corrupted colorings must fail!).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2`.
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage clean study under `deliverable/` (for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build artifacts, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after archive extraction.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em-dashes `—`, zero model/vendor/CLI names).
   - Write `WHY_PEEL.md` (mechanism analysis of why block-circulant / non-circulant symmetry breaking unlocked these Ramsey gaps).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local28_ramsey_ds1_multicolor_sweep/ASTRA_LOCAL28_RECEIPT.md` (`<= 40 lines`) summarizing every certified improvement, exact DS1 Rev. 18 baseline + page, Lean theorem count & axioms, oracle/tamper checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
