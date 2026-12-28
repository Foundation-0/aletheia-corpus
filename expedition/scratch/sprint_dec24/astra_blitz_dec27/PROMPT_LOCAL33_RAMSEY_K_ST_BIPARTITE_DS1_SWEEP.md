# Wave-9 Local Frontier Strike #33 — Complete Bipartite & Off-Diagonal Graph Ramsey Sweep (`DS1` Rev. 18 §3.3 & §4.2) + Zero-Axiom Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local33_ramsey_bipartite_ds1_sweep` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Smash 6+ MORE Live Radziszowski `DS1` Rev. 18 Bipartite & Graph Ramsey Bounds Outside `local22` & `local28` + Certify in Zero-Axiom Lean 4.37.1

Two sibling strikes ALREADY smashed Radziszowski's live survey (`DS1` Revision 18, `https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf`):
- `local22`: $37 \le R(C_4, C_4, C_4, K_4) \le 48$ (`+3`) & infinite family $R(C_4, C_4, C_4, K_{3r+1}) \ge 36r + 1$.
- **`local28_ramsey_ds1_multicolor_sweep`**: **4 zero-axiom bipartite Ramsey records** on §3.3.1(k) p. 23:
  * $R(K_{3,8}, K_{3,8}) \ge 50$ (was 43, `+7`)
  * $R(K_{4,5}, K_{4,5}) \ge 50$ (was 42, `+8`)
  * $R(K_{4,6}, K_{4,6}) \ge 50$ (was 43, `+7`)
  * $R(K_{4,7}, K_{4,7}) \ge 62$ (was 54, `+8`)

**FIRST:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local28_ramsey_ds1_multicolor_sweep/ASTRA_LOCAL28_RECEIPT.md` and inspect its construction (`deliverable/README.md`) so you have **ZERO overlap** with those 4 cells (unless you strictly raise one of them further—prioritize untouched open cells in `DS1` Rev. 18!).

Your mission: Fetch `DS1` Revision 18 (`ejcram18.pdf`) and sweep ALL remaining open **complete bipartite $R(K_{s,t}, K_{s,t})$ & off-diagonal $R(K_{s,t}, K_{u,v})$ / $R(K_{s,t}, K_m)$ / $R(B_n, B_m)$ / $R(K_m - e, K_n - e)$ / $R(W_m, W_n)$ / multicolor $R(K_{2,s}, \dots)$** entries in `DS1` Rev. 18 (§3.3, §3.4, §4.2, §6.3)!
- Especially check **§3.3.1(k) Table & text** for $K_{3,t}$ ($t=4..7, 9..12$), $K_{4,t}$ ($t=4, 8..12$), $K_{5,t}$ ($t=5..10$), $K_{2,s}$ vs $K_{2,t}$, $K_{3,3}$ vs $K_{3,t}$ / $K_n$, and 3-color $R(K_{3,3}, K_{3,3}, K_{3,3})$ / $R(K_{2,3}, K_{2,3}, K_{2,3})$ / $R(K_{2,4}, K_{2,4}, K_{2,4})$!
- Use fast C++17 (`g++ -O3`, `OMP_NUM_THREADS=2`) circulant / Paley / finite-field / Cayley / block-circulant + simulated annealing / tabu search to smash **6 to 15+ untouched `DS1` Rev. 18 cells** with exact, exhaustive zero-violation verification!

**Honesty & Priority Rule (Law 4):**
- Quote exact `DS1` Rev. 18 section, page, and published lower/upper bounds for every improved cell, and check recent 2024–2026 arXiv papers so every claimed improvement strictly exceeds every published bound located. State scope honestly.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove EVERY claimed Ramsey lower bound in `Init`-only Lean 4.37.1 with **ZERO axiom dependencies** (`#print axioms` empty for every theorem!).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) exhaustive verifier + deterministic replay AND 2 independent Python verifiers across ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout + comprehensive tamper rejection tests (`>=40` corrupted colorings must all be rejected!).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2`.
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage clean study under `deliverable/` (for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build artifacts, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after archive extraction.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em-dashes `—`, zero model/vendor/CLI names).
   - Write `WHY_PEEL.md` (algebraic/circulant/finite-field mechanism behind the bipartite Ramsey jumps and the exact obstruction where they saturate).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local33_ramsey_bipartite_ds1_sweep/ASTRA_LOCAL33_RECEIPT.md` (`<= 40 lines`) summarizing every certified record, exact DS1 Rev. 18 baseline + page, Lean theorem count & axioms, oracle/tamper checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
