# Wave-8 Local Frontier Strike #29 — Extremal Girth >= 5 (`ex(n, {C3, C4})`), `ex(n, C4)`, Girth >= 6 (`ex(n, {C3, C4, C5})`) & Cages Record Smash + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local29_girth5_turan_records` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Push Beyond `local20`'s 8 `ex(n, {C3, C4})` Records (`n = 137..144`) Into Adjacent & Higher-Order Extremal Girth Ranges!

A sibling strike (`local20_extremal_c4_golomb_records`) ALREADY proved 8 strict improvements for $\mathrm{ex}(n, \{C_3, C_4\})$ at $n = 137..144$ (`715, 724, 733, 742, 750, 759, 767, 776`). Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/ASTRA_LOCAL20_RECEIPT.md` first so you have **ZERO overlap** with $n = 137..144$!

Your mission: Fetch the latest live published tables (`Goedgebeur et al. arXiv:2508.05562v2`, `Pullagurla Dec 2026`, `Bong 2017`, `Abajo–Diánez`, `Exoo–Jajcay` cages, `House of Graphs`, `leapsinbounds.org`) and discover **10+ NEW exact-certified extremal graph records** in ONE OR MORE of these high-yield zones (ZERO overlap with `n = 137..144`!):
1. **$\mathrm{ex}(n, \{C_3, C_4\})$ (girth $\ge 5$ Turán numbers):**
   - Push into **$n \in [50, 136]$** (any gap in published tables!) AND **$n \in [145, 220]$** (e.g. induced subgraphs/blowups/incidence graphs of generalized quadrangles / polarity graphs / projective plane deletions / C++17 local search + spectral/degree-regularized annealing!).
2. **$\mathrm{ex}(n, C_4)$ ($C_4$-free Turán numbers, allowing triangles!):**
   - Check live published tables (Clapham–Flockhart–Sheehan, Yang–Rowlinson, Yuansheng–Rowlinson, Pullagurla, Goedgebeur, `OEIS A006855`) for $n \in [42, 140]$ where exact lower bounds have open gaps below polarity/Füredi bounds!
3. **$\mathrm{ex}(n, \{C_3, C_4, C_5\})$ (girth $\ge 6$ Turán numbers) OR Smallest $(k, g)$-Cages (Exoo–Jajcay dynamic survey):**
   - Even a single improved $(k, g)$-cage upper bound OR 6+ $\mathrm{ex}(n, \{C_3, C_4, C_5\})$ records beats decades-old benchmarks!

**Honesty & Priority Rule (Law 4):**
- Record exact source citations, URLs, fetch date (`2026-12-27`), and exact previous published records in `deliverable/sources.json` and `deliverable/baselines.json`. Check all recent 2025–2026 arXiv/aiXiv/House-of-Graphs tables so every claimed record strictly exceeds every published baseline found. State scope honestly.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove EVERY claimed extremal graph witness (exact vertex count, exact edge count, simplicity, exact girth / forbidden-cycle-freeness!) in `Init`-only Lean 4.37.1 (target ZERO axioms; print `#print axioms` for every public theorem).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) verifier + deterministic replay AND 2 independent Python verifiers across ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with exact parity + tamper/corruption rejection tests (`>=10` damaged graphs—extra edge forming a $C_3$/$C_4$/$C_5$, duplicate edge, self-loop—must all be rejected!).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2`.
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage clean study under `deliverable/` (for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build artifacts, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after archive extraction.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em-dashes `—`, zero model/vendor/CLI names).
   - Write `WHY_PEEL.md` (structural mechanism behind the improved incidence/polarity/deletion graphs).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local29_girth5_turan_records/ASTRA_LOCAL29_RECEIPT.md` (`<= 40 lines`) summarizing every certified record, baselines, Lean theorem count & axioms, oracle/tamper checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
