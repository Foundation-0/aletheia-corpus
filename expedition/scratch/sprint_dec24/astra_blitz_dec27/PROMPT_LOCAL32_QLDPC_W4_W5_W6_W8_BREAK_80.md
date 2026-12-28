# Wave-9 Local Frontier Strike #32 — CSS qLDPC Break-80 & Hardware-Goldilocks (`w=4, 5, 6, 7, 8`) Exact Record Smash + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Push Beyond Our 107 Certified CSS qLDPC Capacity Records (`w=6: 28.44`, `w=7: 45.00`, `w=8: 66.25`) Into New Uncharted Territory!

Four prior strikes ALREADY delivered **107 exact-certified CSS qLDPC capacity records** dominating the live 8,910-entry `qecchallenge.com` board (`unitaryfoundation/qldpc-challenge`):
- `local3` (8), `cloud1` (1), `local11` (35), `local16` (48, up to `[[336,88,14]]` w=8 `51.33`, `[[384,48,14]]` w=6 `24.50`),
- **`local27_qldpc_ultra_frontier`** (**15 records**, shattering all 4 targets: **`[[396,36,11]]` w=5 `11.00` (+22)**, **`[[432,48,16]]` w=6 `28.44` (+24)**, **`[[470,94,15]]` w=7 `45.00` (+42)**, **`[[456,118,16]]` w=8 `66.25` (+28)**!).

**FIRST:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier/ASTRA_LOCAL27_RECEIPT.md` and inspect its construction (`deliverable/README.md` + `WHY_PEEL.md`) AND the full union of all **107 prior codes + live `qecchallenge.com` board** so you have **ZERO overlap** and strictly beat the live board, ALL 107 prior codes, AND all eligible direct sums at every `(n, w, d)` you claim!

## Uncharted Targets (Push Exact Distance Certification to the Next Ceiling!)
1. **Weight-6 Hardware-Goldilocks (`w = 6`):**
   - Push past `kd^2/n = 28.44` (`[[432,48,16]]`) toward **`kd^2/n >= 32..40+`** (at `n <= 640`, `d in 14..20`) AND/OR attack the **ultra-practical small/medium hardware window `n in 72..240, d in 8..16`** (beating `[[144,12,12]]` / `[[216,36,10]]` / `[[288,12,18]]`!).
2. **Weight-4 & Weight-5 Ultra-Low-Weight Frontier (`w = 4`, `w = 5`):**
   - **`w = 4`** (superconducting / neutral-atom dream weight!) — check live `qecchallenge.com` `w=4` gaps at `n in 40..400, d in 6..14`!
   - **`w = 5`** — push past `kd^2/n = 11.00` (`[[396,36,11]]`) toward **`kd^2/n >= 14..18+`** (`d >= 11..14`)!
3. **Weight-7 & Weight-8 Break-80 Frontier (`w = 7`, `w = 8`):**
   - Push **`w = 7`** past `45.00` (`[[470,94,15]]`) toward **`>= 52..60+`**, and **`w = 8`** past `66.25` (`[[456,118,16]]`) toward **`>= 75..90+`** (`d in 16..20`, `n <= 640`, keeping exact distance certification fast & 100% deterministic in C++17 `-O3` + independent Python!).
4. **100% EXACT Distance Certification (NO probabilistic / BP-OSD-only bounds!):**
   - EVERY claimed distance `d = min(d_X, d_Z)` MUST be **100% EXACTLY CERTIFIED** via deterministic C++17 `-O3` AND verified by an independent second exact verifier, with explicit minimum-weight logical operators `x, z` of exact weight `d_X, d_Z` exhibited!
   - Export clean `unitaryfoundation/qldpc-challenge`-compatible code files + metadata alongside the study package.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove CSS orthogonality (`H_X H_Z^T = 0`), check weight `<= w`, exact `k`, exact logical witnesses, and rational `kd^2/n` bounds in `Init`-only Lean 4.37.1 (`#print axioms` audited).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) verifier AND independent Python verifier(s) tested across ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with exact parity + corruption rejection tests (`>=50` mutations rejected!).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2` (`OMP_NUM_THREADS=2`).
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage final clean study under `deliverable/` (for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build products, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after archive extraction.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em-dashes `—`, zero model/vendor/CLI names).
   - Write `WHY_PEEL.md` (algebraic/homological mechanism + exact next ceiling).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/ASTRA_LOCAL32_RECEIPT.md` (`<= 40 lines`) summarizing every certified record, `kd^2/n` highlights, exact distance certification method, Lean theorem count & axioms, oracle/corruption checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
