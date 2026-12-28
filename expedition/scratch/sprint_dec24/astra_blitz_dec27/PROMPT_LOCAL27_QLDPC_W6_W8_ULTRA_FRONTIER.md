# Wave-7 Local Frontier Strike #27 — Ultra-Frontier CSS qLDPC (`w=5, 6, 7, 8`: Hunting `w=6 kd^2/n > 28` & `w=8 kd^2/n > 60` + Exact Lean 4.37.1)

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Push Beyond Our 92 Prior Certified CSS qLDPC Capacity Records Into New Frontier Regimes!

Three prior strikes ALREADY delivered **92 exact-certified CSS qLDPC capacity improvements** over the live `qecchallenge.com` board (`unitaryfoundation/qldpc-challenge`):
- `local3` (8 records), `local11` (35 records, led by `[[230,62,11]]` w=8 `kd^2/n=32.62`),
- **`local16_qldpc_w6_gross_breaker`** (**48 records**, led by `[[336,88,14]]` w=8 `kd^2/n=51.33`, `[[300,60,15]]` w=8 `kd^2/n=45.00`, `[[384,48,14]]` w=6 `kd^2/n=24.50`, `[[290,58,12]]` w=7 `kd^2/n=28.80`, `[[330,30,10]]` w=5 `kd^2/n=9.09`).

**FIRST:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker/ASTRA_LOCAL16_RECEIPT.md` and inspect its construction family (`deliverable/README.md` or metadata) AND the full baseline set of all 92 prior codes + live `qecchallenge.com` board so you have **ZERO overlap** and strictly dominate BOTH the live board AND all 92 prior codes AND all eligible direct sums at every `(n, w, d)` you claim!

## Frontier Targets (Pick the Highest-Yield Exact-Certifiable Winners!)
1. **Hardware-Goldilocks Low-Weight Frontier (`w = 5` and `w = 6`):**
   - Push **`w = 6`** strictly past `kd^2/n = 24.50` (hunt `n in 144..500`, `d in 10..20`, e.g., `kd^2/n >= 26..35+`) AND/OR smaller-block hardware-sweet-spot `n <= 240` (`[[n, k, d]]` beating IBM Gross `[[144,12,12]]` and `local16`'s `[[216,36,10]]` / `[[308,44,12]]` / `[[384,48,14]]`!).
   - Push **`w = 5`** (huge under-explored headroom—`local16` just gained `+18` qubits on `[[330,30,10]]`!) across `n in 100..450, d in 8..14`!
   - Explore **non-abelian lifted-product / two-block group algebra (2BGA) / generalized bicycle (GB) / bivariate bicycle (BB) / hypergraph product / balanced product / quasi-cyclic coprime-ring** constructions where exact distance certification is tractable!
2. **High-Efficiency `w = 7` and `w = 8` Frontier:**
   - Push **`w = 8`** past `kd^2/n = 51.33` (hunt `kd^2/n >= 55..70+` at `n <= 480`, `d >= 14..18`!) and **`w = 7`** past `28.80` (hunt `>= 35+`)!
3. **100% EXACT Distance Certification (NO probabilistic / Monte Carlo / BP-OSD-only bounds!):**
   - EVERY claimed distance `d = min(d_X, d_Z)` MUST be **EXACTLY CERTIFIED** (via exact branch-and-bound / meet-in-the-middle / exact MILP/SAT/algebraic-group-orbit minimum-weight search in C++17 `-O3`, cross-checked by a completely independent second exact verifier!).
   - Every claimed code MUST satisfy `H_X H_Z^T = 0 (mod 2)`, exact `k = n - rank(H_X) - rank(H_Z)`, exact max check weight `w`, and exact minimum logical operator weight `d_X >= d`, `d_Z >= d` (with explicit minimum-weight logical operators of weight `d_X`, `d_Z` exhibited!).
   - Export every record in clean `unitaryfoundation/qldpc-challenge`-compatible format (parity matrices + metadata) alongside the study package.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove CSS orthogonality (`H_X H_Z^T = 0`), check weight `<= w`, exact `k` (via rank/pivots), and exact distance lower-bound certificates (or exact algebraic/orbit witness checks + structural theorems) in `Init`-only Lean 4.37.1 with ZERO axioms (or document `#print axioms` cleanly).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) verifier AND independent Python verifier(s), tested in ALL THREE Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with exact parity + corruption rejection tests (`>=4` corrupted codes must fail).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2` (`OMP_NUM_THREADS=2`).
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage final clean study under `deliverable/` (designed for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build products, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after extracting `deliverable.tar.gz`.
   - Write `deliverable/README.md` in crisp, restrained British-English research prose (no internal IDs, no `/home/` paths, no em-dashes `—`, no model/vendor/CLI names). Run:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict`
     and ensure `0` failures and `0` warnings!
   - Write `WHY_PEEL.md` (depth-3+ mechanism analysis: what group-ring/homological structure drove these new peaks and where the exact next ceiling lies).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier/ASTRA_LOCAL27_RECEIPT.md` (`<= 40 lines`) summarizing every certified record, `kd^2/n` highlights, exact distance certification method, Lean theorem count & axioms, oracle/corruption checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
