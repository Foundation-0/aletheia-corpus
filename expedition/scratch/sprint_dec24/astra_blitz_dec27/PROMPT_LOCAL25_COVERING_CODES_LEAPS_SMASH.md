# Wave-7 Local Frontier Strike #25 — Covering Codes (`leapsinbounds.org`, Keri, Mixed & Football Pool) Exact Record Smash + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local25_covering_codes_leaps_smash` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Beat Live Published Covering-Code Bounds & Certify Every Result in `Init`-Only Lean 4.37.1

A sibling strike (`local19_open_conjecture_resolution`) ALREADY proved 116 lower bounds for unrestricted $q$-ary Hamming covering codes $K_q(n, R)$ by counting matches among 3 free coordinates (read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/ASTRA_LOCAL19_RECEIPT.md` and `deliverable/data/bounds.tsv` first so you have **ZERO overlap** with those 116 cells!).

Your mission is to push **STRICTLY BEYOND** `local19` along one or more high-yield orthogonal axes:
1. **Live `leapsinbounds.org` binary/ternary/quaternary/quinary covering codes $K_q(n, R)$ (`q = 2, 3, 4, 5, ...`):** Fetch the live tables from `https://leapsinbounds.org` and Gerzson Keri's live covering-code tables (`https://www.sztaki.hu/~keri/codes/` or mirrors) and recent arXiv papers (`Gijswijt–Polak`, `Marosi`, `Ostergard`, `Janssen–Kilakos`, `Applegate–Rains–Sloane`).
   - **Higher-order free-coordinate & exact rational LP/SDP-dual lower bounds:** Generalize 3-coordinate match counting to **4-coordinate / 5-coordinate / pair-intersection / split-sphere / exact rational LP dual certificates** (and/or linear programming over subcube weight distributions, excess counting, or Terwilliger-inspired rational duals) to beat **live `leapsinbounds.org` and Keri lower bounds** for $K_2(n,R)$, $K_3(n,R)$ (including football pool $K_3(n,1)$), $K_4(n,R)$, $K_5(n,R)$, and larger $q$ NOT in `local19`'s 116 cells!
   - **Mixed covering codes $K(t, b; R)$** (covering $\mathbb{F}_3^t \times \mathbb{F}_2^b$ with radius $R$, a famous live Keri table with dozens of open gaps) OR **constant-weight covering / asymmetric covering / football-pool upper-bound explicit constructions** if you find genuine explicit codes that strictly lower a live upper bound!
2. **Upper-bound constructions (bonus if found!):** Explicit covering codes (via exact C++ simulated annealing / group-orbit / piecewise-constant / amalgamated direct sum) that strictly improve a live published upper bound in `leapsinbounds.org` or Keri's tables, with 100% exhaustive radius-$R$ verification.

**Honesty & Priority Rule (Law 4):**
- Fetch and record exact source URLs, fetch date (`2026-12-27`), and exact published values in `deliverable/evidence/sources.json` and `deliverable/evidence/baselines.json`.
- Check recent literature/arXiv/GitHub (`leapsinbounds.org`, Keri, Ostergard, Polak, Gijswijt, Marosi) so you never claim an already-known bound as new. State exact scope honestly (no inflated claims of global priority beyond the live tables/papers checked).
- ZERO overlap with `local19`'s 116 `(q, n, R)` entries.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Prove the general theorem(s) AND every claimed bound instance in `Init`-only Lean 4.37.1 (target ZERO axioms; if unavoidable, only standard `propext`/`Classical.choice`/`Quot.sound` and print `#print axioms` for every public theorem).
   - Run `lake build --wfail` (`RC=0`).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version` (Lean 4.37.1 `leanchecker` parses flags poorly and can consume 17 GiB RAM). ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) verifier AND independent Python verifier (`oracle_a.py` + `oracle_b.py` or C++ + Python), tested in ALL THREE Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with exact byte-identical stdout and corruption/negative rejection tests (`>=4` corrupted cases must fail).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2` (`OMP_NUM_THREADS=2`).
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage final clean study under `deliverable/` (designed to expand cleanly under `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build artifacts, verify `sha256sum -c SHA256SUMS` passes 100% both in-place and after extracting `deliverable.tar.gz`.
   - Write `deliverable/README.md` in crisp, restrained British-English research prose (no internal IDs like `LOCAL25`/`LPI-`/`SOP-`/`Track S`, no `/home/` paths, no em-dashes `—`, no model/vendor/CLI names, no `.html` bloat). Run:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict`
     and ensure `0` failures and `0` warnings!
   - Also write a concise `WHY_PEEL.md` (depth-3+ mechanism analysis: why the obstruction/inequality wins here, where it stops, and what exact structural generalization unlocks the next tier).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local25_covering_codes_leaps_smash/ASTRA_LOCAL25_RECEIPT.md` (`<= 40 lines`) summarizing every certified improvement, baseline table/URL, Lean theorem count & axioms, oracle/corruption checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
