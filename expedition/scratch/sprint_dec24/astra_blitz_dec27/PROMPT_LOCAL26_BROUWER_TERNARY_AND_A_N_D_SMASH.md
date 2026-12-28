# Wave-7 Local Frontier Strike #26 — Brouwer Ternary (`A_3(n,d)`, `A_3(n,d,w)`) & Unrestricted Binary (`A(n,d)`) + Remaining `A(n,d,w)` Exact Record Smash + Lean 4.37.1

You are an independent mathematical discovery and formal-verification worker running locally (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your workspace is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local26_brouwer_ternary_and_binary_records` (create all outputs inside this directory ONLY; do not touch any git repo or sibling strike folder).

## Goal — Beat Live Brouwer Coding Tables Outside Already-Proved Cells & Certify Every Result in `Init`-Only Lean 4.37.1

Sibling strikes ALREADY proved 32 improvements on Brouwer's binary constant-weight table `Andw.html`:
- `local9_brouwer_records`: lower bounds $A(37..43, 8, 7)$
- `local17_grassl_brouwer_records`: lower bounds $A(57, 10, 8) \ge 2916$, $A(60, 10, 8) \ge 3149$
- `local18_brouwer_upper_lower_records`: 18 upper bounds (`A(26,8,7)`, `A(27,8,8)`, `A(29..32,10,11..12)`, `A(31,10,7)`, `A(33,10,7)`, `A(34,10,8)`, `A(37,10,8)`, `A(39,6,5)`, `A(40,6,6)`, `A(46,8,7)`, `A(52,8,7)`, `A(55,8,7)`, `A(55,10,7)`, `A(56,10,8)`) and 5 lower bounds (`A(44..47, 8, 7)`, `A(53, 8, 7)`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/ASTRA_LOCAL18_RECEIPT.md` and `local17_grassl_brouwer_records/ASTRA_LOCAL17_RECEIPT.md` first so you have **ZERO overlap** with those 32 cells!

Your mission is to scan Brouwer's **OTHER live tables** AND **untouched regions of `Andw.html`** (`https://aeb.win.tue.nl/codes/`) fetched fresh on `2026-12-27`, and produce **exact, Lean-4.37.1-certified upper AND/OR lower bound improvements**:
1. **Brouwer's Ternary / $q$-ary Tables:**
   - Ternary constant-weight $A_3(n, d, w)$ (`Andw3.html` or `ternary` tables on `aeb.win.tue.nl/codes/`),
   - Unrestricted ternary $A_3(n, d)$ and quaternary $A_4(n, d)$ (`ternary-1.html`, `quaternary-1.html`),
   - Doubly-constant-weight $T(w_1, n_1; w_2, n_2; d)$ or constant-composition codes $A(n, d, [w_1, w_2, ...])$ if tabulated live on `aeb.win.tue.nl/codes/`.
2. **Untouched Binary Constant-Weight `Andw.html` cells (`d = 4, 6, 8, 10, 12, 14` and larger `n`, `w = 4..14`) AND Unrestricted Binary `A(n, d)` (`binary-1.html`):**
   - Exact rational Delsarte / Johnson / Schrijver / Terwilliger / split-weight-distribution LP upper bounds (with rational dual certificates verifiable in exact integer arithmetic!) and Johnson/shortening/exact-counting recursions.
   - Exact group-orbit / cyclic / quasi-cyclic / lexicode / C++ local-search explicit codes for **lower bounds** (especially `d=10, w=7..10`, `d=12, w=8..12`, `d=8, w=7..9` for `n=48..63` outside `local9/17/18`, and ternary `A_3(n,d,w)` / `A_3(n,d)`!).

**Honesty & Priority Rule (Law 4):**
- Fetch live Brouwer HTML pages fresh on `2026-12-27` and record URLs, timestamps, and exact baseline numbers in `deliverable/evidence/sources.json` and `deliverable/evidence/baselines.json`.
- Also check against recent papers (e.g., Polak, Gijswijt, Litjens, Ostergard, Smith–Montemanni–Perkins, Chee–Ling, Brouwer updates) so you never misattribute known results; state exact scope honestly ("strictly improves Brouwer's live table fetched 27 December 2026; priority beyond checked tables remains open").
- ZERO overlap with the 32 cells from `local9`, `local17`, `local18`.

## Mandatory Engineering & Formal Verification Gate (100% Exact)
1. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put a clean `lakefile.lean` / `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in `deliverable/lean/`.
   - Certify EVERY claimed upper and lower bound in `Init`-only Lean 4.37.1 (zero axioms wherever elementary; if spectral/Delsarte uses standard axioms `propext`/`Classical.choice`/`Quot.sound`, document `#print axioms` cleanly for every theorem).
   - Run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <ModuleName>` inside `deliverable/lean/`!
2. **Zero-Shared-Code Independent Oracles:**
   - Independent C++17 (`g++ -O3`) verifier AND independent Python verifier(s), tested in ALL THREE Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with exact parity + corruption rejection tests (`>=4` corrupted inputs must fail).
   - Keep peak RAM `< 2 GiB` and CPU threads `<= 2` (`OMP_NUM_THREADS=2`).
3. **Clean Deliverable, Checksums & External Writing Gate:**
   - Stage final clean study under `deliverable/` (designed for `studies/<slug>/` in `Foundation-0/math0`), generate `deliverable/SHA256SUMS` AFTER removing `.lake/` build products, verify `sha256sum -c SHA256SUMS` passes 100% in-place and after extracting `deliverable.tar.gz`.
   - Write `deliverable/README.md` in crisp, restrained British-English research prose (no internal IDs, no `/home/` paths, no em-dashes `—`, no model/vendor/CLI names). Run:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict`
     and ensure `0` failures and `0` warnings!
   - Write `WHY_PEEL.md` (depth-3+ mechanism analysis of why these exact gaps existed in the live tables and what structural barrier remains).
4. **Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local26_brouwer_ternary_and_binary_records/ASTRA_LOCAL26_RECEIPT.md` (`<= 40 lines`) summarizing every certified improvement, baseline table/URL, Lean theorem count & axioms, oracle/corruption checks, `verify_apros_gate.py` result, and `SHA256SUMS` digest.
