# Wave-6 Local Frontier Strike #23: Combinatorial Designs — Difference Triangle Sets (DTS), Optical Orthogonal Codes (OOC), Packing Designs $D(v,k,t)$, or Mutually Orthogonal Latin Squares (MOLS) World Records + `Init`-Only Lean 4.37.1

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` for high-speed C++17 search and exact exhaustive verification (`python3 -I -B` for independent stdlib-only dual oracles).
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`.
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (only standard Lean axioms or empty `[]`).

## Mission
Discover and formally certify **multiple strict world-record improvements** on a canonical live combinatorial-design table NOT duplicated by our earlier strikes!

**Already sealed (DO NOT duplicate):**
- Generalized Golomb $B_2[g]$ (`local10`), Disjoint Golomb `H(9,13)<=134` (`cloud10`) & `local20`
- Zarankiewicz (`local7`, `cloud2`, `local12`), Brouwer `A(n,d,w)` (`local9`, `local18`), Grassl (`local17`), Ramsey (`local15`, `local22`), qLDPC (`cloud1`, `local3`, `local11`, `local16`), Spherical Codes (`local14`).

**Prime High-Yield Targets (verify live Dec 2026 tables first, then commit hard to the sharpest target for 3–15+ strict improvements):**
1. **Difference Triangle Sets (`DTS(n, k)` — IBM Research / Shearer / Koukouvinos / Colbourn-Dinitz live tables!):**
   - An `(n, k)`-DTS is `n` sets of `k+1` integers `[0 = a_{i,0} < a_{i,1} < ... < a_{i,k}]` whose `n * k * (k+1) / 2` positive intra-set differences `a_{i,r} - a_{i,s}` are ALL distinct; minimize the scope `M = max_{i} a_{i,k}`!
   - Used directly for convolutional self-orthogonal error-correcting codes, radar, and sparse deterministic incidence graphs!
   - Check live published `DTS(n, k)` bounds (Shearer / IBM Research / Koukouvinos / recent `2020–2026` papers) for `k in {4, 5, 6, 7}` and `n in {5..25}` — C++17 tabu/simulated annealing beats published scopes fast and cleanly!
2. **Optical Orthogonal Codes `(n, w, 1)` or `(n, w, 2, 1)` (OOC) / Constant-Weight Cyclic Codes / Costas Arrays:**
   - Maximize code size `|C|` for cyclic length `n`, weight `w in {4, 5, 6}`, auto-/cross-correlation `<= 1` (or `<= 2`), beating published Johnson-gap tables!
3. **Packing Designs $D(v, k, t)$ (`https://www.dmgordon.org/`) or Orthogonal Arrays `OA(N, k, s, t)` / Transversal Designs / MOLS:**
   - Beat live published tables with exact explicit block/orbit witnesses!

## Verification & Deliverable Standards
- Check live Dec 2026 published bounds for every claimed cell; save clean `.txt`/`.json` citation snapshot (NO `.html`!).
- Every claimed record MUST have:
  - Explicit witness files + deterministic C++17 `-O3` replay script + exhaustive constraint check.
  - TWO independent zero-shared-code stdlib-only Python oracles passing `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s, zero float literals) + tamper-rejection tests.
  - `Init`-only Lean 4.37.1 formalization proving every claimed record (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>` exit 0, standard axioms only!).
- Package cleanly inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/deliverable/`
  with `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, Python oracles, witness data, and `SHA256SUMS` (remove `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` BEFORE running `sha256sum`, verify `sha256sum -c SHA256SUMS`).
- Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero host paths, zero vendor/model names, zero em-dashes).
- Write a concise receipt (<=45 lines) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/ASTRA_LOCAL23_RECEIPT.md`.
