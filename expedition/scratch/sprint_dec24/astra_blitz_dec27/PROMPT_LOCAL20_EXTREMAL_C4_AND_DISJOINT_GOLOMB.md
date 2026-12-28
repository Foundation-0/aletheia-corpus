# Wave-5 Local Frontier Strike #20: Extremal $C_4$-Free / Girth-$\ge 5$ Graphs, Disjoint Golomb Rulers $H(m, k)$, or Packing Designs $D(v, k, t)$ World Records + `Init`-Only Lean 4.37.1

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` for high-speed C++17 search and exact verification (`python3 -I -B` for independent exact stdlib-only dual verification).
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`.
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (only standard Lean axioms or empty `[]`).

## Mission
Discover and formally certify **multiple strict world-record improvements** on a live canonical discrete-mathematics table NOT already covered by our earlier strikes!

**Already sealed (DO NOT duplicate):**
- Zarankiewicz Table 4 (`z(6,20;3,5)=78`, `z(7,14;3,5)=68`) & Sadhu Conj 9.1 (`215/216`, `2/105`)
- Generalized Golomb `g=2 (n=20..21)`, `g=3 (n=19..28)` & Disjoint Golomb `H(9,13)<=134`, `H(2,24)=427`
- Brouwer `A(37..43, 8, 7)` (`local9`) and `A(n,d,w)` (`local18`), Grassl `codetables.de` (`local17`), Ramsey / La Jolla Covering Designs (`local15`), qLDPC (`cloud1`, `local3`, `local11`, `local16`), 4x4 Skew MatMul (`local13`), Spherical Codes (`local14`).

**Choose the HIGHEST-YIELD live canonical table below (check live published Dec 2026 values first!) and smash 3 to 15+ entries:**
1. **Disjoint Golomb Rulers $H(m, k)$ (extending our `H(9,13)<=134` breakthrough!):**
   - Check live published $H(m, k)$ tables (`arXiv` / Kløve / Shearer / Zhang-Ge / Drakakis / `2024-2026` tables) and smash multiple open cells `(m, k)` (e.g., `m=3..12`, `k=9..18`, or exact values / tighter bounds!).
2. **Extremal $C_4$-free graphs $ex(n, C_4)$ (OEIS `A006855`) OR girth-$\ge 5$ extremal graphs $ex(n, \{C_3, C_4\})$ (OEIS `A006856`) OR $ex(n, K_{2,3})$ / $ex(n, K_{3,3})$:**
   - Check live published tables (Garnick-Kwong-Lazebnik, Yuansheng-Rowlinson, Exoo, McKay, OEIS `A006855`/`A006856`, House of Graphs). Search via C++17 bitset simulated annealing / polarity-graph perturbation / circulant / group-invariant constructions for strict new maximum edge counts on open vertex counts `n`!
3. **Dan Gordon's Packing Designs $D(v, k, t)$ (`https://www.dmgordon.org/`) OR Optical Orthogonal Codes / Difference Triangle Sets / Costas / Modular Golomb Rulers:**
   - Beat live published lower/upper bounds with exact explicit witnesses!

## Verification & Deliverable Standards
- Verify EVERY claimed improvement against live published tables (save clean `.txt`/`.json` citation snapshot — NO `.html`!).
- Verify EVERY witness with TWO independent zero-shared-code stdlib-only Python oracles (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero float literals, plus tamper-rejection tests) AND compile + kernel-check in `Init`-only Lean 4.37.1 (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`).
- Package cleanly inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/deliverable/`
  with `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, Python oracles, witness data, and `SHA256SUMS` (remove `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` BEFORE running `sha256sum`, then verify `sha256sum -c SHA256SUMS`).
- Verify external writing gate: `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero host paths, zero vendor/model names, zero em-dashes).
- Write a concise receipt (<=45 lines) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/ASTRA_LOCAL20_RECEIPT.md`.
