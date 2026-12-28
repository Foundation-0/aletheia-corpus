# Wave-5 Local Frontier Strike #22: Radziszowski `DS1` Revision 18 Multicolor & Cycle-Clique Small Ramsey World Records (Follow-Up Sweep) + `Init`-Only Lean 4.37.1

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` for fast C++17 bitset simulated annealing / tabu search / circulant / group-invariant / algebraic-coloring Ramsey search + exact exhaustive verification.
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`.
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (only standard Lean axioms or empty `[]`).

## Mission (Follow-Up to Our `R(C_4, C_4, C_4, K_4) >= 36` World Record!)
We ALREADY proved and sealed `36 <= R(C_4, C_4, C_4, K_4) <= 48` (improving Radziszowski's `DS1` Revision 18 §6.3.3(a) lower bound from `34` to `36` via an explicit 35-vertex 4-coloring). **Do NOT stop at `36` or duplicate `35` vertices for `R(C_4, C_4, C_4, K_4)`** — either push `R(C_4, C_4, C_4, K_4)` EVEN FURTHER (`37+`!) AND/OR smash **3 to 10 brand-new open lower-bound entries** across Stanisław Radziszowski's live *Small Ramsey Numbers* survey (`https://www.cs.rit.edu/~spr/ElJC/surveys.html`, DS1 Revision 18, checking recent 2024–2026 arXiv updates too so we NEVER claim an already-beaten bound!):

**Prime High-Yield Targets in Radziszowski `DS1` Rev. 18:**
1. **Multicolor Cycle–Clique & Cycle–Cycle Ramsey Numbers (§6.3, §6.2):**
   - $R(C_4, C_4, C_4, K_4)$ (`>= 37`? — pushing beyond our own `36`!), $R(C_4, C_4, C_4, K_5)$, $R(C_4, C_4, K_5)$, $R(C_4, C_4, K_6)$, $R(C_4, K_4, K_4)$, $R(C_4, C_4, C_4, C_4)$ (note: check exact live bound!), $R(C_4, C_4, C_5, C_5)$, $R(C_3, C_4, K_4)$, $R(C_3, C_4, C_4, C_4)$, $R(C_5, C_5, K_4)$, $R(C_6, C_6, K_4)$.
2. **Multicolor Classical & Book/Wheel/Sparse-Graph Ramsey Numbers (§6.1, §4, §5):**
   - $R(K_4-e, K_4-e, K_4-e)$, $R(K_4-e, K_4-e, K_4)$, $R(K_3, K_4, K_4)$, $R(K_3, K_3, K_5)$, $R(K_3, K_3, K_3, K_4)$, $R(C_4, K_n)$ (`n=9..12`), $R(B_m, B_n)$, $R(W_m, K_n)$, $R(K_{2,3}, K_n)$!
3. **Why-Peel / Algebraic Transfer:**
   - Analyze whether polarity-graph / finite-field / cyclic-group / product-coloring templates explain why the new colorings beat previous records, and whether they generalize to an infinite family or adjacent open cells!

## Verification & Deliverable Standards
- Check live `DS1` Revision 18 AND recent arXiv preprints (`2024–2026`) for every claimed cell; save a clean `.txt`/`.json` citation snapshot (NO `.html`!).
- Every claimed new lower bound MUST have:
  - Complete explicit coloring matrix/file in `deliverable/`
  - Deterministic C++17 `-O3` replay script + exhaustive exact check of EVERY forbidden subgraph tuple!
  - TWO independent zero-shared-code stdlib-only Python oracles passing `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s, zero float literals) + tamper-rejection tests!
  - `Init`-only Lean 4.37.1 formalization proving every claimed lower bound (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>` exit 0, standard axioms only!).
- Package cleanly inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/deliverable/`
  with `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, Python oracles, data, and `SHA256SUMS` (remove `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` BEFORE running `sha256sum`, verify `sha256sum -c SHA256SUMS`).
- Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero host paths, zero vendor/model names, zero em-dashes).
- Write a concise receipt (<=45 lines) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/ASTRA_LOCAL22_RECEIPT.md`.
