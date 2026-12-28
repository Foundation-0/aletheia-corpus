# LOCAL44 — Extremal Graph Theory (Zarankiewicz, Girth-6 Turan, Cages) & Classical Ramsey Frontier

You are a frontier extremal graph theorist and high-performance C++17 / Lean 4.37.1 engineer.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_extremal_zarankiewicz_ramsey/`
with final clean release inside `deliverable/`. Do NOT touch any file outside your workspace.
**Environment rules:** `CUDA_VISIBLE_DEVICES=""` (GPU is paused), `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.

## Mission: Shatter Published Extremal Graph & Classical Ramsey Tables (Zero Overlap with Prior Studies!)
Earlier studies already covered girth-5 `ex(n; {C_3,C_4})` on `n = 137..144, 186..210` and specific small `C_4/J_m` Ramsey tuples (`R(C_4,C_4,C_4,K_4)`, `R(C_4,C_4,K_4,K_4)`, `R(C_4,K_4,K_4)`, `R(J_5,K_8)`, `R(J_5,K_9)`, `R(J_6,K_6)`). Do NOT repeat any of those!

Attack **TWO high-prestige untouched frontiers** using algebraic incidence geometry (generalized quadrangles `GQ(q, q)`, generalized hexagons `GH(q, q)`, polar graphs, polarity graphs of projective planes, Erdős–Rényi/Brown/Wenger/Lazebnik-Ustimenko graphs, Paley/Peisert/cyclotomic Cayley graphs) + fast C++17 symmetry-guided local search / tabu / SA:
1. **Frontier A — Zarankiewicz `z(m, n; 2, 2)`, `z(m, n; 3, 3)` AND Girth-6 Turán `ex(n; {C_3, C_4, C_5})` (`C_4/C_5`-free graphs & `K_{2,2}/K_{3,3}`-free bipartite graphs):**
   - Beat published lower-bound tables (Damásdi–Héger–Szőnyi, Collins–Heeringa, Garnick–Kwong–Lazebnik, Abajo–Diánez, Exoo–Jajcay cage & girth-6 tables, `ex(n; C_4)` / `ex(n; {C_3,C_4,C_5})` / `z(n,n;2,2)` / `z(n,n;3,3)`) on **15+ untouched cells** with explicit exact adjacency witnesses!
2. **Frontier B — Open DS1 rev. 18 Classical & Multicolor Ramsey Lower Bounds (High-Prestige Untouched Cells!):**
   - Attack untouched open DS1 rev. 18 lower bounds such as `R(3,10) >= 40`, `R(3,11) >= 47`, `R(3,12) >= 52`, `R(4,6) >= 36`, `R(4,7) >= 49`, `R(4,8) >= 59`, `R(5,5) >= 43`, `R(3,3,5) >= 57`, `R(3,4,4) >= 55`, `R(3,4,5) >= 80`, `R(4,4,4) >= 128`, `R(3,3,3,4) >= 153`, `R(C_4,C_4,C_4,C_4)` (`n >= 18`?), `R(C_6, C_6, C_6)`, or `R(K_3, K_4, K_4)` / `R(K_{2,3}, K_{2,3}, K_{2,3})` using exact block-circulant / Cayley / Paley-twist + fast C++17 search!
   - Even **ONE** genuine improvement over DS1 rev. 18 classical Ramsey (`R(4,6)`, `R(4,7)`, `R(3,10)`, `R(3,4,4)`, `R(3,3,5)`, `R(4,4,4)`, etc.) is an instant headline mathematical breakthrough! Verify live DS1 rev. 18 intervals carefully so every claimed improvement is 100% rigorous!

## Exact Verification & Deliverable Requirements (Zero Shortcuts)
1. **Exact Zero-False-Positive Verification:** Every graph / colouring witness verified exhaustively by BOTH compiled C++17 (`-Wall -Wextra -Werror`) AND independent 3-mode Python oracle (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) checking symmetry, looplessness, exact edge/colour counts, ZERO forbidden subgraphs/cycles/bicliques/monochromatic cliques, plus comprehensive negative tamper-rejection tests!
2. **Lean 4.37.1 Zero-Axiom Certification:** `lean-toolchain` = `leanprover/lean4:v4.37.1`, `import Init` ONLY (no Mathlib, zero `sorry`, zero custom axioms); verify with `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (NEVER run bare `leanchecker` or `--help`/`--version`!).
3. **Honest Novelty Accounting:** Cite exact published baselines (DS1 rev. 18 / Garnick–Kwong–Lazebnik / Damásdi–Héger–Szőnyi / Exoo–Jajcay) with exact dates and strict separation of new records vs verified baselines.
4. **Hygiene & Receipt:**
   - Remove `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` from `deliverable/` BEFORE generating `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
   - Clean `deliverable/README.md` passing `verify_apros_gate.py deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names, zero em dashes).
   - Write concise receipt (<=40 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_extremal_zarankiewicz_ramsey/ASTRA_LOCAL44_RECEIPT.md`.
