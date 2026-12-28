# Play 2 Frontier Math Strike — Exact Structure & Rank-16 Integer/Ternary Attack on the `8×8×8` Remainder Core `T_core` of `⟨4,4,4⟩` Rank-48

## Context & Discovery to Exploit
In our newly audited study (`Foundation-0/math0#438`, `studies/fmm-integrality-rigidity/`), the published `⟨4,4,4⟩` rank-48 rational scheme (`q444.json`) splits into:
- `A`: **32** terms that are ALREADY 100% ternary (`{-1, 0, 1}` at both factor and outer-product level),
- `B`: **16** quarter-denominator terms (`|scalar| = 1/4`) that are orbit-rigidly trapped by a 256-edge `(8, 16)`-biregular six-matrix cyclic-trace conflict graph.

Our Why-Peel (`SOP27_WHY_PEEL_PLAY2_FMM.md`) just discovered a stunning structural collapse:
- The 16-term sum `T_B = T_{⟨4,4,4⟩} - T_A` is an **exact primitive integer tensor** (`1212/4096` nonzeros) whose flattening ranks are **`(8, 8, 8)`** over `ℚ`, `𝔽_2`, and `𝔽_3` (exact half of `16`)!
- Projected to its `8 × 8 × 8` concise core `T_core ∈ ℤ^8 ⊗ ℤ^8 ⊗ ℤ^8` (`170/512` nonzeros, entries in `{-2, -1, 0, 1, 2}`), `T_core` has explicit rank `≤ 16` over `ℤ[1/2]` (`ℚ`).
- **THE WORLD-RECORD STAKE:**
  - If `T_core` (or `T_B` in the ambient `16 × 16 × 16` space, remembering `T_A` is already 32 ternary terms!) admits ANY **16-term integer or ternary `{-1,0,1}` decomposition** (outside the `GL_4(ℚ)^3` orbit of `B`), then `T_A + T_B_new` IMMEDIATELY yields the **FIRST-EVER INTEGER / TERNARY RANK-48 SCHEME FOR `⟨4,4,4⟩` MATRIX MULTIPLICATION** (beating Strassen's 49 over `ℤ` / `{-1,0,1}`!)
  - Conversely, if **`R_{𝔽_2}(T_core) ≥ 17`** (or **`R_ℤ(T_core) ≥ 17`** via an exact algebraic/computational obstruction — e.g. `𝔽_2` substitution/Koszul/Strassen lower bound, SAT UNSAT certificate, or exact mod-2 / mod-3 / exact division-algebra rank bound!), that proves a **second, deeper frontier obstruction theorem** showing that EVEN replacing the sum `T_B` arbitrarily (leaving the `q444` orbit completely!) cannot achieve integer rank 48 while keeping `A` fixed!

## Source Files (Read First!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/SOP27_WHY_PEEL_PLAY2_FMM.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/schemes/q444.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/work/whypeel_TB_core.json` (and `work/whypeel_TA_TB.json` — recompute `T_A`, `T_B`, `T_core` directly from `q444.json` independently to be 100% certain of exact unimodular integer bases!)

## Target Directory
Write all work, code, certificates, and deliverables under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/`
- Final concise report (`<= 45` lines): `ASTRA_PLAY2_TCORE_REPORT.md`
- Clean self-contained reproducible package (with `README.md`, `RESULTS.md`, `src/`, `tests/`, `SHA256SUMS`, zero `__pycache__`, zero bare `assert`s, zero host paths/internal IDs, `apros --dupes --strict` `0/0`): `deliverable/`

## Research Plan (Attack Both Ends Rigorously — CPU <= 4 threads, Zero GPU)
1. **Exact Unimodular Core Extraction & Algebraic Identification of `T_core`:**
   - Recompute `T_A`, `T_B = T_{⟨4,4,4⟩} - T_A` directly from `q444.json` over exact `int` / `Fraction`.
   - Find **unimodular integer lattice bases** (via HNF/SNF over `ℤ`, NOT merely rational `ℚ`-bases!) for the image of each mode flattening of `T_B` so that **`T_B` admits an integer rank-`r` decomposition in `ℤ^{16×16×16}` IF AND ONLY IF `T_core_ℤ` admits an integer rank-`r` decomposition in `ℤ^{8×8×8}`** (check SNF invariant factors of the 3 flattenings of `T_B` — are all invariant factors `1`, or are there `2`'s?! That SNF check itself could reveal an instant mod-2 or integrality gap between `T_B` and `T_core`!!).
   - Identify the **exact algebraic structure** of `T_core`:
     - Compute the slice determinant polynomial `P(x_0, ..., x_7) = det(Σ x_i S_i)` in all 3 modes (factor it over `ℚ`, `ℚ(i)`, `ℚ(√2)`, `ℝ`, `𝔽_2`, `𝔽_3`! Check if `P` actually vanishes on any real/rational nonzero vector — remember random sampling misses codimension-1 hypersurfaces if `P` splits into linear/quadratic factors, OR if `P` is a power of a positive-definite quadratic form like `(Σ x_i^2)^4`!!).
     - Compute the centroid (`C(T_core)`), left/middle/right nuclei, and exact Lie algebra of derivations (`Der(T_core)`), plus exact isotopy check against standard `8`-dim algebras (`M_2(ℚ(i))`, `M_2(ℚ[x]/(x^2+1))`, `M_2(ℚ(√±2))`, `ℍ ⊗ ℚ(√d)`, `𝕆`, `⟨2,2,2⟩ ⊗ ℂ`, etc.)!
     - Explain **mathematically** WHY `T_B` has rank 16 over `ℤ[1/2]` and flattening rank 8!
2. **Exact `𝔽_2` (and `𝔽_3`) Tensor Rank Investigation of `T_core mod 2`:**
   - Compute exact algebraic lower bounds on `R_{𝔽_2}(T_core)` (and `R_ℚ(T_core)`, `R_{𝔽_3}(T_core)`):
     - Exact substitution method (over `𝔽_2` and `ℚ` — properly implemented, testing ALL nonzero linear combinations of slices in `𝔽_2^8` since `|𝔽_2^8 \ {0}| = 255` is tiny!!).
     - Exact Koszul flattening / Strassen's equations (`rank([S_i S_j^{-1}, S_k S_j^{-1}])`!).
     - Exact `𝔽_2` slice rank / minimum rank in `span_{𝔽_2}(S_0, ..., S_7)` (exhaust all `255` nonzero slices in each of the 3 modes — instantaneous!).
   - **Direct `𝔽_2` Rank-16 Search:** Since `T_core mod 2` is only `8 × 8 × 8` over `𝔽_2`:
     - Check if `T_core mod 2` can be written as a sum of `≤ 16` binary rank-1 tensors (try flip-graph starting from a valid higher-rank binary decomposition of `T_core mod 2`, e.g. from Gaussian/slice decomposition of rank `≤ 24..32`, AND/OR exact SAT solver if `cadical`/`kissat`/`z3`/`pysat` is installed, or fast custom C++ flip-graph/branch-and-bound!).
     - Record exact best upper bound `R_{𝔽_2}(T_core) ≤ U_2` AND best proven lower bound `L_2 ≤ R_{𝔽_2}(T_core)`!
3. **Direct Integer / Ternary Rank-16 Search on `T_core` (and Alternative Splits of `q444`):**
   - If `R_{𝔽_2}(T_core) ≤ 16` is achieved (or directly in `ℤ` / `{-1,0,1}`):
     - Attempt to lift any `𝔽_2` rank-16 decomposition to `ℤ` / `{-1, 0, 1}` (mod-2 -> mod-4 -> `ℤ` Hensel/SAT lifting + C++ flip-graph over `ℤ` / `{-1, 0, 1}`!).
     - Also check if `T_core` has a **rank-17** ternary decomposition (wait: `32 + 17 = 49` matches Strassen, `32 + 16 = 48` beats Strassen!).
   - Also check whether ANY *other* exact integer sub-sum of `q444.json` (or `q444` over `𝔽_2`!) or `⟨2,4,5⟩` / `⟨3,4,7⟩` exhibits the same half-rank core collapse (`T_B` core rank `= d/2`) — turning a single observation into a general structural theorem if it repeats!
4. **Independent Exact Verification & Deliverable Hygiene:**
   - Every claimed rank bound, algebraic identity, SNF factor, slice determinant factorization, and any discovered decomposition MUST be independently verified by a zero-shared-code exact `int`/`Fraction` verifier (all 3 R4 Python modes `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`).
   - Run `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `deliverable/README.md`, `deliverable/RESULTS.md`, and `ASTRA_PLAY2_TCORE_REPORT.md` (and make sure NO `prose.log` or file inside `deliverable/` ever mentions `../` or internal report names!).
   - Write `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` 100% OK.
   - Write concise final report (`<= 45` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/ASTRA_PLAY2_TCORE_REPORT.md`.
