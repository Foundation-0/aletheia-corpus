You are executing Wave 4A (Mistral-5 Flash PRIMARY): (1) Mandatory SOP-27 Recursive Why-Peel (L0->L5) + U-1..U-5 Neighbor Excavation on ALL 3 new LPI-144 breakthroughs, AND (2) Lean 4 unconditional/conditional Erdős closures for #373, #935, #393, #367 (and #208 feasibility) using `lsernau/abc-lean`'s `Theorems.abc`.

CRITICAL CONSTRAINT:
- Do NOT invoke `lake` or `lean` against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` while `task-62807` is running `leanchecker --fresh`! (Write clean `.lean` files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/` — we will compile & `leanchecker --fresh` them in one serialized `--pool lean` batch right after!)
- Strictly obey Laws 2, 3, 4, 5 & SOP-27 (exact formulas, verbatim file:line citations, zero `sorry`s, zero vocabulary smuggling, stop Why-peeling at concrete mathematical bedrock!).

Inputs on disk:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ASTRA_FRONTIER_UNLOCK_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/{Erdos936FromAbc.lean, Erdos936Unconditional.lean, Erdos977FromAbc.lean, SeedCatalytic.lean, PQ07TightMoves.lean}`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/fc_statements/{373,935,393,367,208}.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ENGINE_DISSECTION_AND_SOP27.md`

Tasks:
1. **Inspect `fc_statements/{373,935,393,367,208}.lean`** verbatim:
   - Notice which ones ALREADY contain proved `of_abc` theorems inside `formal-conjectures` vs which ones only have `sorry`!
   - For EVERY ONE that has an elementary, self-contained proof from `AbcConjecture` (aim especially at `#373`, `#935`, `#393`, `#367` — note Apache-2.0 attribution if adapting any FC statement, and prove cleanly in pure Mathlib on `Theorems.abc`!), write standalone zero-`sorry` Lean 4 files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/` (e.g., `Erdos373Unconditional.lean`, `Erdos935Unconditional.lean`, `Erdos367Unconditional.lean`, `Erdos393Unconditional.lean`) matching `Erdos936Unconditional.lean`'s exact pattern (`import Theorems.Abc`)! If any one requires heavy non-Mathlib lemmas (e.g., Baker/Stewart), report honestly why it fails the short-proof gate (Law 4) instead of writing a `sorry`!
2. **Mandatory SOP-27 Recursive "Why?" Peeling (L0 → L5) + Future-Back Inversion + U-1..U-5 Neighbor Excavation** on ALL THREE verified breakthroughs from Wave 3:
   - **Breakthrough 1:** Sharpened Rational ABC Constant (`exp(2^(2^(12n+89)))` → `exp(2^(2^(⌊23n/2⌋+84)))`) + Structural Double-Exponential Obstruction (`m = 2^l, l = Ω(t), Y = 2^(O(2^l))`).
     * Peel why `l = Ω(t)` forces the double exponential, what exact algebraic change (`Range.lean` `2^35→211815584`, `Q=z^n→z^(32n)`, `auxiliary2868`, `r=8192(l+3)`) bought the `⌊(n+1)/2⌋ + 5` tower drop, AND test **U-1..U-5**: does the **exact same `Range.lean`/`Q=z^(32n)`/`auxiliary2868` tightening** also sharpen:
       - `AbcNumberField`?
       - `Szpiro` (`szpiroIndex m = 36m + 40`)?
       - `Vojta` (`tower 5`)?
       - `ErdosSzemeredi` (`tower 9`)?
       - `FermatCatalan` / `Pillai` / `Mordell`?
       Check the exact dependency files in `repo/src/New/` (READ-ONLY!) and list EVERY downstream theorem whose explicit constant tightens for free!
   - **Breakthrough 2:** Open Erdős Closures via `Theorems.abc` (`#936` [all 4 parts], `#977` [`factorial`], plus `#373/#935/#393/#367`).
     * Peel the exact radical-growth inequality separating ABC-closable Erdős problems (`rad(a·b·c) ≤ c^{1-δ}`) from non-closable ones (`#364` none-vs-finitely-many, `#398` exact-set, `#850` existence-vs-finiteness) + check `U-1..U-5` for any other open `formal-conjectures` / `math0` problems (e.g. non-Erdős OEIS/NumberTheory/Silverman non-Wieferich/Granville squarefree!).
   - **Breakthrough 3:** `Seed` × `PQ-07` Catalytic Strassen Tight-Moves Refinement (`SeedCatalytic.lean` + `PQ07TightMoves.lean`).
     * Peel why `tight_catalytic_iff` and `catalytic_square_obstruction` arise simultaneously in `New.Seed` and `math0`'s `finite_power_catalytic_positivstellensatz` — what is the bare-form invariant (`Law 5 Stage A -> B`), and can it unify into a single Lean theorem in `Foundation-0/math0`?

Deliverables:
- Full treatise: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/SOP27_WHY_PEEL_LPI144_ABC_UNLOCKS.md`
- Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/WAVE4_SUMMARY.md`
- Clean zero-`sorry` Lean files (only those genuinely 0-`sorry`!) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/`
