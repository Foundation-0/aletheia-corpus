You are executing Wave 4A-2 (GPT-6.3-Astra SECONDARY PURE MATH): Close additional OPEN Erdős problems (`#373`, `#935`, `#393`, `#367`, and `#208` if clean) in Lean 4 on top of `lsernau/abc-lean`'s verified `Theorems.abc`!

CRITICAL CONSTRAINTS:
- READ-ONLY against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (NEVER write inside `repo/` or run `lake build` inside `repo/`!).
- Write all new `.lean` files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/`.
- You MAY compile ONLY your new files using `lean` with `LEAN_PATH` pointing read-only at `repo/.lake/build/lib/lean` + packages (just like `verify_all_astra_unlocks.sh`, outputting `.olean` into `astra_unlocks/wave4_erdos/.out/`), AFTER checking `verify_all_astra_unlocks.sh` finishes (or simply write clean `.lean` files and compile with `-j 2` into `.out/`!).
- ZERO `sorry`, ZERO `admit`, ZERO custom axioms (verify `#print axioms` shows ONLY `[propext, Classical.choice, Quot.sound]`!).

Inputs on disk:
- Official `google-deepmind/formal-conjectures` statements (Apache-2.0):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/fc_statements/{373,935,393,367,208}.lean`
- Your already-verified files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`:
  `Erdos936FromAbc.lean`, `Erdos936Unconditional.lean`, `Erdos977FromAbc.lean`, `FCBridge.lean` (`fc_abc` now passes cleanly!)

Tasks:
1. Inspect `fc_statements/{373,935,393,367,208}.lean` carefully!
2. For EVERY ONE whose reduction from `AbcConjecture` / `Theorems.abc` / `fc_abc` can be proved cleanly in pure Mathlib with **ZERO `sorry`s** (start with the cleanest & fastest first: `#935` parts (i)/(ii) if clean, `#367` `higher_full_parts_abc_two`, `#373`, `#393`, `#208`!):
   - Write a self-contained Lean 4.36.0 file in `astra_unlocks/wave4_erdos/` (e.g., `Erdos367FromAbc.lean`, `Erdos935FromAbc.lean`, `Erdos373FromAbc.lean`, `Erdos393FromAbc.lean`, `Erdos208FromAbc.lean`, plus a combined `Wave4Unconditional.lean` importing `Theorems.Abc` that discharges every proved one unconditionally with `#print axioms`!).
   - Keep exact `google-deepmind/formal-conjectures` theorem statement shapes (and note Apache-2.0 attribution if quoting FC statements) so each `of_abc` theorem can also be upstreamed cleanly to `formal-conjectures`!
   - If any of the 5 requires heavy unformalized analytic/S-unit machinery (e.g. Baker/Stewart/Mahler beyond Mathlib), do NOT write a `sorry` — document the exact missing Mathlib lemma honestly in `WAVE4_ERDOS_FINDINGS.md`!
3. Compile every `.lean` file you write against `v4.36.0` (into `wave4_erdos/.out/`, zero writes to `repo/`) and verify `#print axioms` prints ONLY `[propext, Classical.choice, Quot.sound]`!

Deliverables:
- Verified `.lean` files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/`
- Compact summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/wave4_erdos/WAVE4_ERDOS_FINDINGS.md` with exact theorem names, compilation status, `#print axioms` output, and honest blockers for any skipped problem.
