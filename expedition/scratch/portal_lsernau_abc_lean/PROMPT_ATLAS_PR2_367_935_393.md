# Port Already-Compiled Lean 4.36.0 Erdős #367, #935, #393 Proofs into `atlas-lean` Worktree

Goal: Create a clean, self-contained, zero-sorry Lean `v4.36.0` module in a FRESH git worktree off `origin/main` (do NOT touch `atlas_fast_push`'s current branch `feat/erdos-936-977-364-from-abc`!).

## Setup
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push`:
   `git worktree add -B feat/erdos-367-935-393-from-abc ../atlas_wt_367_935_393 origin/main`
2. Target file:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_wt_367_935_393/library/MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc.lean`

## Source Material (DO NOT rewrite from scratch — port directly from our ALREADY-COMPILED Lean 4.36.0 files!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Wave4ABC.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Wave4Block.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Wave4Factorial.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos367FromAbc.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos935FromAbc.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos393FromAbc.lean`
- Reference style from commit `117f2f7` in `atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` (lines 1-60).

## Requirements
- Clean Apache-2.0 header (original contribution), `module`, `public import Mathlib...`, clean docstring referencing Erdős Problems #367, #935, #393, `@[expose] public section`, `namespace MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc`.
- Deduplicate shared helpers cleanly; zero internal IDs (`LPI`/`SOP`/`Wave`/`Track`/`Astra`/`PQ`/`EXP`/`aletheia`), zero local paths, zero `sorry`/`admit`/`axiom`.
- Fast compile check against already-built `v4.36.0` Mathlib in `repo/`:
  ```bash
  cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0" lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_wt_367_935_393/library/MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc.lean
  ```
  Run until `EXIT=0` and `0` warnings!
- Commit cleanly on `feat/erdos-367-935-393-from-abc` (mode `644`, do NOT push!).
- Write `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ATLAS_PR2_READY.md` with commit SHA, exact theorem names, line count, `EXIT=0`, warning count.
