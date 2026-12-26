# Port Already-Proved Fermat–Catalan + Beal Finiteness from `abc` into `atlas-lean` Worktree

Goal: Create ONE clean, self-contained, zero-sorry Lean `v4.36.0` module in a FRESH git worktree off `origin/main` (do NOT touch existing branches in `atlas_fast_push` or `atlas_wt_367_935_393`!).

## Setup
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push`:
   `git worktree add -B feat/fermat-catalan-beal-from-abc ../atlas_wt_fermat_catalan_beal origin/main`
2. Target file:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_wt_fermat_catalan_beal/library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean`

## Source Material (ALREADY PROVED & VERIFIED — port directly!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/fc_wt_fermat_catalan/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean` (commit `95faaf9` — proves `fermat_catalan.variants.of_abc_lt_constant_mul`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/BealOfABC.lean` (proves `beal_conjecture.variants.finite_of_abc` combining `abc` with Mathlib's `FermatLastTheoremThree`!)
3. Reference `atlas-lean` `v4.36.0` style from `atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` (lines 1-60).

## Requirements
- Clean Apache-2.0 header (original contribution), `module`, `public import Mathlib...`, clean docstring referencing Fermat–Catalan conjecture, Beal's conjecture, Masser–Oesterlé $abc$ conjecture, and Euler's theorem ($n=3$ FLT in Mathlib), `@[expose] public section`, `namespace MathlibExt.NumberTheory.FermatCatalanBealFromAbc`.
- Deduplicate shared `AbcConjecture`, `radical`, and reciprocal-sum helpers (`1/m + 1/n + 1/k < 1 → ≤ 41/42`) cleanly so both `fermat_catalan_of_abc` and `beal_finite_of_abc` share the exact same clean core!
- Zero internal IDs, zero local paths, zero `sorry`/`admit`/`axiom`.
- Fast compile check against already-built `v4.36.0` Mathlib in `repo/`:
  ```bash
  cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0" lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_wt_fermat_catalan_beal/library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean
  ```
  Run until `EXIT=0` and `0` warnings!
- Commit cleanly on `feat/fermat-catalan-beal-from-abc` (mode `644`, do NOT push!).
- Write `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ATLAS_PR3_READY.md` with commit SHA, exact theorem names, line count, `EXIT=0`, warning count.
