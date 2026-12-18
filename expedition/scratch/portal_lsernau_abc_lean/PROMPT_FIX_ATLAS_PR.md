# Port Already-Compiled Lean 4.36.0 Erdős #936/#977/#364 Proofs into `atlas-lean` and Commit

Target file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean`

**DO NOT rewrite proofs from scratch!** Start directly from our ALREADY-COMPILED Lean `v4.36.0` source files:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos936FromAbc.lean`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos977FromAbc.lean`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos364FromAbc.lean`

Combine them cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` matching `atlas-lean`'s `v4.36.0` style:
- Clean copyright header (original contribution, Apache-2.0 or MIT), `module`, `public import Mathlib...`, clean module docstring with references to Erdős Problems #936, #977, #364, `@[expose] public section`, `namespace MathlibExt.NumberTheory.ErdosPowerfulFromAbc`.
- Deduplicate shared helpers (`AbcConjecture`, `IsPowerful`, `radical`) cleanly across #936, #977, and #364.
- Zero internal IDs (`LPI`/`SOP`/`Wave`/`Track`/`Astra`/`PQ`/`EXP`/`aletheia`), zero local filesystem paths, zero `sorry`/`admit`/`axiom`.

Fast compile check (Mathlib `v4.36.0` is ALREADY built in `repo/`):
```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0" lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean
```
Run until exit code `0` and `0` warnings!

Then in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push`:
- `chmod 644 library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean`
- `git remote add fork https://github.com/ahrazzle/atlas-lean.git` (or `set-url` if already exists)
- `git checkout -B feat/erdos-936-977-364-from-abc`
- `git add library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean`
- `git commit -m "Add Erdős #936, #977, and #364 powerful-number finiteness from abc"`
- Do NOT push!

Write `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ATLAS_PR_READY.md` with commit SHA, exact theorem names, line count, and `EXIT=0` + warning count.
