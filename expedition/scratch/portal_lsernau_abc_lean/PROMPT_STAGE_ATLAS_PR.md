# Task: Stage Clean Self-Contained Lean 4.36.0 Module for `facebookresearch/atlas-lean` PR

Goal: Produce ONE clean, self-contained, zero-sorry Lean `v4.36.0` file at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean`
and commit it on a new branch `feat/erdos-936-977-364-from-abc` (do NOT push or open PR; leave ready to push to `https://github.com/ahrazzle/atlas-lean.git`).

## Source Material (our own verified Lean 4.36.0 proofs)
Read ONLY these source files:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos936FromAbc.lean`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos977FromAbc.lean`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/lean/Erdos364FromAbc.lean`
4. Reference style in `atlas_fast_push`:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/library/MathlibExt/NumberTheory/AbundantNonCoveringDivisorsErdosProblem277.lean` (lines 1-60 only)
   and check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/.github/workflows/` filenames + any quick PR checks (1 file read max).

## Requirements for `ErdosPowerfulFromAbc.lean`
1. Follow `atlas-lean` conventions (`v4.36.0`):
   - Standard file header (MIT or Apache-2.0 / clean copyright for our original contribution; note `lakefile.toml` sets `weak.linter.style.header = false`), `module`, `public import Mathlib...` (avoid importing all of `Mathlib` if targeted imports work cleanly, or use exact `public import Mathlib...` needed), clean module docstring `# Powerful values of 2^n ± 1, n! ± 1, and consecutive powerful triples from the abc conjecture` with `## References` (Erdős Problems #936, #977, #364; Granville 1998; Walsh 2000; Masser-Oesterlé abc conjecture), `@[expose] public section`, `namespace MathlibExt.NumberTheory.ErdosPowerfulFromAbc`.
   - Include clean definitions `AbcConjecture`, `IsPowerful`, `radical` (or use Mathlib's `Nat.Powerful` / `Nat.Prime.factorization` cleanly so it matches Mathlib 4.36!), and prove ALL SIX theorems with ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`:
     * Erdős #936 (4 parts): `{n | IsPowerful (2^n + 1)}`, `{n | IsPowerful (2^n - 1)}`, `{n | IsPowerful (n! + 1)}`, `{n | IsPowerful (n! - 1)}` are all `Set.Finite` under `AbcConjecture`.
     * Erdős #977 (factorial variant): finiteness of `n` where the largest prime factor of `n! ± 1` or powerful part behaves as proved in `Erdos977FromAbc.lean`.
     * Erdős #364: `{n | IsPowerful (n - 1) ∧ IsPowerful n ∧ IsPowerful (n + 1)}` is `Set.Finite` under `AbcConjecture` (via `(n - 1) * (n + 1) + 1 = n^2`).
   - ZERO internal IDs (no `LPI`, `SOP`, `Wave`, `Track`, `Astra`, `PQ`, `EXP`, `aletheia`), ZERO local filesystem paths.
2. **FAST Compile Verification (CRITICAL — do NOT run `lake build` in `atlas_fast_push`!):**
   Use the ALREADY-BUILT Mathlib `v4.36.0` `.olean`s in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/abc-lean`:
   Run:
   ```bash
   export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/abc-lean
   lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean
   ```
   Fix ANY errors OR linter warnings until exit code is `0` and there are `0` `sorry`/`admit`/`axiom`! (Note: if `module` + `public import` requires `--experimental` or works directly in Lean 4.36.0, verify it directly with `lake env lean` above!)
3. **Git Stage & Commit (do NOT push!):**
   In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push`:
   - `git remote add fork https://github.com/ahrazzle/atlas-lean.git` (or `set-url` if exists)
   - `git checkout -B feat/erdos-936-977-364-from-abc`
   - `git add library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean`
   - `git commit -m "Add Erdős #936, #977, and #364 powerful-number finiteness from abc"`
4. Write a concise `<=25L` receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ATLAS_PR_READY.md`
   listing: commit SHA, file path, line count, theorem names, `lake env lean` RC + warning count, and any `atlas-lean` CI requirements spotted in `.github/workflows/`.
