Implement and verify the surgical, exact-parity Lean `112` declaration-coverage fix in the ALREADY-CLONED staging repository:
`$HOME/Projects/expedition/scratch/pr_stage/pr_cops_lean_112_coverage/repo`
(already on branch `fix/lean-112-declaration-coverage` at upstream `main` `dc7b746f139b9cdcaf1fbb6a58bfe88c76a8e70c`; `make -B all` already works with Jansson!).

DO NOT run the full 1,199-test suite up front (it wastes time on unrelated PATH/runtime tests). Go straight to reading, implementing, building, and running targeted + parity tests!

Steps:
1. Read `src/cops_local_reads.py` (around `112` / Lean matcher lines 190–280), `native/text.inc` (lines 310–440), and the existing native-text/code-112 test files (`rg -n "112|lean" tests/`). Also skim `scratch/portals/ml_wave_dec20/REPORT_COPS_RECOVERY.md` for the real Lean benchmark file paths (`CopsonInequality`, `CopSOSConvex`).
2. Implement exact, byte-for-byte identical Lean 4 declaration matching for `112` in BOTH `src/cops_local_reads.py` AND `native/text.inc`:
   - Track nested Lean block comments (`/- ... -/` with arbitrary nesting depth, ignoring `--` inside block comments and `/-` inside `--` line comments or quoted strings; handle string literals `"..."` with `\"` escapes so `/-` inside strings doesn't start a block comment).
   - At top-level (or column-0 / non-commented line start outside block comments, preserving `cops`'s existing indentation/top-level convention — check how `112` handles indentation in `src/cops_local_reads.py` and `native/text.inc`!), match standard Lean 4 declarations:
     - Optional leading `@[...]` attribute(s) on the same line (including multiple `@[simp] @[inline]` or `@[simp, ext]`).
     - Optional modifier sequence (0 or more, whitespace-separated): `private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped`, `local`.
     - Declaration keyword followed by whitespace (or `:` / `{` / `[` / `(` for anonymous `instance`/`example`!): `theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, `example`.
     - Note: Check whether `112` should match lines starting with leading whitespace inside `namespace`/`section` blocks (check real Lean files like `CopsonInequality` and `CopSOSConvex`!) vs indented proof steps inside a theorem body — be careful NOT to introduce false positives on indented tactic lines like `  have ...` or `  let ...` or `  exact ...` (none of which are in the declaration keyword set, though `  example` or `  theorem` in doc comments must not match!). Document the exact indentation rule clearly and make Python and C17 100% identical on every single line!
   - Make sure BOTH single-file and directory / fallback paths use the exact same logic in Python and C17.
3. Run `make -B all` to compile the updated native C17 binary cleanly with zero warnings.
4. Add focused unit tests in the repo's existing test module(s) covering:
   - All 11 Lean 4 declaration forms (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, `example`), including anonymous `instance : ...` and `example : ...`.
   - Modifier combinations (`private lemma`, `noncomputable def`, `protected theorem`, `scoped instance`, `partial def`, `unsafe axiom`, etc.) and leading `@[simp]` / `@[ext, simp]` attributes.
   - False-positive guards: column-1 `theorem` inside `/- ... -/` block comment (including nested `/- /- ... -/ theorem fake -/`), `-- theorem fake` line comment, docstring `/-- ... theorem fake ... -/`, keyword prefix non-matches (`definition`, `theorem_helper`, `class_name`, `defeq`, `example1`), and `/-` inside a string literal followed by a real declaration.
   - **Strict Python vs native C17 parity** asserting byte-identical output on the same Lean fixtures (single-file and directory modes!).
5. Run all relevant test files (`tests/test_native_text.py`, `tests/test_local_reads.py`, `tests/test_codes.py`, `tests/test_source.py` — whichever match `112`/text/local_reads/native_text) under all three R4 Python modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Zero bare `assert`s in any new non-test code.
6. Run `112 -n 10000` (both Python fallback AND native C17 binary!) on `CopsonInequality` and `CopSOSConvex` (from `REPORT_COPS_RECOVERY.md`) and verify 100% Python == C17 exact parity and record exact before (18 / 43) vs after counts!
7. Verify `git diff` has ZERO internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`), ZERO `[REDACTED_SECRET:unix_home_path]` host paths, and clean formatting. Commit on branch `fix/lean-112-declaration-coverage` with BOTH:
   - `GIT_AUTHOR_NAME="Ahraz Arifuddin"` `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`
   - `GIT_COMMITTER_NAME="Ahraz Arifuddin"` `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   DO NOT fork, push, open issues, or open PRs.
8. Overwrite `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_STAGE_COPS_PR.md` (`<=25` lines) with exact HEAD SHA, changed files, before/after counts on real Lean files (Python vs C17 parity verified), and exact 3× R4 test pass counts.
