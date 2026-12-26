Edit, build, test, and commit the Lean `112` declaration-coverage parity fix in the ALREADY-CLONED repo:
`$HOME/Projects/expedition/scratch/pr_stage/pr_cops_lean_112_coverage/repo`
(already on branch `fix/lean-112-declaration-coverage` at `dc7b746f139b`).

STRICT SPEED RULE: Do NOT run `unittest discover` (1,199 tests) and do NOT write scratch prototype files! Read ONLY the 3 target files, apply edits immediately, run `make -B all`, run targeted tests + real-file parity check, and commit!

1. Inspect:
   - `src/cops_local_reads.py` (around `112` / Lean matching)
   - `native/text.inc` (around `112` / Lean matching)
   - `tests/test_native_text.py` (or whichever test file tests `112` / native text parity — find with `rg -n "text.*lean|112" tests/`)
   - Check the two real Lean file paths (`CopsonInequality` and `CopSOSConvex`) from `scratch/portals/ml_wave_dec20/REPORT_COPS_RECOVERY.md` via `rg -n "CopsonInequality|CopSOSConvex" scratch/portals/ml_wave_dec20/REPORT_COPS_RECOVERY.md`.
2. Implement the exact SAME lexical-state-aware Lean 4 declaration matcher in BOTH `src/cops_local_reads.py` AND `native/text.inc` (for single-file, directory, and fallback paths):
   - Track nested Lean block comments (`/- ... -/` nesting depth `>= 0`; ignore `--` inside block comments; ignore `/-` inside `--` line comments and double-quoted strings `"..."` with `\"` escapes).
   - Outside block comments, at the start of a line (after optional leading whitespace ONLY if the repo's convention or real files use indented declarations inside `namespace`/`section` — verify against `CopsonInequality` and `CopSOSConvex` so real counts match exact 28 and 91, without false positives on tactic lines!), match:
     - 0 or more leading `@[...]` attribute blocks (supporting nested `[...]` or balanced brackets on the line, separated by spaces/tabs).
     - 0 or more modifiers (whitespace-separated): `private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped`, `local`.
     - One declaration keyword followed by whitespace OR one of `:`, `{`, `[`, `(` (for anonymous `instance`/`example`): `theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, `example`.
     - Reject identifier continuations (`definition`, `theorem_foo`, `class_name`, `defeq`, `example1`) and lines commented with `--` or inside `/- ... -/` or `/-- ... -/`.
3. Compile native C17: `make -B all` (must succeed cleanly with 0 warnings).
4. Add focused unit tests in the native-text / `112` test module verifying:
   - All 11 Lean declaration keywords + modifier chains + `@[...]` attributes + anonymous `instance :` / `example :`.
   - False-positive guards: column-1 `theorem` inside `/- ... -/`, nested `/- /- ... -/ theorem fake -/`, `/-- docstring theorem fake -/`, `-- theorem fake`, keyword-prefix identifiers (`definition`, `theorem_helper`, `example1`), and `/-` inside string literal before a real declaration.
   - Strict byte-for-byte Python vs native C17 parity on single-file and directory fixtures.
5. Run ONLY the targeted text/local_reads/native_text/codes tests under all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`). Zero bare `assert`s in `src/`.
6. Run `112 -n 10000` with BOTH Python fallback AND native C17 binary on `CopsonInequality` and `CopSOSConvex`, confirming exact byte-for-byte parity (`Python == C17`) and exact before (`18` / `43`) vs after hit counts!
7. Verify `git diff` has ZERO internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`) and ZERO `[REDACTED_SECRET:unix_home_path]` paths. Commit on `fix/lean-112-declaration-coverage` with BOTH:
   - `GIT_AUTHOR_NAME="Ahraz Arifuddin"` `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`
   - `GIT_COMMITTER_NAME="Ahraz Arifuddin"` `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Do NOT fork, push, open issues, or open PRs.
8. Overwrite `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_STAGE_COPS_PR.md` (`<=25` lines) with exact HEAD SHA, changed files, before/after counts (Python vs C17 parity verified), and exact 3× R4 test pass counts.
