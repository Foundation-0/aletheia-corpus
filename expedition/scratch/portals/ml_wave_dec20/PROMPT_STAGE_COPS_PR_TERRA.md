Stage and verify a clean, surgical, non-colliding PR for our regular collaborator's repo `1337isnot1337/cops` fixing Opportunity #1 (`112 text lean` Lean declaration coverage parity across BOTH Python AND native C17!), per `scratch/portals/ml_wave_dec20/RECEIPT_COPS_RECOVERY.md` and `REPORT_COPS_RECOVERY.md`.

Work in a fresh staging clone at:
`$HOME/Projects/expedition/scratch/pr_stage/pr_cops_lean_112_coverage/repo`
(clone fresh from `https://github.com/1337isnot1337/cops.git`, create branch `fix/lean-112-declaration-coverage` off `main`).

Steps:
1. Read `scratch/portals/ml_wave_dec20/REPORT_COPS_RECOVERY.md` (the sections detailing `112` Lean coverage in `src/cops_local_reads.py:210-213` and `native/text.inc:333-385`, plus how `cops` builds/tests its native C17 binary and Python fallback!).
2. Inspect `src/cops_local_reads.py`, `native/text.inc`, `tests/test_source.py`, `tests/test_codes.py`, and `Makefile` / build scripts in the fresh clone. Check `gh pr list --repo 1337isnot1337/cops --state open` to confirm zero collision with `#202`/`#203`.
3. Implement the clean, exact parity fix in BOTH:
   - `src/cops_local_reads.py` (`112` Lean declaration regex/matcher)
   - `native/text.inc` (matching C17 matcher for `112` Lean declarations)
   so all standard Lean 4 declaration forms (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, `example` — plus `private`/`protected`/`noncomputable`/`partial`/`unsafe`/`scoped`/`local` modifiers and leading attributes `@[...]`) are matched identically in BOTH Python and C17, without matching comments/docstrings/prose false positives!
4. Rebuild the native C17 binary cleanly (if build tooling is present) AND write comprehensive unit tests covering:
   - All Lean 4 declaration forms + modifier prefixes + non-declaration false-positive guards (comments, strings, indented proof lines).
   - **Exact Python vs native C17 parity** on the same Lean fixtures!
   - Run the full existing test suite (`pytest` / `unittest` — whatever the repo uses) AND 3× R4 Python (`-I -B`, `-I -O -B`, `-I -B -W error` where supported).
5. Commit on `fix/lean-112-declaration-coverage` with BOTH `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Zero internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`) or `[REDACTED_SECRET:unix_home_path]` paths in any code/commit/tests.
   - DO NOT fork, push, open issues, or open PRs (coordinator handles claim issue + `apros` PR body + push after blinded diff check).
6. Write a concise receipt (`<=25` lines) to:
   `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_STAGE_COPS_PR.md`
   including exact HEAD SHA, changed files, before/after hit counts on real Lean files, Python vs C17 parity test results, and full test suite pass counts.
