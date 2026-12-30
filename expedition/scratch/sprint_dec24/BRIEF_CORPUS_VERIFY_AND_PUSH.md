# Verify Already-Compiled `aletheia-corpus` and Complete Clean SOP-8 Push

Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`

Context: The full `compile_aletheia_corpus.py` rebuild ALREADY completed at `2026-12-28 21:17 CST` (`CORPUS_MANIFEST.json`, `SECRET_SCRUB_RECEIPT.json`, and `SHA256SUMS` are freshly written, and `.act` files are already gone). Do **NOT** re-run a full compile unless one of the verification checks below fails!

## Steps
1. Verify `tools/compile_aletheia_corpus.py` diff (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus diff tools/compile_aletheia_corpus.py`):
   - Confirm `*.act`, `*.act.part*`, `work/activations/` are excluded in both fresh scan and `carry_forward`.
   - Check syntax & warnings under `python3 -I -B -m py_compile tools/compile_aletheia_corpus.py`, `python3 -I -O -B -m py_compile tools/compile_aletheia_corpus.py`, and `python3 -I -B -W error -m py_compile tools/compile_aletheia_corpus.py`.
2. Verify zero `.act` files remain:
   - `find [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus -name '*.act' -o -name '*.act.part*'` must return 0 lines.
3. Verify `SECRET_SCRUB_RECEIPT.json` has `0` unredacted/live secrets (read top-level summary fields with a small Python snippet — do NOT dump the 3 MB file to stdout).
4. Run `3x` `python3 -I -B tools/compile_aletheia_corpus.py --verify-only` (check `--help` first if `--output`/`--corpus-dir` flag is needed) and confirm all 3 runs exit 0 (`valid=true`).
5. Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus && sha256sum -c --quiet SHA256SUMS)` and confirm exit 0; record `wc -l SHA256SUMS`.
6. Check current branch (`git branch --show-current`) and `git status -s`. Stage all clean changes, commit with author `shahid arifuddin <shahid@askaconsult.com>` (zero `Co-Authored-By`, clean commit message), and push to `origin` on the active sync branch (confirm `git status` clean and remote HEAD matches local HEAD).
7. Write a concise receipt (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CORPUS_FIX_SYNC_RECEIPT.md` with:
   - `# STATUS: SYNCED` (or `BLOCKED` with exact error)
   - Branch name & pushed commit SHA
   - `.act` count = `0`, `SECRET_SCRUB_RECEIPT.json` live secrets = `0`, `SHA256SUMS` entry count & exit 0, `3x --verify-only` PASS
   - `git status --short` = clean.
