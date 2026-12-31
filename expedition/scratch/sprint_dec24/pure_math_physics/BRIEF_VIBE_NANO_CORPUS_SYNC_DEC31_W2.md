# SOP-8 Sync of `Foundation-0/aletheia-corpus` After Dec 31 Wave 2

## Goal
Run the secret-scrubbed corpus compiler in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`, run all mandatory verification checks (`3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` == `0` secrets, `0` conflicts), commit and push cleanly to `Foundation-0/aletheia-corpus` (or open a clean PR if `main` is branch-protected — check branch protection / recent git log first!).

## Strict Execution Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`:
   - Check `git status`, `git branch`, `git log -n 5 --oneline`, and `python3 -I -B tools/compile_aletheia_corpus.py --help`.
   - Follow the exact invocation pattern shown in recent commits / compiler help so you do not break layout, manifests, or scrub receipts!
2. Run the secret-scrubbed corpus compilation cleanly (`PYTHONDONTWRITEBYTECODE=1`).
3. Verify ALL SOP-8 gates:
   - Run `3x -I --verify-only` (i.e. `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `--verify-only` if supported — check `--help`!)
   - Verify `sha256sum -c SHA256SUMS` (or exact manifest filename in the repo) passes `100%` OK!
   - Inspect `SECRET_SCRUB_RECEIPT.json` (or equivalent scrub receipt) and confirm `0` secrets leaked!
   - Verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Confirm `0` merge conflicts and zero `/home/` paths in public prose/files if enforced by the verifier.
4. Push / Open PR cleanly:
   - Check `git status` — if changes exist, commit with a clean grounded commit message (no internal host paths or secrets) and push. If `main` rejects direct push due to branch protection, push to a branch `sync/corpus-2026-12-31-w2` and open a PR (reading `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and passing `verify_apros_gate.py --dupes --strict` `0/0` on the PR body!). If direct push to `main` is the established pattern (check `git log -n 5`), push cleanly. If no diff exists after compilation, report cleanly!
5. Write a concise `<= 16`-line receipt (commit SHA or PR URL, verify-only 3-mode status, SHA256SUMS pass count, `SECRET_SCRUB_RECEIPT.json` secret count, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CORPUS_SYNC_DEC31_W2_RECEIPT.md`
