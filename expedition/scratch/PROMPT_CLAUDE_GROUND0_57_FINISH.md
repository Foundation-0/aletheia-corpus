ALETHEIA-SCOPE: systems

Your previous pass (`task-58942`) already authored, verified, committed, and fast-forward pushed commit `f8c13c8` (`Accrue five more December 16 dossiers and repin #135-#140 to review heads`) onto `Foundation-0/ground0#57` (`theorems/dec16-riesz-tao-cerny-trifference-wave`) inside `$HOME/.cache/aletheia-work/ground0_57_ff_sync`, then hit timeout (`rc=124`) right at the final comment/cleanup/receipt step!

Execute a fast, surgical finish pass (< 5 minutes):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md`.
2. In `$HOME/.cache/aletheia-work/ground0_57_ff_sync` (on `f8c13c8`), quickly confirm:
   - Author+committer = `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` `Co-Authored-By` trailers.
   - `git status --short` is clean (`0` `_src/`, `0` `__pycache__`).
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_ground0.py` PASS (`0` findings).
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B site/build.py` (or check exact build script) PASS + record exact dossier count.
   - `sha256sum -c SHA256SUMS` PASS (if `SHA256SUMS` exists in root or per-dossier).
   - `$HOME/.local/bin/aletheia audit-check "$HOME/.cache/aletheia-work/ground0_57_ff_sync"` & `--safety-scan --safety-max-file-bytes 33554432` PASS (`0` findings, `0` bare asserts, `0` host paths, `0` internal IDs, `0` process commentary about `1337isnot1337`).
   - If ANY check fails, fix cleanly with a fast-forward commit and push; otherwise DO NOT touch git history!
3. Check comments on `Foundation-0/ground0#57` and `Foundation-0/ground0#13` (`gh pr view 57 -R Foundation-0/ground0 --json comments` / `gh issue view 13 -R Foundation-0/ground0 --json comments`). If the `f8c13c8` fast-forward summary comment is NOT yet posted on `#57` or `#13`, post crisp `apros` comments via `--body-file - <<'EOF'` (zero internal IDs, zero host paths, zero AI vendor names, zero process commentary).
4. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` tail; append a concise verification entry for `f8c13c8` if not already logged.
5. Delete `$HOME/.cache/aletheia-work/ground0_57_ff_sync` completely (`rm -rf "$HOME/.cache/aletheia-work/ground0_57_ff_sync"`).
6. Write a concise `<= 20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0_57_ff_sync_receipt.txt` with:
   - `PR_URL=https://github.com/Foundation-0/ground0/pull/57`, `COMMIT_SHA` (`f8c13c8` or latest), `COMMENT_URL`, `TRACKER_URL`
   - `SYNCED_UPSTREAM_PRS` (exact list of dossiers accrued & repinned)
   - `DOSSIER_COUNT`, `VERIFY_GROUND0`, `SITE_BUILD`, `SHA256SUMS`, `AUDIT_CHECK`, `SAFETY_SCAN`
   - `BARE_ASSERTS=0 PATH_LEAKS=0 INTERNAL_IDS=0 PROCESS_COMMENTARY=0 LAKE_BUILDS=0 CLEANUP_OK`
