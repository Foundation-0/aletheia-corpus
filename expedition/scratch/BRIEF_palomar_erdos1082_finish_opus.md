# Brief: Finish & Verify Erdős #1082 Palomar Submission Package (Resume from e4c56f9)

ALETHEIA-SCOPE: pure-math
Work as a SINGLE agent — do NOT spawn background subagents!
Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push. Never add `Co-Authored-By`.

The previous run already built and pushed `Foundation-0/math0` branch `palomar/erdos-1082-record` (`e4c56f9`), exported `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_packages/erdos-1082-record/`, and wrote `PALOMAR_ERDOS_1082_SUBMISSION_SHEET.md` and `DRAFT_FORUM_AND_POST_ERDOS_1082.md`, timing out only on the final audit/receipt/cleanup step.

## Exact Steps (Fast, Surgical — ~2–3 min)
1. Inspect `/tmp/math0_palomar_1082` (`git status`, `git log -n 3`):
   - Verify `SHA256SUMS` passes (`sha256sum -c SHA256SUMS` RC=0).
   - Verify `lake build` + `$HOME/.local/bin/leanchecker --fresh` RC=0 (if not already recorded cleanly on `e4c56f9`).
   - Run `$HOME/.local/bin/aletheia audit-check <submission_dir> --safety-scan` -> PASS!
   - If any file needs a small fix (e.g. stale `SHA256SUMS` after commit `e4c56f9`, or hygiene issue), commit cleanly and push non-force to `palomar/erdos-1082-record`.
2. Ensure `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_packages/erdos-1082-record/` is 100% in sync with the pushed `HEAD` commit on `palomar/erdos-1082-record` (no `.git`/`.lake`/`__pycache__`).
3. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PALOMAR_ERDOS_1082_SUBMISSION_SHEET.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/DRAFT_FORUM_AND_POST_ERDOS_1082.md`:
   - Confirm the submission sheet cites the exact final pushed commit SHA (e.g. `e4c56f9` or newer if updated).
   - Confirm ZERO internal IDs (`Track S*`, `SOP-*`, `EXP-*`, `LPI-*`, `V2`, `v2`, `AUDIT-*`, `CS-*`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in public prose/branch files, and crisp `apros` prose.
4. Remove `/tmp/math0_palomar_1082` cleanly.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_erdos1082_receipt.txt` (`<=20L`) with `BRANCH`, `COMMIT_SHA`, `LOCAL_PKG_DIR`, `SUBMISSION_SHEET`, `DRAFT_POSTS_FILE`, `LAKE_BUILD_RC`, `LEANCHECKER_RC`, `R4_PARITY`, `SHA256SUMS_RC`, `AUDIT_CHECK`, `HYGIENE_LEAKS`, `TMP_CLEANED`.
