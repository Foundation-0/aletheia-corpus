# Brief (Part 2): Finish Foundation-0/aletheia-corpus Option A Fresh PR + Public Safety Gate

Part 1 already created `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_option_a` on fresh branch `corpus/sync-2026-12-24-clean` from `origin/main` (`1e85ffe71`), updated compiler excludes for untracked build/lock files, and timed out right as compilation finished (`MD SHA256SUMS` left mid-compile).

Finish cleanly and fast (do NOT start over from scratch!):
1. Verify/finish compilation into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_option_a`:
   - Re-run the corpus compiler synchronously (do NOT background-poll) with `--out [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_option_a`, confirm `SHA256SUMS` exists and `sha256sum -c SHA256SUMS` passes 100% with **0 untracked/build/lock paths**, confirm `3x -I --verify-only` passes, and confirm `SECRET_SCRUB_RECEIPT.json` reports `0` live secrets, `0` private keys, `0` `/home/` host paths, `0` Meta `HOLD_PRIVATE_TOS` raw files.
   - Stage ALL tracked corpus files (`git add -A`) and make ONE clean commit on `corpus/sync-2026-12-24-clean` (zero prior `#5` commits in history!). Push WITHOUT force (`git push -u origin corpus/sync-2026-12-24-clean`).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and referenced `clean-writing.md`), draft and `verify_apros_gate.py --dupes` (`exit 0`, 0 failures, 0 warnings; 0 em dashes, 0 internal IDs, 0 `/home/` paths, 0 model/CLI/vendor names):
   - Open fresh Option A PR on `Foundation-0/aletheia-corpus` (`main <- corpus/sync-2026-12-24-clean`) explaining clean single-commit snapshot from `main`, pruned build/lock entries in `SHA256SUMS`, `3x` verify + `0` live secrets, and PI ruling lifting the competition embargo on HALO/WC/B24 data.
   - Post a short `apros`-gated closing comment on `Foundation-0/aletheia-corpus#5` pointing to the new fresh PR and close `#5`. Verify both live texts via `verify_apros_gate.py --dupes`.
3. **Fail-Closed Full-History Public Safety Gate:**
   - Scan `origin/main` (`git log --all --stat` / tracked blobs on `origin/main` + new branch) for ANY live secrets/API tokens/private keys or Meta `HOLD_PRIVATE_TOS` raw files.
   - ONLY IF `0` live secrets and `0` Meta `HOLD_PRIVATE_TOS` raw files exist in `origin/main` + new branch history, flip repo visibility to public: `gh repo edit Foundation-0/aletheia-corpus --visibility public --accept-visibility-change-consequences` and verify `isPrivate == false`.
   - If ANY live secret or Meta `HOLD_PRIVATE_TOS` raw file is found in old `origin/main` commits, DO NOT flip visibility — log exact commit SHA(s) and file path(s)!
4. Clean local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (`git status` clean, zero leftover 22 dirty untracked files if superseded by the new clean PR).
5. Write concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_OPTION_A.md`.
