# Brief: Foundation-0/aletheia-corpus Option A Fresh PR + Public-Readiness Safety Audit

PI Ruling (2026-12-24 16:51Z):
- Approved **Option A** (fresh clean PR branch from `main`, closing `#5`).
- Confirmed `Foundation-0/aletheia-corpus` no longer needs to be private, nor does the competition data inside (HALO/WC/B24 competition embargo is lifted).

## Mandatory Pre-Public Safety Gate (FAIL-CLOSED)
Even though competition data embargo is lifted, **public visibility still strictly requires**:
1. ZERO live secrets (`chabi/*`, API keys, bearer/OAuth tokens, `.env`, SSH/private keys).
2. ZERO `/home/<user>` host paths.
3. ZERO Meta `HOLD_PRIVATE_TOS` raw files.
4. `WEIGHTS=0` (no model weight blobs).

## Steps
1. **Inspect `#5` Review & Repo State:**
   - Read all review comments on `Foundation-0/aletheia-corpus#5` (`gh pr view 5 -R Foundation-0/aletheia-corpus --comments` and review threads) so we know every single technical item `zero-aska` flagged (especially the 615 untracked build/lock paths in `SHA256SUMS`).
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (`git status`, `git branch`, `git log -n 5`).

2. **Fix `SHA256SUMS` / Compiler Hygiene & Build Clean Option A Branch from `origin/main`:**
   - Work in a clean checkout/worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_option_a` branched directly from `origin/main` (e.g. `corpus/sync-2026-12-24-clean`).
   - Run the secret-scrubbed corpus compiler (`scripts/compile_aletheia_corpus.py` or equivalent — check exact compiler invocation used by `kaizen_mechanical_sync.py`!), ensuring:
     - `SHA256SUMS` lists ONLY tracked/committed corpus files (0 untracked build/lock/cache paths — fix the generator or filter cleanly if it emits build/lock files!).
     - Run `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, and confirm `SECRET_SCRUB_RECEIPT.json` has `0` live secrets, `0` private keys, `0` `/home/` host paths, `0` Meta `HOLD_PRIVATE_TOS` raw files.
   - Commit cleanly on `corpus/sync-2026-12-24-clean` and push WITHOUT force.

3. **Open Fresh Option A PR & Close `#5` (`apros`-gated!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (plus referenced `clean-writing.md` / `source-examples.md`).
   - Draft PR body for the fresh clean PR (noting PI's ruling lifting competition embargo on HALO/WC/B24 history, pruning untracked build/lock paths from `SHA256SUMS`, clean single-commit snapshot from `main`, exact `SHA256SUMS` & secret-scrub receipt). Gate with `verify_apros_gate.py --dupes` (`exit 0`, 0 failures, 0 warnings; 0 em dashes, 0 internal IDs, 0 `/home/` paths, 0 model/CLI/vendor names).
   - Open the new PR against `Foundation-0/aletheia-corpus` `main`.
   - Draft and `apros`-gate a concise closing comment on `Foundation-0/aletheia-corpus#5` pointing to the new fresh PR and close `#5`. Verify both live texts via `verify_apros_gate.py --dupes`.

4. **History Audit & Visibility Flip Gate (FAIL-CLOSED):**
   - Audit **entire git history** of `origin/main` (and the new branch) for:
     - live secrets / API tokens / private keys (`gitleaks` / regex / `aletheia audit-check --safety-scan` across tracked history)
     - Meta `HOLD_PRIVATE_TOS` raw files
     - `[REDACTED_SECRET:unix_home_path]` paths
   - **ONLY IF** the full history audit proves **0 live secrets and 0 Meta `HOLD_PRIVATE_TOS` raw files**, flip repo visibility to public (`gh repo edit Foundation-0/aletheia-corpus --visibility public --accept-visibility-change-consequences`) and verify `isPrivate == false`.
   - **IF ANY** live secret or Meta `HOLD_PRIVATE_TOS` raw file is found in `origin/main` history, **DO NOT FLIP VISIBILITY**; record exact commit SHA(s) and file path(s) in the receipt so PI can decide on history scrub first!

5. **Clean Local Worktree:**
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`: if its 22 dirty files are fully captured in the fresh PR (and nothing unique would be lost), reset/clean it cleanly to match the new clean branch or `origin/main` so `kaizen_mechanical_sync.py` sees `0` dirty files.

6. **Write Receipt (`<= 35L`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_OPTION_A.md` with: new PR URL + commit SHA, `#5` closed confirmation, `SHA256SUMS` count & `0` build/lock entries, full-history safety scan verdict, live `isPrivate` status, `apros` gate receipts, and `publish/aletheia-corpus` clean status.
