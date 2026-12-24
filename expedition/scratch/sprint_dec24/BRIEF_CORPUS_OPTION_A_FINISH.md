# Task: Zero-Copy `Foundation-0/aletheia-corpus` Option A Clean PR + Public Release Safety Gate

Complete `Foundation-0/aletheia-corpus` Option A **IN-PLACE (ZERO COPY)** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`, then write a compact `<=25L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_OPTION_A.md`

---

## HARD DISK CONSTRAINT (READ FIRST!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` is `17 GiB` (`5.6G .git` + `11G` working tree), and `/tmp` is only a `16 GiB` tmpfs!
- **NEVER clone or copy `aletheia-corpus` into `/tmp` or anywhere else!**
- Operate **IN-PLACE** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (`0` extra disk space!).
- Keep the old branch ref `corpus-sync-123-dec08-harvest` intact in git (do NOT delete it locally), simply reset its dirty working tree (remember `publish/aletheia-corpus` is a compiled mirror of `~/Projects/expedition`) and switch to fresh branch `corpus/sync-2026-12-24-clean` off `origin/main`!

---

## Steps
1. **Clean in-place checkout off `origin/main` (`publish/aletheia-corpus`):**
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`
   - `git fetch origin main`
   - `git reset --hard && git clean -fd`
   - `git checkout -B corpus/sync-2026-12-24-clean origin/main`
   - Verify `git status -sb` is completely clean at `origin/main`.
2. **Compile & Verify (allow full runtime; do NOT kill early!):**
   - Locate `compile_aletheia_corpus.py` (under `~/Projects/expedition/scripts/` or `tools/`). Check `--help` quickly; do NOT read thousands of lines unless there is an actual failure.
   - Run the compiler targeting `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` directly (note: on `publish/aletheia-corpus`, `.git` is a normal directory, not a worktree file, so no worktree `.git` file bug!).
   - Verify cleanly:
     - `3x` isolated `--verify-only` (`python3 -I -B`),
     - `sha256sum -c SHA256SUMS` (`0` mismatches; print summary count only),
     - `SECRET_SCRUB_RECEIPT.json`: inspect summary JSON fields to confirm `0` unredacted live secrets (`findings == 0` / clean).
3. **Commit, Push, Open Fresh PR (`apros`-Gated), Close `#5`:**
   - **MANDATORY `apros`:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` + `references/source-examples.md`.
   - Stage & commit cleanly on `corpus/sync-2026-12-24-clean` (check `git diff --cached --stat | tail -n 10` — ensure no build artifacts or secrets).
   - Push `corpus/sync-2026-12-24-clean` (`git push -u origin corpus/sync-2026-12-24-clean`).
   - Draft concise PR body to `/tmp/corpus_pr_body.md` (`0` internal IDs like `LPI-*`/`SOP-*`/`CS-*`/`KG-*`, `0` `/home/` paths, `0` model/CLI names, `0` em/en dashes, `0` `@`-mentions) and pass `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py --dupes /tmp/corpus_pr_body.md` (`exit 0`).
   - Open PR against `main` via `gh pr create --repo Foundation-0/aletheia-corpus --base main --head corpus/sync-2026-12-24-clean --title ... --body-file /tmp/corpus_pr_body.md`.
   - Re-fetch live PR body and verify `verify_apros_gate.py --dupes` exits `0`.
   - Close PR `#5` with a concise `apros`-clean comment pointing to the new clean PR URL (`gh pr close 5 --repo Foundation-0/aletheia-corpus --comment ...`).
4. **Fail-Closed Full-History Public Safety Gate (In-Place `git` Scan):**
   - Competition privacy embargo on HALO/WC/B24 data is lifted, so Raz authorized flipping `Foundation-0/aletheia-corpus` to public **IF AND ONLY IF** full git history has `0` live secrets and `0` Meta `HOLD_PRIVATE_TOS` raw files!
   - Run a fast Python/git scan over all blobs/paths reachable from `origin/main` and `corpus/sync-2026-12-24-clean`:
     1. Path check (`git rev-list --objects origin/main corpus/sync-2026-12-24-clean`): check for `chabi/`, `.env`, `*.pem`, `*.key`, `id_rsa`, `id_ed25519`, or Meta `HOLD_PRIVATE_TOS` raw files.
     2. Content check (`git grep` across `origin/main` and `corpus/sync-2026-12-24-clean`, plus `git log --all -S` / quick blob scan for real secret prefixes `ghp_`, `gho_`, `github_pat_`, `sk-ant-`, `sk-proj-`, `hf_`, `AKIA`, `AIzaSy`, `BEGIN RSA PRIVATE KEY`, `BEGIN OPENSSH PRIVATE KEY`, distinguishing live tokens from regex patterns or placeholder redactions like `[REDACTED]`).
     3. Report whether any raw `[REDACTED_SECRET:unix_home_path]` strings exist in historical commits vs current HEAD.
   - **Decision rule (FAIL-CLOSED):**
     - If `0` live secrets AND `0` Meta `HOLD_PRIVATE_TOS` raw files across full git history: flip visibility public (`gh repo edit Foundation-0/aletheia-corpus --visibility public --accept-visibility-change-consequences`) and verify `gh repo view Foundation-0/aletheia-corpus --json isPrivate,visibility`.
     - If ANY real live secret or Meta `HOLD_PRIVATE_TOS` raw file exists in history: **DO NOT flip public**; record exact commit SHA(s), file path(s), and safe scrub remediation plan in the receipt!

Write the compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_OPTION_A.md` with new PR URL, `#5` status, `SHA256SUMS` status, full-history safety scan result, and final `isPrivate`/`visibility`.
