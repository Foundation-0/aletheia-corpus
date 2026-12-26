Execute clean `SOP-8` archival sync Pass `#164` for `Foundation-0/aletheia-corpus` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`.

MANDATORY SAFETY & PROFILE RULES:
1. Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` first.
2. NEVER run `git reset --hard`, `git rebase`, or `git push --force`.
3. Verify live repo metadata: `gh repo view Foundation-0/aletheia-corpus --json isPrivate,visibility` must confirm `isPrivate: true`.
4. Note the local checkout `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` currently has an interrupted unstaged delete state (`git status -s` shows `D ...` files from an earlier interrupted run). Clean ONLY the working tree safely via `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus checkout -- .` (and remove any untracked temp files if needed) so it starts cleanly at `HEAD` (`c79595ce...`), and verify `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus status -s` is empty and matches `origin/<current-branch>`.
5. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/compile_aletheia_corpus.py` (inspect `--help` first to use exact canonical flags!) cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`).
6. Run mandatory verification gates:
   - `3× -I` `--verify-only` parity across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (all RC=0).
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus && sha256sum -c SHA256SUMS | tail -n 10` (0 failures!).
   - Verify `SECRET_SCRUB_RECEIPT.json` shows `live_secrets_remaining == 0` (0 live secrets!).
   - Verify `WEIGHTS=0`, `ELF=0`, `SQLITE_DB=0`, `LAKE=0`, `PYC=0`, `OVER_95MIB=0`.
   - Verify `git merge-tree --write-tree` against `origin/main` exits 0 (0 conflicts).
7. Stage, commit with DCO sign-off (`git commit -s -m "corpus(pass-164): sync Dec 15 breakthroughs, LPI-93/94/95 SOPs, and verified Lean/Q certs"`), and push strictly fast-forward (NEVER `--force`) to the active branch (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus push origin <branch>`).
8. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sop8_corpus_pass164_receipt.txt` with commit SHA, parent SHA, branch/PR URL, file count, `SHA256SUMS` pass count, `0` live secrets, and `merge-tree RC=0`.
