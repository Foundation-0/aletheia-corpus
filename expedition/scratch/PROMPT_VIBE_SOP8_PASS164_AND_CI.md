Run **SOP-8 `aletheia-corpus` Sync Pass #164** + check live CI on **Palomar #8 (`Foundation-0/math0` run `49534385079`)** and **`Foundation-0/aletheia#156`**!

TASK 1 — Quick CI Checks (no polling loops, 2 single `gh` calls):
1. `gh run view 49534385079 --repo Foundation-0/math0 --json status,conclusion,url`
   - If `conclusion == "success"`, update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/08_bala_supercongruence.md` and row 8 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/INDEX.md` to `READY_TO_SUBMIT (CI GREEN + PE-01..04 PASS)` with the run URL!
   - If `failure`, record the exact failing step tail (`--log-failed | tail -n 25`) in the receipt.
2. `gh pr checks 156 --repo Foundation-0/aletheia` — record whether `verify-r4-r5` is now GREEN after commit `3c84eaf`.

TASK 2 — `SOP-8` `aletheia-corpus` Sync Pass #164 (STRICT SECRET-SCRUBBED COMPILER!):
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/` and check how Pass #163 (`c79595ce`, `Foundation-0/aletheia-corpus` PR `#5`) was compiled and synced (check `git log -n 3` and the corpus compiler script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` or `tools/` — look for `compile_aletheia_corpus` / `sync_aletheia_corpus` / `aletheia_corpus`).
- Run the canonical secret-scrubbed compiler cleanly (with `PYTHONDONTWRITEBYTECODE=1`, `0` host paths, `0` secrets, `PRIV=0` — ZERO mention of any private repo/quote-engine, `WEIGHTS=0`, exclude raw Meta `HOLD_PRIVATE_TOS` & `chabi/*`).
- Verify EVERY mandatory `SOP-8` gate:
  1. `3x -I --verify-only` (or canonical verification commands from the compiler) PASS
  2. `sha256sum -c SHA256SUMS` PASS (`0` mismatches)
  3. `SECRET_SCRUB_RECEIPT.json` confirms `0` secrets / `0` leaks
  4. `$HOME/.local/bin/aletheia audit-check` PASS on the corpus export
- Commit cleanly on the existing `Foundation-0/aletheia-corpus` PR `#5` branch (preserving history, NEVER force-push!) and push cleanly (`git push`)!

Write a compact (`<= 16` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sop8_pass164_and_ci_receipt.txt` with exact CI statuses (`math0` run `49534385079`, `aletheia#156`), `aletheia-corpus` Pass #164 commit SHA, `SHA256SUMS` + `SECRET_SCRUB_RECEIPT` verification, and any issues found.
