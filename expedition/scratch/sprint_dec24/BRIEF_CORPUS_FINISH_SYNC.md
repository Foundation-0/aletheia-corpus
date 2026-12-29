# Finish `aletheia-corpus` `.act` Exclusion Fix and Execute Clean SOP-8 Sync

Context:
Earlier workers already patched `publish/aletheia-corpus/tools/compile_aletheia_corpus.py` (including `is_excluded_weight_filename(fname)` in `carry_forward` around line 2978) to exclude `*.act` / `*.act.part*` / `work/activations/` (fixing the 25 GiB blob sweep). The previous run timed out at 600s mid-rebuild.

## Steps
1. Inspect `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus diff tools/compile_aletheia_corpus.py` and verify:
   - `*.act`, `*.act.part*`, `work/activations/` are cleanly excluded in BOTH fresh scan AND `carry_forward`!
   - Run the compiler's own self-tests (`python3 -I -B tools/compile_aletheia_corpus.py --self-test` or equivalent if supported; check `-I -B` and `-I -O -B` parity).
   - Confirm zero bare `assert`s or syntax warnings in the edited diff.
2. Run a full clean SOP-8 compile of `publish/aletheia-corpus` (secret-scrubbed compiler, syncing latest `Foundation-0/math0#450`, `enuminous` 4 PRs + 1 issue, `GPU_STRIKE23`, `INBOUND_DECODE_FIBER_LINEAGE`, and `LPI-419` `ProjectDXAI/math` ledgers/reports).
3. Verify ALL SOP-8 gates:
   - Zero `*.act` or `*.act.part*` files in `publish/aletheia-corpus` (`find ... -name '*.act*'`).
   - `SECRET_SCRUB_RECEIPT.json` shows `0` live secrets.
   - `3x` `python3 -I -B` `--verify-only` checks pass (`valid=true`).
   - `sha256sum -c SHA256SUMS` exits `0` (record exact file count OK).
4. Commit cleanly (`shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By`) and push to `origin/corpus/sync-2026-12-24-clean` (confirm `git status` clean and push succeeds with 0 conflicts).
5. Write a concise receipt (`<= 25` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CORPUS_FIX_SYNC_RECEIPT.md`
   containing: `# STATUS: SYNCED`, exact commit SHA, `.act` count = `0`, `SECRET_SCRUB_RECEIPT.json` secrets = `0`, `SHA256SUMS` count OK, `3x --verify-only` PASS, and push confirmation.
