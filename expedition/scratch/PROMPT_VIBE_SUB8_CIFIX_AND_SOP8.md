Execute two clean, surgical fixes (~4 minutes total):

TASK 1 — Fix Palomar #8 Preflight CI Failure (`Foundation-0/math0` run `49534385079`) to GREEN:
1. Run `gh run view 49534385079 --repo Foundation-0/math0 --log-failed | tail -n 60` to see the exact failing step (`module header keyword errors on test .lean files`!).
2. Inspect `/var/tmp/math0_bala_palomar/.github/workflows/palomar-preflight.yml` and the exact `.lean` files in `/var/tmp/math0_bala_palomar/results/bala-supercongruence-classification/` (compare against the GREEN `palomar/all-r-fcq` branch's `.github/workflows/palomar-preflight.yml` on `Foundation-0/math0`!).
3. Fix the exact cause cleanly (e.g., if `palomar-preflight.yml` uses an older Lean version or wrong path or a test `.lean` file has an incompatible header/keyword — do NOT weaken any mathematical proof!).
4. Re-verify locally with `flock /tmp/lean_build.lock lake build` (NO `-j 1`), `flock /tmp/lean_build.lock $HOME/.local/bin/leanchecker --fresh Bala`, and `$HOME/.local/bin/aletheia audit-check /var/tmp/math0_bala_palomar/results/bala-supercongruence-classification` -> `PASS`.
5. Commit cleanly onto `palomar/bala-supercongruence` (NO force push!), push `origin palomar/bala-supercongruence`, record the exact new commit SHA and new CI run URL, and update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/08_bala_supercongruence.md` and `INDEX.md` with the new commit SHA!

TASK 2 — Complete `SOP-8` `aletheia-corpus` Sync Pass #164 cleanly:
1. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/`, first restore any partial unstaged state from the interrupted prior run (`git checkout -- . && git clean -fd` ONLY if untracked partial compiler files exist; verify `git status -sb` starts clean at Pass `#163` commit `c79595ce` on branch `corpus-sync-123-dec08-harvest`!).
2. Run the canonical secret-scrubbed compiler: `PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py` (allow up to 240s — it builds cleanly!).
3. Verify ALL `SOP-8` gates:
   - `3x -I --verify-only` (if supported by `tools/compile_aletheia_corpus.py`, else verify exact compiler flags from `git log -n 2`!)
   - `sha256sum -c SHA256SUMS` -> `0` failures
   - `SECRET_SCRUB_RECEIPT.json` -> `0` secrets / `0` leaks (`PRIV=0`, `WEIGHTS=0`, `0` host paths)
4. Commit cleanly (`Pass #164`) and `git push` to `Foundation-0/aletheia-corpus` PR `#5` branch!

TASK 3 — Single check `gh pr checks 156 --repo Foundation-0/aletheia` (confirm `verify-r4-r5` GREEN after `3c84eaf`).

Write a compact (`<= 16` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sub8_cifix_and_sop8_receipt.txt`.
