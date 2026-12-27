# Task: Finalize, Verify `3x R4`, Push & Reply for `Moissanite-Labs/holosphere#31` R2 Patch

All 4 code and documentation fixes for `orda-aska`'s audit findings are ALREADY written inside `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/wt_holosphere31/studies/cdqi-post-transformer-v4/` (by the previous turn, which hit wall-clock timeout right while the `3x R4` check was running). Your job is strictly to finish verification, commit, push, reply, and verify live `apros 0/0`.

## Steps (Work in `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/`)
1. Inspect `finalcheck.py`, `reply.template.md`, `receipt.template.md`, and `git -C wt_holosphere31 status -sb` + `git -C wt_holosphere31 diff --stat` to confirm all 4 fixes are cleanly present in `wt_holosphere31/studies/cdqi-post-transformer-v4/{verify_cdqi_v4.py,README.md,SPEC.md,WHY_PEEL.md}`.
2. Run `3x R4` parity cleanly (sequentially or in parallel with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` using `$HOME/.venvs/aletheia-gpu/bin/python`) on `wt_holosphere31/studies/cdqi-post-transformer-v4/verify_cdqi_v4.py`:
   - `-I -B` -> `r4_std.out`
   - `-I -O -B` -> `r4_opt.out`
   - `-I -B -W error` -> `r4_warn.out`
   Confirm all 3 exit `0`, are non-empty, and have IDENTICAL `sha256sum`! (Do NOT commit `r4_*.out` inside `wt_holosphere31` unless already tracked — save them in the scratch parent dir.)
   - If `verify_cdqi_v4.py` fails any check, inspect the exact error and fix cleanly, then re-run `3x R4`!
3. Regenerate `wt_holosphere31/studies/cdqi-post-transformer-v4/SHA256SUMS` covering all tracked study files (`README.md`, `SPEC.md`, `WHY_PEEL.md`, `verify_cdqi_v4.py` — check what `SHA256SUMS` originally covered!), and confirm `sha256sum -c SHA256SUMS` passes 100%.
4. Run hygiene & `apros` checks:
   - Zero `/home/`, zero `/Users/`, zero secrets, zero internal IDs (`Track S*`/`SOP-*`/`LPI-*`/`EXP-*`/`CS-*`/`KG-*`), zero `__pycache__`, zero bare `assert`s, zero weights (`WEIGHTS=0`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `SPEC.md`, `WHY_PEEL.md`, and the reply draft (`reply_final.md` — check `thread.json` / `gh api repos/Moissanite-Labs/holosphere/issues/31/comments` to verify whether `> Automated posting by agentic team with human oversight.` is already in the thread; include it ONCE ONLY if not already present in the thread!). Fix any `apros` finding until `0/0` PASS (if any study `.md` file is touched, update `SHA256SUMS` and re-verify).
5. Commit cleanly inside `wt_holosphere31` on branch `feat/cdqi-post-transformer-v4` (`git add studies/cdqi-post-transformer-v4 && git commit -m "fix(studies): resolve ARM64 pruning, key-ID PCA, FP16 CBNorm64 prescale, and N* derivation in CDQI v4 [skip ci]"`), and `git push origin feat/cdqi-post-transformer-v4`.
6. Update `reply_final.md` with the real pushed commit SHA and `3x R4` stdout SHA-256, re-run `verify_apros_gate.py --dupes --strict` (`0/0` PASS), post on `Moissanite-Labs/holosphere#31` (`gh pr comment 31 --repo Moissanite-Labs/holosphere --body-file reply_final.md`), immediately read back the live comment body via `gh api`, and verify `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
7. Remove the temporary worktree cleanly (`git -C "$HOME/Projects/holosphere" worktree remove --force "$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/wt_holosphere31"`).
8. Write a compact `<=25L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/HOLOSPHERE31_R2_RECEIPT.md` with: commit SHA, `3x R4` SHA-256, `SHA256SUMS` count, summary of all 4 verified fixes, live comment URL, and live `apros` status.
