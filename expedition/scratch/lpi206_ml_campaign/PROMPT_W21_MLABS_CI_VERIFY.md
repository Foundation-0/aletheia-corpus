All 6 `Moissanite-Labs` CI fix commits were just pushed from `[REDACTED_SECRET:unix_home_path]/Projects/mlabs-ci-fixes/` before the previous worker hit its turn limit:
1. `Moissanite-Labs/gemma#8` (`2a338ed`)
2. `Moissanite-Labs/holosphere#30` (`f1255af`)
3. `Moissanite-Labs/qing#7` (`77ee494`)
4. `Moissanite-Labs/quant#205` (`fa5710d`)
5. `Moissanite-Labs/quant#206` (`36e64d1`)
6. `Moissanite-Labs/quant#207` (`601f0c6`)

### Your Task
1. Run `gh pr checks <num> --repo Moissanite-Labs/<repo>` across all 6 PRs (if any check is still `pending` / `in_progress`, wait briefly — up to 90s total — or check the completed run status).
2. If ANY of the 6 PRs STILL has a failing check after the pushed commit:
   - Fetch `--log-failed` via `gh run view`, fix the remaining failure cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/mlabs-ci-fixes/<repo>` (remember `quant` uses worktrees `quant-205`, `quant-206`, `quant-207`!), verify locally in 3x R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), set `GIT_AUTHOR_*`/`GIT_COMMITTER_* = Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, commit, push, and recheck `gh pr checks`!
3. Also verify git author/committer on the 6 pushed commits and confirm `verify_apros_gate.py --dupes` passes on any modified markdown files (`0` em dashes, `0` `/home/` paths, `0` internal IDs).
4. Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_MLABS_CI_FIXES.md` (`<= 55` lines) with the exact final table covering all 6 PRs: root cause, commit SHA, local verification, and live GitHub Actions check status (`PASS` / `PENDING` / `FAIL`).
