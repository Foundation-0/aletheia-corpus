You are finishing and pushing the CI fixes for 6 open pull requests in `Moissanite-Labs` whose clean clones ALREADY exist under `[REDACTED_SECRET:unix_home_path]/Projects/mlabs-ci-fixes/`:
1. `Moissanite-Labs/quant#207` (`feat/tangential-kronecker-rmsnorm-clipping`)
2. `Moissanite-Labs/quant#206` (`docs/simplify-naming-and-links`)
3. `Moissanite-Labs/quant#205` (`circuit-aware-swiglu-l27-clipping`, draft)
4. `Moissanite-Labs/qing#7` (`docs/simplify-naming-and-links`)
5. `Moissanite-Labs/gemma#8` (`docs/simplify-naming-and-links`)
6. `Moissanite-Labs/holosphere#30` (`docs/simplify-naming-and-links`)

Read the initial triage report first:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_MLABS_CI_FIXES.md`
And the PR dossiers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/{quant_207,quant_206,quant_205,qing_7,gemma_8,holosphere_30}.md`.

### Mandatory Execution Rules
- You MUST actually fix, locally test, commit, and push ALL 6 PR branches! Do NOT stop after investigation!
- Set git author/committer on every commit:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
- Use CPU-only Python (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if torch/numpy are needed).
- Inspect `.github/workflows/*.yml` and `gh run view <run_id> --repo Moissanite-Labs/<repo> --log-failed` for EVERY failing job on each PR (not just one job — remember `quant` PRs failed BOTH `hub-check` AND `cpu-parity-and-hygiene`!).
- Fix EVERY root cause honestly:
  - For `quant#207`, `#206`, `#205`: regenerate hub `data.json` cleanly via the repo's own generator script AND check why `cpu-parity-and-hygiene` failed (fix any real test/hygiene/import/doc mismatch without weakening tests!).
  - For `qing#7`: update the `README_HF_LINK` validator test/script so it checks the current renamed Hugging Face URL cleanly (matching the actual public `ahrazzle/...-mlabs` repo URLs) AND verify all other tests pass.
  - For `gemma#8`: inspect why the two pinned-hash tests fail after the docs rename — update any pinned manifest/doc hashes consistently (or restore files that should not have been altered if they are frozen receipts!) so all tests pass honestly.
  - For `holosphere#30`: update the README URL test to match the current renamed Hugging Face URL (matching actual public `ahrazzle/...-mlabs` URLs) AND verify every other check passes.
- Run the exact CI test commands locally on every branch in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) until exit code 0!
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on any modified markdown/docs (`rc=0`, ZERO em dashes, ZERO `/home/` paths, ZERO internal IDs).
- Push every fixed branch to `origin` (`Moissanite-Labs/<repo>`), then run `gh pr checks <num> --repo Moissanite-Labs/<repo>` to record the live post-push CI state!

### Output Report
Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_MLABS_CI_FIXES.md` (`<= 60` lines) with a complete final table for all 6 PRs (root cause, exact fix applied, old SHA, new pushed SHA, 3x R4 local verification status, post-push CI status).
