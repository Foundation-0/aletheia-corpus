You are diagnosing and fixing the failing CI checks on 6 recent open pull requests across `Moissanite-Labs`:
1. `Moissanite-Labs/quant#207` (`feat/tangential-kronecker-rmsnorm-clipping`)
2. `Moissanite-Labs/quant#206` (`docs/simplify-naming-and-links`)
3. `Moissanite-Labs/quant#205` (`circuit-aware-swiglu-l27-clipping`, draft)
4. `Moissanite-Labs/qing#7` (`docs/simplify-naming-and-links`)
5. `Moissanite-Labs/gemma#8` (`docs/simplify-naming-and-links`)
6. `Moissanite-Labs/holosphere#30` (`docs/simplify-naming-and-links`)

Read their dossiers first in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/`:
- `quant_207.md`, `quant_206.md`, `quant_205.md`, `qing_7.md`, `gemma_8.md`, `holosphere_30.md`

### Step 1: Fetch Exact Failing CI Logs
For each PR, inspect its failing GitHub Actions job logs via `gh run view <run_id> --repo Moissanite-Labs/<repo> --log-failed` (or `gh pr checks <num> --repo Moissanite-Labs/<repo>`). Identify the exact root cause of every failure (e.g., broken renamed links/slugs in `hub-check`, stale package/module/repo name assertions in `cpu-parity-and-hygiene` / `r4-cpu-parity-and-hygiene`, hygiene checks, missing files, etc.).

### Step 2: Fix Cleanly in Isolated Checkouts
- Clone each repo into `[REDACTED_SECRET:unix_home_path]/Projects/mlabs-ci-fixes/<repo>` (clean clones; do NOT touch unrelated directories).
- Set git author/committer on all commits:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
- For each PR branch:
  - Fix the REAL root cause cleanly (NEVER delete or weaken tests, NEVER disable CI checks, NEVER bypass hygiene gates).
  - If the failure in `docs/simplify-naming-and-links` (`quant#206`, `qing#7`, `gemma#8`, `holosphere#30`) came from an overly aggressive find-and-replace that broke Python package/import names, test assertions, site hub links, or filenames, restore code/import identifiers while keeping the simplified public repo names and valid links intact!
  - If `quant#207` and `quant#205` fail `hub-check` or `cpu-parity-and-hygiene` due to a shared upstream issue or a bug in the PR branch, inspect `main` vs the PR diff carefully and fix cleanly!
  - Run the exact failing CI commands locally in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if needed) until every check passes locally!
  - Verify zero em dashes (`verify_apros_gate.py --dupes`), zero `/home/` paths, zero internal IDs, and `WEIGHTS=0` on any edited markdown/docs.
  - Push each fixed branch to `Moissanite-Labs/<repo>` (all 6 are our own public org repos under `SOP-11b`), wait briefly or inspect `gh pr checks` to confirm CI restarts cleanly (and passes if fast enough!).

### Output Report
Write a concise report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_MLABS_CI_FIXES.md`
with a table covering all 6 PRs: root cause of CI failure, fix applied, old/new commit SHA, local 3x R4 verification result, and post-push GitHub Actions check status.
