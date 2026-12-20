You are finishing the final commit, 3x R4 verification, and pre-flight report for our GREENLIT Muse Glimmer 1.5 flagship braid on branch `feat/dyadic-pcwsc-schur-cathedral` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo` (0 Claude, 0 Neon, $0.00 during this prep — DO NOT push or run `--submit`, coordinator will push and submit immediately after your receipt!).

The previous `codex/gpt-6.3-astra` worker ALREADY wrote and tested all upgrades:
- Modified: `scripts/cathedral.py`, `scripts/evaluate_cathedral.py`, `scripts/h200.sh`, `tests/test_dyadic_schur_cathedral.py`
- New: `scripts/hub_check.py`, `scripts/load_cathedral.py`, `scripts/rotation_probe.py`, `scripts/stage_cathedral.py`, `tests/test_staging.py`
- It already verified a small Muse checkpoint reloaded with identical BF16 parameter hashes and generated tokens from both text and image inputs, and hit the 600s deadline right during the final hygiene/commit step!

Your exact mission (work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition`):
1. Inspect `git status`, `git diff`, and the new scripts in `scratch/lpi206_ml_campaign/siliglimmer_repo` (and check `glimmer_braid_astra.log` tail for the exact past Moissanite-Labs findings and rotation probe numbers already measured!).
2. Run ALL active tests (`tests/test_dyadic_schur_cathedral.py` and `tests/test_staging.py` — plus `scripts/rotation_probe.py` if standalone) across ALL THREE R4 modes using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""` — host GPU0 needs reset):
   - Mode A: `-I -B`
   - Mode B: `-I -O -B`
   - Mode C: `-I -B -W error`
   Verify 0 bare `assert`s in all modified/new Python files, 0 warnings/failures, and deterministic metric parity!
3. Run a strict hygiene audit on ALL modified + new files in `siliglimmer_repo`:
   - 0 secrets / tokens / API keys
   - 0 `/home/` or username paths
   - 0 internal IDs (`LPI-`, `SOP-`, `EXP-`, `Track S`, `AUDIT-`, `CS-`, `KG-`)
   - `WEIGHTS=0` (make sure no temporary staging weights or test checkpoints remain untracked inside `siliglimmer_repo`!)
4. Commit cleanly on `feat/dyadic-pcwsc-schur-cathedral` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Then run `bash scripts/h200.sh <NEW_COMMIT_SHA> --dry-run` (and `scripts/hub_check.py` read-only if applicable) to confirm the exact submit command is 100% ready!
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_GLIMMER_BRAID_PREFLIGHT.md` (exact table of past Moissanite-Labs/HF advances audited → which ones were braided & measured gain vs which ones were skipped & why, exact export/staging/reload verification, 3x R4 test results, exact H200 submit command + cost cap + private staging repo target).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_GLIMMER_BRAID.md` (STRICTLY <=25 lines: new commit SHA, braided past advances + measured delta, export format & private staging repo, 3x R4 pass count, `h200.sh --dry-run` verdict, and exact 1-line `h200.sh <sha> --submit` command).
