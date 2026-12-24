# Finish Verification & Ship `exact_stability/` Toolkit PR to `Moissanite-Labs/transverse-interp`

An earlier non-Claude engineering run (`devin fusion`) already implemented the entire `exact_stability/` toolkit, `tests/test_exact_stability.py`, `verify_exact_stability.py`, `docs/exact-stability.md`, and `.github/workflows/exact-stability.yml` inside `$HOME/.cache/aletheia-work/transverse_interp_toolkit` (branch `feat/exact-stability-toolkit`), plus draft `pr-body.md` and `tracker-draft.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit/`. It only timed out because non-interactive `devin` blocked its git commit/push call.

## Your Concise Verification & Shipping Checklist (`100%` Non-Claude `H4`-Safe, CPU-Only, `$0` Spend)
1. **Verify Working Tree & Open PRs (`SOP-9`):**
   - `cd "$HOME/.cache/aletheia-work/transverse_interp_toolkit"`
   - Confirm `git remote -v` points to `https://github.com/Moissanite-Labs/transverse-interp.git`, `git branch --show-current` is `feat/exact-stability-toolkit`, and check `gh pr list --repo Moissanite-Labs/transverse-interp --state open` to confirm zero file conflicts with `#26`, `#27`, `#28`.
   - Inspect `.github/workflows/exact-stability.yml` to confirm it is clean, path-scoped (does NOT trigger Lake/Lean builds!), and has zero security/workflow issues.
2. **Run Full Verification Suite (CPU-Only, `< 150 MiB` RAM):**
   - Run `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest tests/test_exact_stability.py -v` -> confirm ALL tests PASS (fix any minor edge bug cleanly if needed!).
   - Run **3x `-I` byte-identical parity** on `verify_exact_stability.py` (with `PYTHONPATH=.` since `-I` drops CWD):
     - `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONPATH=. $HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_exact_stability.py`
     - `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONPATH=. $HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B verify_exact_stability.py`
     - `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONPATH=. $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error verify_exact_stability.py`
     Confirm identical stdout SHA-256 and `0` bare `assert`s in `verify_exact_stability.py`!
   - Also run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit/crosscheck.py` (with `PYTHONPATH=.`) to confirm independent cross-check PASS.
3. **Hygiene & `apros` Gate:**
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan <file>` on every new/modified file (`exact_stability/*.py`, `tests/test_exact_stability.py`, `verify_exact_stability.py`, `docs/exact-stability.md`, `.github/workflows/exact-stability.yml`) -> confirm `PASS` & `0` findings.
   - Grep all staged files (plus `pr-body.md` and `tracker-draft.md`) for internal IDs (`M2ML-`, `LPI-`, `SOP-`, `EXP-`, `CS-`, `Track S`, `AUDIT-`), `/home/`, or AI vendor/model names (`Claude`, `Gemini`, `Codex`, `Devin`, `OpenAI`, `Anthropic`, `Google`) -> clean any hit before committing!
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`; polish `pr-body.md` and `tracker-draft.md` if needed so they are crisp `apros` prose with accurate test counts & scope boundaries.
4. **Commit, Push, Open PR & Cleanup:**
   - Remove any `__pycache__` / `.pytest_cache` before staging.
   - `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
   - Stage only the repo files (`exact_stability/`, `tests/test_exact_stability.py`, `verify_exact_stability.py`, `docs/exact-stability.md`, `.github/workflows/exact-stability.yml`), verify `git diff --cached --stat`, commit cleanly (`0` `Co-Authored-By` trailers).
   - Push cleanly: `git push -u origin feat/exact-stability-toolkit`.
   - Open PR on `Moissanite-Labs/transverse-interp` using `gh pr create --repo Moissanite-Labs/transverse-interp --base main --head feat/exact-stability-toolkit --title "..." --body-file - <<'EOF'`.
   - Wait briefly / inspect hosted CI (`gh pr checks <PR_URL> --repo Moissanite-Labs/transverse-interp`).
   - Post a concise `apros` comment on `Moissanite-Labs/transverse-interp#1` (Breakthrough Tracker) via `--body-file - <<'EOF'`.
   - Remove `$HOME/.cache/aletheia-work/transverse_interp_toolkit` (`rm -rf`) after push & PR confirmation (`CLEANUP_OK=YES`).
   - DO NOT touch shared expedition ledgers (`cartography/*.md`, `verification/AUDIT_LOG.md`, `crystals/*.md`).
5. **Write Final Receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit_receipt.txt`:**
   Include: `VERDICT=PASS_SHIPPED`, `REPO=Moissanite-Labs/transverse-interp`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `MODULE_PATH`, `TEST_COUNTS`, `PYTEST_STATUS`, `VERIFY_3X_I`, `CI_STATUS`, `AUDIT_CHECK`, `SAFETY_SCAN`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
