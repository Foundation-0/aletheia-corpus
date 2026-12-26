# W18-GAP3-STACK — Capture Stranded LXE Inference Portfolio Triage & `q4x` Repro into `Moissanite-Labs/stack` (`opencode/subq-savant-1.4-free`)

## Context
`W18-GAP1` identified one remaining stranded ML research bundle not yet captured in any `Moissanite-Labs` repo:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/LXE_PORTFOLIO_TRIAGE_W18.md` (SHA-256 `d72da00d…`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/repro_w18_lxe2_q4x_cholesky.py`
Target repo: **`Moissanite-Labs/stack`** (`research/lxe-inference-triage-2026-12/`, on dedicated branch `research/lxe-inference-triage` — do NOT touch root `README.md` because `W18-R4` is updating root `README.md` on a separate branch!).

## Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24`).
2. Read `LXE_PORTFOLIO_TRIAGE_W18.md` and `repro_w18_lxe2_q4x_cholesky.py` thoroughly.
3. Checkout fresh `Moissanite-Labs/stack` (`origin/main`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18gap3_stack` (NEVER `/tmp`!). Create branch `research/lxe-inference-triage`.
4. Package cleanly under `research/lxe-inference-triage-2026-12/`:
   - `README.md` (clean `apros`-polished technical note summarizing the `ferrite`, `mgx`, `qfnx`, and `q4x` architectural findings & verified `q4x` Cholesky bug repro, linking cleanly to public upstream repos and `Moissanite-Labs/{quant,kernels,stack,interp}` with NO stale `sili*` or `transverse-interp` URLs!).
   - `repro_q4x_cholesky.py` (clean, self-contained, `0` bare `assert`s, `0` `/home/` paths, `0` internal IDs!).
5. Verify `repro_q4x_cholesky.py` under `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error` via `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, or stdlib `python3` if pure stdlib) — all 3 MUST exit `0` identically!
6. Run hygiene check confirming **ZERO internal IDs** (`W18-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`), **ZERO `/home/` paths**, **ZERO secrets**, **WEIGHTS=0**, **ZERO bare `assert`s**.
7. Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`, push `research/lxe-inference-triage`, and open a clean PR on **`Moissanite-Labs/stack`** (`gh pr create`).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18GAP3_STACK_PR.md` in strictly **`<= 16 lines`**: PR URL, branch, commit SHA, files added, `3× R4` test output, and hygiene check result (`0` issues).
