# Surgical Fix for Modal Volume Mount Pre-GPU Error (`cannot mount volume on non-empty path: "/opti_vol"`)

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V2_RECEIPT.md` (bounded slice) — `run-halo-live-v2` (`#6645`) built the H200 image cleanly in `4.36s` on `ahraz-arifuddin` (`$0.00` billed!) and halted fail-closed at container startup with:
`Runner failed with exception: cannot mount volume on non-empty path: "/opti_vol"`

## Exact Surgical Fix (`wc-opti` ONLY — Do NOT touch `wc-spec` or `wc-showcase#1`!)
1. **Inspect `modal_halo_orthtriad_h200.py:252-271` & `:2097-2116` (and ALL image-build steps):**
   - Remove `TMPDIR=/opti_vol/tmp` and ALL `/opti_vol/*` (and any `/hf_cache/*` or `/corpus_stage3/*`) variables from image-build `.env(_IMAGE_ENV)` — keep `TMPDIR=/tmp` in the container image!
   - Also check EVERY `.run_commands(...)` / `pip_install(...)` in the Modal `Image` definition to ensure ZERO commands create files or directories inside ANY of the 3 Modal volume mount paths (`/opti_vol`, `/hf_cache`, `/corpus_stage3`) during image build (even add an explicit final check/cleanup `rm -rf /opti_vol /hf_cache /corpus_stage3` in the image build if any tool could touch them, AND double-check Modal expects empty/non-existent mount targets!).
   - Apply the runtime `/opti_vol/*` env vars (`TMPDIR=/opti_vol/tmp`, cache dirs, etc.) ONLY at runtime inside `execute_live_h200_rlvr_stage` (`sub_env`, after volumes are mounted and `mkdir -p` runs at runtime!).
   - Also check `modal_halo_orthtriad_h200.py`'s `smoke-1h` & `flagship1-8h` & `coentry2-3h` function definitions so ALL mounted volumes (`/opti_vol`, `/hf_cache`, `/corpus_stage3`) are guaranteed empty in the image!
2. **Add R5 Regression Test:**
   - Add a deterministic R5 unit test in `wc-opti` asserting ZERO mount-point prefixes (`/opti_vol`, `/hf_cache`, `/corpus_stage3`) appear in `_IMAGE_ENV` (image-build env), while runtime `sub_env` sets them properly!
3. **Verify & Push (`$0` spend, ZERO secrets):**
   - Run `3x -I -B` on `wc-opti` test suite (`pytest` + `unittest` + `3/3` Modal dry-runs) + `aletheia audit-check` PASS (`PYCACHE/LAKE/WEIGHTS=0`).
   - Confirm `wc-spec` and `wc-showcase#1` untouched, `modal --profile ahraz-arifuddin app list` = `0`.
   - Commit & push cleanly to `wc-opti` (standalone `git -C ... push`).
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_VOLENV_FIX_RECEIPT.md` with exact commit SHA, diff summary, and SHA-256.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
