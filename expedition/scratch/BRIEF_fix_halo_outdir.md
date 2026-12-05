# Surgical Fix for HALO `run_setup.py:77` Non-Empty `output_dir` (`wc-opti` ONLY)

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V3_RECEIPT.md` (bounded slice) — live H200 `smoke-1h` (`63s`, `+$0.01`) passed EVERY subsystem (mounts, H200 CUDA, WC live P441, offline `Gemma-4-31B-it @ 842da379`, dataset gate, `halo launch grpo/offline` YAML parse + DP init!) and failed ONLY on `halo`'s `run_setup.py:77`:
`ValueError: Output directory '/opti_vol/orthtriad_runs/smoke-1h' already exists and is not empty. Found 2 items: ['orthtriad_smoke-1h_recipe.yaml', 'train.log'].`

## Exact Surgical Fix (`wc-opti` ONLY — Do NOT touch `wc-spec` or `wc-showcase#1`!)
1. **Separate `run_meta_dir` from Fresh Empty `halo_output_dir` (`modal_halo_orthtriad_h200.py:1030-1039, 1882-1932` & anywhere referencing stage output dir):**
   - For EVERY live run (`smoke-1h`, `flagship1-8h`, `coentry2-3h`), generate a unique `run_id = f"{ts_utc}_{secrets.token_hex(4)}"` (deterministic in `--dry-run` using a fixed dry-run tag so `3x -I` stays bit-exact!).
   - Write ALL launcher metadata (`orthtriad_<stage>_recipe.yaml`, `train.log`, `run_receipt.json`, intermediate logs) into `run_meta_dir = Path(opti_root) / "orthtriad_runs" / f"{stage}_meta_{run_id}"`.
   - Pass a **completely separate, guaranteed-empty** `halo_output_dir = Path(opti_root) / "orthtriad_runs" / f"{stage}_out_{run_id}"` (do NOT create ANY file inside `halo_output_dir` before invoking `halo launch`; assert `not halo_output_dir.exists() or not any(halo_output_dir.iterdir())` right before `subprocess.Popen`!) to BOTH the recipe YAML `output_dir:` AND `--output_dir=`!
   - Record BOTH `run_meta_dir` and `halo_output_dir` cleanly in `run_receipt.json` (and ensure any post-run checkpoint/metric reader reads checkpoints from `halo_output_dir` while logs/receipts live in `run_meta_dir`!).
   - Also check `halo`'s `run_setup.py` / `grpo` config for any other pre-launch directory checks (e.g., `logging_dir`, `overwrite_output_dir`, checkpoint dir) so there are ZERO remaining `run_setup.py` surprises!
2. **Add R5 Regression Test:**
   - Add a deterministic R5 test in `test_orthtriad_qsi_gate.py` verifying that right before `halo launch` is invoked, `halo_output_dir` is strictly distinct from `run_meta_dir` (not equal, not parent/child!) and contains ZERO files (`recipe.yaml` and `train.log` live strictly in `run_meta_dir`), AND verifying `run_setup.py`'s empty-dir invariant passes!
3. **Verify & Push (`$0` spend, ZERO secrets):**
   - Run `3x -I -B` on `wc-opti` `unittest` + `pytest` + `3/3` Modal dry-runs + `aletheia audit-check --safety-scan --strict-ancestors PASS` (`PYCACHE/LAKE/WEIGHTS=0`).
   - Confirm `modal --profile ahraz-arifuddin app list` = `0` running, `wc-spec` & `wc-showcase#1` untouched.
   - Commit & push cleanly to `wc-opti` (standalone `git -C ... push`).
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_OUTDIR_FIX_RECEIPT.md` with exact commit SHA + SHA-256.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
