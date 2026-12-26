You are executing Strike GLIMMER-RUN2-VISION-FIX (`SOP-25` diagnosis & final polish for `Moissanite-Labs/siliglimmer#1`).

CONTEXT:
Muse Glimmer 1.5 H200 Run 2 (`ahrazzle/6b28150eb24e6835cb5c6c60`, commit `a7121089242950029d1d12249db992a13ec5e3e4`) ran for 13m 10s (~$1.10) and PASSED all 52 layers (312 projections), aggregate quality gates, cold reload, and 16,384-token BF16 forward KL — then exited right near the finish line (line 301 of 324) at:
`scripts/evaluate_cathedral.py:301 -> scripts/vision_smoke.py:67 -> ValueError: incomplete Muse final turn`.

MANDATORY STEPS:
1. **Dump & Mine the Full 993-Line Run 2 Live H200 Log (`SOP-25`):**
   - Run `hf jobs logs ahrazzle/6b28150eb24e6835cb5c6c60 > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_h200_run2.log` and `hf jobs inspect ahrazzle/6b28150eb24e6835cb5c6c60 > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_h200_run2_inspect.json`.
   - Extract EVERY live 29.78B Muse Glimmer 1.5 result ALREADY achieved in Run 2:
     - Exact 52-layer / 312-projection aggregate held error (`dyadic` vs `pc` vs `sq` vs `sq_search`), per-tensor win rate, `% nonzero gauge slots`, active layers `/52`, identity-gauge layers.
     - Exact bpw (`<= 4.5 bpw`), cold reload verification verdict, **exact 16,384-token BF16 forward KL**, VRAM peak, NVML sampling Hz & average power W, exact wall time & estimated USD cost.
     - Exact log output around line 301 (`ocr(...)`)!

2. **Root-Cause `ValueError: incomplete Muse final turn` (`vision_smoke.py:67`):**
   - Inspect `siliglimmer_repo/scripts/vision_smoke.py`, `siliglimmer_repo/scripts/evaluate_cathedral.py` (especially lines 260-324!), and Muse Glimmer 1.5's actual chat template / tokenizer special tokens (check `siliglimmer_repo/models/bf16/` or Hugging Face tokenizer/config for `Muse` / `Glimmer-1.5` chat template, thinking tags, `enable_thinking`, stop tokens, `max_new_tokens`).
   - Determine EXACTLY why `vision.generated_text(...)` raised `incomplete Muse final turn`:
     - Is Muse Glimmer 1.5 emitting a reasoning/thinking block (`<|thought|>...` or similar) that exhausts `max_new_tokens` before reaching `<|final|>` / turn-end?
     - Does Muse Glimmer 1.5's `apply_chat_template` support `enable_thinking=False` (or non-thinking prompt prefix), OR does `max_new_tokens` need to be larger, OR is the turn delimiter in `vision_smoke.py` mismatched with Glimmer 1.5's actual tokenizer output?
     - ALSO check whether the BF16 baseline model passes the exact same OCR harness cleanly! In `evaluate_cathedral.py`, verify the **BF16 baseline OCR BEFORE quantizing (at least 1 quick case or all 12 — takes <15s on H200!)** OR print the exact decoded string (`repr(decoded)`) on any mismatch/parse failure so we NEVER get an opaque error!
   - **CRITICAL AUDIT OF EVERY SINGLE LINE AFTER LINE 301 (`evaluate_cathedral.py`, `stage_cathedral.py`, `load_cathedral.py`, `h200.sh`):**
     Verify with 100% thoroughness that NOTHING after line 301 can trip on Run 3:
     - `stage_cathedral.py` upload to `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` (repo creation `private=True`, `HF_TOKEN` env var, sharded safetensors upload, large folder upload timeout / `upload_large_folder` vs `upload_folder`, `README.md` / `config.json` / `cathedral_manifest.json` / `receipt.json` / `SHA256SUMS`, exact cold reload verification!).
     - NVML telemetry summary (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) saved cleanly into the staging receipt JSON so `SOP-13` public release has EVERY required field!
     - Check whether `evaluate_cathedral.py` saves full `receipt.json` + per-layer stats JSON into the staged HF repo so we can download & audit them offline after Run 3 finishes!

3. **Fix, Verify 3x R4 Locally, & Push Commit to `Moissanite-Labs/siliglimmer#1`:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo` on branch `feat/dyadic-pcwsc-schur-cathedral`.
   - Use `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Add unit tests for the fixed `vision_smoke.py` turn parsing (including thinking-block / `enable_thinking=False` / exact Glimmer 1.5 chat template behavior + diagnostic output on failure) AND staging receipt/upload path!
   - Run full 3x R4 test suite (`-I -B`, `-I -O -B`, `-I -B -W error`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), verify `0` bare asserts, `WEIGHTS=0`, `0` host paths/internal IDs, `hub_check.py` PASS, and `bash scripts/h200.sh <NEW_COMMIT> --dry-run` PASS!
   - Push the new commit to `origin feat/dyadic-pcwsc-schur-cathedral` (standalone `git push`, NO force-push!).
   - **DO NOT run `--submit` yourself!** Return exact verified commit SHA & ready command.

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `glimmer_h200_run2.log` + `glimmer_h200_run2_inspect.json`
2. `REPORT_GLIMMER_RUN2_LIVE_METRICS_AND_FIX.md` (ALL live 29.78B Muse Glimmer 1.5 Run 2 metrics + exact OCR root cause + post-line-301 staging audit + fix verification)
3. `RECEIPT_GLIMMER_RUN2_FIX.md` (STRICTLY <= 25 lines: exact Run 2 live 52-layer dyadic/pc/sq/sq_search & 16,384-tok BF16 KL & bpw & cost, exact OCR root cause, post-301 audit fixes, new pushed commit SHA, 3x R4 counts, `--dry-run PASS`, exact submit command).
