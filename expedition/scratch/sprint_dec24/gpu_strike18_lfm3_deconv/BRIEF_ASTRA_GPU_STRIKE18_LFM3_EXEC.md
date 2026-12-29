# Brief: Resume & Execute GPU Strike 18 — Real-GPU 3rd-Architecture Universality + 5-Arm Causal 2×2 Scale-vs-Norm Factorial (`LiquidAI/LFM3-1.7B`)

## Context & T1 Unblock
Your prior pass (`ASTRA_GPU_STRIKE18_LFM3_REPORT.md`) cleanly built and R4-verified the complete native `Lfm3ForCausalLM` 5-arm factorial pipeline in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/deliverable/` (`153` projections, `9/9` R4 tests in all 3 modes, synthetic 5-arm CPU pass), and stopped ONLY because the local Hugging Face cache snapshot for `LiquidAI/LFM3-1.7B` (`f72dfe953f534820b0cbbbff63b003fd2d43ced5`) was missing its `.safetensors` weights and tokenizer files.

## Step 0: Fetch Complete `LiquidAI/LFM3-1.7B` Snapshot (Then Go Strictly Offline!)
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`.
2. Check free disk space (`df -h "$HOME"` — require `>= 15 GiB` free before downloading).
3. With network enabled (do NOT set `HF_HUB_OFFLINE=1` for this single download call), download the complete `LiquidAI/LFM3-1.7B` snapshot into the standard HF cache:
   ```bash
   hf download LiquidAI/LFM3-1.7B --revision f72dfe953f534820b0cbbbff63b003fd2d43ced5
   ```
   (If that exact revision lacks weights or fails, try `hf download LiquidAI/LFM3-1.7B` on `main` and record the exact resolved commit SHA.)
4. Verify the downloaded snapshot contains `model*.safetensors`, tokenizer files, `config.json`, and upstream license file.
5. **Automatic Fallback ONLY if `LiquidAI/LFM3-1.7B` is gated/HTTP-401/403 or unavailable:** Immediately switch to our already-cached, complete, 3rd distinct architecture family **`thinkingmachines/Inkling-2-Mini`** (`$HOME/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/` — verify license/config/weights) and execute the exact same 5-arm causal 2×2 scale-vs-norm factorial there instead!
6. Once the snapshot is verified on disk, export `HF_HUB_OFFLINE=1` for ALL subsequent GPU/eval/packaging steps!

## Step 1: Execute the Full 5-Arm Causal 2×2 Scale-vs-Norm Factorial on Real GPU
Execute the full protocol from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/BRIEF_ASTRA_GPU_STRIKE18_LFM3_3ARCH_FACTORIAL.md` reusing your already-built `deliverable/` code (patching only anything required by the real weights/tokenizer/dtype):
- **Hardware & Guard Hygiene (STRICT):**
  - Always use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` and `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
  - Wrap EVERY GPU invocation with:
    ```bash
    python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- <cmd>
    ```
  - If `host_resource_guard.py` returns RC=2 (e.g. `HEAVY_LEAN_CONFLICT` with a parallel Lean audit), wait 30s and retry calmly (up to 6 retries).
  - Verify post-run GPU cleanup (`memory_allocated() == 0`, `nvidia-smi < 50 MiB`).
- **Quantization Baseline (`Arm A`) & Exact Zero-FLOP 5-Arm Factorial:**
  - Build a clean SphereMap LUT4 quantized baseline `Arm A` (`0` extra inference FLOPs, storing integer LUT4 indices + `*.scales_f16` + untouched `model.embedding_norm.weight` / final norm) on the target model.
  - Fit shared-input pooled group-ridge scale deconvolution (`S`, keeping final norm 100% UNTOUCHED = `norm_A`) strictly on the calibration train split (`WikiText-2` train + code corpus, zero test leakage, verify `0` shared 8-grams / 64-char spans with all 4 test splits!), selecting ridge regularization strictly on held-out calibration validation windows BEFORE touching any test split!
  - Construct ALL 5 arms cleanly:
    - **`A`**: LUT4 quantized baseline + untouched `norm_A`
    - **`N_scale`**: Reflected scale delta (`2*s_A - s_S`, matched L2 magnitude) + **untouched `norm_A`** (pure scale null with ZERO norm confound!)
    - **`S`**: Group-ridge deconvolved scales + **untouched `norm_A`** (pure scale main effect!)
    - **`R`**: LUT4 baseline scales + final-norm readout fit on `A` (pure norm main effect!)
    - **`S+R`**: Group-ridge deconvolved scales + final-norm readout fit on `S` (joint effect!)
  - Score ALL 5 arms on ALL 4 test splits (**WikiText-2 2K `8x256`**, **WikiText-2 16K `32x512`**, **GSM8K OOD `8x256`**, **ARC-Challenge OOD `8x256`**) + greedy 16-token exact match on GSM8K & ARC-C, reporting forward KL vs BF16 teacher, NLL, PPL, Top-1 agreement, window win rates, AND the exact additive 2×2 ANOVA contrast decomposition:
    - Scale main effect: `S - A`
    - Norm main effect: `R - A`
    - Interaction: `(S+R - S) - (R - A)`
    - Pure scale null: `N_scale - A` (confirming BOTH KL AND PPL move in the expected direction under untouched `norm_A`!)
- **Selection, Staging & Packaging (IF `PROMOTE`):**
  - Choose winner (`S` or `S+R`) strictly by pre-registered calibration validation KL (never test peeking!).
  - Measure real cold-reload `max_abs_logit_diff == 0.0`, 3-trial decode speed (`tok/s`) vs `Arm A`, and real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + laptop idle/display disclaimer).
  - If `PROMOTE`: stage the clean HF release under `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` (or matching fallback model name) with `0 B` delta vs `Arm A` (`model.safetensors` byte-identical header, `SHA256SUMS` 100% OK, upstream LICENSE copied, clean `README.md` passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` `0/0`, ZERO internal IDs or `[REDACTED_SECRET:unix_home_path]` paths). Remember `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!
- **Final Deliverable Verification:**
  - Re-run all R4 unit tests in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), update `deliverable/SHA256SUMS` (`sha256sum -c` 100% OK), verify `apros --dupes --strict` `0/0` on `deliverable/README.md` and HF `README.md`.
  - Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/ASTRA_GPU_STRIKE18_LFM3_REPORT.md` with the complete, exact, evidence-backed real-GPU report (<= 85 lines, clear top-line `VERDICT: PROMOTE` or `FALSIFIED` / `PARTIAL/FRAGILE`, exact 5-arm table, exact 2×2 decomposition table, exact 3-architecture cross-model comparison table, cold reload + NVML numbers, and staged HF path if promoted).
