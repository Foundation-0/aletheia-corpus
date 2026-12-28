You are executing **`GPU_STRIKE11`** — the real-silicon RTX 3080 experimental test of **`LPI-411` (Point-Observer Medium Deconvolution & Channel-Noise Inversion for Inference)**, directly braiding Track A (`OPUS56_LPI411_INVERSE_THEORY.md`, pure inverse-problems theory) and Track B (`ASTRA_LPI411_INFERENCE_MAPPING.md`, 7-stage Law-5 inference audit + preregistered `run_strike11.sh` / `strike11.py`).

STRICT HARDWARE & SAFETY GUARDRAILS (`K-06` — ZERO EXCEPTIONS):
- Sole RTX 3080 Laptop GPU (`SM 86`, 8 GiB VRAM, 31 GiB host RAM).
- **WRAP EVERY SINGLE GPU STAGE** in:
  `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <cmd>`
- Peak sampled board VRAM MUST stay `<= 5.8 GiB` (`5,939 MiB`). NEVER co-reside full BF16 Dory and `v4` simultaneously!
- Real 100 Hz NVML board telemetry (`90-110 Hz`, `<= 50 ms` max interior gap) on EVERY timed window + **EXPLICIT uncontrolled-laptop GPU board-only disclaimer** (excluding CPU and RAM; energy readings not guaranteed consistent due to thermal state, ambient temperature, fan curve, and dynamic power limits) in `README.md`, `RESULTS.md`, AND every raw `*.nvml.json` file!
- Verify `torch.cuda.memory_allocated() == 0` after teardown AND `nvidia-smi < 50 MiB` (`0%` util) after EVERY stage and at exit!
- **WEIGHTS = 0** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (store any temporary scratch arrays/matrices outside `expedition/`, e.g. `/tmp/g11_scratch`, and delete `/tmp/g11_scratch` on exit!).
- ZERO edits to prior strike directories (`gpu_strike10_*`, `lpi411_observer_medium_deconvolution/`). Work cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/`!

PREREGISTERED SOURCE & SCIENTIFIC INTEGRITY:
- Inspect the preregistered spec & ready-to-run harness in:
  * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/ASTRA_LPI411_INFERENCE_MAPPING.md` (§4)
  * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/run_strike11.sh`
  * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/strike11.py`
  * `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/OPUS56_LPI411_INVERSE_THEORY.md` (read §0 for the 10 sharp inverse-theory guards: Theorem C, `[M3.2]` eigenvector condition, `[M4.7]` per-node vs baseline error, `[M5.7]` moving-target Kalman caution — reflect these exact caveats in our honest interpretation!).
- Record the exact SHA-256 of the frozen preregistration files (`ASTRA_LPI411_INFERENCE_MAPPING.md`, `run_strike11.sh`, `strike11.py`) BEFORE running anything.
- Copy `run_strike11.sh` and `strike11.py` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/work/` and run all 3 preregistered experiments strictly offline (`HF_HUB_OFFLINE=1`):
  1. **Experiment 1 (`Dory-2.0-4B` `SphereMap v4`, `model.layers.51.mixer.down_proj`):** Static rank-8 COSTAR/Wiener output correction vs raw `v4`, zero-incremental-kernel folded row gain, dark-frame mean alone, signed output-permuted rank-8 null, shuffled-residual norm-matched rank-8 null, and signed shuffled dark null!
  2. **Experiment 2 (`Qwen2.5-0.5B` last-layer KV Value symmetric 4-bit rounding):** Adaptive-optics guide-star / pilot-token online calibration on disjoint prefix rows (`0, 6, ..., 186` -> remaining `160` rows) vs raw quantized V, static dark frame `mu_t`, repeated-space dark frame, permuted `mu_t`, permuted gains, shuffled-target norm-matched gains, and pooled isotropic gain!
  3. **Experiment 3 (Looped Pointer LM, 3 seeds):** Covariance-aware conditional innovation risk stopping vs raw margin policy on fixed models!
- **HONESTY RULE (Law 3 & Law 4):** DO NOT move thresholds, change splits, cherry-pick ranks/prompts, or rerun for favorable timing! If a harness bug blocks execution (path, dtype, CUDA build flag, API mismatch), fix ONLY the mechanical bug cleanly, document the exact diff from the frozen `strike11.py`, and report EVERY PASS and EVERY HONEST FAIL transparently with exact numbers and per-window / per-round paired vectors!

CLEAN-ROOM DELIVERABLE & VERIFICATION (`deliverable/`):
Package `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/deliverable/` ready for blinded 7-gate audit & `Moissanite-Labs/kernels` Draft PR (`experiments/observer_medium_deconvolution/`):
- Total size `< 15 MiB`, `WEIGHTS = 0`, `0` ELF/shared objects, `0` `.lake/`/`__pycache__`/`*.pyc`, `0` `.log` files in `SHA256SUMS`.
- ZERO internal IDs (`GPU_STRIKE*`, `STRIKE*`, `LPI-*`, `OPUS56*`, `EXP-Q*`, `SOP-*`, `CS-*`, `Track S*`), ZERO `/home/` host paths, ZERO model/vendor/CLI/agent names in prose, ZERO em dashes (`—`).
- ALL `.cu` files compile cleanly for `sm_86` with `nvcc -std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion` (`0` warnings!).
- ALL `.py` files have `0` bare `assert`s and `0` shadowed nested loop variables; CPU replay script (`reproduce_cpu.sh` + `src/verify_cpu.py` or `strike11.py <dir>`) exits 0 with byte-identical stdout across `python3 -I -B`, `-I -O -B`, and `-I -B -W error`!
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md` & `RESULTS.md`, and verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` exits 0 with **`0` errors and `0` warnings**!
- Include the uncontrolled-laptop GPU board-only NVML disclaimer in BOTH `README.md` AND `RESULTS.md` AND all `*.nvml.json` files!
- Seal `SHA256SUMS` covering EVERY file in `deliverable/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0!
- Delete `/tmp/g11_scratch` and any temporary build artifacts inside `deliverable/` (`__pycache__`, `*.o`, `*.so`, `.pyc`). Confirm `nvidia-smi` shows `< 50 MiB, 0%`.
- Write complete, concise receipt (`<= 120` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/GPU_STRIKE11_RECEIPT.md`
  with exact preregistration digests, any mechanical harness fix diff, exact tables & PASS/FAIL decisions for all 3 experiments, NVML telemetry summary table (`Live B = 0`, `Post MiB < 50`), deliverable byte size, `SHA256SUMS` count & digest, 3-mode CPU replay digest, and `apros 0/0` score. Do NOT commit, push, or open a PR.
