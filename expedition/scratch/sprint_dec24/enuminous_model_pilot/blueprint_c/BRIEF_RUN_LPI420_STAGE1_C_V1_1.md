# LPI-420 Blueprint C v1.1 — Pin Fix (Raw Byte SHA-256 vs Xet ID) & Live RTX 3080 Laptop GPU Stage-1 Execution

## Context & Strict Rules
- You are executing **Blueprint C v1.1** (`LiquidAI/LFM3-1.7B` layers 20-23 FFN down projections x `SphereMap LUT4` x `enuminous/Rotation` `T = blockdiag(R_theta) D blockdiag(H_64/8)` + `enuminous/RSI` 16-angle search) on our local **NVIDIA GeForce RTX 3080 Laptop GPU (8 GB VRAM, 31 GiB RAM)**.
- **Zero Claude / H4 strict.** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1` and `PYTHONDONTWRITEBYTECODE=1`.
- **WEIGHTS=0 in `expedition/`:** ALL weight/checkpoint/packed/search binary outputs MUST go under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1/` (NEVER inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`).
- **Immutability of v1.0:** Do NOT edit, overwrite, or delete ANY Blueprint C v1.0 frozen file (`stage1_c.json`, `pilot_c_stage1.py`, `stage1_runtime.py`, `zoo_replay_c.py`, `SHA256SUMS_C`, `ASTRA_LPI420_STAGE1_C_REPORT.md`, `checks/`, `checks_gpu/`).

## Required Reading (Read First on Disk)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/ASTRA_LPI420_STAGE1_C_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/BRIEF_RUN_LPI420_STAGE1_C.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/stage1_c.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/pilot_c_stage1.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/stage1_runtime.py`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/zoo_replay_c.py`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/pins.json` (confirming observed byte SHA-256 `135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330`)

## Step 1: Log T1 Prototype-Friction Peel & Create Immutable v1.1 Preregistration
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/SOP27_WHY_PEEL_STAGE1_C_PIN_MISMATCH.md` (concise T1 peel: v1.0 pinned the HF Xet blob ID `2b9d5a54...` instead of the verified byte SHA-256 `135922ca...`, and `--dry-run` called `model_pins(full=False)` so preflight missed it; zero search/held-out rows were touched).
2. Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/stage1_c_v1_1.json` as an exact copy of `stage1_c.json` with ONLY these minimal, transparent prototype-friction changes:
   - Set `base.weight_sha256` to `"135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330"` (independently verified against `sha256sum` and `gpu_strike20_gauss_seidel_deconv/deliverable/pins.json`).
   - Record `base.xet_blob_id` = `"2b9d5a54a773ac33ffd53bd50baf170ebeb718cd94ea271a8ef4c89a01b582f5"` separately for audit provenance.
   - Point output directory to `"[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1"` (clean separate dir).
   - Update version/run tag to `v1_1` if present in config metadata.
   - Keep EVERY scientific parameter 100% identical to v1.0: same layers 20-23 FFN down projections, same `T = blockdiag(R_theta) D blockdiag(H_64/8)` family, same 16-angle `pi/16` discrete grid, same 64-proposal `rot_rsi` vs 64-proposal `rot_random` vs `unrotated_lut4` (`T=I`) vs `theta=0` (`D H_64/8`) decomposition, same calibration & held-out `GSM8K`/`ARC-C`/`C4 en` 96-row partitions, same promotion/kill gates and Zoo metrics!
3. Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/pilot_c_stage1_v1_1.py` ONLY if needed so `--dry-run` runs `model_pins(full=True)` (or `--verify-pins-full`) and defaults to `stage1_c_v1_1.json` (and ensure any runtime check accepts NVIDIA GeForce RTX 3080 Laptop GPU `>= 7 GiB` VRAM without hardcoded model names). Also ensure `zoo_replay_c.py` works cleanly with `stage1_c_v1_1.json` / the v1.1 output dir (if `zoo_replay_c.py` hardcodes v1.0 paths, create `zoo_replay_c_v1_1.py` without touching v1.0).
4. Freeze `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/SHA256SUMS_C_v1_1` (`sha256sum -c SHA256SUMS_C_v1_1` PASS) BEFORE launching GPU.
5. Run R4 3-flag parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on CPU `--dry-run` WITH full byte SHA-256 verification (`full=True`) enabled and verify PASS before touching CUDA!
6. Append a compact SHA-256 Preregistration block for Blueprint C v1.1 to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` BEFORE GPU launch (following existing formatting, never modifying earlier entries).

## Step 2: Execute Blueprint C v1.1 on RTX 3080 Laptop GPU
1. Follow every execution, telemetry, and verification requirement from `BRIEF_RUN_LPI420_STAGE1_C.md` adapted cleanly to `v1_1` and `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1/`:
   - Wrap GPU execution via `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 2100 -- ...` (check the exact `host_resource_guard.py` path used in `BRIEF_RUN_LPI420_STAGE1_C.md` or `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`!).
   - Capture real **external NVML telemetry** (`nvidia-smi` polling at 1s interval or `pynvml` in an external wrapper) recording `nvml_avg_power_w`, `nvml_peak_power_w`, `nvml_energy_j`, `energy_wh_run`, `nvml_peak_mem_mib`, and wall clock seconds.
   - Verify **explicit decomposition** of both calibration KL and held-out KL/NLL:
     1. `unrotated_lut4` (`T = I`)
     2. `fixed_hadamard_sign` (`theta = 0`, i.e. `D blockdiag(H_64/8)` before any Givens angle search)
     3. `rot_rsi` (64 proposals via `enuminous/RSI` coordinate/step search over 16 angles)
     4. `rot_random` (matched 64 proposals via random search over the same 16 angles)
     5. `bf16_teacher` reference NLL
   - Verify **cold reload** from the saved packed/rotated artifacts under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1/` in a fresh subprocess, confirming `max_abs_diff == 0.0` (exact bitwise `S_16` decode + logit/KL reproduction).
   - Run offline CPU **`zoo_replay_c.py` (or `v1_1`) `--measured`** on the actual Stage-1 C v1.1 held-out outputs (`TURTLE`, `CAT`, `notSupported` / `supported`, per-study `g_j`, `[49]` sign/order-stat gates, etc.).
   - Verify **GPU teardown** (`nvidia-smi` `< 50 MiB`, `0` stray python processes) and **`WEIGHTS=0`** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
   - Store logs/checks in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/checks_gpu_v1_1/`.

## Step 3: Write Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/ASTRA_LPI420_STAGE1_C_V1_1_REPORT.md` starting on line 1 with:
`# VERDICT: PROMOTE_TO_STAGE2` OR `# VERDICT: KILLED_STAGE1`
(strictly applying the preregistered all-gates rule with zero post-hoc moving of goalposts!).
Include:
- Exact v1.1 preregistration SHA-256 + `SHA256SUMS_C_v1_1` + R4 3/3 + full payload SHA-256 verification.
- Complete decomposition table (`T=I`, `theta=0`, `rot_rsi`, `rot_random`, `bf16_teacher`): calibration forward KL, accepted proposals, final 16 angles (`pi/16` units), plus per-layer (`L20..L23`) stats if logged.
- Full held-out 3-study table (`GSM8K`, `ARC-C`, `C4 en`, `96` rows each): KL, NLL, `DeltaKL` vs `rot_random` and vs `unrotated_lut4` and vs `theta=0`, `[49]` order-stat gates, Zoo `TURTLE` / `CAT` / `g_j` verdicts.
- Exact cold-reload verification, bitwise `S_16` `max_abs_diff`, NVML power/energy/VRAM telemetry, wall time, GPU teardown check, and `WEIGHTS=0` proof.
- Concise initial SOP-25 / SOP-27 diagnostic observations (whether the gain is mostly `H_64/8 + D` Hadamard incoherence, Givens `R_theta` angle search, or `RSI` vs `random` search efficiency) so an independent CPU Why-Peel can follow immediately.
