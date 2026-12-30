# Task: LPI-420 Blueprint C (SphereMap LUT4 x enuminous/Rotation + RSI Pre-Quantization Basis Search) CPU-Only Scaffold, Dry-Run & Preregistration

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/`.

## Strict Constraints
1. **STRICTLY CPU-ONLY — DO NOT TOUCH CUDA OR GPU!** Another worker currently owns the RTX 3080 Laptop GPU for Blueprint B. Every Python command MUST set `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. Do NOT run `nvidia-smi` for training or acquire any GPU lock.
2. **Do NOT touch ANY existing Blueprint B or Blueprint A files** (`pilot_stage1*.py`, `stage1*.json`, `SHA256SUMS*`, `zoo_replay*.py`, `blueprint_a/`, `ASTRA_LPI420_*`, `SOP27_*`). Put ALL new Blueprint C files strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/`.
3. **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** Never create `.pt`, `.pth`, `.safetensors`, or `.bin` files anywhere in `expedition/`. Configure Blueprint C's future GPU output root to `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/`.
4. **Correct Hardware Gate:** In `blueprint_c/pilot_c_stage1.py`, check `torch.cuda.device_count() == 1 and torch.cuda.get_device_properties(0).total_memory >= 7 * 2**30` and log the actual `torch.cuda.get_device_name(0)` (`NVIDIA GeForce RTX 3080 Laptop GPU`) — NEVER hardcode `"4060"`.

## Context & Inputs to Read First
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md` (specifically Blueprint C: `SphereMap LUT4 × enuminous/Rotation` pre-quantization orthogonal basis `T = blockdiag(R_θ) D blockdiag(H_64/8)` searched via `enuminous/RSI` discrete coordinate search on `{-2,-1,0,1,2}π/16` vs random angle search control and unrotated LUT4 control, plus bitwise `S_16` decode-fiber invariance gate!).
2. Read `alternatives.json`, `check_alternatives.py`, `NOTICES.md`, and `zoo_replay.py` so Blueprint C uses the exact disjoint `96`-row partitions (`GSM8K`, `ARC-C`, `C4 en`) with `0` 64-byte overlap against WikiText-2 train and Blueprint B's 256 rows, and wires cleanly into the real `Post156` Zoo + `lineage_applicability_gate.py`.
3. Inspect the local `enuminous/Rotation` and `enuminous/RSI` MIT clones referenced in `inventory.json` / `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`, AND inspect the existing `LFM3-1.7B` / `LFM3-1.7B-SphereMap-LUT4-Deconv-v2` config/quantization structure under `[REDACTED_SECRET:unix_home_path]/hf-releases/` or `~/.cache/huggingface/hub/` (read-only metadata/header check — do NOT load multi-GB weights into CPU RAM during scaffold!).
4. Also inspect the SphereMap LUT4 math/quantizer implementation in our workspace (`Moissanite-Labs` / `publish/` / `scratch/` references in `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md` or `rg` bounded) so Blueprint C faithfully implements the exact LUT4 quantization + exact orthogonal pre-rotation `W' = W T`, `x' = T^T x` identity (orthogonality `||T^T T - I||_inf < 1e-6`, zero-error FP32 equivalence before quantization, AND bitwise `S_16` LUT-index/codebook permutation invariance!).

## Deliverables inside `blueprint_c/`
1. `blueprint_c/stage1_c.json`: Frozen preregistered Blueprint C config pinning:
   - Base model snapshot path & SHA-256 metadata (`LiquidAI/LFM3-1.7B` or pinned local model per `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`, recording exact license!)
   - Exact orthogonal transform family `T = blockdiag(R_θ) D blockdiag(H_64/8)` (exact unit-norm Walsh-Hadamard `H_64/8` + fixed sign diagonal `D` + 2×2 Givens blocks `R_θ` with discrete angles `θ_k ∈ {-2,-1,0,1,2}π/16`)
   - Exact arms (matched evaluation budget, shared calibration slice from WikiText-2 train, disjoint from all 3 held-out studies):
     - Treatment (`rot_rsi`): `enuminous/RSI` discrete single-coordinate search (`ΔKL > 10^-12` / strict forward-KL reduction on calibration slice) over `θ_k ∈ {-2,-1,0,1,2}π/16`
     - Control 1 (`rot_random`): matched-evaluation-budget random angle search over the exact same discrete angle set `{-2,-1,0,1,2}π/16`
     - Control 2 (`unrotated_lut4`): exact unrotated SphereMap LUT4 baseline (`T = I`)
   - Exact held-out studies (`96` rows each: `GSM8K`, `ARC-C`, `C4 en` from `alternatives.json`, Blueprint C seeds `+352`, zero 64-byte overlap)
   - Exact promotion/kill gates from `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`:
     - `macro ΔKL >= 0.0002` (forward KL reduction vs BOTH `rot_random` and `unrotated_lut4`), every paired `g_jk > 0` and sorted paired row-bootstrap `[49] > 0` (2,000 PCG64 resamples), every `ΔNLL >= 0` (no NLL regression), exact `S_16` LUT permutation invariance (`max_abs_diff == 0.0`), exact orthogonality check (`||T^T T - I||_inf < 1e-6`), measured decode latency / overhead accounting (explicitly testing whether `T` folds offline into adjacent weights or incurs online `H_64/8 + Givens` cost), real `Post156` Zoo (`TURTLE >= 0.18`, `>= 3` positives, `0` vetoes, `supported`, `accepted`), peak reserved VRAM `<= 6.5 GiB`, elapsed `< 2,100 s` (35 min), finite state, zero overlap.
2. `blueprint_c/pilot_c_stage1.py`: Clean, self-contained runner (`0` bare `assert`s!) with:
   - `--dry-run`: strictly CPU-only synthetic tiny-dim smoke test exercising exact `T = blockdiag(R_θ) D blockdiag(H_64/8)` orthogonality (`||T^T T - I||_inf`), exact FP equivalence `x W^T == (x T) (W T)^T`, LUT4 quantization error + forward KL, `enuminous/RSI` discrete coordinate search vs `rot_random` vs `unrotated_lut4`, exact `S_16` codebook permutation invariance (`max_abs_diff == 0.0`), paired bootstrap, and zero-overlap verification in `< 10 s` and `< 500 MiB` RAM!
   - `--stage1`: full GPU runner saving quantized `.safetensors` + angle metadata + per-row JSONs + `freeze.json` + `decision.json` ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/`.
   - `--study <name>`: deterministic per-study evaluation and cold reload check.
3. `blueprint_c/zoo_replay_c.py`: Offline CPU replay wiring `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/` into real `Post156` Zoo + `lineage_applicability_gate.py`, plus `--fixtures` self-test passing right now!
4. **R4 3-Mode Verification (CPU-only):**
   - Run `pilot_c_stage1.py --dry-run` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and confirm byte-identical JSON receipts (`blueprint_c/checks/{normal,opt,werror}.json`).
   - Run `zoo_replay_c.py --fixtures` in all 3 R4 modes and confirm PASS.
   - Verify `0` bare `assert`s across `blueprint_c/*.py`, `0` 64-byte overlap across partitions, and `WEIGHTS=0` new weight files in `expedition/`.
5. **SHA-256 Manifest & Ready-to-Run GPU Brief:**
   - Write `blueprint_c/SHA256SUMS_C` and compute concat SHA-256 of `stage1_c.json + pilot_c_stage1.py`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/BLUEPRINT_C_SCAFFOLD_REPORT.md` starting with `# STATUS: READY_FOR_STAGE1_GPU` (or `# STATUS: BLOCKED` with exact reason), summarizing exact rotation math, foldability vs runtime overhead analysis, VRAM budget for RTX 3080 Laptop GPU (8 GB), R4 3/3 hashes, and exact preregistered GPU launch command.
   - Do NOT edit `verification/AUDIT_LOG.md` yet (avoid write conflict with Blueprint B — provide the exact preregistration line to append once Blueprint B finishes!).
