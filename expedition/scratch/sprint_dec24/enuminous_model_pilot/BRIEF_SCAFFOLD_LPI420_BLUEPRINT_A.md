# Task: LPI-420 Blueprint A (Qwen2.5-1.5B-Instruct + enuminous/RSI Selective Readout) CPU-Only Scaffold, Dry-Run & Preregistration

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/`.

## Strict Constraints
1. **STRICTLY CPU-ONLY — DO NOT TOUCH CUDA OR GPU!** Another worker currently owns the RTX 3080 Laptop GPU for Blueprint B. Every Python command MUST set `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. Do NOT run `nvidia-smi` for training or acquire any GPU lock.
2. **Do NOT touch ANY existing Blueprint B files** (`pilot_stage1.py`, `pilot_stage1_v1_1.py`, `stage1.json`, `SHA256SUMS*`, `zoo_replay*.py`, `ASTRA_LPI420_*`, `SOP27_*`). Put ALL new Blueprint A files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/`.
3. **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** Never create `.pt`, `.pth`, `.safetensors`, or `.bin` files anywhere in `expedition/`. Configure Blueprint A's future GPU output root to `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`.
4. **Correct Hardware Gate (Learn from Blueprint B v1.0!):** In Blueprint A's runner (`blueprint_a/pilot_a_stage1.py`), check `torch.cuda.device_count() == 1 and torch.cuda.get_device_properties(0).total_memory >= 7 * 2**30` and log the actual `torch.cuda.get_device_name(0)` (`NVIDIA GeForce RTX 3080 Laptop GPU`) — NEVER hardcode `"4060"`!

## Context & Inputs to Read First
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md` (Blueprint A specification, `alternatives.json` disjoint study locks, exact utility `+1 / -2 / 0`, `RSI` discrete single-coordinate search `ΔU > 10^-12` vs uniform full search control, promotion/kill gates, Apache-2.0 + MIT `enuminous/RSI` rights).
2. Read `alternatives.json`, `check_alternatives.py`, `NOTICES.md`, `stage1.json`, and `zoo_replay.py` so Blueprint A reuses the exact frozen common input contract, disjoint `96`-row partitions (`GSM8K`, `ARC-C`, `C4 en`) with `0` 64-byte overlap against both WikiText-2 train AND Blueprint B's 256-row partitions, and the real `Post156` Zoo + `lineage_applicability_gate.py`.
3. Inspect the local `enuminous/RSI` clone/source referenced in `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md` / `inventory.json` to make sure the discrete single-coordinate update rule (`ΔU > 10^-12` strict improvement accept/reject) faithfully implements the bare operator from `enuminous/RSI` (MIT licensed, properly credited).
4. Inspect local cached `Qwen/Qwen2.5-1.5B-Instruct` config/tokenizer/files under `~/.cache/huggingface/hub/` (read-only metadata/config check, CPU-only, `HF_HUB_OFFLINE=1` — avoid loading 3 GB float32 weights into RAM if unnecessary; if needed for tokenizer check, load tokenizer only, keeping RAM tiny!).

## Deliverables inside `blueprint_a/`
1. `blueprint_a/stage1_a.json`: Frozen preregistered Blueprint A config pinning:
   - Base model snapshot path + exact config/tokenizer/safetensors SHA-256 hashes (`Qwen/Qwen2.5-1.5B-Instruct`, Apache-2.0)
   - Architecture: frozen base `Qwen2.5-1.5B-Instruct` (`bfloat16` / `float16` memory-safe for `<= 6.5 GiB` peak VRAM on RTX 3080 Laptop GPU 8 GB!) + low-rank (`r = 8`) selective next-byte readout head (`14,336` trainable grad params + `8` discrete `RSI`-searched coordinate gains + abstention threshold / policy) — verify exact parameter count and memory footprint math (`<= 5.5 GiB` reserved VRAM!).
   - Exact arms (shared init, shared data, shared eval, matched step/eval budgets):
     - Treatment (`rsi_coord`): gradient-trained rank-8 readout + `enuminous/RSI` discrete single-coordinate acceptance search (`ΔU > 10^-12` strict gain on held-out calibration slice disjoint from all 3 test studies!).
     - Control 1 (`grad_only` / `base_uniform`): exact same gradient-trained rank-8 readout without `RSI` discrete search (or uniform full-step baseline matched in evals, per Blueprint A spec — include BOTH `grad_only` and `uniform_search` matched-eval control if budget fits `< 30 min`, or exact preregistered comparator from `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`!).
   - Exact utility `+1` correct / `-2` wrong / `0` abstain on causal next-byte / next-token prediction (make sure the tokenization-to-byte alignment is 100% causal, exact, deterministic, and clearly documented so there is zero leakage or tokenizer ambiguity!).
   - Exact held-out studies from `alternatives.json` (`96` rows each: `GSM8K`, `ARC-C`, `C4 en`, zero 64-byte overlap with WikiText-2 train or Blueprint B's 256 rows, verified by `check_alternatives.py`).
   - Exact promotion/kill gates from `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`:
     - `macro ΔU >= 0.01`, every paired `g_jk > 0` and sorted paired row-bootstrap `[49] > 0` (2,000 PCG64 resamples), every `Δfalse <= 0.002`, every `Δcoverage >= -0.01`, real `Post156` Zoo CAT/TURTLE (`TURTLE >= 0.18`, `>= 3` applicable positives, `0` vetoes, `supported`, `accepted`), peak reserved VRAM `<= 6.5 GiB`, elapsed `< 2,100 s` (35 min), finite state, zero overlap, cold reload `max_abs_diff <= 1e-5` (exact `0.0` in deterministic fp32/bf16 eval).
2. `blueprint_a/pilot_a_stage1.py`: Clean, self-contained runner (`0` bare `assert`s!) with:
   - `--dry-run` (strictly CPU-only synthetic tiny-hidden-dim smoke test that exercises the EXACT rank-8 readout, selective utility `+1/-2/0`, `RSI` discrete single-coordinate search `ΔU > 10^-12`, matched comparator, paired bootstrap, and zero-overlap verification in `< 10 s` and `< 500 MiB` RAM!).
   - `--stage1` (for the later GPU execution, saving frozen `.safetensors` adapter + per-row JSONs + `freeze.json` + `decision.json` ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`).
   - `--study <name>` (deterministic per-study evaluation and cold reload check).
3. `blueprint_a/zoo_replay_a.py`: Offline CPU replay wiring `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/` into the real `Post156` Zoo and `lineage_applicability_gate.py`, plus `--fixtures` self-test passing right now!
4. **R4 3-Mode Verification (CPU-only):**
   - Run `pilot_a_stage1.py --dry-run` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and confirm byte-identical JSON receipts (`blueprint_a/checks/{normal,opt,werror}.json`).
   - Run `zoo_replay_a.py --fixtures` in all 3 R4 modes and confirm PASS.
   - Verify `0` bare `assert`s across `blueprint_a/*.py`, `0` 64-byte overlap across all partitions, and `WEIGHTS=0` new weight files in `expedition/`.
5. **SHA-256 Manifest & Ready-to-Run GPU Brief:**
   - Write `blueprint_a/SHA256SUMS_A` and compute concat SHA-256 of `stage1_a.json + pilot_a_stage1.py`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/BLUEPRINT_A_SCAFFOLD_REPORT.md` starting with `# STATUS: READY_FOR_STAGE1_GPU` (or `# STATUS: BLOCKED` with exact reason), summarizing architecture, exact VRAM budget math for RTX 3080 Laptop GPU (8 GB), `RSI` operator fidelity, R4 3/3 hashes, and exact preregistered GPU launch command.
   - Do NOT edit `verification/AUDIT_LOG.md` yet (avoid write conflict with the concurrent Blueprint B worker — report the exact preregistration line to append once Blueprint B finishes!).
