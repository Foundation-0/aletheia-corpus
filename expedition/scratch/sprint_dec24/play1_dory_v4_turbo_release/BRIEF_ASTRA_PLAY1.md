# Brief: ASTRA_PLAY1_V4_TURBO_RELEASE (Play 1 Flagship HF + Standalone Engine Staging & RTX 3080 Verification)

You are staging and verifying the flagship **Play 1** public release of **Dory-2.0-4B `SphereMap v4-Turbo`** (`chunk_lut4_gemv.cu` + Zero-Weight Suffix-PLD lossless speculative decode) for Hugging Face under `ahrazzle/...` and preparing the companion zero-weights GitHub release package for `Moissanite-Labs/kernels`.

## Workspace & Output Root
- Working / report directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/`
- HF Staging directory (MUST live under `$HOME/hf-releases/`, NEVER inside `$HOME/Projects/expedition/`): decide exact repo slug after Step 1 lineage check (target: `$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-Turbo/` unless live `ahrazzle` HF already has an identical-weights `v4` repo where in-place upgrade is strictly cleaner per LPI-61; explain choice explicitly in report).
- **WEIGHTS=0 RULE:** NEVER copy `.safetensors`, `.bin`, `.pt`, `.gguf`, `.npz` weight files into `$HOME/Projects/expedition/`. All model weights stay strictly under `$HOME/hf-releases/`.
- **STRICT HYGIENE:** Zero `[REDACTED_SECRET:unix_home_path]` paths in staged HF files or GitHub package files. Zero secrets. Zero internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `GPU_STRIKE*`, `LPI-*`, `PLAY1`, `#45xx`) in any public README/model card/receipt!
- **DO NOT PUSH LIVE TO HF OR GITHUB.** Your job is complete staging, real RTX 3080 verification, `apros --dupes --strict` (`0/0`), `SHA256SUMS`, and `publish_hf_artifact.sh --dry-run` PASS. Independent blinded audit (`mistral-5-0-flash`) and live upload (`mistral-5-0-nano`) run right after you finish.

## Required Reading First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh` (plus any template under `references/`).
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` / `source-examples.md` as needed; run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on every public `.md`).
3. Existing local staging dirs:
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` (inspect EVERYTHING here: weights, `config.json`, `dory_lut4_v4.py`, `modeling_dory2.py`, `LICENSE*`, `FINDINGS.md`, `eval_nvml_receipt.json`, `README.md`, `SHA256SUMS`).
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-CrystalSpec-v2/` (reference approved layout: `NOTICE_UPSTREAM_LICENSE.txt`, `NVML_TELEMETRY.json`, `README.md`, `config.json`).
4. Verified `GPU_STRIKE10` source & results:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/` (`src/`, `results/`, `README.md`, `REPORT.md`).

## Step-by-Step Execution Plan

### Step 1: Lineage & Upstream Check (Read-Only)
- Query live HF repos under `ahrazzle` (`hf models list --author ahrazzle --limit 100 --format json` and `hf collections list` if supported, or `python3` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` using `huggingface_hub.HfApi`) to see which Dory / SphereMap repos and collections currently exist live on HF (`ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`, `ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768`).
- Inspect `gh pr view 76 -R Moissanite-Labs/kernels` and `gh pr list -R Moissanite-Labs/kernels --limit 15` and `gh pr list -R Moissanite-Labs/quant --limit 15` to see current PR state.
- Inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` weights SHA-256 and confirm they match the exact `v4` checkpoint used by `GPU_STRIKE10`.

### Step 2: Build Clean Standalone `Dory-2.0-4B-SphereMap-v4-Turbo` HF Staging Directory
- Stage under `$HOME/hf-releases/<canonical_repo_name>/` (recommended: `Dory-2.0-4B-SphereMap-v4-Turbo` if creating a new flagship repo, or note if updating existing `v4` repo — hardlink large weight files on the same filesystem with `cp -al` or `ln` so disk space isn't wasted, while ensuring every file is a regular non-symlink file that `hf upload` and `sha256sum` handle cleanly).
- Include ALL required HF Hub & `SOP-13` artifacts:
  1. Root `config.json` (with valid `model_type` & `architectures` so HF sets `trackDownloads: true`), `generation_config.json`, tokenizer files, `chat_template.jinja`, `configuration_dory2.py`, `modeling_dory2.py`.
  2. Exact `SphereMap v4` quantized weights (bit-identical to verified `GPU_STRIKE10` checkpoint).
  3. Clean, self-contained **`v4-Turbo` CUDA + Python runtime** inside the repo (e.g., `v4_turbo/` containing `chunk_lut4_gemv.cu`, `chunk_gemv_bf16.cu`, `project.cu`, `dispatcher.cu`, `build.sh`, plus clean modular Python wrapper + root `generate_v4_turbo.py` CLI) with:
     - Portable CUDA arch detection in `build.sh` (auto-detect GPU compute capability via `nvidia-smi` / `torch.cuda.get_device_capability()`, default fallback to `sm_86`, cleanly supporting Ampere/Ada/Hopper without hardcoding local paths!).
     - Standard `v4-Turbo` decode mode (`--mode turbo`, exact `chunk_lut4_gemv.cu` + fused projection + CUDA graphs).
     - Bit-exact lossless Zero-Weight Suffix-PLD speculative decode mode (`--mode suffix-pld`, `0` draft model VRAM, exact rejection verification preserving `0` greedy flips).
     - Clean `--help`, `--prompt`, `--max-new-tokens`, `--verify-parity` (compares standard vs Suffix-PLD token-by-token on the prompt).
  4. `LICENSE` + `NOTICE_UPSTREAM_LICENSE.txt` (inheriting exact upstream license from base Dory-2.0-4B / Qwen / Apache-2.0 — verify exact upstream license from existing Dory releases).
  5. `verification_receipt.json` (machine-readable receipt containing: exact verified `GPU_STRIKE10` benchmark table vs `bf16`, `v4` baseline, `bitsandbytes 0.51.0` NF4, `bnb_cached`, plus fresh RTX 3080 staging smoke-test numbers, 100 Hz NVML metrics `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, and `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`).
  6. `README.md` model card:
     - Follow `aletheia-hf-publish` template + YAML frontmatter (`license`, `base_model`, `tags`, `library_name`, etc.).
     - Follow `apros` strictly: Raz's voice, concise, direct, honest scope & limitations, British/natural phrasing where appropriate, ZERO em dashes (`—`), ZERO stock AI hype, ZERO internal IDs, ZERO `[REDACTED_SECRET:unix_home_path]` host paths.
     - Include full-repo `hf download` quickstart (standard `v4-Turbo` AND `--mode suffix-pld`), exact benchmark table (`36.885 tok/s` / `0.5401 tok/J` standard vs `bitsandbytes` & `bnb_cached` across all 6 axes; `59.458 tok/s` / `0.7823 tok/J` bit-exact lossless `2,304/2,304` Suffix-PLD with `0` draft VRAM; `0.0` max logit diff vs `v4` reference), AND the verbatim uncontrolled-laptop energy disclaimer from `aletheia-hf-publish/SKILL.md`.
     - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <staged>/README.md` passes with `0` errors and `0` warnings!
  7. `SHA256SUMS` covering every file in the staged repo (`sha256sum -c SHA256SUMS` 100% PASS).

### Step 3: Real RTX 3080 Offline End-to-End Smoke & Bit-Exact Parity Test
- Run via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in:
  `time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- ...`
- Load DIRECTLY from the staged `$HOME/hf-releases/<canonical_repo_name>/` directory (zero external paths into `scratch/`!).
- Verify and record into `verification_receipt.json` + report:
  1. Clean CUDA kernel compilation (`build.sh`, 0 errors).
  2. Exact `0.0` max absolute logit diff between `v4` reference path and `v4-Turbo` (`chunk_lut4_gemv.cu`) path on real prompt tokens.
  3. Exact `100%` token-for-token greedy parity between `--mode turbo` and `--mode suffix-pld` on at least 2 prompts (e.g., technical reasoning + structured repetition/code), measuring live `tok/s`, peak VRAM (`<= 5.8 GiB`), and 100 Hz NVML steady-state power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, checking gap diagnostics).
  4. Clean GPU teardown (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).

### Step 4: Dry-Run HF Publish Gate & Companion Zero-Weights GitHub Package
- Run `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --dry-run` against the staged directory and capture its full output (`EXIT 0` required; fix every warning/error until 100% green!).
- Prepare the companion zero-weights GitHub package under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/` (`WEIGHTS=0`, containing the standalone `v4_turbo/` CUDA/Python package, `generate_v4_turbo.py`, `README.md` passing `verify_apros_gate.py --dupes --strict` `0/0`, unit/import smoke test passing CPU-only under `-I -B`, `-I -O -B`, `-I -B -W error`, and `SHA256SUMS`). Note clearly whether it should be added to `Moissanite-Labs/kernels#76` (and promote `#76` Draft -> Ready) or opened as a dedicated clean PR in `Moissanite-Labs/kernels`.

## Deliverables Required
1. Staged HF directory `$HOME/hf-releases/<canonical_repo_name>/` passing `sha256sum -c SHA256SUMS`, `verify_apros_gate.py --dupes --strict` (`0/0`), and `publish_hf_artifact.sh --dry-run` (`RC=0`).
2. Companion zero-weights GitHub package under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/`.
3. Concise, exact report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/ASTRA_PLAY1_REPORT.md` including:
   - Chosen canonical HF repo ID (`ahrazzle/...`) and exact LPI-61 lineage rationale.
   - Exact file manifest, `SHA256SUMS` count & verification, `publish_hf_artifact.sh --dry-run` command & exit status.
   - Exact RTX 3080 smoke-test parity & 100 Hz NVML metrics (`0.0` logit diff, `100%` Suffix-PLD token parity, `tok/s`, peak VRAM, teardown check).
   - Recommended exact live publish commands for `NANO_PUBLISH_PLAY1` (both HF upload + collection registration AND `Moissanite-Labs/kernels` PR promotion/update).
