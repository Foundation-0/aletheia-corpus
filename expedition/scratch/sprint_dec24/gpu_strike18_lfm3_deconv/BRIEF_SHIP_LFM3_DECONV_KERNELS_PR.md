# Ship Companion Study PR to `Moissanite-Labs/kernels` + `#52` Cross-Validation Ping-Pong (`LFM3-1.7B` Zero-FLOP Multi-Band Scale Deconvolution)

You are shipping the companion code, receipts, and cross-validation study for **`https://huggingface.co/ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv`** (live at commit `87ea768aacf97d71f730d6b39d2d16b2c88c787e`, `model.safetensors` SHA-256 `a2730da080b02fb0f8ac1743e003b2590612a2d5a5de9b6b42346d2f3d87f586`, `1,304,068,752` bytes, `0 B` delta vs base LUT4) to `Moissanite-Labs/kernels`, following the exact high bar of PRs `#79` (`Dory-2.0-4B`) and `#80` (`Gemma-4-E4B-IT`).

## Non-Negotiable Rules
- Working directory for git clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/ship_work/` (NEVER `/tmp`, NEVER mutate the source `deliverable/` directly — copy into `ship_work/kernels/studies/lfm3-1.7b-lut4-multiband-deconv/` and scrub there!).
- Clone command: `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Moissanite-Labs/kernels.git ship_work/kernels` then sparse-checkout `studies/gemma4-e4b-lut4-multiband-deconv` (to inspect layout/conventions if needed) and create branch `study/lfm3-1.7b-lut4-multiband-deconv`.
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers anywhere in commits or PR body.
- ZERO weight files (`*.safetensors`, `*.bin`, `*.pt`, `*.gguf`, `*.npz`) and ZERO `__pycache__` or `.pyc` anywhere in the PR.
- External writing gate: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY prose file (`README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, PR body draft, `#52` comment draft, AND the fetched live PR body and live `#52` comment). Every single check MUST report `0 failure(s), 0 warning(s)`.
- ZERO GPU usage (CPU-only tests and packaging).

## Source Material to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/deliverable/` (all code, `README.md`, `test_invariants.py`, `results/*.json`, `results/tests_*.log`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/HF_PUBLISH_LFM3_DECONV_RECEIPT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/BLINDED_AUDIT_LFM3_DECONV_HF.md` (especially lines 61-74 scrub checklist!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/SOP27_WHY_PEEL_LFM3_3ARCH.md` (for accurate cross-architecture technical synthesis in `M1_MAX_CROSSVAL_DIRECTIVE.md` and `#52`)
5. Inspect `Moissanite-Labs/kernels` PR `#80` (`studies/gemma4-e4b-lut4-multiband-deconv/README.md` and `M1_MAX_CROSSVAL_DIRECTIVE.md`) via `gh` or sparse checkout to match directory conventions cleanly.

## Step-by-Step Execution

### 1. Copy & Thoroughly Scrub `studies/lfm3-1.7b-lut4-multiband-deconv/`
- Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/deliverable/` into `ship_work/kernels/studies/lfm3-1.7b-lut4-multiband-deconv/`.
- **Apply EVERY scrub requirement (and verify with an automated scanner on ALL files including decoded JSON!):**
  1. Remove ALL internal infrastructure & host-path references:
     - Replace `$HOME/.venvs/aletheia-gpu/bin/python3` / `[REDACTED_SECRET:unix_home_path]/...` with configurable `${PYTHON_BIN:-python3}` (or standard `python3 -I -B`) in `guard.sh`, `run.sh`, `seal_stage.sh`, `README.md`, etc.
     - Remove `ALETHEIA_RESOURCE_GUARD_ACTIVE` / `host_resource_guard.py` / `verify_apros_gate.py` / `Projects/expedition` references from `experiment.py`, `guard.sh`, `run.sh`, `seal_stage.sh`, `README.md`, and any other script; make `guard.sh` a clean standalone optional wrapper (or drop internal guard hooks while keeping memory-hygiene/env hygiene intact).
     - Replace any internal leak-scan regex tokens in `seal_stage.sh` (do NOT embed banned internal prefixes like `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `Track S`, `aletheia`, `Co-Authored-By` as literal substrings in `seal_stage.sh` or any test — either keep `seal_stage.sh` generic to standard host-path/secret checks or omit internal token lists).
     - In `corpus.py`, replace any host-local `~/hf-datasets/lpi239_fable_slice` or local HF snapshot path defaults with standard env-var overrides (`LFM3_BASE_MODEL`, `CORPUS_CACHE_DIR`) and clean public Hugging Face / standard dataset fetch documentation (noting clearly how the 4 evaluation splits were built and pinning their SHA-256 digests).
     - Inspect EVERY `results/*.json` (`sources.json`, `preflight.json`, `audit.json`, `reload.json`, `storage.json`, `fit.json`, `selection.json`, `teacher.json`, `overlap.json`, `interventions.json`, `A.json`, `R.json`, `S.json`, `S+R.json`, `N_scale.json`, `decode_*.json`) and `results/tests_*.log` for ANY `/home/`, `shahid`, `aletheia`, `expedition`, `lpi239`, `gpu_strike`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `Track S`, `claude`, `opus`, `astra`, `codex`, `gemini`, `glm-`, `hermes`, `commandcode`, `devin`, `muse`, `Co-Authored-By` (case-insensitive!). Sanitize ONLY host/local path strings (e.g., `[REDACTED_SECRET:unix_home_path]/...` -> `<local-cache>/...` or relative filename) and NEVER alter any numerical metric, SHA-256 of model/data, or statistical result! If `results/tests_*.log` contains host paths, re-generate `results/tests_*.log` cleanly by running `test_invariants.py` inside the clean `ship_work/kernels/studies/lfm3-1.7b-lut4-multiband-deconv/` directory so the logs are 100% live and clean.
  2. Update `README.md`:
     - Link directly to the LIVE HF release: `https://huggingface.co/ahrazzle/LFM3-1.7B-SphereMap-LUT4-Deconv` (commit `87ea768aacf97d71f730d6b39d2d16b2c88c787e`, `model.safetensors` SHA-256 `a2730da080b02fb0f8ac1743e003b2590612a2d5a5de9b6b42346d2f3d87f586`, `1,304,068,752` B, `0 B` delta).
     - Document the `trust_remote_code=False` requirement and note that upstream `config.json` keeps its original `auto_map` field so loading relies on native LFM3 support in current `transformers`.
     - Ensure zero broken relative links (`../gpu_strike16`, `../gpu_strike17`, `seal.log`, etc.); link to the sibling studies in `Moissanite-Labs/kernels` by proper repo-relative links or full GitHub URLs (`#79`, `#80`).
     - Ensure exact consistency of ALL numbers with `results/*.json` (Wiki 2K `-20.21%` `S` / `-21.79%` `S+R` 8/8; Wiki 16K `-21.90%` `S` / `-23.03%` `S+R` 32/32; GSM8K `-15.74%` `S` / `-15.70%` `S+R` 7/8; ARC-C `-15.49%` `S` / `-15.72%` `S+R` 8/8; pure norm `R` `-0.77%..-1.16%`; reflected null `N_scale` `0/24` short, `0/32` long, `+85%..+106%` worse KL; 2x2 ANOVA residual `0.0e+00`; NVML telemetry + `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer).
  3. Add `M1_MAX_CROSSVAL_DIRECTIVE.md` (matching `#79` and `#80`):
     - Concise, actionable cross-validation protocol for Apple Silicon M1 Max (Metal/MLX unified memory):
       - Reproducing the 153-tensor LUT4 dequantize + scale-only update (`0 B` storage delta, `0` extra FLOPs) on a hybrid shortconv (13 layers) + full/sliding GQA (11 layers) backbone.
       - Verifying whether the scale-only vs norm-only PPL split (`S` drives `66%–79%` of PPL drop on tied-head LFM3 vs `96.6%` norm-driven on Gemma-4) and `16K` context `-23.03%` KL reduction hold identically under FP16/BF16 Metal accumulation.
       - Measuring M1 Max unified-memory decode throughput (`tok/s`) and `powermetrics` energy at 2K and 16K context on `LFM3-1.7B-SphereMap-LUT4-Deconv` vs base LUT4.
       - Flagging the next open diagnostic from the factorial reflection ratio (`R = ΔKL(N_scale)/|ΔKL(S)| = 4.75–5.77 > 3`): hidden-covariance ridge (`G_X`) has ~30–41% metric misalignment relative to the logit-Fisher Hessian, motivating Fisher-weighted ridge and joint 16-centroid LUT codebook deconvolution as the next zero-FLOP follow-up.

### 2. Run ALL Verification Gates BEFORE Committing
- Run `test_invariants.py` in ALL 3 R4 modes with `PYTHONDONTWRITEBYTECODE=1` inside `studies/lfm3-1.7b-lut4-multiband-deconv/` (using `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if numpy/torch is needed, and check `0` bare `assert`s in tests/library paths and `0` `__pycache__`). Save the clean stdout to `results/tests_normal.log`, `results/tests_optimized.log`, `results/tests_warnings.log` (stripping any local host paths if present).
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `README.md` and `M1_MAX_CROSSVAL_DIRECTIVE.md` -> MUST be `0 failure(s), 0 warning(s)`.
- Run a comprehensive Python leak scanner across EVERY file in `studies/lfm3-1.7b-lut4-multiband-deconv/` (checking raw bytes AND recursively decoded JSON strings) for ALL banned patterns (`/home/`, `shahid`, `aletheia`, `expedition`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `Track S`, `KG-`, `gpu_strike`, `lpi239`, `Co-Authored-By`, model/CLI/vendor names, `*.safetensors|*.bin|*.pt|*.gguf|*.npz`). Must return **0 hits**!
- Regenerate `studies/lfm3-1.7b-lut4-multiband-deconv/SHA256SUMS` covering EVERY file in that study folder except `SHA256SUMS` itself, sorted deterministically, and verify `sha256sum -c SHA256SUMS` returns 100% OK with `0` extra/unlisted files.

### 3. Commit, Verify `git archive HEAD`, Push & Open PR
- Check `git status` and commit ONLY `studies/lfm3-1.7b-lut4-multiband-deconv/` with:
  - `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add LFM3-1.7B zero-FLOP multi-band LUT4 scale deconvolution study"`
  - Verify `git log -1` shows exact author and ZERO `Co-Authored-By`.
- Verify clean archive integrity: extract `git archive HEAD -- studies/lfm3-1.7b-lut4-multiband-deconv` to a temporary subdir inside `ship_work/_archive_check/`, run `sha256sum -c SHA256SUMS` inside it, and confirm 100% OK, then remove `ship_work/_archive_check/`.
- Push branch `study/lfm3-1.7b-lut4-multiband-deconv` to `origin`.
- Write PR body to `ship_work/pr_body.md`, pass `verify_apros_gate.py --dupes --strict ship_work/pr_body.md` (`0/0`), open the PR via `gh pr create --repo Moissanite-Labs/kernels --base main --head study/lfm3-1.7b-lut4-multiband-deconv --title "Add LFM3-1.7B zero-FLOP multi-band LUT4 scale deconvolution study" --body-file ship_work/pr_body.md`.
- Fetch the live PR body via `gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body > ship_work/live_pr_body.md` and run `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` (`0/0`).
- Wait for ALL CI checks to finish and confirm 100% SUCCESS via `gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels --watch` (if any check fails, diagnose and fix cleanly on the branch, re-seal `SHA256SUMS`, re-verify `git archive`, and re-confirm 100% CI SUCCESS).

### 4. Post 3-Architecture Completion Ping-Pong Comment on `Moissanite-Labs/kernels#52`
- Draft a sharp, concrete, Raz-voice comment in `ship_work/issue52_comment.md` announcing completion of the 3-architecture zero-FLOP scale deconvolution sweep (`Dory-2.0-4B` PR `#79`, `Gemma-4-E4B-IT` PR `#80`, and `LFM3-1.7B` PR `#<PR_NUM>`) with all 3 live HF links, the clean 5-arm 2x2 causal factorial result on `LFM3-1.7B` (highlighting why scale drives PPL on tied-head LFM3 vs norm on Gemma-4, `-23.03%` KL at 16K context 32/32, `0/56` null wins), and concrete M1 Max cross-validation asks pointing to `M1_MAX_CROSSVAL_DIRECTIVE.md`.
- Run `verify_apros_gate.py --dupes --strict ship_work/issue52_comment.md` -> MUST be `0/0`.
- Post to `Moissanite-Labs/kernels#52` via `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file ship_work/issue52_comment.md`.
- Fetch the live posted comment via `gh api` to `ship_work/live_issue52_comment.md` and run `verify_apros_gate.py --dupes --strict ship_work/live_issue52_comment.md` -> MUST be `0/0`.

### 5. Clean Up & Write Concise Receipt
- Completely delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/ship_work/`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/SHIP_LFM3_DECONV_KERNELS_PR_RECEIPT.md` (`<= 25 lines`) containing:
  - PR URL, branch, head commit SHA, author check (zero `Co-Authored-By`)
  - Exact `gh pr checks` count & status (100% SUCCESS)
  - Live `#52` comment URL
  - Live HF model URL & commit SHA (`87ea768aacf97d71f730d6b39d2d16b2c88c787e`)
  - `SHA256SUMS` counts (working tree & `git archive HEAD`)
  - R4 test counts across all 3 modes
  - Leak scan result (`0` hits, `0` weights)
  - `apros --dupes --strict` results (`0/0` on all prose files, live PR body, and live `#52` comment)
  - Confirmation that `ship_work/` is completely deleted.
