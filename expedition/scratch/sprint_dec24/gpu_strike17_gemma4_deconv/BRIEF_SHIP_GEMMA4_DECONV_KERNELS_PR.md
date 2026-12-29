# Brief: Ship Scrubbed Gemma-4-E4B-IT Zero-FLOP Multi-Band Scale Deconvolution Study PR to `Moissanite-Labs/kernels` + Post `orda-aska` M1 Max Ping-Pong Update on `#52`

## Role & Rules
You are an independent engineering shipping agent. You have full read/write/git/`gh` access (standing PI approval for `Moissanite-Labs/kernels` PRs and `#52` issue comments).
- **Author identity:** `git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`. ZERO `Co-Authored-By` lines.
- **Task-local clone ONLY (NEVER `/tmp`):** Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/ship_work/kernels` using fast sparse clone:
  ```bash
  git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Moissanite-Labs/kernels.git ship_work/kernels
  cd ship_work/kernels && git sparse-checkout set studies/dory-v4-lut4-multiband-deconv
  ```
- **Match sibling style:** Inspect `studies/dory-v4-lut4-multiband-deconv/` (from PR #79) to match repo conventions, layout, `tests/`, `SHA256SUMS`, and `M1_MAX_CROSSVAL_DIRECTIVE.md`.
- **Mandatory Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, the PR body, or the `#52` comment. Run:
  ```bash
  python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>
  ```
  Every public markdown file, PR body, and issue comment MUST pass with `0 failure(s), 0 warning(s)` (zero em dashes, British spelling where natural, direct causal Raz prose, zero stock intros).
- **Zero Leaks / Zero Internal IDs / Zero Weights:**
  - `WEIGHTS=0`: ZERO `.safetensors`, `.bin`, `.pt`, `.gguf`, `.npz` files in the PR.
  - ZERO `[REDACTED_SECRET:unix_home_path]` or local host paths, ZERO `aletheia` references, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`, `K-1`, `K-2`, `K-3`, `AUDIT-*`, `GPU_STRIKE*`, `astra`, `opus`, `glm`, `hy4`, `codex`, `claude`).
  - Note specifically from the prior blinded audit: in the raw deliverable `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/deliverable/`, host paths appeared in `results/stage_gpu.log` and `seal_stage.sh`, internal labels `K-1/K-2/K-3` appeared in `audit.py`/`results/audit.json`, and internal guard references appeared in `guard.sh`/`run.sh`/`check_stage.sh`/`seal_stage.sh`. Scrub EVERY ONE of those cleanly (omit raw machine logs like `stage_gpu.log` and internal wrapper scripts like `guard.sh`/`seal_stage.sh` or replace with clean portable `README.md` / CLI flags; rename any `K-1..K-3` check IDs cleanly to descriptive names like `check_scale_invariants` / `check_null_separation` / `check_reload_parity` when copying into the public study, keeping raw measured numbers 100% verbatim and exact!).

## Exact Verified Facts & Source Material
- **Live Hugging Face Model:** `https://huggingface.co/ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv`
  - Live commit SHA: `44f52a548eaf42f6cafc48e3b700ee4a73167572`
  - Base quantized checkpoint: `ahrazzle/Gemma-4-E4B-IT-SphereMap-v3` (pure softmax attention + Per-Layer-Embedding + 18 KV-sharing layers `24..41`, `42` layers total)
  - `model.safetensors`: `6,476,741,268` bytes (`0 B` delta vs base), LFS SHA-256 `d75626c5969cf45b8afa651f3ff5b3ea644ee54411105b592ffa25e8548a6596`, byte-identical 1,011-tensor header; ONLY `95` LUT4 `*.scales_f16` + `248` W8 `*.scales_f16` (`343` projections total) and `model.norm.weight` modified (`0` extra inference FLOPs, `0 B` extra weight bytes).
- **Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/deliverable/`
- **Why-Peel source (for causal norm-vs-scale honesty in `README.md`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/SOP27_WHY_PEEL_GPU_STRIKE17.md`
- **Verified Numbers (Arm `B3`, selected strictly on held-out calibration validation windows 56-63 before test scoring):**
  - WikiText-2 2K (`8x256`): KL `0.064618 -> 0.050713` (`-21.52%`, `8/8` wins), PPL `95.209 -> 83.946`
  - WikiText-2 16K (`32x512`): KL `0.063268 -> 0.050229` (`-20.61%`, `32/32` wins), PPL `77.918 -> 69.251`, Top-1 `90.09% -> 91.21%`
  - GSM8K OOD (`8x256`): KL `0.031185 -> 0.025491` (`-18.26%`, `7/8` wins), PPL `12.635 -> 11.986`, Top-1 `95.70% -> 95.85%`
  - ARC-Challenge OOD (`8x256`): KL `0.047965 -> 0.040634` (`-15.28%`, `8/8` wins), PPL `25.109 -> 23.381`, Top-1 `91.06% -> 91.89%`
  - Matched Null `N` (random sign-flipped scale perturbation at identical norm `norm_B3`): `0/24` wins (KL worsens `+65%` to `+83%`, confirming `100%` of the KL recovery comes from directional group-ridge scale deconvolution while `96.6%` of the WikiText-2 PPL reduction comes from `model.norm.weight` readout rescaling - report this causal split candidly!).
  - Shared-Input Penalty Pooling (`B1` vs `B2`): pooling 4-fold CV SSE across projections sharing one input (`q/k/v`, `gate/up`) reduces ridge hyperparameter count from `343` to `253` (`-26.2%`), cuts CV SSE by `-72,155`, and beats per-projection `B2` on validation KL and 3/4 test splits.
  - Cold Reload & Decode Parity (RTX 4060 Laptop 8 GB, NVML): `max_abs_logit_diff = 0.0` (`176/176` block hashes exact), decode `40.57` vs `40.66 tok/s` (`99.85%`), peak `4073.19 MiB`, `64.49 W`, `1.590 J/tok`, `0.629 tok/J`, `0.0565 Wh` (includes laptop idle/display baseline).

## Required Deliverables
1. **Branch & PR in `Moissanite-Labs/kernels`:**
   - Branch name: `study/gemma4-e4b-lut4-multiband-deconv`
   - Directory: `studies/gemma4-e4b-lut4-multiband-deconv/` containing:
     - Clean, scrubbed study code (`common.py`, `corpus.py`, `engine.py`, `freeze.py`, `ridge.py`, `cascade.py`, `readout.py`, `evaluate.py`, `decode.py`, `package_cpu.py`, `package_gpu.py`, `launch.py`, clean scrubbed `audit.py`)
     - Clean `protocol.md`, `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md` (explicitly guiding `orda-aska` on M1 Max Apple Silicon to cross-validate BOTH `ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` AND `ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv` in Metal/MLX, verify `0 B` tensor-header parity, decode tok/s + energy on M1 Max, and optionally run a causal `scale-only` vs `norm-only` split on Apple Silicon)
     - Clean scrubbed `results/` JSON files (`evaluate_*.json`, `decode_*.json`, `cascade_*.json`, `B1_ridge.json`, `B2_ridge.json`, clean scrubbed `audit.json` — omit `stage_gpu.log` and `apros.log`)
     - `tests/test_gemma4_deconv_invariants.py`: pure-Python (`unittest`, ZERO bare `assert`, ZERO GPU needed) tests verifying exact JSON metrics, matched-null separation, shared-input vs per-projection ridge DoF (`253` vs `343`), causal norm-vs-scale consistency, and zero path/internal-ID leaks across the study directory. Run in ALL 3 R4 modes:
       - `python3 -I -B -m unittest discover -s studies/gemma4-e4b-lut4-multiband-deconv/tests -v`
       - `python3 -I -O -B -m unittest discover -s studies/gemma4-e4b-lut4-multiband-deconv/tests -v`
       - `python3 -I -B -W error -m unittest discover -s studies/gemma4-e4b-lut4-multiband-deconv/tests -v`
     - `SHA256SUMS` covering every file in `studies/gemma4-e4b-lut4-multiband-deconv/` (excluding `SHA256SUMS` itself), verified with `sha256sum -c SHA256SUMS` BOTH in working tree AND after `git archive HEAD studies/gemma4-e4b-lut4-multiband-deconv/`!
   - Full leak grep check across `studies/gemma4-e4b-lut4-multiband-deconv/` returning `0` hits for: `[REDACTED_SECRET:unix_home_path]`, `aletheia`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `GPU_STRIKE`, `K-1`, `K-2`, `K-3`, `Co-Authored-By`, `astra`, `opus`, `glm-5`, `hy4`.
   - `apros --dupes --strict` PASS `0/0` on `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, `protocol.md`, PR body, AND `#52` comment.
   - Push branch and open PR via `gh pr create`. Wait briefly (`<= 90s`) and record PR URL, head SHA, and initial CI status (`gh pr checks`).
2. **Post Ping-Pong Update on `Moissanite-Labs/kernels#52`:**
   - First inspect the latest comment on `Moissanite-Labs/kernels#52` (`gh issue view 52 --repo Moissanite-Labs/kernels --comments | tail -n 30`) so the new update flows naturally from our Dory comment (`#issuecomment-8165425605`).
   - Post a concise, substantive `apros 0/0` comment notifying `orda-aska` that the second architecture family — `ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv` (`44f52a54`) — is now live on HF alongside the new companion PR in `Moissanite-Labs/kernels`, summarizing the verified `-15.3%` to `-21.5%` OOD/ID KL drop at `0 B` / `0` FLOPs, candidly flagging the causal scale-vs-norm finding (`100%` of KL recovery from group-ridge scales, `96.6%` of WikiText-2 PPL drop from `model.norm.weight`), and giving concrete M1 Max Metal/MLX cross-validation tasks.
3. **Clean up & Write Receipt:**
   - Remove `ship_work/` cleanly after verifying remote PR commit + live PR body `apros 0/0` + live `#52` comment `apros 0/0`.
   - Write compact receipt (<= 35 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/SHIP_GEMMA4_DECONV_KERNELS_PR_RECEIPT.md` with PR URL, commit SHA, CI check state, `#52` comment URL, `SHA256SUMS` count (staged & `git archive`), R4 test pass count, leak grep `0`, and `apros 0/0` checks.
