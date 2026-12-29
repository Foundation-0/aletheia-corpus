# GPU_STRIKE16: Separating Sample Size vs Domain Mix (`16K-Prose` vs `16K-75/25`) & Zero-FLOP Release Staging of `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`

You are executing on a real NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM, `SM_86`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
**STRICT WORKSPACE & HYGIENE RULES:**
- Write ALL code, logs, diagnostics, and reports under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/` (`deliverable/` for clean self-contained reproduction scripts + results + `README.md` + `SHA256SUMS`).
- **`WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** NEVER save `.safetensors`, `.bin`, `.pt`, or `.pth` checkpoints inside `expedition/`.
- **STAGING ON `PROMOTE` (`SOP-13`):** If (and ONLY if) ALL promotion kill gates `K-1..K-4` PASS, stage the complete folded release checkpoint under `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` containing:
  - Identical safetensors shards/tensor names/shapes/dtypes as `Dory-2.0-4B-SphereMap-v4-LUT4` (ONLY updated `scales_f16` and, if selected, `model.norm.weight`; `0` extra weight bytes!),
  - Tokenizer, config, modeling/runtime files, and upstream `LICENSE` / `NOTICE_UPSTREAM_LICENSE.txt` copied cleanly from the local `Dory-2.0-4B-SphereMap-v4-LUT4` snapshot,
  - A clean Hugging Face `README.md` model card (with valid YAML frontmatter, real NVML power/energy metrics + methodology disclaimer, exact 3-split + BF16 teacher scorecard, ZERO internal IDs like `Track S*`/`LPI-*`/`SOP-*`/`EXP-*`/`GPU_STRIKE*`/`PLAY*`/`OPUS`/`ASTRA`/`CLAUDE`/`CODEX`, ZERO em dashes, passing `verify_apros_gate.py --dupes --strict` with `0` failures and `0` warnings!),
  - `SHA256SUMS` (`LC_ALL=C` sorted, self-excluded, verified `sha256sum -c SHA256SUMS` 100% OK),
  - AND verify **exact bit-for-bit reload invariance (`max_logit_diff == 0.0`)** across ALL 3 test splits when loading directly from `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`!
- **ALWAYS wrap every GPU run** via:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --wait-seconds 600 --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
- Confirm clean GPU teardown at exit (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`). Original cached checkpoints MUST remain byte-identical (pre/post SHA-256 verified).

## Scientific Origin (`SOP-25` Synthesis of Strikes 14 & 15)
- **Strike 14 (`2K` 100% WikiText-2):** WikiText-2 KL `-34.95%` (`0.03379`, PPL `20.918 < 21.016`), GSM8K KL `-16.66%` (`0.03286`), ARC KL `-14.71%` (`0.02714`), greedy 16-tok exact match `4/8 (101/128)` GSM8K & `5/8 (83/128)` ARC.
- **Strike 15 (`16K` = 50% WikiText-2 + 50% Coding):**
  - Proved **H1** conclusively: `BF16 teacher` itself has higher PPL and lower entropy on BOTH OOD sets (`GSM8K BF16 PPL = 5.2102 > A = 5.1309`; `ARC BF16 PPL = 9.3638 > A = 9.3441`; `WikiText-2 BF16 PPL = 20.5191 < A = 21.0163`).
  - Crushed OOD KL to **`-27.99%` GSM8K (`0.02839`, Top-1 `94.43%`, `+1.07 pp`)** and **`-18.95%` ARC (`0.02579`, Top-1 `92.92%`, `+1.27 pp`)**, with `Arm 3` (`+ norm fold`) achieving `24/24` window wins, `GSM8K PPL 5.0934`, `ARC PPL 9.2460`!
  - **ONLY failure in Strike 15:** 50% raw coding tokens pulled WikiText-2 (prose) away (`WikiText-2 KL -26.50% < 30%`, `PPL 21.080 > 21.016`), AND `T = 2K -> 16K` changed sample size and domain mix simultaneously.

## Exact 2×2 Causal Factorial & Release Candidate Selection (Zero Leakage)
Reuse Strike 15's exact verified loader, bit-faithful FP16-folded full multi-band group solver (`Arm 1` style — NOT the restricted `Arm 2` down-penalty that hurt greedy GSM8K `94/128 -> 77/128`!), exact 3 evaluation splits (`WikiText-2 test`, `GSM8K test`, `ARC-Challenge test`, identical SHA-256 token hashes), and exact `0` 8-token / 64-char overlap assertions against all 3 test splits.

Run these clean arms (all 0 extra bytes, 0 extra FLOPs, bit-exact FP16 `scales_f16`):
1. **Baseline A (Original):** Exact Strike 14/15 reproduction (`0.05195 / 0.03943 / 0.03182` KL).
2. **Arm P (`16K-Prose` — 64 spaced WikiText-2 train windows, 0% code):** Pure sample-size control (`2K -> 16K` holding domain = 100% prose constant!). Cleanly isolates sample-size scaling vs domain diversity!
3. **Arm M (`16K-75/25` — 48 spaced WikiText-2 train + 16 coding windows, 75% prose / 25% code, ZERO GSM8K/ARC exposure!):** Balanced prose + structured-syntax mixture!
4. **Arm P+N (`16K-Prose` + Zero-FLOP Final `model.norm.weight` Fold)** and **Arm M+N (`16K-75/25` + Zero-FLOP Final `model.norm.weight` Fold):**
   - Fit a regularized scalar + diagonal gain on `model.norm.weight` strictly on held-out calibration folds (minimizing calibration forward KL + small NLL balance — **NO test-set peeking!**).
   - Also record pure 1-scalar `norm.weight *= s` diagnostics for transparency.
5. **Pre-Registered Selection Rule (ZERO test-set cherry-picking!):**
   - Select the release candidate strictly from `{Arm P, Arm M, Arm P+N, Arm M+N}` by evaluating **calibration-only** held-out macro-fold forward KL (with a clean pre-registered rule: compare `P` vs `M` on **both** calibration prose folds AND calibration code folds — specifically the `75/25` candidate `M` / `M+N` is the pre-registered primary release candidate unless `P` / `P+N` strictly dominates on balanced calibration CV; document the exact selection rule before looking at test numbers!).
6. **Arm Null (Matched Permuted-Group Null):** Permute the selected candidate's per-group updates $\delta g_{c,b}$ within each layer (seed `16005`, verifying exact sorted multiset equality before FP16 rounding). MUST degrade KL vs Baseline A on ALL 3 splits!
7. **Greedy 16-Token Continuation Match vs BF16 Teacher** across all 8 GSM8K and 8 ARC prompts + **4-Pass Layer-38 RMSE** across all 3 test splits!

## Preregistered Promotion Kill Gates (ALL 4 MUST PASS for `PROMOTE` & `[REDACTED_SECRET:unix_home_path]/hf-releases/` Staging)
- **K-1 (Decisive 3-Split Fidelity & Calibration Win):** Selected zero-FLOP candidate achieves:
  - **`>= 30.0%` ID KL drop on WikiText-2** (`<= 0.036365`),
  - **`>= 20.0%` OOD KL drop on GSM8K** (`<= 0.031545`),
  - **`>= 15.0%` OOD KL drop on ARC-Challenge** (`<= 0.027049`),
  - Improves forward KL on **`24/24` held-out windows** (`8/8` on every split!),
  - Strictly higher Top-1 agreement with BF16 teacher than Baseline A on **ALL 3 splits**,
  - **WikiText-2 PPL strictly better than Baseline A (`< 21.016333`)** (moving monotonically toward `BF16 20.5191`), AND on GSM8K/ARC (where `BF16 PPL > A`), **either** strictly better raw PPL than Baseline A (`GSM8K < 5.130874`, `ARC < 9.344136`) **or** strictly closer to `BF16 PPL` (`|PPL - PPL_BF16| < |PPL_A - PPL_BF16|`) with `PPL <= PPL_A + 0.015`,
  - Matched Permuted-Group Null is strictly worse than Baseline A on KL across ALL 3 splits.
- **K-2 (Clean Causal Separation):** Cleanly separates `2K -> 16K-Prose` (sample size) from `16K-Prose -> 16K-75/25 -> 16K-50/50` (code ratio) with verified `0` 8-token / 64-char overlap against all 3 test splits.
- **K-3 (True Zero-Overhead & Bit-Exact Disk Reload):** **0 extra bytes**, **<= 1.0% median paired decode speed delta** (4 alternating pairs, 8 warmup + 64 timed tokens, CUDA events + real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), AND **exact bit-for-bit reload invariance (`max_logit_diff == 0.0`!)** across ALL 3 splits when loading the staged disk checkpoint from `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/`!
- **K-4 (Verification & Prose Hygiene):** Unit tests pass in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s). `deliverable/README.md`, report, AND staged HF `README.md` (if `PROMOTE`) pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` (`0` fails, `0` warns) with zero internal IDs. `deliverable/SHA256SUMS` (and staged HF `SHA256SUMS` if `PROMOTE`) 100% OK. `WEIGHTS=0` in `expedition/`.

## Required Outputs
1. Clean self-contained code + results + `README.md` + `SHA256SUMS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/deliverable/`.
2. If `PROMOTE`: complete staged HF release in `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` (`SHA256SUMS` 100% OK, `apros 0/0`, disk-reloaded `max_logit_diff == 0.0`).
3. Concise verdict report (`<= 65` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md` with Verdict (`PROMOTE` or `NO_RELEASE`), 2×2 factorial scorecard (`A`, `2K`, `16K-Prose`, `16K-75/25`, `+NormFold`, `16K-50/50 ref`, `Null`), greedy match table, Layer-38 4-pass RMSE, paired CUDA-event speed + NVML energy table, kill-gate table (`K-1..K-4`), and staged HF directory details (if `PROMOTE`).
