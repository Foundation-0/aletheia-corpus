# Track S200 (`EXP-Q100a`) — DCLM `L_ans` vs `L_MCF` Surrogate Calibration & `FO-NPG` Zero-Backprop ES SNR Probe

## Mission & Context
- Read `$HOME/Projects/expedition/scratch/PORTALS_P242_MATH_EVAL.md` (lines 55–125) and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- Build and run Track S200 in `$HOME/Projects/expedition/track-s200-fonpg-logprob/` to execute the `#1` Smith-EV (`4.80`) Wave-23 GPU unlock (`EXP-Q100a`) on the idle RTX 3080 (`8 GiB`) using cached `Qwen2.5-1.5B-Instruct` and `SiliQwen 2.0` (`.slqw v2` from `$HOME/Projects/expedition/track-s194-siliqwen-v2/` or `$HOME/hf-releases/SiliQwen-2.0/`).
- **HARD RULE:** ZERO Claude models/CLIs anywhere. ZERO edits to `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, or `track-s194-*`.

## Exact Falsifiable Experiment (`PREREG` Locked Before Live GPU)
1. **Part A — DCLM Fig. 5 / `anpaure/pretraining-index` Surrogate Calibration (`CS-04` Test):**
   - Construct a deterministic, self-contained, real multi-choice & answer-completion benchmark (`N >= 64` items across 4 families: arithmetic/GSM-style, symbolic logic, physics/math laws, and decoy-option format stress tests; split strictly `cal` vs `eval` with logged seeds).
   - Measure per-item **4 signals** on BOTH BF16 `Qwen2.5-1.5B-Instruct` AND quantized `SiliQwen 2.0` (using exact quantized `.slqw v2` dequant/forward, never substituting BF16 `embed`/`lm_head` silently):
     - `acc_01`: binary 0/1 MCF accuracy (`argmax` over option letters `A/B/C/D`),
     - `L_MCF`: log-probability on the single letter of the right answer (`log P(letter*)`),
     - `L_ans`: length-normalized & raw log-probability on the **entire correct answer string** (`log P(full_answer*)`),
     - `NLL_unif`: uniform token-level cross-entropy on the full prompt+answer continuation.
   - Also inject controlled **format-distractor / option-letter permutation & capitalization perturbations** to test whether `L_MCF` exhibits format-fragility / benchmaxing drift (`CS-04` substitution shadow) relative to `L_ans` and `NLL_unif` (compute exact Spearman/Pearson correlation, rank-AUC across perturbations, and quantization delta `Delta(SiliQwen2.0 - BF16)`).
2. **Part B — `anpaure/rl-no-backward#1` `FO-NPG` vs Vanilla Rademacher ES Step-0 SNR (`SiliTrain` Unlock):**
   - On a small frozen `Qwen2.5-1.5B-Instruct` backbone with rank-`8` LoRA adapters (attention `q_proj/v_proj` on last 4 layers to stay safely `< 5.5 GiB` VRAM), compute exact paired-seed (`K=16` antithetic perturbations, `3` seeds) **Step-0 gradient directional cosine against exact autograd backprop gradient** AND **signal-to-noise ratio (SNR)** comparing:
     - Vanilla zero-order ES with `acc_01` (binary reward),
     - Vanilla zero-order ES with `L_MCF` (single-letter logprob),
     - Vanilla zero-order ES with `L_ans` (full-answer logprob),
     - **First-Order Natural Policy Gradient / Fisher-preconditioned ZO (`FO-NPG` style variance-reduced reward normalization + diagonal/Kronecker empirical Fisher preconditioning, zero backprop on forward rollout)** with `L_ans` vs `L_MCF` vs `acc_01`,
     - Matched shuffled-label adversarial null (`null_shuffle`).
   - Run a short live 5-step zero-backprop update verification on the held-out `eval` split (strictly disjoint from `cal` update split!) verifying whether `FO-NPG + L_ans` improves held-out `L_ans` and `acc_01` without degrading `NLL_unif` vs vanilla ES and null.

## Mandatory Kill Gates & Engineering Contracts
- **KG-1 (Calibrated Surrogate Separation):** `L_ans` achieves strictly lower permutation-perturbation variance and higher quantization-fidelity rank correlation (`Delta_SiliQwen2`) than `L_MCF` (`p < 0.05` bootstrap/permutation over `eval`), OR honestly report `PARTIAL`/`FALSIFIED` if `L_MCF` ties/beats `L_ans`.
- **KG-2 (ES SNR Breakthrough):** `L_ans` / `FO-NPG` achieves `>= 2.0x` Step-0 cosine/SNR vs binary `acc_01` ES on exact paired seeds AND beats `null_shuffle` (`p < 0.01`), OR log honest `FALSIFIED` / `PARTIAL`.
- **KG-3 (Held-Out Generalization):** 5-step `FO-NPG + L_ans` strictly beats matched null on held-out `eval` without collapsing `NLL_unif` (`delta_NLL <= +0.05`).
- **KG-4 (Live Telemetry & Reproducibility):**
  - **1-Pass Live-GPU (`profiles/probe.md`):** Run `--torch-selftest` (CPU/mock, zero multi-GB load) and syntax/AST checks BEFORE touching GPU. Wrap EVERY live GPU run via:
    `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
  - Record live NVML power/energy (`post-__exit__` window only, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_c`).
  - Flush metrics + `STAGE1_VERDICT.json` BEFORE helper-scoped GPU teardown (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB` post-exit).
  - Include deterministic offline `--check` mode verifying `rederived == STAGE1_VERDICT.json` (`3x -I` bit-identical: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s on trust paths).
  - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` on all created files (zero `unix_home_path` leaks).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/track-s200-fonpg-logprob/run_s200_probe.py`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md` (with explicit `N0/N1/N2`, oracle class `sampled`/`anchor`, scope limits, and `M-Labs`/`Foundation-0` transfer tables).
- Keep worker context `< 300K` (bounded reads `<=120L`).
- Finish by posting a `<= 12`-line `@coordinator [done]` summary (verdict, key numbers for Parts A & B, NVML, SHA-256s, `3x -I` & `audit-check` status) AND calling `swarm_wait` in the same final turn!
