# GPU_STRIKE12: SOP-25 Expectation-Mismatch Inversion of LPI-411 on Real RTX 3080 Silicon

You are executing **`GPU_STRIKE12`**, the preregistered, real-silicon **`SOP-25` Expectation-Mismatch Inversion** of `GPU_STRIKE11` on our single NVIDIA RTX 3080 Laptop GPU (`SM_86`, 8 GiB VRAM).

- Working / deliverable directory: `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable`
- Final receipt (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/GPU_STRIKE12_RECEIPT.md`
- Reference packages (READ-ONLY — do NOT modify!):
  - `GPU_STRIKE10` (`SphereMap v4-Turbo` + proven `100%`-hard multi-hop pointer benchmark): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable`
  - `GPU_STRIKE11` (prior single-layer / symmetric-KV / undertrained-pointer run): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike11_observer_medium_deconvolution/deliverable`

## Strict Hardware, Telemetry & Hygiene Discipline (NON-NEGOTIABLE)
1. **Strictly Offline & Guarded:** Run EVERY GPU stage serially through:
   `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <cmd>`
   Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/CUDA/HF runs.
2. **VRAM & Cleanup:** Keep peak board VRAM strictly `<= 5.8 GiB` (unload BF16 teacher completely before loading quantized model!). Verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi` board usage `< 50 MiB` (`0%` util) after EVERY stage and at final exit.
3. **Real 100 Hz NVML Telemetry:** Record real 100 Hz NVML board telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, sample count, `min_hz`, `max_hz`, `max_gap_ms`) for EVERY timed window AND timed warmup! **Fix the `GPU_STRIKE11` startup-gap flaw:** start the NVML sampler thread cleanly AFTER CUDA/model setup completes (or record clean dedicated steady-state timed-window traces with `min_hz >= 99 Hz` and `max_gap_ms <= 50 ms`) and include the exact disclaimer in `README.md`, `RESULTS.md`, AND every `*.nvml.json`:
   `"Uncontrolled laptop GPU board-only telemetry (excluding CPU, RAM, and display); power and energy readings depend on thermal state, ambient temperature, fan curve, and dynamic power limits."`
4. **No Conditional CUDA Graph Nodes:** Never use `cuGraphInstantiateWithFlags` conditional graph nodes (use static two-graph capture as in `GPU_STRIKE10`).
5. **Packaging & Hygiene:** Zero model weights (`.safetensors`/`.pt`/`.bin`/`.pth`/`.gguf`) inside `deliverable/` (`WEIGHTS = 0`), zero ELF/`.so`/`.o`/`.log`/`__pycache__`/`.pyc`, total `deliverable/` `<= 10 MiB`. All `.cu` files must compile cleanly under `nvcc -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion` with ZERO warnings. All `.py` files must have 0 bare `assert`s, 0 shadowed nested loop variables, and a deterministic CPU-only `reproduce_cpu.sh` verifier passing identically across `-I -B`, `-I -O -B`, and `-I -B -W error` with empty stderr. `README.md` and `RESULTS.md` MUST pass `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` (`0` errors, `0` warnings) with zero em dashes, zero internal IDs (`GPU_STRIKE12`, `LPI-411`, `SOP-*`, `Track S*`, etc.), zero host paths (`/home/`, `/Users/`), zero model/vendor/CLI names (checkpoint names `Dory-2.0-4B` and `Qwen2.5-0.5B` are factual experimental subjects and allowed). Seal `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` exits `0`. Do NOT commit, push, or open any PR.

---

## Preregistered Three-Experiment Plan (Strict `SOP-25` Inversion of `GPU_STRIKE11`)

### Experiment 1: Full-Stack 52-Layer Pre-`lm_head` Fisher/KL Observer Lens on `Dory-2.0-4B` `SphereMap v4-Turbo`
**Why `GPU_STRIKE11` failed Exp 1:** Repairing only 1 of 52 layers (`layers.51.mixer.down_proj`) cut that layer's local MSE by **38.6%** (`0.2623 -> 0.1610`), proving strong low-rank quantization error structure, yet hit a single-layer ceiling (`-0.81%` KL) and suffered Euclidean-MSE vs cross-entropy mismatch (`raw PPL 20.542 -> 20.608`).

**Inversion:** Attack **ALL 52 layers' accumulated quantization distortion simultaneously** in ONE single observer lens right after the final RMSNorm (immediately before `lm_head`): $\hat{h} = h + b + U V^\top h$ (costing only $2 r d$ FLOPs per token — `< 0.5%` of a single forward pass!).
- **Strict Split Discipline (ZERO Leakage!):**
  - `cal_split`: calibration tokens (e.g., `2,048`–`4,096` tokens from offline local dataset/corpus used in `GPU_STRIKE10`/`GPU_STRIKE11`).
  - `eval_in`: strictly disjoint in-domain held-out tokens (`>= 2,048` tokens, matching `GPU_STRIKE10`/`GPU_STRIKE11` eval protocol).
  - `eval_ood`: strictly disjoint out-of-domain held-out tokens (`>= 2,048` tokens from a different domain/genre in the offline local corpus, e.g., code/technical/math vs prose/wiki — document exact local source!).
- **Stage 1A (Spectral Diagnosis of Full-Stack Error $\Delta h_{\text{final}} = h_{\text{final}}^{\text{BF16}} - h_{\text{final}}^{\text{v4}}$):**
  - Measure and report the exact singular-value spectrum / cumulative explained variance of $\Delta h_{\text{final}}$ at ranks `1, 4, 8, 16, 32, 64, 128` AND effective rank (`exp(entropy)`), plus dark-frame bias fraction $\|\mathbb{E}[\Delta h]\|^2 / \mathbb{E}[\|\Delta h\|^2]$.
- **Stage 1B (Paired Arms — ALL fitted strictly on `cal_split`, evaluated on BOTH `eval_in` AND `eval_ood`, AND timed on real batch-1 `SphereMap v4-Turbo` decode with 100 Hz NVML!):**
  1. `raw_v4_turbo` (unmodified `SphereMap v4-Turbo` baseline),
  2. `dark_only` ($\hat{h} = h + b_{\text{cal}}$, zero matrix cost),
  3. `diag_affine` ($\hat{h} = \gamma \odot h + b$, zero extra matmul — foldable into final RMSNorm!),
  4. `costar_mse_r16` and `costar_mse_r32` (ridge-regularized Euclidean MSE low-rank repair of $h_{\text{final}}^{\text{BF16}} - h_{\text{final}}^{\text{v4}}$),
  5. **`costar_kl_r16` and `costar_kl_r32`** (direct logit-KL + L2-regularized observer lens: optimize $(b, U, V)$ via Adam/L-BFGS on `cal_split` minimizing $D_{\mathrm{KL}}(p_{\text{BF16}} \| \text{softmax}(W_{\text{lm}} \hat{h})) + \lambda (\|U\|_F^2 + \|V\|_F^2)$ using ONLY the frozen BF16 teacher logits + `v4` hidden states on `cal_split` — fast, fits in seconds on GPU without touching the 52 layers!),
  6. **Strict Matched Nulls (matched rank & Frobenius norm to best `costar_kl`):** `orth_null` (random orthogonal subspace of same rank & norm), `scramble_null` (channel-permuted U/V), `shuffle_null` (fitted on token-shuffled `(h_v4, logits_bf16)` pairs).
- **Preregistered PASS Gate (ALL required simultaneously):**
  1. Best `costar_kl` strictly reduces `KL` vs `raw_v4_turbo` by **`>= 5.0%` relative** on BOTH `eval_in` AND `eval_ood`,
  2. Strictly improves BOTH `raw PPL` AND `fitted PPL` vs `raw_v4_turbo` on BOTH `eval_in` AND `eval_ood` (fixing `GPU_STRIKE11`'s `ΔLabel` regression!),
  3. Top-1 agreement vs BF16 teacher does not regress (`>= raw_v4_turbo - 0.05 pp`, ideally strictly higher!),
  4. Strictly beats ALL 3 matched nulls (`orth_null`, `scramble_null`, `shuffle_null`) on BOTH `KL` and `raw PPL` on BOTH splits,
  5. Real RTX 3080 batch-1 `v4-Turbo` decode overhead is **`<= 1.5%`** latency (with 100 Hz NVML `tok/s` and `tok/J` logged!).
  - *Honest Fail Discipline:* If ANY gate fails (e.g., if full-stack $\Delta h_{\text{final}}$ is genuinely high-rank or fails `eval_ood`), report `FAIL` honestly with the exact spectral rank & `ΔKL / ΔLabel / ΔNLL` decomposition!

### Experiment 2: Theorem-C Controlled KV-Cache Bifurcation on `Qwen2.5-0.5B` (Zero-Mean Symmetric vs Systematic-Bias Asymmetric/Clipped KV)
**Why `GPU_STRIKE11` failed Exp 2:** Per-token symmetric 4-bit KV-Value rounding had tiny error (`KL = 0.00050`) and zero cross-position bias (`transfer = 1.0036`), confirming Theorem C's white-noise obstruction.

**Inversion:** Map BOTH sides of the Theorem-C phase boundary on real `Qwen2.5-0.5B` last-layer KV cache (disjoint prefix pilot `32` tokens -> `160` unseen suffix tokens):
- **Regime A (Zero-Mean Control — Per-Token Symmetric 4-bit Values):** Re-verify honest white-noise boundary (`transfer ~ 1.00`, pilot should NOT beat raw).
- **Regime B (Systematic-Distortion Regime — Per-Channel Static-Scale 3-bit / 4-bit Asymmetric & Outlier-Clipped KV Values & Keys, realistic hardware KV compression where systematic channel shift + clipping bias occur!):**
  - Compare `raw`, `static_dark`, `prefix_pilot` (online rank-4/affine adaptive-optics calibration fitted strictly on disjoint prefix tokens `0..31` and applied to unseen suffix positions `32..191`), `iso_shrink`, and matched nulls (`orth`, `scramble`, `shuffle`) on BOTH `KL`, `raw PPL`, `fitted PPL`, and `transfer MSE ratio` (per head and overall).
- **Preregistered PASS Gate:**
  - Regime A confirms `transfer >= 0.98` (honest negative boundary), AND
  - In Regime B, `prefix_pilot` achieves **`transfer <= 0.85` overall AND `<= 0.90` on both heads**, AND strictly beats `raw` AND ALL matched nulls (`orth`, `scramble`, `shuffle`) on BOTH `KL` (`>= 15%` reduction) AND `raw PPL`, with real RTX 3080 latency overhead `<= 3.0%`!

### Experiment 3: Delayed-Arrival Conditional Innovation Stopping on `GPU_STRIKE10`'s Proven `100%`-Hard Pointer Architecture
**Why `GPU_STRIKE11` failed Exp 3:** `strike11.py` did not reproduce `GPU_STRIKE10`'s `100%`-hard model (`B` hard accuracy was `2.7–3.5%` instead of `100.0%`, failing the premise gate `-need` on all 3 seeds!).

**Inversion:** Reuse the EXACT proven `GPU_STRIKE10` model architecture & training recipe (`$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src/`) across 3 seeds (`11, 22, 33`), verifying the premise gate FIRST (`B` fixed 4-pass hard accuracy `>= 95%`, `A` fixed 2-pass hard accuracy `<= 15%` on all 3 seeds!).
- Evaluate on BOTH:
  - **Split S1 (`Standard Depth-Essential Pointer`):** Same hard/easy mixture as `GPU_STRIKE10`.
  - **Split S2 (`Deceptive Flat-Prefix / Delayed-Hop Stress Split`):** Hard 4-hop sequences constructed (or selected by clean task structure: e.g., self-loop / identity-hop at steps 1–2 before a non-trivial jump at steps 3–4, OR holding identical step-2 hidden state delta $\|\Delta h_2\|$ small on hard examples — verify the exact task construction has zero label leakage and `B` achieves `>= 95%` while `A` achieves `<= 15%`!).
- Compare arms (threshold/calibrator fitted strictly on disjoint validation split, timed with static two-graph CUDA capture + 100 Hz NVML on RTX 3080!):
  1. `A` (fixed 2-pass), `B` (fixed 4-pass),
  2. `small_delta` (naive exit when $\|\Delta h_2\|_2 \le \tau$ — the exact rule Opus 5.6 `[M5.7]` warned against!),
  3. `raw_margin` (`GPU_STRIKE10` logit-margin exit),
  4. **`innovation_risk`** (lightweight calibrated posterior risk predictor over `[margin_2, entropy_2, \|\Delta h_2\|, \|h_2\|, cos(h_1, h_2)]` — or exact ridge/logistic head predicting $P(\text{arg}\max p_2 \neq \text{arg}\max p_4)$ / expected $\text{KL}(p_4 \| p_2)$ on disjoint calibration trajectories!),
  5. **Matched Nulls:** `perm` (permuted features), `scramble` (random linear combination), `iso` (isotropic norm-only exit).
- **Preregistered PASS Gate (ALL 3 seeds `11, 22, 33`):**
  1. Premise gate passes on all 3 seeds (`B` hard `>= 95%`, `A` hard `<= 15%`),
  2. On Split S2 (delayed-hop stress), `small_delta` suffers measurable hard-accuracy collapse (proving `[M5.7]`'s obstruction empirically!) while `innovation_risk` maintains **`>= 99.0%` hard accuracy** (matching `B` within `<= 1.0 pp`) AND beats `small_delta`, `perm`, `scramble`, `iso`,
  3. Real static two-graph RTX 3080 batch-1 speedup of `innovation_risk` is **`>= 1.25×`** over fixed 4-pass `B` (with `>= 1.20×` `tok/J`) AND matches or improves upon `raw_margin`'s accuracy-speed Pareto point!

## Final Deliverable & Receipt
- Package everything cleanly inside `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable/` (`README.md`, `RESULTS.md`, `reproduce_cpu.sh`, `src/`, `results/`, `SHA256SUMS`), run all 3 Python replay modes, strict `nvcc` check, `verify_apros_gate.py --dupes --strict` (`0/0`), `sha256sum -c SHA256SUMS`, and confirm final `nvidia-smi` is `< 50 MiB / 0%`.
- Write concise, exact `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/GPU_STRIKE12_RECEIPT.md` (`<= 110` lines) with exact tables, PASS/FAIL verdicts, spectral rank findings, NVML stats, and manifest SHA-256.
