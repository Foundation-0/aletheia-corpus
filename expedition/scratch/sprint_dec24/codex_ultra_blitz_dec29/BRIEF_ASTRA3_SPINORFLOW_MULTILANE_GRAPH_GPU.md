# ASTRA-3 (INVERT-OP v1 `[PROXY-DECOUPLE]` — Strictly Non-Claude H4-Clean): Typed Multi-Lane SpinorFlow + Drift-Free Bare-Zeeman/KV + Deterministic Graph Coprocessor (Local RTX 4060 GPU)

## Strategic Objective (PI Directives #41-#44, #52, #53, #56, #80)
Decouple **probabilistic dynamical inference** from **exact factual memory** and **deterministic structured/graph computation**, building a real, benchmarked, ablated GPU prototype that braids our verified breakthroughs:
1. **SpinorFlow Guided Capacity Expansion & Drift-Free Bare-Zeeman Lane (PI #52):**
   - Separate the compact dynamical core from a drift-free bare-Zeeman / salient external memory lane (`W_mem` + clause salience + differential-LR birth schedule curing Trap 5 Late-Cosine Birth Tax & scaling `wd_q ∝ D / 480` curing width overfitting!).
2. **Deterministic Graph Coprocessor Lane (`Foundation-0/math0#488` `C17` + `META-04`):**
   - Attach an explicit deterministic graph-rewriting / message-passing / algebraic-state coprocessor lane (solving structured tasks like multi-hop graph reachability, non-Abelian group composition `S_4 x Z_2`, exact arithmetic/copying/event-ordering that degrade probabilistic transformers!) with a learned/calibrated routing gate that preserves zero-shock isometric attachment (`|ΔL_0| < 1e-5` at init).
   - Reference on disk: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c17_avian_sync_graph_coprocessor/` and `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/NEON_CONVERGENCE_WEAVE_MASTER.md`.
3. **Signal-Deconvolution / Medium-Noise Inversion (PI #56) + SphereMap / Residual-Calibration:**
   - Test whether explicit medium-noise inversion / whitening between lanes strictly improves OOD/contradiction AUROC and long-horizon length generalization (`L_train -> 4x..8x L_test`) without bloating core parameters.

## Strict K-06 Host & GPU Rules (CRITICAL!)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3` for PyTorch!).
- **NEVER run GPU training while competing heavy/Lean jobs starve RAM!** Wrap EVERY GPU training/benchmark command with:
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script.py>`
- Keep VRAM strictly `< 5.5 GiB` on our 8 GB RTX 4060 Laptop GPU, measure real NVML power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), and clean GPU memory (`torch.cuda.empty_cache()`, verify `nvidia-smi < 50 MiB`) on exit.
- **Zero-Hype Adversarial Experimental Rigor (Laws 2, 3, 4, 5 & SOP-25):**
  - Pre-register exact hypotheses, baselines, matched parameter/compute budgets, multi-seed OOD & scrambled-input quotient-safe nulls (NEVER single-seed label shuffles!), and hard kill gates in `PREREGISTRATION.json` BEFORE running training!
  - Run matched controls: (1) Vanilla Transformer / compact baseline, (2) Core-only dynamical baseline, (3) Multi-Lane (Core + Bare-Zeeman Memory Lane + Deterministic Graph Coprocessor Lane) with Differential-LR birth, (4) Ablations removing each lane + scrambled-graph null!
  - Measure BOTH accuracy/length-extrapolation (`L_train -> 4x/8x`, `S_4 x Z_2`, multi-hop graph composition, Needle-in-a-Haystack + unseen paraphrase recall, OOD/contradiction AUROC) AND wall-clock throughput / NVML Joules per token!
  - Honestly report ANY kill-gate failure or trade-off (SOP-25 expectation-mismatch inversion!).

## Deliverables
- Clean reproducible codebase + exact multi-seed JSON results + NVML energy receipts + 3x R4 verification of deterministic metrics in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra3_multilane_spinor_graph_gpu/`.
- Write `ASTRA3_MULTILANE_GPU_REPORT.md` with exact tables, ablation deltas, null controls, NVML telemetry, kill-gate verdicts (`PROMOTE` / `PARTIAL` / `FALSIFIED`), and next scaling blueprint (do NOT push to GitHub/HF yet — dedicated verification & `apros`/`SOP-13` packaging follow).
