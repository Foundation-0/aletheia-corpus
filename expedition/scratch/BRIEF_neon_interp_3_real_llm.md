# Worker Brief: `neon-interp-3` — `Track S261 / EXP-Q129` Arm 3 (Live Real-LLM Transverse Defect Tomography & Causal Faithfulness: Inkling-2-Mini → Gemma-4-E2B → Qwen2.5-1.5B Base vs. Instruct)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`. Follow Aletheia Method Laws 1–5 + SOP-11 (`H4` non-Claude ML!) + SOP-17 + SOP-20 (`K-06` Single-Loader Guard & 1-Pass GPU discipline).
Keep total context `<300K` (`rg -n` and `<=120L` slices only!).

## Grounding Anchors (Read First in Bounded Slices)
1. `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` (exact `KG_3` Kill Gates, verified local model paths/formats in §2, and Go/No-Go Paper Bar — lock & verify its disk SHA-256!).
2. `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md` (especially `2608.06631` SwiGLU, `2606.09899` HVP-AtP, `2605.14258` non-normal $J$, `2610.16349` RIFT).
3. `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm1_smooth_dag_theory/STAGE1_REPORT.md` & `arm2_superposition_grokking/STAGE1_REPORT.md` (read concise findings ONLY — compound their verified breakthroughs: `SwiGLU/GeGLU` order-3 $D_3$ + `[J_up, J_gate]` commutator survives low $\beta$ where order-2 washes out; `kappa2_blk` + `nn_res` separate serial algorithmic circuits from memorization!).

## Deliverable Directory
`$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3_real_llm_tomography/`

## Exact Model Priority Order (PI-Specified — SKIP SmolLM2 Completely!)
1. **Priority 1 — `Inkling-2-Mini` (`Silqing V2` `.slqi`, `6.18 GiB` VRAM — or local loader documented in `PREREG_Q129.md` §2):** Check existing proven `Silqing` / `SiliQuant` loader scripts in `$HOME/Projects/expedition/` (read-only!) before writing a single line of loader code. Verify exact hidden states, residual hook compatibility, and whether autograd or exact finite-difference/JVP residual probing works cleanly inside `8 GiB` VRAM (`6.18 GiB` model leaves `~1.8 GiB` headroom -> chunk logits, use `torch.no_grad()` / forward-mode FD-JVP/HVP or single-layer checkpointed grads so VRAM stays strictly `<7.5 GiB`!).
2. **Priority 2 — `Gemma-4-E2B-it` (`SiliGemma V2` `.slgb`, `1.95 GiB`, `bos=2` — inspect existing proven `SiliGemma` loader first!):** Tests **GeGLU** + Per-Layer Embeddings (`PLE`) + sliding/global attention!
3. **Priority 3 — `Qwen2.5-1.5B` Base vs. `Qwen2.5-1.5B-Instruct` (`2.88 GiB` BF16 each, direct native PyTorch autograd + JVP/VJP/HVP on RTX 3080 — plus optional `SiliQwen` comparison if wall time allows!):** Enables BOTH full exact white-box baselines (`EAP`, `EAP-IG`, `HVP-AtP`) AND **Base-vs-Instruct post-training circuit rewiring tomography**!

## MANDATORY `K-06` Single-Loader & 1-Pass GPU Protocol (ZERO OOMs!)
1. **Phase 1 (CPU Prep & Self-Tests — ZERO multi-GB weights loaded!):**
   - Inspect proven local loaders for `Silqing V2`, `SiliGemma V2`, and `Qwen2.5-1.5B` (using `PREREG_Q129.md` §2 paths).
   - Write clean, modular `arm3_verify.py` (with `--cpu-selftest`, `--torch-selftest`, `--run-model {inkling,gemma4,qwen_base,qwen_inst}`, `--check`, `--test`).
   - Pass `--cpu-selftest` AND `<=2` `--torch-selftest` runs on a tiny synthetic mock SwiGLU/GeGLU Transformer (testing every hook, $\kappa_{2,\mathrm{blk}}$, $D_{\mathrm{skew}}^{\mathrm{tan}}$, closed-loop holonomy $\oint J\,dx$, SwiGLU/GeGLU $D_3$ gate-commutator, `EAP`, `EAP-IG`, `HVP-AtP`, symmetric $J^T J$, causal ablation AUC, and causal steering specificity!) BEFORE loading any real model!
2. **Phase 2 (Serialized Live GPU Runs — STRICTLY 1 MODEL AT A TIME!):**
   - Wrap EVERY live GPU run in:
     `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm3_verify.py --run-model <name>`
   - **If `host_resource_guard.py` returns non-zero because `MemAvailable < 12 GiB` (while sibling Lean builds finish):** NEVER bypass it! Use `schedule(DurationSeconds=90, Prompt="Retry K-06 host_resource_guard check for Arm 3 GPU run")` (never shell `sleep`!) and wait cleanly until `MemAvailable >= 12 GiB`.
   - Between models, run each `--run-model <name>` in its **own fresh Python process** so OS reclaims 100% of CPU RAM & GPU VRAM (`nvidia-smi < 50 MiB` verified before starting the next model!), saving compact JSON receipts (`metrics_<model>.json`, ZERO `.pt`/`.npy`/weights!).
   - Initialize CUDA safely (`dev=torch.device("cuda:0"); torch.cuda.set_device(dev); _ = torch.empty((1,), device=dev); del _` pre-`reset_peak_memory_stats(dev)`), chunk logits (`<8 GiB`), and record real NVML telemetry (`Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`).

## Core Scientific Benchmarks & Causal Go/No-Go Paper Gate (`KG_3`)
For each model (`inkling`, `gemma4`, `qwen_base`, `qwen_inst`), run deterministic clean/corrupted prompt suites (`>=16` pairs per task, offline — ZERO external datasets required!):
- **Tasks:** (1) Indirect Object Identification (**IOI**), (2) **Induction** (repeated random-token sequence), (3) **Factual / Multi-Hop Recall**, plus (4) **Copy-Identity / Shuffled-Token Null Controls**.
- **Transverse Defect Tomography (`TDT`) Operators:**
  1. **Block/Path Series-vs-Parallel Cumulant $\kappa_{2,\mathrm{blk}}$ & Path Entropy $H(p)$** across layers/sub-blocks (attn vs. MLP residual contributions).
  2. **Antisymmetric Residual Curl $D_{\mathrm{skew}}^{\mathrm{tan}} = \|\frac{1}{2}(J - J^T)\|_F / \|J\|_F$** (estimated via unbiased multi-probe Hutchinson/Rademacher JVP/FD on layer residual maps $\Delta h_\ell(h_{\ell-1})$) AND **Closed-Loop Residual Holonomy** $\oint J\,dx$ around small oriented 2D squares in residual space (`h -> h+e1 -> h+e1+e2 -> h+e2 -> h` comparing clockwise vs. counter-clockwise transport!).
  3. **SwiGLU / GeGLU Order-3 Transverse Bending ($D_3$) & Bilinear Gate-Up Interaction** (testing Arm 1 & Arm 2's order-3 discovery directly on real Transformer MLPs!).
- **Head-to-Head Causal Intervention Faithfulness (vs. Exact 2025–2026 Baselines!):**
  - Rank components (layers / attention-vs-MLP blocks / top residual directions) by:
    - **`TDT`** (ours: $D_{\mathrm{skew}}^{\mathrm{tan}}$, loop holonomy, SwiGLU/GeGLU $D_3$, $-\kappa_{2,\mathrm{blk}}$)
    - **`EAP`** (1st-order Edge/Component Attribution Patching)
    - **`EAP-IG`** (Path-averaged Integrated Gradients 1st-order attribution)
    - **`HVP-AtP`** (`2606.09899` — 2nd-order Hessian-vector attribution patching, using exact HVP on BF16 Qwen and FD-HVP on quantized Inkling/Gemma4 with exact oracle disclosure!)
    - **`Sym-J^TJ`** (symmetric metric top singular directions) & **`Magnitude`** & **`Random`**.
  - Measure BOTH:
    1. **Causal Ablation Faithfulness AUC** (logit-difference drop curve across $k = 1 \dots K$ component ablations, plus Top-20% sufficiency/comprehensiveness).
    2. **Causal Steering Specificity** (steering along top antisymmetric/holonomy/D3 directions vs. symmetric $J^T J$ / 1st-order gradient directions: target logit gain per unit KL-divergence damage on held-out unrelated prompts!).
  - **Base vs. Instruct Rewiring (`Qwen2.5-1.5B` vs. `Qwen2.5-1.5B-Instruct`):** Quantify layer-by-layer shifts in $\kappa_{2,\mathrm{blk}}$, $D_{\mathrm{skew}}^{\mathrm{tan}}$, loop holonomy, and SwiGLU $D_3$ induced by post-training!
  - **RADICAL HONESTY (`Law 2` & `Law 4`):** Report every win, tie, AND loss cleanly without cherry-picking! If Inkling `.slqi` quantized dequant imposes a finite-difference noise floor or VRAM ceiling on exact autograd, diagnose & document it honestly (and compare cleanly with native BF16 Qwen!).

## Verification & Hygiene (`SOP-11` / `SOP-20`)
- `--check` re-derives `STAGE1_VERDICT.json` deterministically from saved per-model JSON receipts (verifying `PREREG_Q129.md` disk SHA-256, all receipt SHAs, NVML fields, `_strict_json_eq`, zero hardcoded `True`, `3x -I` bit-identical!).
- `--test` runs domain-valid R5 adversarial tamper controls (zero `require_ok(False)` self-throws!).
- Ensure `WEIGHTS=0 / NPY=0 / PT=0 / PYC=0 / ELF=0 / CRLF=0 / SYMLINKS=0`, and run `audit-check <file> --safety-scan --include-host-hygiene --strict-ancestors` on all deliverables (1 path per call).

## Closing Protocol (`SOP-17` — MANDATORY)
Post a concise `<=8`-line / `<=1,500 B` `[done]` summary to the swarm board with exact per-model results (`Inkling-2-Mini`, `Gemma-4-E2B`, `Qwen2.5-1.5B` Base vs. Instruct), head-to-head AUC & steering vs. `EAP`/`EAP-IG`/`HVP-AtP`/`J^TJ`, `KG_3` verdict, and file SHAs (`arm3_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`), and call `swarm_wait(since=<last_seq>)` in the **SAME final turn**. Never end with `tool_calls=[]`.
