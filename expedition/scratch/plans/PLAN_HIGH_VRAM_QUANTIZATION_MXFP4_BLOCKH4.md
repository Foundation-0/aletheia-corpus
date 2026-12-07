# Execution Plan: High-VRAM Quantization Scale-Up (`MXFP4 E8M0/32` ↔ `BlockH4-G64`, Exact BF16 Teacher KL & Frontier Sparse MoE)

> **Status:** `Qwen/Qwen3.5-9B` streaming quantization & verification harness is built and verified on CPU (`117/117` isolated tests ×3 + `15/15` PyTorch selftests, `0` bare `assert`s), with exact preflight byte accounting complete. Local `8 GiB` VRAM / `31 GiB` RAM execution cleanly fail-closed at the host memory guard — making **Google Colab A100/L4** and **distributed multi-GPU clusters** the immediate execution unlock!  
> **Related Trackers:** Cross-linked with `Moissanite-Labs/siliqwen#1`, `Moissanite-Labs/siligemma#1`, and `siliconcordat/weft#3`.

---

## 1. Objective & Core Research Question

Modern open-weight frontier models increasingly adopt native **OCP MXFP4 (`E8M0` shared exponent per block of `32` elements, `4.25` effective bpw)** alongside hybrid attention (`SWA + global`), `ReLU²` non-gated MoE experts, and per-expert RMSNorms — while our lattice quantization stack (`A_16` / `BlockH4` with group size `G = 64` + zero-bit `(P,S)` SwiGLU folding + Fisher mixed-bit allocation) achieves exact byte-matched compression at **`3.25` to `4.25` effective bpw**.

This plan executes a **strictly byte-matched, exact-BF16-teacher-KL head-to-head comparison** of:
1. **`OCP MXFP4` (`E8M0`, block-32, `4.25` eff. bpw)** vs. **`BlockH4-G64` (`4.25` eff. bpw)**, and
2. **`BlockH4-G64` at `3.25` eff. bpw** (`A0` uniform, `A1` zero-bit `(P,S)` SwiGLU folding, `A2` calibration-only Fisher 4/3/2 mixed allocation with `n4 == n2` exact byte parity, and matched negative controls `A3`/`A4`)

across three pinned open-weight flagships (`Qwen/Qwen3.5-9B`, `google/gemma-4-12B-it`, `google/gemma-4-26B-A4B-it`), plus architecture-level transfer and cluster-scale evaluation for frontier trillion-parameter sparse MoEs (`1.1055T total / 55B active` MXFP4 + `3.24B` EAGLE/Markov speculative draft heads).

---

## 2. Verified Preflight Engineering & Exact Byte Accounting

### 2.1 `Qwen/Qwen3.5-9B` Pinned Preflight (`c202236235762e1c871ad0ccb60c8ee5ba337b9a`)
- **Verified Architecture (`transformers==5.24.0`, `torch==2.15.0+cu132`):** `32` text layers (`24` linear attention + `8` full attention, interval `4`), `hidden_size = 4096`, `intermediate_size = 12288`, `vocab_size = 248320`, untied embeddings (`tie_word_embeddings = false`); vision tower (`27`-layer ViT) and MTP head excluded for text-only benchmark. Total shard bytes `19.31 GB` (`19,306,216,416 B` tensor data).
- **Protected BF16 Scope (`3.8028 GiB`, `4,083,183,616 B`):** `embed_tokens` + `lm_head` (untied BF16) + all RMSNorms + `conv1d` + `A_log`/`dt_bias` + gate projections. Quantizable linear params: `6,912,212,992`.
- **Exact Static Footprint & Local Hardware Bottleneck Finding:**
  - `A_ref4` (`4.0` nominal / `4.25` eff. bpw, `G=64`): `3.4199 GiB` packed + `3.8028 GiB` protected = **`7.2227 GiB`** — **exceeds a `7.2 GiB` local `8 GiB`-VRAM arena ceiling** unless embeddings are quantized (explicitly flagged rather than silently relaxing protection!).
  - `A0` / `A1` / `A2` (`3.0` nominal / `3.25` eff. bpw, `G=64`): `2.6152 GiB` packed + `3.8028 GiB` protected = **`6.4180 GiB`** (fits `8 GiB` VRAM with `0.78 GiB` headroom, but local CPU staging hit our fail-closed `12.0 GiB` `MemAvailable` guard at `9.65–10.53 GiB` free RAM).
  - **Readiness:** `117/117` isolated CPU tests PASS across `-I -B`, `-I -O -B`, `-I -B -W error` + `15/15` PyTorch selftests (`0` bare `assert`s). Ready to execute immediately on Colab A100/L4!

### 2.2 Additional Pinned Flagship Targets & Frontier MoE Anatomy
| Target Model | Pinned HF Revision SHA | Scale & BF16 Footprint | Key Structural Focus |
|---|---|---|---|
| `Qwen/Qwen3.5-9B` | `c202236235762e1c871ad0ccb60c8ee5ba337b9a` | `~9B` text (`19.31 GB` BF16) | Hybrid `24` linear + `8` full attn; untied `248K` vocab; exact BF16 teacher KL fits natively on A100 40/80 GiB. |
| `google/gemma-4-12B-it` | `43c9d014b231474fa7212dbb48a762566c2b255d` | `11.96B` dense (`~23.9 GiB` BF16) | Cross-family dense control; `MXFP4/32` vs `BlockH4-G64` + `(P,S)` folding + exact BF16 teacher KL on A100 40/80 GiB. |
| `google/gemma-4-26B-A4B-it` | `4d7ae4984b7db7de8f8457170b3f1a419ee76d52` | `25.81B` sparse MoE (`~51.6 GiB` BF16) | Hot/cold expert `2.0/3.0` bpw allocation, flash-aware router distillation, exact cold-MB/token streaming, `MXFP4/32` vs `BlockH4-G64`. |
| Frontier Sparse MoE Study (`Amazon-FMR/Ergo` + `dspark` draft) | `5700ec7df58e...` / `dd6ea8923818...` | `1.1055T` total / `55B` active (`626 GB` MXFP4); `3.24B` EAGLE-style draft (rank-256 Markov + confidence head) | Architecture study (`256` `ReLU²` non-gated experts, top-8 sigmoid + `router_bias`, per-expert output RMSNorm, `SWA-512 + global/4`, native `MXFP4 E8M0/32`). Note: non-OSI commercial-revenue-capped open-weights license — keep strictly clean-room for operator parity & benchmark studies; evaluate full weights only on multi-GPU clusters. |

---

## 3. Physics-Driven Model Optimization Extension (Least-Resistance Routing, Quantization & Zeroth-Order Training)

Extending our verified series–parallel effective-resistance algebra, turbulent $p$-Laplacian drag, *Physarum* conductance erosion, and L2/L3 silicon roofline metrology (`N* = 256` cache cliff) directly to neural model optimization yields **three exact, falsifiable research arms** running alongside the flagship quantization scale-up:

### Arm 1 — Turbulent `p = 3` Back-Pressure MoE Routing & `p -> 1+` *Physarum* Continuous Structural Pruning
- **Operator:** Replace auxiliary load-balancing loss weights and manual `router_bias` schedules with physical **$p$-Laplacian turbulent drag** inside expert gating: high expert load $q_e$ induces nonlinear resistive back-pressure $\propto R_e |q_e|^{p-1}$ ($p=3$) that automatically diverts excess tokens without an auxiliary loss hyperparameter. Post-training, apply continuous **$p \to 1^+$ *Physarum* conductance erosion** ($\dot{G}_e = |q_e|/L_e - \gamma G_e$) to smoothly prune redundant experts or channels.
- **Matched Baselines & Negative Control:** Compare (a) Softmax top-$k$ + standard auxiliary load-balance loss, (b) Sigmoid top-$k$ + auxiliary-free `router_bias`, (c) Turbulent `p=3` back-pressure sigmoid routing (zero aux loss, zero manual bias step), and (d) *Physarum* continuous pruning vs magnitude pruning at identical parameter budgets and seeds (`42 / 137 / 2026`). Negative control: sign-flipped drag (anti-dissipative positive feedback) MUST trigger expert collapse.
- **Falsifiable Gate:** Equal-or-better held-out F1 and expert load CV (`<=` aux-free `router_bias`) with zero auxiliary-loss hyperparameter — otherwise record an honest null result.

### Arm 2 — Silicon-Impedance-Aware Series–Parallel Mixed-Precision Quantization
- **Operator:** Model transformer bit-width allocation as a series–parallel minimum-dissipation network — **depth layers in series** (cumulative Jacobian error amplification) and **attention heads / MoE experts in parallel** — weighted by **measured hardware roofline execution time** $T_{\mathrm{roof}}(b_j)$ rather than raw parameter counts, explicitly capturing L2/L3 cache-spill boundaries (such as the `N* = 256` cache-pinned micro-MoE cliff). Solve the resulting constrained allocation via exact-$\mathbb{Q}$ *Physarum* IRLS / KKT water-filling to minimize KL distortion per unit hardware roofline time.
- **Matched Baselines & Negative Control:** Compare at strictly matched average bpw and wall-time budget: (a) uniform 4-bit (`MXFP4` / `BlockH4-G64`), (b) cache-blind diagonal-Fisher / activation-norm sensitivity allocation, and (c) Impedance-Aware Series–Parallel allocation on `Qwen3.5-9B` / `Gemma-4-12B-it` (Colab A100) and AVX2 L2-pinned micro-models (local CPU). Negative control: inverted-impedance allocation (assigning higher precision to least-sensitive/slowest tensors) MUST strictly worsen the KL-vs-latency Pareto frontier.
- **Falsifiable Gate:** Strictly dominate both uniform and cache-blind sensitivity baselines by `>= 5%` lower KL at matched wall-time OR `>= 10%` lower wall-time at matched KL — otherwise record an honest null result.

### Arm 3 — *Physarum* Adaptive-Subspace Zeroth-Order / `LoRA-ES` Optimization
- **Operator:** Assign per-direction conductance $G_k(t)$ to candidate low-rank perturbation subspaces in zeroth-order / `LoRA-ES` black-box optimization: directions carrying positive reward flux erode open ($G_k \uparrow$) while loss-increasing directions receive reflected back-pressure ($G_k \downarrow$, $-\gamma G_k$ decay), concentrating fixed evaluation budgets onto active low-resistance valleys rather than sampling isotropically.
- **Matched Baselines & Negative Control:** Compare (a) isotropic `LoRA-ES`, (b) CMA-ES / diagonal natural-ES, and (c) *Physarum* Conductance-ES across fixed budgets (`500–2,000` forward passes) on ill-conditioned synthetic valleys ($\kappa = 10^4$) and micro-model adaptation. Negative control: scrambled conductance updates MUST collapse back to isotropic ES.
- **Falsifiable Gate:** `>= 20%` fewer forward evaluations to reach target validation loss vs isotropic `LoRA-ES` without higher cross-seed variance — otherwise record an honest null result.

---

## 4. Execution Plan: Colab A100/L4 Pilot vs. Distributed Team Handoff

### Track A — Colab A100 / L4 & Local CPU Piloted (Core Maintainers)

1. **Local CPU Micro-Testbed (Fast Pilot for Least-Resistance Optimization Arms 1–3):**
   - Run Arm 1 (Turbulent `p=3` MoE routing + `p -> 1+` *Physarum* pruning) on our frozen micro-MoE tasks (`seeds 42/137/2026`), Arm 2 on L2-pinned AVX2 shapes (`N*=256`), and Arm 3 (*Physarum* Conductance-ES vs isotropic `LoRA-ES` & diagonal natural-ES) on `kappa = 10^4` valleys + micro-model adaptation before scaling to multi-billion-parameter checkpoints.
2. **Colab A100 / L4 Flagship Quantization Scale-Up (`Qwen/Qwen3.5-9B` & `google/gemma-4-12B-it`):**
   We run **Priority 1 (`Qwen/Qwen3.5-9B`)** and **Priority 2 (`google/gemma-4-12B-it`)** (plus **Priority 3 `google/gemma-4-26B-A4B-it`** on A100 80 GiB) using a **pure-stdlib deterministic `nbformat v4.5` notebook compiler** (zero extra local pip dependencies, zero hardcoded tokens) with a 6-cell verifiable receipt pipeline:

   - **Cell 0 — Hardware & Provenance Gate:** Captures `nvidia-smi`, GPU tier (`L4 24 GiB` or `A100 40/80 GiB`), RAM, CUDA/PyTorch/Transformers versions into `ENV_RECEIPT.json` tagged `compute_class: "CLOUD_COLAB_A100"` / `"CLOUD_COLAB_L4"` (strictly separated from local RTX 3080 energy/latency tables!).
   - **Cell 1 — Pre-Run Code Verification:** Asserts exact `SHA-256` of the pinned quantization & test scripts and executes `117/117` CPU checks + `15/15` PyTorch selftests before loading any weights.
   - **Cell 2 — Pinned Revision Snapshot:** Fetches exact 40-hex HF commit into `/content/hf_cache` (never inside the receipt archive; any gated token read solely via `google.colab.userdata.get("HF_TOKEN")`).
   - **Cell 3 — Preregistered Arms + Exact BF16 Teacher KL + `MXFP4/32` vs `BlockH4-G64` + Impedance-Aware Series–Parallel Allocation:**
     - Computes exact BF16 teacher logits (`Qwen3.5-9B` `19.31 GB` and `Gemma-4-12B-it` `23.9 GiB` fit natively on A100 40/80 GiB!).
     - Runs `A_ref4` (`BlockH4-G64`, `4.25` eff. bpw), `A_mxfp4_b32` (`OCP MXFP4 E8M0/32`, byte-matched `4.25` eff. bpw), `A0` (`3.25` eff. bpw uniform), `A1` (`(P,S)` zero-bit folding, calibration-only), `A2` (Fisher `4/3/2` exact byte parity), Impedance-Aware Series–Parallel allocation (Arm 2), and matched negative controls (random/inverted allocations) on equal-length held-out splits with strict calibration/test separation.
   - **Cell 4 — `100 Hz` NVML Telemetry & Clean Teardown:** Logs `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` with explicit `CLOUD_SHARED_HOST_COLAB` disclaimer, and asserts `torch.cuda.memory_allocated() == 0` post-teardown.
   - **Cell 5 — Weight-Free SHA-256 Receipt Export (`WEIGHTS=0`, `< 5 MiB`):** Packs canonical JSON verdicts (`sort_keys=True`, `allow_nan=False`), per-sample paired NLL/KL JSONL, `ENV_RECEIPT.json`, and `SHA256SUMS` into a verifiable `.tar.gz` receipt archive for local ingestion and blinded review.

### Track B — Team-Executable Elsewhere (Start Directly From This Issue!)

Team members with multi-GPU nodes (`2×–8× A100/H100/B200`) or CUDA/Triton kernel experience can directly execute:

1. **B1. `google/gemma-4-26B-A4B-it` Full MoE Quantization, Router Distillation & Turbulent `p=3` Routing Sweep (`A100 80 GiB` / `2× A100`):**
   - **Target:** Execute all MoE arms (`B0–B4`: `2.0/3.0` bpw hot/cold expert split, flash-aware router distillation against exact BF16 teacher KL, byte-matched `MXFP4 E8M0/32` vs `BlockH4-G64`, plus Turbulent `p=3` back-pressure routing & `p -> 1+` *Physarum* expert pruning from Section 3 Arm 1), reporting exact cold-MB/token, load CV, token-weighted NLL, and paired bootstrap confidence intervals.
2. **B2. Frontier Trillion-Scale Sparse MoE (`1.1T/55B`) & Speculative Draft (`dspark`) Cluster Evaluation (`8× H100/B200`):**
   - **Target:** Evaluate native `MXFP4` vs `BlockH4-G64` layer-wise SQNR and KL sensitivity on frontier `ReLU²` MoE checkpoints (`per-expert RMSNorm` error containment), and benchmark rank-256 Markov + confidence speculative drafting throughput (`tok/s`, acceptance rate $\alpha$, `J/tok`) — plus evaluate distilling the lightweight Markov+confidence speculative acceptance head onto small `0.5B–3B` CPU/edge models!
3. **B3. Custom Fused FP4/FP8 CUDA & Triton Kernels (`sm_86`, `sm_89`, `sm_90`, `sm_100`) & Roofline-Guided Mixed Precision:**
   - **Target:** Implement zero-register-spill fused `BlockH4-G64` and `OCP MXFP4 E8M0/32` dequant-GEMV/GEMM kernels in PTX/CUDA and Triton (leveraging Hopper/Blackwell native FP4/FP8 Tensor Cores where available, and DP4A/register-shuffle on Ampere/Ada), verified bit-exact against reference dequantizers (`0` spill bytes, `compute-sanitizer` clean, real NVML `tok/J`), and feed their measured $T_{\mathrm{roof}}(b_j)$ curves directly into Section 3 Arm 2's series–parallel optimizer.
4. **B4. Large-Scale *Physarum* Conductance-ES (`LoRA-ES`) & Embedding Quantization Trade-Off Study:**
   - **Target:** (a) Scale Section 3 Arm 3 (*Physarum* adaptive-subspace zeroth-order `LoRA-ES` vs isotropic ES and CMA-ES/natural-ES) to `1B–9B` checkpoints on `1× A100/H100`; (b) systematically measure the exact NLL/KL cost of FP8 (`E4M3`), INT8, and `BlockH4` quantization on untied `embed_tokens` + `lm_head` (`3.8028 GiB` on `Qwen3.5-9B`) to unlock `<= 6.5 GiB` deployment on `8 GiB` consumer GPUs.

---

## 5. Acceptance Criteria & Anti-Goodhart Verification Gates

1. **Exact Byte Parity & Parameter Accounting:** Byte-matched comparisons (`MXFP4/32` vs `BlockH4-G64`, `A0/A1/A2`, Arm 2 mixed-precision) must match effective bits-per-weight within `<= 0.01 bpw` and verify exact `quant_calls == expected` across all arms.
2. **Calibration-Only Selection & Equal-Length Splits:** All scaling, `(P,S)` folding, Fisher / impedance-aware bit allocations, and *Physarum* pruning schedules must be fit strictly on the calibration split; evaluation splits must use uniform token-weighted NLL and exact paired KL against the BF16 teacher.
3. **Active Negative Controls:** Every sweep must include sign-flipped / random / inverted-impedance / scrambled-conductance controls proving non-vacuous signal, plus quantized `embed`/`lm_head` NLL verification whenever embeddings are compressed.
4. **Hardware Isolation & Cryptographic Receipts:** Cloud GPU energy/latency measurements must carry explicit hardware class tags (never mixed with laptop/edge RTX 3080 tables). Every run exports canonical JSON + `SHA256SUMS` + zero-leak check before publication.

---

## 6. Prior Art & Attribution

- OCP Microscaling Formats (`MXFP4` / `MXFP8`, `E8M0` block-32): Open Compute Project Microscaling Formats Specification v1.0; Rouhani et al. (2023).
- Hadamard / block-lattice quantization & sensitivity-guided mixed precision: Tseng et al. (QuIP#); Ashkboos et al. (QuaRot); Frantar et al. (GPTQ); Dong et al. (2020, HAWQ-V2 Hessian mixed-precision).
- Auxiliary-free MoE load balancing & natural/evolutionary optimization: Fedus et al. (Switch Transformer); DeepSeek-V3 auxiliary-free bias balancing; Amari (1998, Natural Gradient); Hansen (CMA-ES); Bonifaci et al. (2012) & Straszak–Vishnoi (2016) *Physarum* IRLS/LP; Williams, Waterman & Patterson (2009) Roofline.
- Speculative decoding with hidden-state fusion & draft acceptance heads: Li et al. (EAGLE / EAGLE-2 / EAGLE-3) and public `Amazon-FMR/Ergo` + `dspark` technical documentation (note license boundaries for external weights).
- **Novelty Scope:** Controlled, byte-matched, exact-teacher-KL empirical comparison plus falsifiable physics-driven model-optimization extensions; potential methodological novelty claimed only after blinded multi-architecture verification demonstrates strict Pareto improvements over matched baselines.
