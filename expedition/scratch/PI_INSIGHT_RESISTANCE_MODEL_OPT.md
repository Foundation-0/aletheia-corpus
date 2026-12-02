# PI Insight Capture (SOP-12): Path of Least Resistance for Model Optimization (`EXP-Q125` Candidate)

- **Captured:** 2026-12-01T17:13-06:00
- **Source:** PI insight extending Physical Path of Least Resistance (Series-Parallel Effective Resistance, *Physarum* Adaptive Conductance, Turbulent $p$-Laplacian Drag, & Silicon Roofline Impedance) from formal proofs directly to neural model optimization, quantization, MoE routing, and black-box fine-tuning.
- **Hard Rule:** Zero Claude models/CLIs on ANY execution or audit of `EXP-Q125` (strictly Gemini + non-Claude external blinded auditors `vibe / mistral-large-4-0`, `muse / muse-wonder-full-1.0`, `qwen / qwen4-max`).

## 3 Exact, Falsifiable Model-Optimization Operators (Law-5 Anti-Smuggling)

### Arm 1: Turbulent Back-Pressure MoE Routing (`p = 3` Drag) & *Physarum* Structural Pruning (`p -> 1+`)
- **Operator:** Replace/compare against standard auxiliary load-balancing loss and Ergo's manual `router_bias` with physical **$p$-Laplacian turbulent drag** inside expert gating (high expert load $q_e \implies$ nonlinear back-pressure $\propto R_e |q_e|^{p-1}$ automatically diverts excess tokens without an extra loss weight), and test post-training **$p \to 1^+$ *Physarum* erosion** ($\dot{G}_e = |q_e|/L_e - \gamma G_e$) for smooth continuous pruning of redundant experts/neurons.
- **Matched Testbed (Local CPU, fast):** `M4`/`M5`/`M6` micro-MoE tasks (exact same datasets, seeds `42/137/2026`, param budgets) comparing:
  - `B0`: Softmax top-$k$ + standard auxiliary load-balance loss
  - `B1`: Amazon-Ergo sigmoid top-$k$ + aux-free `router_bias`
  - `M_turb_p3`: Turbulent `p=3` back-pressure sigmoid routing (0 aux loss, 0 manual bias step)
  - `M_physarum_prune`: Post-training `p -> 1+` continuous expert/channel conductance erosion vs magnitude pruning.
- **R5 Control:** Sign-flipped drag (anti-dissipative positive feedback -> must trigger expert collapse!).
- **Kill-Gate:** `M_turb_p3` achieves equal-or-better held-out F1 & expert load CV (`<= B1`) with zero auxiliary loss hyperparameter, OR honestly logs `NULL_RESULT`.

### Arm 2: Silicon-Impedance-Aware Series-Parallel Mixed-Precision Quantization (`SiliQuant` x `EXP-Q124` x `EXP-Q121`)
- **Operator:** Model transformer precision allocation as a Series-Parallel minimum-dissipation circuit where **depth layers act in series** (cumulative Jacobian error amplification) and **parallel heads/experts act in parallel**, weighted by **real hardware roofline impedance** $T_{\mathrm{roof}}(b_j)$ (explicitly capturing the `EXP-Q124` L2/L3 cache-spill cliff, e.g., keeping hot layers cache-pinned for super-linear speedup!). Solve continuous/LP bit allocation via exact-$\mathbb{Q}$ *Physarum* IRLS / KKT water-filling.
- **Matched Testbed (Colab A100 / Local CPU):** Compare at strictly matched average bits-per-weight (`bpw`) and latency budget:
  - `B0`: Uniform `4-bit` (`MXFP4` / `BlockH4-G64`)
  - `B1`: Naive diagonal-Fisher / activation-norm sensitivity bit allocation (cache-blind)
  - `M_imp_sp`: **Impedance-Aware Series-Parallel Allocation** optimizing KL-per-nanosecond on `EXP-Q121` (`Qwen3.5-9B` / `Gemma-4-12B` on Colab A100 + `M1..M6` AVX2 L2 shapes locally).
- **R5 Control:** Inverted-impedance allocation (giving high bits to least-sensitive/slowest tensors -> must worsen KL-latency Pareto frontier!).
- **Kill-Gate:** Strictly dominates uniform & cache-blind sensitivity on KL-vs-latency Pareto frontier by `>= 5%` lower KL at matched wall-time (or `>= 10%` faster at matched KL), else honest `NULL_RESULT`.

### Arm 3: *Physarum* Adaptive-Subspace Zeroth-Order / `LoRA-ES` Optimization
- **Operator:** Assign per-direction conductance $G_k(t)$ to candidate low-rank perturbation subspaces in zeroth-order / `LoRA-ES` optimization; directions yielding positive reward flux erode open ($G_k \uparrow$) while loss-increasing directions receive reflected back-pressure ($G_k \downarrow$, $-\gamma G_k$ decay), concentrating finite evaluation budgets onto the true low-resistance loss valley.
- **Matched Testbed (Local CPU/GPU):** Compare isotropic `LoRA-ES` (`B0`), CMA-ES/diagonal natural-ES (`B1`), and *Physarum* Conductance-ES (`M_physarum_es`) on fixed evaluation budgets (`500..2000` forward passes) across synthetic ill-conditioned valleys (`kappa = 10^4`) + real micro-model fine-tuning.
- **R5 Control:** Scrambled conductance updates -> collapses back to `B0`.
- **Kill-Gate:** `>= 20%` fewer forward evaluations to reach target validation loss vs isotropic `B0` without higher variance, else honest `NULL_RESULT`.

## Law-4 Novelty & Prior-Art Grounding (`N0` Baseline)
Explicitly credits: Amari (1998) natural gradient; Dong et al. (2020) HAWQ-V2 Hessian mixed-precision; Fedus et al. / DeepSeek-V3 aux-free MoE balancing; Bonifaci et al. (2012) & Straszak-Vishnoi (2016) *Physarum* IRLS/LP; Williams-Waterman-Patterson (2009) Roofline. Potential `N1` only upon blinded multi-architecture verification (`vibe` + `muse`) showing strict Pareto gains over matched baselines (`B0`/`B1`).
