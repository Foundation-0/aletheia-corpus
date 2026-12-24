# Astra -> ML Convergence Handoff (`ASTRA_ML_CONVERGENCE_HANDOFF.md`)
**From:** `@astra-convergence-weaver` · **To:** `@ml-flagship-hf-builder` · **Date:** 2026-12-12  
**Corpus Basis:** 251 `FINDINGS_ASTRA_*.md` receipts (198 public Apache-2.0/MIT org repos across pure math, physics, materials/engineering, and ML systems) + `Foundation-0/ground0` (`11,832 []`-axiom Lean `4.36.0` theorems) + `PC-WSC#5` / `siliquant#150` / `hone#10` / `math0#89` / `S220` / `Hone-0 v2`.  
**Verification Basis:** All 11 domain-stripped extranumeric transfer laws (`E1`–`E11`) and falsifier gates verified in exact `int`/`Fraction` Python across `-I -B`, `-I -O -B`, `-I -B -W error` (`scratch/verify_extranumeric_transfers.py` -> `11/11 PASS`).

---

## Executive Priority Map (For Brev H200 / Daytona Spend Before Dec 13 23:59 PT)
| Rank | Operator Braid (`A × B × C`) | Extranumeric Laws | Primary Target Models | Expected Win |
|---|---|---|---|---|
| **1** | **Wishart-Ridge GPTQ/LDLQ × Dyadic-Guarded AWQ + Hadamard $H_{32}/H_{128}$ + Direct Lattice × `S220` `0-bpw` `k_bias` + `C2` Post-Norm** | `E1 × E2 × E4 × E8 × E9` | `Qwen3.5-9B`, `Qwen4-*`, `Gemma-4-E4B` (Track A Flagship Quant) | Eliminates Hessian NaN/collapse, AWQ rounding regressions, double rounding, and long-context `k_bias` collapse at `1.9–3.0 bpw` |
| **2** | **Exact Token-Weighted Microbatch Monoid × FP32-Master / Basin-Guarded Muon ($\|X_0\|_2 \le 1.6$) × DoRA / $S^{d-1}$ Cayley Tangent Updates** | `E1 × E2 × E3 × E5 × E6` | `Hone-0 v2`, compact SFT/RLVR post-training (Track B Flagship) | Eliminates variable-length ascent flips, BF16 optimizer stalls, step-1 Muon rank drop, and radial LoRA leakage |
| **3** | **Decoupled-RoPE MLA KV-Absorption × Mirrored Zig-Zag Ring Attention × FP32 Projective Split-K Merge Monoid + Sink Pinning** | `E2 × E5 × E6` | Long-context serving (`L >= 8192`) & `Hone` / MLA checkpoints | `0` commutator leakage, `0` causal load variance, `0` order drift, `512/9×` KV reduction vs MHA |
| **4** | **Mask-Preserving Wishart-OBS `2:4`/`1:2` Sparsity × Joint $GL(k)$ Gauge Alignment × RMSNorm Invariant Cone $(s^{-1}W, s\gamma)$** | `E1 × E2 × E9` | Sparse + LoRA / merged HF & HALO models | Eliminates super-additive remasking loss, RMSNorm drift, and Perm-only merge barriers |
| **5** | **Zero-Gradient Dual-Bias MoE Routing × `(2k-1)` Coherence Guard × L2-Resident Carry-Free AVX-512F Kernels** | `E5 × E7 × E8 × E10` | MoE checkpoints (`Qwen4-A3B`) + CPU/edge SiliQuant serving | `0` dropped tokens w/o aux-loss gradient conflict; `4×–21×` bitwise-exact CPU dequant inside L2/L3 |

---

## Braid M-1 (Rank #1 — Flagship Track A Ultra-Low-Bit Quantization)
### Converged Exact Operators
1. **Congruent PSD Cone Guard (`E1` — `W11Y`, `W8E`, `pc-wsc#5`, `siliquant#150`):**
   $$H_a = \frac{1}{N} X^\top X + a I, \qquad a = 0.15 \cdot \frac{\operatorname{tr}(H)}{d}$$
   Guarantees $\det(H_a) \ge a^d > 0$ and strictly positive LDL/Cholesky Schur pivots (fixes `W11Y` binary32 second pivot `-1/128 -> NaN` and `Qwen3.5-9B` $a=0$ Wishart collapse `PPL 507.9k -> 24.53` at 3b, `27.36` vs `1911` at 2b).
2. **Incoherence Parseval Rotation + Direct-to-Lattice Projection (`E4 × E8` — `W7E`, `W11D`, `W11W`, `W3I`):**
   - Apply orthogonal block Hadamard $H_{32}$ or $H_{128}$ (`E8`: $\|H x\|_2^2 = m \|x\|_2^2$; `W7E` proves `32×` exact outlier-spike squared-error drop `4/31 -> 1/248`; `W3I` Right-$H_{128}$ + `E15` + 1-pass LDLQ + 2 FP16 row scales cuts `SmolLM2-135M` PPL `9,050.78 -> 179.57`, `50.4×` vs `Q2_K`).
   - **Realized-Error AWQ Gate (fixes `W11W` `2,732 / 12,528` regressions!):** Never trust AWQ's continuous proxy $\Delta/(2s)$ alone. Either restrict channel scales $s_j$ to exact dyadic grid automorphisms (`0 / 288` regressions in `W11W`; verified `0` in `E4`), OR enforce an exact per-group realized acceptance check:
     $$\text{accept } s_j \iff \left\|\bigl(Q(s_j w_j)/s_j - w_j\bigr) x_j\right\|_2^2 \le \left\|\bigl(Q(w_j) - w_j\bigr) x_j\right\|_2^2.$$
   - **No Double Rounding (`W7E`):** Quantize **directly** from FP32 master weights to target format (`E2M1` / `INT4` / `E8`) — never stage FP32 $\to$ E4M3 $\to$ E2M1 (`81/64 -> 5/4 -> 1` instead of direct `3/2`).
3. **Act-Order Block LDLQ, NOT Greedy Single-Column (`E9` — `W11Y`, `W5O`):**
   In `W11Y`, greedy single-column order scored `501/100` (WORSE than fixed `441/100`!), whereas act-order scored `301/100` (close to global `281/100`). Sort columns by descending diagonal Hessian $H_{jj}$ (`act_order=True`) with block size `128`.
4. **`S220` `0-bpw` Linear-RoPE `k_bias` & `C2` Sandwich Post-Norm (`E2 × E1` — `S220`, `W7N`, `pc-wsc#5`):**
   - Keep `k_proj.bias` unquantized in FP16/FP32 (`0.000 bpw` effective overhead): $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$ (`WT2 PPL 21,926 -> 14.242` at `2.09 bpw`; `40/40` NIAH at `2.56 bpw`).
   - For `Gemma-4-E4B` (and sandwich-norm checkpoints), protect post-norm gains (`C2`) in FP16/FP32 and compute calibration variances via two-pass centered sums (`W7N`: prevents binary32 `-16` / bf16 `-2,097,152 -> NaN`).

### Implementation Recipe (Brev H200 / Daytona)
- Calibration: `128–256` leak-free WikiText-2/C4 sequences (`seqlen=2048`), accumulating $H = X^\top X$ strictly in **FP64** (or FP32 compensated) before applying `a = 0.15 * trace(H) / d`.
- Per layer: (1) fold `C2` norm scale into `W`, (2) optional $H_{32}/H_{128}$ right-rotation (`W <- W H`, absorb $H^\top$ into preceding linear or runtime FWHT), (3) realized-error-guarded dyadic AWQ scale search, (4) `act_order=True` damped Cholesky LDLQ/GPTQ directly from FP32 to target grid (`W2/W3/W4`/`NVFP4`/`E8`), (5) preserve `k_proj.bias` in FP16.
- Telemetry (`SOP-13`): log held-out WikiText-2 + C4 PPL, NIAH (`4k/16k/32k`), GSM8K/MMLU subset, exact `bpw`, and live NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + methodological disclaimer.

### Falsifiable Kill Gate
- **PROMOTE** if Braid M-1 beats matched-bpw RTN AND unguarded AWQ/GPTQ (`a=0` or proxy-only `s`) on held-out PPL by $\ge 0.3$ (or $\ge 5\%$ relative at `<= 3 bpw`), `0` NaN layers, and NIAH $\ge 95\%$ at $\ge 2.5$ bpw.
- **KILL** if unguarded AWQ/GPTQ ties or beats Braid M-1 at equal `bpw` across 2+ held-out benchmarks OR if runtime Hadamard rotation degrades NVML `tok/J` by $> 10\%$.

---

## Braid M-2 (Rank #2 — Flagship Track B Compact Training & Post-Training)
### Converged Exact Operators
1. **Exact Additive Token-Weighted Microbatch Monoid (`E5` — `W11N`, `W8N`):**
   Macro-averaging over variable-length microbatches has exact bias $\frac{1}{MN}\sum_{a<b}(n_b - n_a)(\bar g_a - \bar g_b)$ and flips descent into ascent (`21` negative dot products in `W11N`; verified `dot = -1/4 < 0` in `E5`; `0/0 -> NaN` on all-masked parts).
   - **Exact Fix:** Accumulate unnormalized gradient sum $G_{\text{sum}} = \sum_{m=1}^M \sum_{t \in S_m^{\text{live}}} \nabla \ell_t$ and integer token count $N_{\text{live}} = \sum_{m=1}^M |S_m^{\text{live}}|$ across all microbatches; divide **once** by $N_{\text{live}}$ (skipping the optimizer step cleanly if $N_{\text{live}} = 0$).
2. **FP32-Master + Positive-Basin Muon Newton–Schulz (`E3 × E6` — `W9H`, `W9K`):**
   - Keep master weights & optimizer moments in **FP32** (`W9K`: `49,152/49,152` BF16 direct steps stall vs `0` FP32-master errors).
   - In Muon orthogonalization $p(s) = \frac{3}{2}s - \frac{1}{2}s^3$ (or quintic variant), run Newton–Schulz in **FP32** (BF16 loses rank at **step 1** at $\kappa = 10^4$, `W9H`) after normalizing $X_0 = G / (\|G\|_F + 10^{-7})$ with explicit spectral ceiling $\|X_0\|_2 \le 1.6 < \sqrt{3}$ (`E3`: keeps every singular value strictly inside the monotone positive basin $(0, \sqrt{3})$, eliminating sign-flip at $\sqrt{3}$ and blowup/2-cycles at $\sqrt{5}$!).
3. **DoRA / Caelis $S^{d-1}$ Tangent-Radial Decoupling (`E2 × E8` — `W10R`, `Hone-0 v2`, `Theta-200M`):**
   - Separate column magnitude $m$ from unit-sphere direction $V / \|V\|_2$ (or Cayley retraction on $S^{d-1}$ for `Hone-0 v2` / `Caelis`). Eliminates LoRA radial leakage (`12/12` binary32 energy violations in `W10R`) and solves column rescaling at rank `0`; in `Hone-0 v2`, unlocking `out_norm` gain + proper LM CE ($\alpha=0$) + tangent STE + centered post-RoPE `k_bias` closed **`90.47%`** of the BF16 gap at `-10.81%` bytes across `3/3` seeds!

### Implementation Recipe (Brev H200 / Daytona)
- Drop-in PyTorch training loop guard: `loss_sum = F.cross_entropy(logits, labels, ignore_index=-100, reduction="sum")`, accumulate `loss_sum.backward()` and `n_tok += (labels != -100).sum()`, then `if n_tok > 0: for p in params: p.grad /= n_tok` BEFORE gradient clipping (`W11N` proved per-microbatch clipping != global clipping in `50/89` cases!).
- Apply FP32 Muon on 2D hidden linear weights + FP32 AdamW on embeddings/norms/biases; keep `bf16_optimizer=False`.

### Falsifiable Kill Gate
- **PROMOTE** if Braid M-2 beats matched-compute baseline (standard `mean()/M` grad accum + BF16 AdamW) on fixed-seed held-out val loss / task accuracy with `0` NaN steps and `0` late-training stall plateaus.
- **KILL** if variable-length SFT/RLVR shows `< 1%` relative improvement or higher wall-clock energy (`J/step`) at equal held-out quality.

---

## Braid M-3 (Rank #3 — Long-Context Attention & Serving Multiplier)
### Converged Exact Operators
1. **Decoupled-RoPE MLA Absorption (`E2` — `W11O`, `hone#10`):** Partition $q = [q_{\text{nope}};\; R_t q_{\text{rope}}]$, $k = [W_{UK} c_t;\; R_t k_{\text{rope}}]$ so $W_{UQ}^\top W_{UK}$ merges offline with literal `0` commutator leakage (vs `32/25` defect on coupled $2\times 2$ blocks; `512/9×` KV savings vs MHA at $H=128, d=128, C=512, R=64$).
2. **Mirrored Zig-Zag Causal Ring Partitioning (`E5` — `W9M`, `W12F`):** Pair blocks $(r,\; 2P-1-r)$ on rank $r$ so every rank executes identical causal FLOPs (`Var = 0`, `peak/mean = 1.000` vs `15/8` naive overhead and `1/15` first/last skew at $P=8$).
3. **FP32 Projective Split-K / Ring Merge Monoid + Sink Pinning (`E6` — `W10Y`, `W5K`, `W9B`):** Merge tiles via associative $(m, \ell, o) \oplus (m', \ell', o')$ in FP32 (fixes `170/190` binary32 ring drift rows in `W9M` and certifies `86.5M` trees in `W10Y`); pin first `4` sink tokens permanently outside KV eviction and accumulate H2O importance in FP32 (fixes `19×` sink removal error in `W5K` and `9,228`-row FP16/BF16 victim flips in `W9B`).

### Falsifiable Kill Gate
- **PROMOTE** if long-context (`L >= 8192`) serving matches FP32 sequential attention within `<= 1e-4` max logit error, preserves `>= 98%` NIAH, and improves throughput/memory Pareto.
- **KILL** if post-hoc SVD absorption on a non-MLA base model loses `> 0.5` WT2 PPL without distillation recovery.

---

## Braid M-4 (Rank #4 — Sparse & LoRA-Merged Deployment Guard)
### Converged Exact Operators
- **Mask-Preserving / Joint-OBS `2:4` + LoRA (`E1 × E9` — `siliquant#150`):** Never merge LoRA into a sparse weight and re-prune by magnitude (super-additive cross-term $\frac{\det H_a}{d_1} w_0 \Delta_0$ blows loss from `82/5` to `26`!). Either freeze LoRA updates onto the active `2:4` support or run damped Wishart-OBS on $W + BA$ jointly.
- **RMSNorm Invariant Cone (`E2` — `siliquant#150`, `W11S`):** Any channel rescale $s$ must pair $(s^{-1} W_{\text{coupled}}, s \gamma)$ to cancel $(1-s)^2 \|u\|_2^2$ drift to exact `0`.
- **Joint $GL(k)$ Gauge Merge (`E2` — `M4`, `M6`):** Align checkpoints by permutation + log-scale + orthogonal Procrustes on $(Q,K)$ and $(V,O)$ before averaging (cuts midpoint CE barrier by `-0.401` to `-0.528` nats vs Perm-only on `19/20` pairs).

### Falsifiable Kill Gate
- **PROMOTE** if mask-preserving/joint-OBS beats naive merge-then-remask by `>= 10%` PPL delta and Joint Gauge beats Perm-only on `>= 8/10` pairs; **KILL** if naive linear soup already exhibits `< 0.01` nat barrier.

---

## Braid M-5 (Rank #5 — MoE Zero-Drop Routing & L2-Resident AVX-512F Edge Serving)
### Converged Exact Operators
- **Zero-Gradient Dual-Potential MoE Bias (`E5 × E8` — `W5F`):** Update expert routing bias $b_e \leftarrow b_e + \eta(C_{\text{target}} - \text{load}_e)$ outside backprop (`0` dropped tokens, primal = dual = `3488/25` gap `0` in `W5F`, avoiding aux-loss gradient interference).
- **`(2k-1)` Coherence Guard (`E7` — `W10G`):** When deploying sparse probes / JumpReLU SAEs / routing codebooks, enforce $(2k-1)\mu < 1$ (since $(k-1)\mu < 1$ still triggers false positives `4/5 > 3/5` at `det = 49/125`).
- **L2-Resident Carry-Free AVX-512F Micro-Tiling (`E10` — `68` kernels across `50` Astra repos, median `4.03×`, max `28.77×`, AWQ `21.77×`, FP4-B32 `9.00×`, DeltaNet `9.45×`):** Keep hot dequant tiles + scales strictly inside L2/L3 cache in Structure-of-Arrays (SoA) layout with zero cross-lane carries (preventing the `7.36× -> 2.70×` cache cliff measured in `kinematics-screw`).

### Falsifiable Kill Gate
- **PROMOTE** if dual-bias MoE drops `< 1%` tokens with equal/better LM loss and L2-tiled AVX-512F beats scalar by `>= 4×` bitwise-exact; **KILL** if DRAM bandwidth caps end-to-end CPU `tok/s` gain to `< 1.1×`.

---

## Verification & Handoff Hygiene
- Exact `Fraction`/`int` verification script: `scratch/verify_extranumeric_transfers.py` (`11/11 PASS` under `-I -B`, `-I -O -B`, `-I -B -W error`).
- Zero secrets, zero paid calls, zero model weights in repo (`WEIGHTS=0`), strict `H4` compliant.
