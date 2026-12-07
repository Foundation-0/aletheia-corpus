# Reverse Functor Derivation: $\mathcal{T}^{-1}_{\mathrm{Gemma4} \to \mathrm{Qwen2.5}}$ & **`SiliQwen 1.0`**

**Track:** `TRACK-S182C` (`EXP-Q77`)  
**Upstream Forward Functor:** `$HOME/Projects/expedition/track-s182-gemma4-siliquant-s1/QWEN_TO_GEMMA4_FUNCTOR_FULL.md`  
**Target Flagship Release:** `SiliQwen 1.0` (`Qwen/Qwen2.5-1.5B` $\to$ `siliquant-hf-v1`, target HF `ahrazzle/SiliQwen-1.0`, GitHub `Moissanite-Labs/siliqwen`)

---

## 1. Executive Summary

Forward functor analysis (`S182`) showed why `Gemma-4-E2B` achieves higher natural isotropy under `SiliQuant A_16-BlockH4` than `Qwen2.5-1.5B`:
1. `Gemma-4` possesses four native `RMSNorm` barriers (`post_attention`, `post_feedforward`, `q_norm`, `k_norm`), unit-variance `v_norm` (scale-free softmax/V), explicit FP32 residual `layer_scalar` valves, and **unit-gain** residual norms where `embed_scale = sqrt(h)`.
2. By contrast, `Qwen2.5-1.5B` lacks internal `q/k/v_norm`, ships quantized with unweighted or `QuadLPT-SharedNorm` (`colscale_fp32_bits`) columns, and exhibits **21 rank-4 attention needles** (`cos_max_r4 in [0.6234, 0.9009]` across `L04, L17, L20, L21, L23, L24, L25` `{q, k, v}_proj`) in `track-s179-lora-a16-tomography/cpu_prep_measurements.json`!
3. Crucially, the shipped `QuadLPT-SharedNorm` needles trace to `colscale_fp32_bits`: dividing decoded weights by per-column scales injects an anisotropic column envelope into unweighted $(W - W_q)$, raising `cos_max_r4` up to `0.9009`, whereas exact pre-quantization gauge equilibration removes scale spikes **without** `colscale_fp32_bits` (`+0 B`, `0.0` drift before quantization).

The reverse functor $\mathcal{T}^{-1}_{\mathrm{Gemma4} \to \mathrm{Qwen2.5}}$ imports every structural advantage of `Gemma-4` back into `Qwen2.5-1.5B` at **`+0 B` architecture overhead** and **`100%` drop-in `Qwen2ForCausalLM` / `SiliquantForCausalLM` compatibility**.

---

## 2. Angle A: Exact Zero-Overhead Gauge Group $\mathcal{G}_{\mathrm{Qwen2}}$ `(G1..G4)`

Any valid gauge $g \in \mathcal{G}_{\mathrm{Qwen2}}$ must satisfy exact functional equivalence across all inputs $x$:
$$f_{\theta}(x) \equiv f_{g \cdot \theta}(x), \qquad \Delta_{\mathrm{FP64}} = 0.0, \qquad \Delta_{\mathrm{FP32}} \le 10^{-5},$$
while preserving `tie_word_embeddings=True` (`embed_tokens.weight` aliased to `lm_head.weight`).

### 2.1 `(G1)` BF16-Exact Pre-Attention Gauge (`input_layernorm` $\leftrightarrow$ `{q, k, v}_proj`)
`Qwen2RMSNorm` computes $y = \frac{x}{\|x\|_{\mathrm{rms}}} \odot \gamma_{\mathrm{in}}$ with `gamma_in` stored in `bfloat16` (`min=-0.789, max=8.188` on `Qwen2.5-1.5B`).
For optimal equilibration scaling
$$d_{\mathrm{in}, j} = \mathrm{clamp}\!\left(\left(\frac{\mathbb{E}[x_j^2] + \epsilon}{\bar{W}_{\mathrm{attn}, j}^2 + \epsilon}\right)^{1/4},\; 0.1,\; 10.0\right), \quad \bar{W}_{\mathrm{attn}, j}^2 = \frac{\sum_i W_{q,ij}^2 + \sum_i W_{k,ij}^2 + \sum_i W_{v,ij}^2}{d_q + d_k + d_v},$$
where expectations come **strictly from disjoint `WT2-validation` slices**, naive floating-point division `gamma / d_in` introduces BF16 norm rounding error, and tiny weights (`|gamma_j| < 1e-4`) diverge under inversion.
We eliminate both hazards via **BF16-exact norm folding**:
$$M = \{j : |\gamma_{\mathrm{in}, j}| \ge 10^{-4}\}, \qquad \tilde{\gamma}_{\mathrm{in}, j} = \begin{cases} \mathrm{bf16}(\gamma_{\mathrm{in}, j} / d_{\mathrm{in}, j}) & j \in M, \\ \gamma_{\mathrm{in}, j} & j \notin M, \end{cases}$$
$$d_{\mathrm{in}, j}^{\mathrm{ex}} = \begin{cases} \gamma_{\mathrm{in}, j} / \mathrm{fp32}(\tilde{\gamma}_{\mathrm{in}, j}) & j \in M, \\ 1.0 & j \notin M, \end{cases} \qquad W_p' = W_p \, \mathrm{diag}(d_{\mathrm{in}}^{\mathrm{ex}}), \quad p \in \{q, k, v\}.$$
Because $\tilde{\gamma}_{\mathrm{in}, j} \cdot d_{\mathrm{in}, j}^{\mathrm{ex}} = \gamma_{\mathrm{in}, j}$ holds cleanly against the actual BF16-stored norm weight, forward passes suffer **zero BF16 norm truncation drift**, and the transformed calibration second moment is $\mathbb{E}[(y'_j)^2] = \mathbb{E}[y_j^2] / (d_{\mathrm{in}, j}^{\mathrm{ex}})^2$.

### 2.2 `(G2)` BF16-Exact Pre-MLP Gauge (`post_attention_layernorm` $\leftrightarrow$ `{gate, up}_proj`)
Identical BF16-exact equilibration between `post_attention_layernorm.weight` (`min=-0.000, max=5.562`) and `{gate_proj, up_proj}` input columns ($W_{\mathrm{gate}}' = W_{\mathrm{gate}} D_{\mathrm{mlp}}^{\mathrm{ex}}$, $W_{\mathrm{up}}' = W_{\mathrm{up}} D_{\mathrm{mlp}}^{\mathrm{ex}}$). Notice `SiLU` acts elementwise after linear projection, so pre-projection column scaling on `gate_proj` and `up_proj` leaves residual streams and `down_proj` invariant.

### 2.3 `(G3)` Half-Split RoPE-Commuting $Q \leftrightarrow K$ Pair Scale Gauge
**Architecture Correction:** In HuggingFace `Qwen2Attention` (`d_h = 128`, `12` Q heads, `2` KV heads, `6:1` GQA), `rotate_half(x)` pairs indices `(k, k + d_h/2) = (k, k + 64)` for $k \in \{0, \dots, 63\}$ (with identical RoPE frequency $\theta_k$ on both coordinates), **not** interleaved pairs `(2k, 2k+1)`.
Since $R(\theta_k) \in SO(2)$ commutes with isotropic $2 \times 2$ dilation $s_{g,k} I_2$ on `(k, k+64)`, scaling within each GQA group $g \in \{0, 1\}$ ($h \in \{6g, \dots, 6g+5\}$) and each RoPE plane $k \in \{0, \dots, 63\}$:
$$q'_{h, (k, k+64)} = s_{g,k}\, q_{h, (k, k+64)}, \qquad k'_{g, (k, k+64)} = s_{g,k}^{-1}\, k_{g, (k, k+64)},$$
gives exact pre-softmax invariance:
$$\big(R(\theta_k) q'_{h,(k,k+64)}\big)^\top \big(R(\theta_k) k'_{g,(k,k+64)}\big) = \big(R(\theta_k) q_{h,(k,k+64)}\big)^\top \big(R(\theta_k) k_{g,(k,k+64)}\big).$$
Both weight rows and biases `(W_q, b_q)` scale by $s_{g,k}$ and `(W_k, b_k)` by $s_{g,k}^{-1}$, with optimal output-pair equilibration
$$s_{g,k} = \mathrm{clamp}\!\left(\left(\frac{\mathbb{E}[k_{g,k}^2 + k_{g,k+64}^2]}{\frac{1}{6}\sum_{h=6g}^{6g+5}\mathbb{E}[q_{h,k}^2 + q_{h,k+64}^2] + \epsilon}\right)^{1/4},\; 0.2,\; 5.0\right).$$
This emulates `Gemma-4` `q_norm / k_norm` head-pair balancing at `+0 B`, `0` FLOPs.

### 2.4 `(G4)` $O(128)$ Walsh–Hadamard + Diagonal Head Gauge (`v_proj` $\leftrightarrow$ `o_proj`) & $H_4$ Cancellation Fix
Inside each attention head $h$ of group $g = \lfloor h/6 \rfloor$, attention mixing multiplies $v_{g,t}$ by scalar weights $\alpha_{h,t}$ and sums linearly before `o_proj` block $W_{o,h} \in \mathbb{R}^{1536 \times 128}$:
$$\sum_t \alpha_{h,t} W_{o,h} (W_{v,g} y_t + b_{v,g}) = \sum_t \alpha_{h,t} \big(W_{o,h} D_{v,g} H_{128}\big) \big(H_{128}^\top D_{v,g}^{-1} (W_{v,g} y_t + b_{v,g})\big),$$
where $H_{128} = H_{128}^\top = H_{128}^{-1} \in O(128)$ is the normalized $128 \times 128$ Sylvester Walsh–Hadamard matrix and $D_{v,g}$ equilibrates `v_proj` output variance against mean GQA column norms of `o_proj`:
$$d_{v,g,c} = \mathrm{clamp}\!\left(\left(\frac{\mathbb{E}[v_{g,c}^2] + \epsilon}{\frac{1}{6}\sum_{h=6g}^{6g+5}\frac{1}{1536}\sum_{i=1}^{1536} W_{o,i,128h+c}^2 + \epsilon}\right)^{1/4},\; 0.1,\; 10.0\right).$$

**Critical Algebraic Cancellation Discovery:** In `siliquant-hf-v1`, `"block_h4"` quantization applies $Q_{\mathrm{BlockH4}} = I_{32} \otimes H_4$ along input dimension $128$. Because $H_{128} = H_{32} \otimes H_4$ and $H_4^2 = I_4$, quantizing $W_{o}' = W_o D_v H_{128}$ with `rotation="block_h4"` **cancels the inner $H_4$ factor** back to $H_{32} \otimes I_4$, degrading local 4-channel mixing! Setting `siliquant_layer_map[o_proj]["rotation"] = "axis"` AFTER baking $H_{128}$ preserves **full 128-dimensional Walsh–Hadamard isotropy** inside `W_o'` while eliminating runtime `Block-H4` rotation on `o_proj` (`0` runtime extra FLOPs). Meanwhile `v_proj` receives $H_{128}^\top$ on its *output* rows (dimension 256) and keeps `"block_h4"` on its orthogonal *input* columns (dimension 1536), so no cancellation occurs on `v_proj`.

### 2.5 Exact Obstruction for Global Residual $H_{1536}$ (Law 5 Honesty)
Can an orthogonal matrix $Q \in O(1536)$ be conjugated across the full residual stream (`embed_tokens` $\leftrightarrow$ `layers` $\leftrightarrow$ `model.norm` $\leftrightarrow$ `lm_head`) at `+0 B`?
**No — it is algebraically obstructed:**
1. `Qwen/Qwen2.5-1.5B` has `tie_word_embeddings=True` (`embed_tokens.weight` and `lm_head.weight` share the identical storage pointer).
2. `model.norm.weight` ($\gamma_{\mathrm{final}}$) is highly non-constant (`min=0.0049, max=8.8750, mean=3.4600, std=0.5206`, `~1811x` dynamic range on `Qwen2.5-1.5B`).
3. Conjugating residual coordinates $x \mapsto Q x$ leaves $W_{\mathrm{embed}} \mapsto W_{\mathrm{embed}} Q^\top$, which forces the output norm layer to satisfy $Q\, \mathrm{diag}(\gamma_{\mathrm{final}})\, Q^\top = \mathrm{diag}(\gamma_{\mathrm{final}})$ if `lm_head` remains tied — false for any Hadamard/dense $Q \in O(1536)$ because $\gamma_{\mathrm{final}}$ has distinct entries. Absorbing $\mathrm{diag}(\gamma_{\mathrm{final}}) Q^\top$ into `lm_head` separately would force untying `lm_head`, adding $151{,}936 \times 1536 \times 2\,\mathrm{B} = 466{,}747{,}392\,\mathrm{B} = +445.13\,\mathrm{MiB}$ of sidecar memory. Thus we preserve `tie_word_embeddings=True` (`+0 B`) and explicitly record global residual rotation as obstructed.

---

## 3. Angle B: Activation-Weighted Optimal $s_g^*$ (`+0 B` Storage)

Under SiliQuant `A_16`, each group of 128 rotated weights $x_{i,g} = (W_{i,g} Q_{\mathrm{rot}}) \in \mathbb{R}^{128}$ is scaled by $s_g \in \mathbb{F}_{16}$ and snapped to $C_{16}$ (`||y||^2 <= 16` + SECDED parity, with sparse CSR overflow above `[-16, 15]`). Standard unweighted `s_g^{\max}` ignores coordinate importance $\mathbb{E}[x_j^2]$ and induces CSR bloat when $\alpha_g < 1$.
For each group `(row i, col-group g)` across transformed inputs $\tilde{x}$:
$$\alpha_g^* = \arg\min_{\alpha \in \{0.88, 0.94, 0.98, 1.00, 1.03\}} \sum_{j=0}^{127} a_{g,j} \left(W_{i,g,j} - \big(Q_{A_{16}}(x_{i,g};\, \alpha s_g^{\max}) Q_{\mathrm{rot}}^\top\big)_j\right)^2$$
subject to the **strict CSR overflow guard**
$$\mathrm{ov}\big(y(\alpha)\big) \le \max\big(\mathrm{ov}(y_{\mathrm{base}}),\; 1\big),$$
where $a_{g,j}$ denotes post-gauge expected squared activation covariance collected strictly from `WT2-validation` (`wt2_act_cal`, disjoint from `wt2_val_guard` and all test splits). Keeping `max_ov_per_group = 1` prevents CSR overflow explosion (`bpw <= 5.2055`) at **`+0 B` metadata cost**.

---

## 4. Angle C: Expanded `L10..26` Laminar Basin + `down_proj` (`8960`-Wide FFN Write Surface)

Direct measurement from `track-s179-lora-a16-tomography/cpu_prep_measurements.json` across `L00..27` proves why `L10..23` stopped conservatively early:
- **Early Boundary Edge (`L00..09`):** `gen step_norm_rel` falls from `18.9345` (`L00`), `1.6842` (`L01`) down to `0.3810` (`L09`); `cd step_norm_rel` falls from `15.8958` (`L00`) to `0.3938` (`L09`). Kept **100% frozen** (also enabling the `35.71%` prefix hoist).
- **Classic Mid-Stack (`L10..23`):** `cd step_norm_rel in [0.3067, 0.4549]` (mean `0.3803`), `cd state_turn in [0.0424, 0.0850]` (mean `0.0613`).
- **Late Laminar Extension (`L24..26`):** `cd step_norm_rel = [0.3792, 0.3315, 0.3545]` (mean `0.3551`, **even more laminar** than `L10..23`!), `cd state_turn = [0.0361, 0.0311, 0.0328]`, `gen step_norm_rel = [0.4270, 0.4059, 0.4064]`.
- **Exit Unembedding Cliff (`L27`):** `gen step_norm_rel = 0.9598`, `gen state_turn = 0.6139`, `cd step_norm_rel = 1.0269`, `cd state_turn = 0.7380` (`x_in = 274.94 -> dx = 263.59`). Kept **100% frozen**!

Extending the steerable submanifold to **`L10..26`** (`17` layers) and adding low-rank **`mlp.down_proj`** (`1536 x 8960` FFN residual write matrix, `41,984` rank-4 params/layer) alongside `{q_proj, o_proj}` (`24,576` rank-4 params/layer) yields `51` steerable matrices (`d_lora = 1,131,520`) folded **100% into the discrete `A_16` integer lattice** via `+0 B` `FT_PIWL`.

---

## 5. Angle D: Native Continuous Valves (`RMSNorm gamma + q/k/v.bias`)

Every `Qwen2DecoderLayer` already stores continuous unquantized parameters outside `A_16`:
- `input_layernorm.weight` (`1536`), `post_attention_layernorm.weight` (`1536`)
- `self_attn.{q, k, v}_proj.bias` (`1536 + 256 + 256 = 2048`)

Across `L10..26` (`17` layers), these sum to **`87,040` native continuous parameters** (`5,120 / layer`, saved directly in BF16 `model.safetensors`, `+0 B` sidecar, $\eta_{\mathrm{Voronoi}} \equiv 0$). During ES:
1. Perturbations `v_eps` are drawn from `Plastic_PhiD_QMC`, normalized per valve tensor scaled by `max(rms(theta_v), 0.05) * sigma_valve`, and evaluated **without mutating weights** in exact pair-batched `(2*P)` forward hooks (computing `RMSNorm` directly from `inp[0]` so near-zero norm weights never trigger division).
2. Accepted updates accumulate into persistent FP32 `EF_valve`, snap cleanly to `bfloat16` parameter storage, and store `EF_valve = target - param.data.float()`, preserving exact bit-level reload parity with zero drift.

---

## 6. Angle E: Hoisted `L0..9` (`35.71%` Compute Cut) + `Plastic_PhiD_QMC`

Hoisting `L0..9` forward states once per fixed training batch skips `10/28` transformer blocks across all `2 * P = 12` antithetic pair perturbations per iteration (`~1.556x` theoretical suffix ratio, gated at `>= 1.35x` empirical GPU speedup and `<= 1e-5` logit parity). Saved compute enables deep co-evolution of `L10..26` `A_16` matrices and continuous valves under `Plastic_PhiD_QMC` and strict OOD-safe validation clamping (`WT2VAL_DRIFT_CAP = 0.10`, `GSM_CAL_TOL = 0.002`).
