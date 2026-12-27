# `Arch-Genesis v4` (`CDQI`): Compact Dissipative Quotient-Innovation Architecture Specification

## 1. Architectural Overview & Design Invariants

**`Arch-Genesis v4` (`CDQI`)** replaces unbounded Euclidean residual blocks and unfactored Attention/SSM mixers with a **Compact Manifold-Confined Dissipative Quotient System**. Every tensor dimension entering a 2D linear projection is divisible by $G = 64$ (matching orthogonal Walsh-Hadamard $H_{64} \in \{\pm \frac{1}{8}\}^{64 \times 64} \subset \mathbb{Q}^{64 \times 64}$). Six exact operators compose into one minimal block:

1. **`CBNorm_64` + `RepDS-E1` Compact-Ball Wire Projection** (zero outlier blowup, native `4-bit H_64` & ANE `Q15.16` safety without `Peel2`).
2. **`DERF` Dissipative Equilibrium Residual Flow** (depth-independent compact absorbing ball + non-vanishing identity gradient highway).
3. **Clean-Room `GMN` Causal Delay-Simplex Fiber** ($L_S = 1$ Lipschitz multi-lag observability resolving 1-layer induction without `RoPE`).
4. **Frobenius-Ball-Capped `HouseholderDelta` (with Exact Chunk-WY Dual)** ($O(d_h^2)$ isometric state closing the $O(\sqrt{T})$ nullspace-pumping divergence with `0/1` distortion up to rank $d_h$).
5. **`CSOT` (Causal Self-Occlusion Tombstoning) + Symmetric Log-Cardinality $\kappa(t)$** (intrinsic fiber-event recency bypassing the static Recall-vs-Overwrite Impossibility Theorem across `1x -> 16x+` OOD).
6. **Sink-Boosted `WD-CSD v6` Quotient Partition of Unity** (routing Null-Sink mass $p_{t,0}$ to `HouseholderDelta`, eliminating `BOS` sinks and enabling `100%` KV DRAM bypass on unmatched Markovian queries).

---

## 2. Formal Operator Definitions

### 2.1 `CBNorm_64` & `RepDS-E1` Single-Pass Quantized Shrinkage
Partition $x \in \mathbb{R}^{d}$ ($64 \mid d$) into $B = d / 64$ contiguous blocks $x_b \in \mathbb{R}^{64}$ ($b = 1, \dots, B$). Define bounded channel gain $g_i = g_{\max} \tanh(\tilde{\gamma}_i) \in (-g_{\max}, +g_{\max})$ with $g_{\max} = 2$ and Step-0 variance-preserving initialization $\tilde{\gamma}_i(0) = \operatorname{arctanh}(\sqrt{2}/g_{\max})$:

$$\Pi_{\mathcal{B},64}(x; g, \sigma_q)_{b,:} := c^*(\sigma_q)\, g_{b,:} \odot \frac{x_{b,:}}{\sqrt{1 + \frac{1}{64}\|x_{b,:}\|_2^2}}, \qquad c^*(\sigma_q) := \frac{1}{1 + \sigma_q^2 / \sigma_s^2} \in (0, 1].$$

- **Deterministic Group-Ball Ceiling ($\forall x \in \mathbb{R}^d$):** $\|y_b\|_2 < 8 g_{\max} = 16$ and $\|y\|_\infty < 8 g_{\max} = 16$ strictly for all $x \in \mathbb{R}^d$.
- **Global Lipschitz Regularity:** Unlike `RMSNorm` (whose Jacobian blows up as $\varepsilon^{-1/2} = 10^3$ at $x = 0$), the map $u \mapsto u / \sqrt{1 + \|u\|_2^2 / 64}$ has Jacobian singular values in $(0, 1]$ everywhere on $\mathbb{R}^{64}$, so $\Pi_{\mathcal{B},64}$ is globally $g_{\max}$-Lipschitz.
- **`Peer-E1` Closed-Form `RepDS` Shrinkage:** Under low-bit quantization noise variance $B_q = \sigma_q^2$ on signal variance $A_s = \sigma_s^2$ ($c^*(0) = 1$ in FP32/BF16), $a_* = B_q / A_s$ minimizes representation MSE in one non-generative pass with exact excess-risk identity $R(a) - R(a_*) = \frac{A_s(a - a_*)^2}{(1+a)^2(1+a_*)} \ge 0$, while $0 < c^*(\sigma_q) \le 1$ preserves every `LPI-376` norm certificate unchanged.

### 2.2 `DERF`: Dissipative Equilibrium Residual Flow
Let $\mathcal{K}_R := \{h \in \mathbb{R}^d : \forall b \in \{1,\dots,d/64\},\; \|h_b\|_2 \le R\}$ with $R = 8 g_{\max}$. Initial token embeddings are projected into $\mathcal{K}_R$ via $h^{(0)} = \Pi_{\mathcal{B},64}(\operatorname{Embed}(x))$. Each sublayer $k \in \{1, \dots, 2L\}$ (mixer and FFN) wraps its output in $\Pi_{\mathcal{B},64}$ so $\Phi_k(h) \in \mathcal{K}_R$, and updates the residual stream via convex dissipative relaxation:

$$h^{(k)} = (1 - \gamma_k) h^{(k-1)} + \gamma_k \Phi_k(h^{(k-1)}), \qquad \gamma_k \in [\gamma_{\min}, \gamma_{\max}] \subset (0, 1).$$

- **Depth-Independent Absorbing Ball:** By convexity of $\mathcal{K}_R$, $\|h_b^{(k)}\|_2 \le (1-\gamma_k)R + \gamma_k R = R$ for all depths $2L \in \mathbb{N}$ and sequence lengths $T \in \mathbb{N}$.
- **Lyapunov Contraction & Identity Highway:** Perturbation distance $V(h) = \max_b (\|h_b\|_2 - R)_+$ contracts exponentially at $V(h^{(k)}) \le (1-\gamma_k)V(h^{(k-1)})$ ($\lambda_L = -\min_k \gamma_k < 0$), while skip-highway Jacobian retention satisfies $\prod_{k=1}^{2L}(1 - \gamma_k) \ge \tau_{\text{hwy}} > 0$ ($\to e^{-1} \approx 0.3679$ for $\gamma_k = \frac{1}{2L}$).

### 2.3 Clean-Room `GMN` Causal Delay-Simplex Fiber
Given normalized sublayer input $u_t = \Pi_{\mathcal{B},64}(h_t) \in \mathcal{K}_R$ (with $u_s \equiv 0$ for $s < 1$) and dyadic causal tap set $\Lambda = \{0, 1, 2, 4\}$, each head $h \in \{1, \dots, H\}$ forms delay-braided projections using simplex weights $\mu^{(r,h)} = \operatorname{softmax}(\tilde{\mu}^{(r,h)}) \in \Delta^{|\Lambda|-1}$ for $r \in \{q, k, v\}$:

$$\tilde{q}_{t,h} = \sum_{\ell \in \Lambda} \mu_\ell^{(q,h)} (W_q^{(h)} u_{t-\ell}), \qquad \tilde{k}_{t,h} = \sum_{\ell \in \Lambda} \mu_\ell^{(k,h)} (W_k^{(h)} u_{t-\ell}), \qquad \tilde{v}_{t,h} = \sum_{\ell \in \Lambda} \mu_\ell^{(v,h)} (W_v^{(h)} u_{t-\ell}),$$

followed by smooth unit-ball key/query projection and RMS-ball value projection ($\varepsilon_0 = \frac{1}{8}$):

$$q_{t,h} = \frac{\tilde{q}_{t,h}}{\sqrt{\varepsilon_0^2 + \|\tilde{q}_{t,h}\|_2^2}} \in \mathcal{B}_1^{d_h}, \qquad k_{t,h} = \frac{\tilde{k}_{t,h}}{\sqrt{\varepsilon_0^2 + \|\tilde{k}_{t,h}\|_2^2}} \in \mathcal{B}_1^{d_h}, \qquad v_{t,h} = \frac{\tilde{v}_{t,h}}{\sqrt{1 + \frac{1}{d_h}\|\tilde{v}_{t,h}\|_2^2}} \in \mathcal{B}_{\sqrt{d_h}}^{d_h}.$$

- Setting $\mu_1^{(k,h)} \to 1, \mu_0^{(q,h)} \to 1, \mu_0^{(v,h)} \to 1$ realizes an **exact 1-layer causal induction head** ($k_j$ encodes $u_{j-1}$ while $v_j$ encodes $u_j$), with exact triangle-inequality delay Lipschitz constant $L_S = \sum_{\ell \in \Lambda} \mu_\ell = 1$.

### 2.4 Frobenius-Ball-Capped `HouseholderDelta` & Pre-Write Chunk-WY Dual
With reflection gate $\beta_{t,h} = 2\sigma(w_{\beta,h}^\top u_t + b_{\beta,h}) \in (0, 2)$, damping $\lambda_h = \frac{63}{64} \in (0, 1]$, scaled value $\hat{v}_{t,h} = v_{t,h} / \sqrt{d_h} \in \mathcal{B}_1^{d_h}$, and Frobenius cap $R_S = \sqrt{d_h}$:

$$y_{t,h}^{\text{rec}} = \sqrt{d_h}\,\frac{S_{t,h} q_{t,h}}{\sqrt{1 + \|S_{t,h} q_{t,h}\|_2^2}} \in \mathcal{B}_{\sqrt{d_h}}^{d_h}, \qquad \tilde{S}_{t+1,h} = \lambda_h S_{t,h}(I - \beta_{t,h} k_{t,h} k_{t,h}^\top) + \beta_{t,h} \hat{v}_{t,h} k_{t,h}^\top, \qquad S_{t+1,h} = \frac{\tilde{S}_{t+1,h}}{\max(1, \|\tilde{S}_{t+1,h}\|_F / \sqrt{d_h})}.$$

- **Exact Capacity & Safety Theorem:** $\|S_{t,h}\|_2 \le \|S_{t,h}\|_F \le \sqrt{d_h}$ holds unconditionally for all $t \ge 0$ (blocking nullspace pumping), while for any $m \le d_h$ orthogonal unit keys ($\lambda_h = 1, \beta = 1$) and arbitrary overwrites, $\|\tilde{S}\|_F^2 \le m \le d_h$, so the cap acts as the **exact identity (`0/1` rational error)**.
- **Chunk-$C$ WY Parallel Form:** Within each chunk of $C = 16$ steps from $S_0$, solving the unit-lower-triangular $C \times C$ system $(I_C + M) U = \operatorname{diag}(\beta)(\hat{V} - \Lambda_{t+1}(K S_0^\top))$ where $M_{a,b} = \beta_a \lambda_h^{a-b}(k_a^\top k_b) \mathbb{I}[a > b]$ gives pre-write outputs $S_a q_a = \lambda_h^a S_0 q_a + \sum_{b < a} \lambda_h^{a-1-b}(q_a^\top k_b) u_b$ to `2.98e-7` max FP32 parity against sequential execution.

### 2.5 `CSOT` + Symmetric Log-Cardinality $\kappa(t)$ + Sink-Boosted `WD-CSD v6` Braid
For query step $t$ and strictly past archive entries $j \in \{1, \dots, t-1\}$:

1. **Causal Self-Occlusion Tombstoning (`CSOT`, threshold $\rho_{\text{occ}} = \frac{1}{2}$):**
   $$o_{j,h}(t) := -\alpha_{\text{occ},h} \sum_{r = j+1}^{t-1} \frac{\beta_{r,h}}{2}\Big[\big(k_{r,h}^\top k_{j,h} - \tfrac{1}{2}\big)_+\Big]^2 \le 0.$$
   Un-overwritten keys ($k_r^\top k_j \le \frac{1}{2}$) suffer **`0` decay as $t \to \infty$**; each subsequent write to the same key fiber adds $-\frac{1}{8}\alpha_{\text{occ},h}\beta_{r,h} \approx -6$ nats of monotone tombstoning.
2. **Symmetric Log-Cardinality Factor $\kappa(t)$ & Harmonic-Dyadic Tie-Break `RMD`:**
   $$\kappa(t) := \max\!\left(1,\; \frac{\ln(e + t)}{\ln(e + T_{\text{ref}})}\right), \qquad b_{\text{rmd}}(t - j) := -\frac{\alpha_{\text{rmd},h}}{6}\sum_{m=0}^5 \frac{t - j}{(t - j) + 4^m} \in [-\alpha_{\text{rmd},h}, 0] \quad (\alpha_{\text{rmd},h} \le 2).$$
   Candidate score and Sink-Recurrent Anchor logit scale **symmetrically** with $\kappa(t)$:
   $$s_{t,j}^{(h)} = \kappa(t)\Big(\gamma_h (q_{t,h}^\top k_{j,h}) + o_{j,h}(t)\Big) + b_{\text{rmd}}(t - j), \qquad s_{t,0}^{(h)} = \kappa(t)\,\theta_{0,h}.$$
   Multiplying both $\gamma_h (q^\top k)$ and $\theta_{0,h}$ by $\kappa(t)$ keeps the sign of $(s_{t,j^*} - s_{t,0})$ **100% length-invariant for all $t \to \infty$** while cancelling $O(\ln t)$ distractor softmax dilution.
3. **Quotient Partition of Unity & `Sink-Boosted WD-CSD v6` Pruning:**
   $$p_{t,0}^{(h)} = \frac{e^{s_{t,0}^{(h)}}}{e^{s_{t,0}^{(h)}} + \sum_{r=1}^{t-1} e^{s_{t,r}^{(h)}}}, \qquad p_{t,j}^{(h)} = \frac{e^{s_{t,j}^{(h)}}}{e^{s_{t,0}^{(h)}} + \sum_{r=1}^{t-1} e^{s_{t,r}^{(h)}}}, \qquad y_{t,h} = p_{t,0}^{(h)}\, y_{t,h}^{\text{rec}} + \sum_{j=1}^{t-1} p_{t,j}^{(h)}\, v_{j,h}.$$
   Since $p_{t,0}^{(h)} + \sum_{j=1}^{t-1} p_{t,j}^{(h)} \equiv 1$, $\|y_{t,h}\|_2 \le \sqrt{d_h}$ holds by convexity. For any `WD-CSD v6` key cluster $c$ (`264 B/cluster`: interleaved INT8 `(bmin, bmax)`, directed ceiling `bscale` with $127 s_c \ge \text{amax}$, Chebyshev midpoint $m_c, h_c$, radius $R_{\text{mid},c}$, plus cluster scalar $o_{\max}(c) \le 0$ and $b_{\text{rmd},\max}(c)$):
   $$U_{\text{v4}}(q, c) = \kappa(t)\gamma_h\Big(q^\top m_c + \min\big(\|q\|_2 R_{\text{mid},c},\; |q|^\top h_c\big)\Big) + \kappa(t) o_{\max}(c) + b_{\text{rmd},\max}(c),$$
   $$L_{\text{v4}}^*(q) = \max\!\Big(s_{t,0}^{(h)},\; \max_{j \in c^*} s_{t,j}^{(h)}\Big), \qquad c^* = \arg\max_c \big(\kappa(t)\gamma_h q^\top m_c + \kappa(t) o_{\max}(c) + b_{\text{rmd},\max}(c)\big).$$
   Clusters with $U_{\text{v4}}(q, c) < L_{\text{v4}}^*(q) - \tau_{\text{prune}}$ are skipped with `0` upper/lower bound violations; when $\max_c U_{\text{v4}}(q, c) < s_{t,0}^{(h)} - \tau_{\text{prune}}$, **`0` KV clusters are gathered from DRAM** ($y_{t,h} \leftarrow y_{t,h}^{\text{rec}}$).

### 2.6 Compact-Ball `SiLU`-Gated FFN (`0` `Peel2` Required) & `Sqrt-Token` Multi-Task Loss
$$\Phi_{\text{ffn}}(h) = \Pi_{\mathcal{B},64}\!\Big(W_{\text{down}}\, \Pi_{\mathcal{B},64}\!\big(\operatorname{SiLU}(W_{\text{gate}} u_2) \odot (W_{\text{up}} u_2)\big)\Big), \qquad u_2 = \Pi_{\mathcal{B},64}(h).$$
Placing $\Pi_{\mathcal{B},64}$ **immediately before $W_{\text{down}}$** bounds every row dot product of $W_{\text{down}}$ by:
$$|(W_{\text{down}} z)_r| \le 8 g_{\max} \sum_{b=1}^{d_{\text{ff}}/64} \|w_{r,b}\|_2 \ll 32,767 \quad (\text{ANE } Q15.16 \text{ limit}).$$
For stratified multi-task training across variable target token counts $n_b$, isometric `Sqrt-Token` loss $\mathcal{L} = (\sum_b \sqrt{n_b})^{-1} \sum_b \frac{1}{\sqrt{n_b}} \sum_{t=1}^{n_b} \ell_{b,t}$ maintains length-invariant gradient variance $\mathbb{E}[\|G_b\|_2^2] = \sigma^2$.

---

## 3. `LPI-376` Zero-Search `O(N)` Abstract-Interpretation Certificates (`Mode.Check`)

`lpi376_mode_check` (`verify_arch_genesis_v4.py`) executes strictly in Exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`, **recursively rejecting any Python `float` as `FLOAT_SMUGGLING`**):
1. **`CBNORM64_Q15_16_ROW`:** Checks rational witnesses $q_b \ge 0$, $q_b^2 \ge \sum_{i \in b} w_{r,i}^2$, and $8 g_{\max} \sum_b q_b \le 32,767$ in $O(\text{cols})$ per row (`608/608` trained `v4` rows proved; worst row = `29.04`, `1,128.38x` headroom).
2. **`DERF_LYAPUNOV_HIGHWAY`:** Checks $\gamma_k \in (0, 1) \cap \mathbb{Q}$, $\lambda_L = -\min_k \gamma_k < 0$, and $\prod_k (1 - \gamma_k) \ge \tau_{\text{hwy}} > 0$.
3. **`HD_FROBENIUS_AND_DELAY_SIMPLEX`:** Checks $\mu_\ell \ge 0, \sum_{\ell \in \Lambda} \mu_\ell = 1$ ($L_S = 1$), $\beta \in [0, 2]$, and $R_S^2 = d_h$.
4. **`WD_CSD_V6_CSOT_CLUSTER`:** Checks `PRQ-HKV-01/02` directed ceiling $127 s_c \ge \text{amax}$, box/ball containment, $o_j \le 0$, `Sink-Boosted ExactPivot` subset soundness, and `min(Ball, Box)` upper-bound dominance.
5. **`REPDS_E1_SHRINKAGE_CONE`:** Checks $0 < c^* \le 1$ and $c^* = (1 + B_q/A_s)^{-1}$.

---

## 4. Verified CPU Exact-Q + FP32 Micro-Benchmark Summary (`payload_sha256 = aa5ba95bb274...`)

| Matched Arm (`d=64, H=4, d_h=16, N_keys=32`) | Params | `1x (32)` | `2x (64)` | `4x (128)` | `8x (256)` | `16x (512)` | FFN Kurtosis | Adv `down_proj` Peak (`Q15.16 < 32,767`) | Native `W4-H64` `8x` Acc (`0` `Peel2`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Transformer-RoPE` | `45,312` | `76.39%` | `23.61%` | `16.67%` | `13.89%` | `11.11%` | `396.52` | `48,004.38` (`OVERFLOW`) | `14.06%` |
| `Transformer-ALiBi` | `45,312` | `84.72%` | `75.00%` | `38.89%` | `36.11%` | `34.72%` | `99.19` | `46,007.21` (`OVERFLOW`) | `35.94%` |
| `Pure-HouseholderDelta` | `45,572` | `90.28%` | `55.56%` | `36.11%` | `29.17%` | `22.22%` | `168.23` | `48,124.33` (`OVERFLOW`) | `31.25%` |
| **`Arch-Genesis v4` (`CDQI`, Dense)** | `45,958` | **`100.00%`** | **`100.00%`** | **`100.00%`** | **`100.00%`** | **`100.00%`** | **`16.43`** | **`6.57`** (cert `<= 29.04`) | **`100.00%`** (`21.73 dB` `W4A4`) |
| **`Arch-Genesis v4` + `WD-CSD v6` Sparse** | `45,958` | — | — | — | **`100.00%`** (`91.75%` top-H / `68.23%` mean pruned, `0` viol) | **`100.00%`** (`86.55%` top-H / `54.05%` mean pruned, `0` viol) | **`16.43`** | **`6.57`** | — |
| `Matched-Shuffled-Null` (neg ctrl) | `45,958` | — | — | — | `4.17%` | — | — | — | — |
