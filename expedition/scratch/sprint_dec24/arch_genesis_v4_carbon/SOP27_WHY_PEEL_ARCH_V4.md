# SOP-27 Retrodictive Future-Back Inversion & T1-T4 Recursive "Why?" Peel (`Arch-Genesis v4`)

## 1. Future-Back Inversion (2030 Post-Transformer Vantage Point)

Standing in a solved **2030 cross-silicon sequence architecture**—where models extrapolate cleanly from short training windows (`1x`) to `16x+` context lengths at $O(1)$ expected KV memory traffic per routine step, execute natively in `4-bit` Walsh-Hadamard (`H_64 + S63-4b / TFP6 IH-4`) arithmetic without post-hoc outlier repair (`0` `Peel2` passes), never overflow fixed-point accumulators (`0` ANE `Q15.16` `32,767` violations), and ship with zero-search $O(N)$ static abstract-interpretation proof certificates (`LPI-376`)—why did **both** 2024–2026 Softmax Transformers and 2024–2026 State-Space Models / Linear RNNs fail?

Viewed backward from 2030, Attention and SSMs were not opposite architectures; they were **dual degenerate projections of one unfactored system**. Each discarded half of a mathematical conservation law while allowing internal signals to evolve in unbounded Euclidean space $\mathbb{R}^d$ under extrinsic wall-clock indexing.

---

## 2. Recursive "Why?" Peeling (`T1 -> T2 -> T3 -> T4` Bedrock Sieve)

### T1 — Surface Symptoms (Empirical Failure Modes Across Verified Findings)
- **Softmax Transformers (`LlamaRoPE`, `ALiBi`, `Dory` full-attn / `MLP`):**
  1. Dense $O(T)$ KV reads per token decode ($O(T^2)$ prefill) and anisotropic outlier spread (`12x–65x` channel skew breaking spherical ball pruning `WD-CSD v5.1` to `99.87%` kept).
  2. Severe activation kurtosis (`99.2–396.5` excess kurtosis in matched micro-benchmarks; `A_spike = 160` on `23/23` `Dory 2.0 4B` `relu^2` `down_proj` layers causing `S_l1 = 35,507..71,724.36 > 32,767` ANE `Q15.16` overflow and requiring post-hoc `Peel2` spike peeling).
  3. Catastrophic `1x -> 8x+` OOD extrapolation failure (`RoPE` drops `76.39% -> 13.89%` at `8x`; `ALiBi` drops `84.72% -> 36.11%` at `8x`).
  4. Multi-layer induction grokking bottleneck (`12K–16K` steps required to compose 2-layer shift-and-match circuits; `98.44%` attention-sink collapse in `Stage-3 v3.1` `H3` when entropy regularization fights un-anchored softmax).
- **SSMs / Linear-RNNs / Pure `HouseholderDelta` (`S_{t+1} = S_t(I - \beta_t k_t k_t^\top) + \beta_t v_t k_t^\top`):**
  1. Sharp associative recall cliff once active distinct bindings $N_{\text{bind}}$ exceed head state rank $d_h$ (`90.28%` at `1x` [`8 < 16` keys] collapsing to `29.17%` at `8x` [`32 > 16` keys] and `22.22%` at `16x`).
  2. Uncertifiable infinite-horizon norm growth under adversarial rank-deficient writes when undamped ($\lambda_h = 1$).

### T2 — Mechanism Peel (*Why do these dual symptoms arise?*)
- **Why does Softmax Attention manufacture `A_spike` outliers, collapse on `8x` OOD, and scan $O(T)$ keys?**
  - *Why 2a (Un-anchored Simplex Constraint):* Standard Softmax enforces $\sum_{j=1}^{t-1} p_{t,j} = 1$ even on routine Markovian tokens (~80%+ of language modeling steps) where **no** episodic retrieval is needed. To emit a no-op, heads inflate a `BOS` sink token to massive norm so it absorbs unused probability mass while cancelling in `W_o`—creating extreme activation kurtosis and breaking low-bit `H_64` quantization.
  - *Why 2b (Extrinsic Wall-Clock Lag Addressing):* Attention scores memory using extrinsic token-index lag $\Delta t = t - j$ (`RoPE` rotations $\cos(\omega_i \Delta t)$ or `ALiBi` linear penalties $-m_h \Delta t$) rather than intrinsic key-overwrite events.
  - *Why 2c (Degree-2 Unbounded FFN Wires):* Gated/squared FFNs (`relu^2`, `SwiGLU`) multiply two unbounded linear projections and feed the degree-2 product directly into `down_proj` without compact manifold projection.
- **Why does an SSM / `HouseholderDelta` hit an unbreakable recall cliff AND fail static infinite-horizon certification?**
  - *Why 2d (Single Fixed-Rank Quotient State):* It forces both predictable Markovian dynamics and arbitrary high-entropy episodic key-value bindings into one fixed $d_h \times d_h$ matrix $S_t$, discarding the history quotient fiber.
  - *Why 2e (Inhomogeneous Nullspace Pumping):* Although the homogeneous Householder factor $H_t = I - \beta_t k_t k_t^\top$ satisfies $\|H_t\|_2 \le 1$ for $\|k_t\|_2 \le 1, \beta_t \in [0, 2]$, the forced recurrence $S_t = S_{t-1} H_t + \beta_t v_t k_t^\top$ is **not** bounded in Frobenius or spectral norm at $\lambda_h = 1$!

### T3 — Exact Operator Impossibility Peel (*Three Formal Obstructions*)

1. **Obstruction A — `H2` / Fiber-Unidentifiability Cliff & Uncapped Nullspace-Pumping Counterexample (SSMs):**
   - *Fiber Collision Floor (`Dec 25 T0 #1` / clean-room `GMN` SI 3 `H2` Lower Bound):* Any fixed-rank state map $S: \mathcal{X}^* \to \mathbb{R}^{d_h \times d_h}$ has rank $\le d_h$. Once $N_{\text{bind}} > d_h$ linearly independent/distinct key bindings occur, two histories $x, x'$ with target values $v \neq v'$ collide on the quotient fiber ($S(x) = S(x')$), forcing every readout $\hat{F}$ to suffer worst-case error:
     $$\inf_{\hat{F}} \max_{u \in \{x, x'\}} \|\hat{F}(S(u)) - F(u)\|_\infty \ge \frac{1}{2}\|v - v'\|_\infty.$$
   - *Exact-$\mathbb{Q}$ Nullspace-Pumping Counterexample (Uncapped `HouseholderDelta`):* For $d_h = 4, \lambda_h = 1, \beta_t = 1$, writing identical unit value $v_t = e_1$ onto unit rational keys chosen sequentially in $\ker(S_{t-1})$ (`e_1, e_2, e_3, e_4, (1/2,-1/2,1/2,-1/2), (1/2,-1/2,-1/2,1/2), (1/2,1/2,-1/2,-1/2)`) satisfies $S_{t-1} k_t = 0$ at every step $t$, yielding exact unbounded growth $\|S_t\|_F^2 = \|S_t\|_2^2 = t \in \{1, 2, 3, 4, 5, 6, 7, \dots\} \to \infty$ (`verify_arch_genesis_v4.py` Suite 1B).

2. **Obstruction B — The Static Positional-Encoding Recall-vs-Overwrite Impossibility (Static KV Attention):**
   - Consider *any* static lag-biased attention score $s_{t,j} = \gamma(q_t^\top k_j) + b(t - j)$ with bounded content term $|\gamma(q_t^\top k_j)| \le \Gamma$ and monotone non-increasing bias $b: \mathbb{N} \to (-\infty, 0]$, $b(1) = 0$.
   - **(i) Long-Horizon Recall** of an un-overwritten binding at lag $T$ over a recent distractor at lag $1$ requires $b(T) > -\Gamma$.
   - **(ii) Multi-Overwrite Separation** of $M$ writes to the *same* key $k$ at lags $1 \le \Delta t_1 < \dots < \Delta t_M \le T$ (where $\gamma q_t^\top k$ cancels identically across all $M$ copies!) by margin $\delta > 0$ per overwrite requires telescoping sum $b(T) \le b(\Delta t_M) - b(\Delta t_1) \le -(M - 1)\delta$.
   - **Contradiction:** Whenever $M > 1 + \Gamma / \delta$, **no static function $b(\Delta t)$ can satisfy both $-\Gamma < b(T)$ and $b(T) \le -(M-1)\delta$**. `ALiBi` violates (i) at `4x–16x` OOD; `NoPE` and bounded static decays violate (ii) under repeated overwrites; `RoPE` violates translation/scale invariance outside $T_{\text{train}}$.

3. **Obstruction C — Unbounded Euclidean Wire & Multi-Task Gradient Variance Bombs (Silicon & Training):**
   - Post-RMSNorm degree-2 FFN intermediates $z = \operatorname{relu}^2(W_{\text{up}} u)$ grow as $O(d \|\gamma\|_\infty^2 \|W_{\text{up}}\|_2^2)$ (`46,007–48,124 > 32,767` in `d=64` stress at `max|gamma|=54.5`; `71,724.36` in `Dory L3.down_proj`).
   - In mixed-length multi-task training (`Stage-3 v3.1` RTX 3080 autopsy), token-mean weighting $\propto n_b$ starves short tasks (`256:1`), while per-example mean $\propto 1/n_b$ amplifies 1-token gradient variance (`21.63x` variance bomb). Only **isometric `Sqrt-Token` weighting** $\mathcal{L} \propto \sum_b \frac{1}{\sqrt{n_b}} \sum_{t=1}^{n_b} \ell_{b,t}$ preserves length-invariant martingale gradient energy $\mathbb{E}[\|G_b\|_2^2] = \sigma^2$ for all $n_b \in [1, \infty)$.

---

### T4 — The Bedrock Diagnosis & Exact Architectural Inversion

> **T4 Bedrock Flaw:** Standard Transformers and SSMs conflate **unbounded Euclidean wire geometry** with an **unfactored sequence history indexed by extrinsic wall-clock lag $\Delta t$**.
>
> **The 2030 Inversion (`Arch-Genesis v4` / `CDQI`):**
> 1. **Confine every wire and residual state by construction to a Compact Group-64 Ball (`CBNorm_64` + `DERF` Dissipative Convex Highway):** hard deterministic ceiling $\|z_b\|_2 < 8 g_{\max}$ before every projection (including `down_proj`), globally $\le g_{\max}$-Lipschitz everywhere on $\mathbb{R}^d$, native `4-bit H_64` compatibility without `Peel2`, and $O(N)$ zero-float `LPI-376` `Q15.16` & Lyapunov certifiability.
> 2. **Factor sequence memory via a Convex Sink-Routed Quotient Partition of Unity:** route the Null-Sink probability $p_{t,0}$ directly to a **Frobenius-Ball-Capped `HouseholderDelta` + Clean-Room `GMN` Delay-Simplex** recurrent predictor ($O(1)$ Markovian/1-layer-induction flow, zero `BOS` sinks, `100%` `WD-CSD v6` KV DRAM bypass on routine tokens), while indexing episodic bindings in **intrinsic key-overwrite time via Causal Self-Occlusion Tombstoning (`CSOT`)** + **Symmetric Log-Cardinality Scaling $\kappa(t)$** + **`WD-CSD v6` Hybrid Ball-Box pruning** (`0` decay at infinite un-overwritten lag, exponential `-6`-nat/overwrite stale tombstoning, `100.0%` recall from `1x` to `16x` OOD).

---

## 3. Law-4 Honest Scope, Kill Conditions, & Non-Claims
1. **Sparse Wall-Clock Crossover (`N >= N*`):** Per the verified `Stage-3 v3.1` roofline (`N* = 35,575` at `d=128`), `WD-CSD v6` cluster pruning (`54%–68%` all-head mean, `86.6%–91.8%` top retrieval head, `100.0%` on Markovian null queries at `0` violations) certifies exact arithmetic/DRAM reduction at micro-scale and delivers wall-clock decode speedups (`2.66x–14.80x` Flash) in the `width >= 1024, N >= 16K–128K` regime.
2. **Prefill Complexity of `CSOT`:** Exact parallel `CSOT` uses the lower-triangular `K K^T` prefix sum ($O(T^2 d_h)$ during dense prefill, identical complexity class to standard Flash prefill, or $O(T \cdot BC)$ when restricted to `WD-CSD v6` online spherical buckets), while autoregressive decode updates only the `O(1)` `WD-CSD v6` clusters exceeding $\rho_{\text{occ}} = 0.5$ without mutating `BMinMax` key envelopes.
3. **Clean-Room Provenance:** `GMN` delay-factorization (`H2`/`H4`) is used strictly at the mathematical theorem level (`0` lines of non-commercial `pao-unit/gmn` code).
