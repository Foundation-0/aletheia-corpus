# Strike 10 Theory, SOP-27 Why-Peel, Lean 4 Blueprint, and Live GPU Protocol

Architecture: **`Schur-Spec-Credit` (SSC)** - Exact Schur-Complement Layer-Skip & KV-Splice Geometry (`Schur-Splice`), Hodge Potential-vs-Curl Skip Sensitivity (`Hodge-Skip`), Drought-Proof Multi-Width Deficit-Credit Speculative Control (`Spec-Credit`), and Margin-Guarded Batched Verification (`Verify-Coupling`).

---

## Layer 1: Plain-English First Principles

Modern fast LLM inference tries to cheat the cost of running every layer on every token in three ways: skipping layers inside the same model (`inkling-selfspec`), handing cached memory (`KV`) between different engines or models (`NeuralSplice XKV`, `vllm-cross-model-kv`), and guessing several future tokens cheaply before verifying them in one batch (`SpecFabric`). Across all three systems, practitioners run into four stubborn failures that look unrelated on the surface, yet come from the exact same underlying mathematics:

1. **Why naive layer-skipping collapses accuracy (`46/50 -> 11/50`) while a small bridge recovers most of it (`42/50`), yet cross-model KV transfer hits hard ceilings (`R_K^2 = 0.760`, `R_V^2 = 0.625`):**
   Suppose you skip a layer (or move KV state from a small model to a large one) and try to reconstruct the missing state from what you kept. The total reconstruction error splits orthogonally into two parts. The first part is the **geometric misalignment** of what *is* recoverable (for example, the skipped layer rotated or rescaled the residual, so passing the kept state through unchanged as `W = I` gets wrecked even when 100% of the information is still present!). A small low-rank bridge removes that misalignment, explaining the jump from `11/50` back to `42/50`. The second part is the **Schur complement floor**: the exact variance in the target state that is genuinely orthogonal to every linear combination of the kept state. No linear bridge of any size can ever cross that floor, which explains the hard ceilings on cross-model KV transfer and why `42/50` stops short of `50/50`. Worse, if you skip two coupled layers in a row, the missing information compounds strictly faster than the sum of single-layer errors, so a layer-skip planner must track how many layers have been skipped since the last full anchor layer.

2. **Why skipping some layers self-heals while skipping others blows up downstream:**
   Every residual attention or mixing layer splits into two opposite motions: a **potential (symmetric dissipative)** part that smooths states toward an equilibrium, and a **curl (skew-symmetric rotational)** part that twists states sideways at right angles to where they currently point. If you skip a dissipative potential layer early, later potential layers pull the state back toward equilibrium so the error shrinks exponentially with depth. If you skip a rotational curl layer, later curl layers either preserve the phase error forever (if orthogonal) or amplify it exponentially (in standard residual updates `x + h K x`). Even worse, because every rotational update is perpendicular to the current vector, per-channel rescaling (such as LayerNorm gains) recovers **zero percent** of a skipped curl layer, and because rotations live in 2D planes, an odd-rank bridge cannot even repair one rotation plane cleanly.

3. **Why fixed draft lengths and naive streak/AIMD speculative controllers bleed throughput during hard reasoning droughts and bait loops:**
   When a model enters a hard reasoning stretch where draft tokens stop matching, a fixed draft width `K` keeps paying full verification cost for zero accepted drafts. A naive streak counter waits for `L` zeros in a row before backing off, and resets its counter to zero on a single accepted token. An oscillating or "bait-and-switch" stream that accepts one token every `L` rounds keeps the controller stuck at high cost forever, no matter how long you make the cooldown `R`. Standard AIMD width controllers suffer the exact same trap on alternating or partial-acceptance streams. The fix is **economic accounting**: track the exact net time lost or saved on every round as an integer deficit counter `d`, clamp the maximum allowed draft width smoothly down to `k_min` as `d` approaches a budget `D`, enter a safe cooldown of `R` serial steps when `d` hits `D`, and re-enter at `d = D - 1` so the first probe can risk only minimum width `k_min`. This lets *any* smart online width predictor run at full speed when drafts are working, while proving an unbeatable worst-case slowdown floor `1 + (eta + alpha * k_min) / (R + 1)` across every possible input stream.

4. **Why batched verification reproduces only `35/300` identical greedy sequences (and breaks `32-35/36` rows on stock CUDA) even when accuracy is identical (`249/300` vs `249/300`):**
   Batching `W` tokens into one matrix multiplication reorders floating-point additions, perturbing logits by a tiny `eps ~ 1e-3`. Greedy `argmax` has a vertical cliff: whenever the gap between the #1 and #2 logits is smaller than `2 * eps`, that tiny rounding wobble flips the chosen token with probability 1 (total variation distance `1`). Over an 877-token math solution, even a `0.25%` near-tie rate causes `(1 - 0.00245)^877 = 11.6%` (`~35/300`) identical sequences, while accuracy barely moves because near-tie tokens are almost equally good. Under stochastic maximal coupling, the exact same `eps` perturbation shifts the target distribution by at most `tanh(eps / 2) <= eps / 2` (over `2000x` smaller at `eps = 1e-3`!). For deterministic greedy decoding, checking whether the observed batched top-2 margin exceeds `2 * eps` certifies bit-exact serial equivalence with zero recompute, replaying only the `<1%` ambiguous tokens in scalar mode to restore `100%` sequence identity on any kernel.

---

## Layer 2: SOP-27 Recursive Why-Peel & False-Bedrock Sieve

### False-Bedrock Sieve (T1-T4 Refutations)

| # | False Bedrock Claim | Sieve Class | Exact Mathematical Refutation & Verified Witness |
|---|---|---|---|
| FB-1 | "Small local norm or high cosine similarity `cos(h_l, h_{l+1}) > 0.999` certifies safe layer skipping." | T1 / T3 | Wave 1B parity-null witness flips token sign at `cos > 999/1000`. Theorem A2 proves matched local error `1/4` yields a **`625 : 1`** terminal rollout error ratio (`m = 4`) between Euler curl and dissipative potential! |
| FB-2 | "Rank-`r` SVD of cross-covariance `G_BA` (or isotropic `M = I` regression) is the optimal low-rank KV/hidden splice." | T3 | Theorem A1 proves unwhitened cross-SVD is suboptimal under anisotropic `G_AA` (`11` vs `3` exact distortion; `R^2 = 1/12` vs `3/4`). Under downstream attention/readout metric `M`, isotropic rank-1 fails (`error = 1`) while `M`-weighted Schur-Splice achieves `error = 0`! |
| FB-3 | "Multi-layer skip distortion is additive across layers, so layers can be chosen independently." | T3 | Theorem A1b (Nested Schur Chain Identity) proves `S_{C|A} - S_{C|(A,B)} = S_{CB|A} S_{B|A}^+ S_{BC|A} >= 0` (exact witness penalties `358/27`, `269/135`). In Theorem A3's 6-layer DP, additive skipping gets cost `29` vs coupled Viterbi optimum `25` (over `5,632` schedules). |
| FB-4 | "Averaging per-round acceptance ratios `a_t / min(k_t, a_t + 1)` estimates token acceptance probability `p`." | T3 | Stopping-time Jensen bias strictly underestimates `p`! Exact witness at `p = 3/4, k = 3`: `E[a / min(k, a+1)] = 39/64 = 0.6094 < 3/4`, whereas the Ratio-of-Expectations `E[a] / E[min(k, a+1)] == 3/4` identically for every `k >= 1` and `p in [0, 1]`! |
| FB-5 | "Increasing cooldown `R` protects Streak-Reset or AIMD controllers from adversarial droughts; variable width breaks minimax bounds." | T1 / T3 | Theorem B2 proves Streak-Reset bait ratio `8/5` and AIMD oscillating bait ratio `5/4` are **100% independent of `R`**, while `Spec-Credit` with exact envelope `K_safe(d)` attains the exact causal minimax floor `37/36` for all parameters without sacrificing full width `K_max` in good regimes. |
| FB-6 | "`35/300` sequence non-identity in `inkling-selfspec` implies broken speculative sampling coupling." | T2 / T3 | Theorem C2 separates mathematical coupling bias (exact `0` for maximal coupling; `1/16` TV for wrong-residual resampling) from BF16 batch-order non-associativity: at `T = 877` tokens and `pi = 1/408` near-tie rate, greedy collapse yields `34.87 / 300` identical sequences, completely cured by Theorem C3's `mu_tilde > 2 * eps` guard! |

---

## Pillar A: Exact Schur-Complement Layer-Skip, Hodge-Skip, and Coupled Viterbi Geometry

### Theorem A1 (`N1`): Metric-Weighted Rank-`r` Schur-Complement Splice Floor & Pythagorean Decomposition

Let paired source/kept and target/skipped state matrices `(X_A, X_B)` form the symmetric PSD joint Gram matrix
$$G = \begin{pmatrix} G_{AA} & G_{AB} \\ G_{BA} & G_{BB} \end{pmatrix} \succeq 0, \qquad G_{AA} \in \mathbb{R}^{d_A \times d_A},\; G_{BB} \in \mathbb{R}^{d_B \times d_B}.$$
Let $G_{AA}^+$ be the Moore-Penrose pseudoinverse, $W^* := G_{BA} G_{AA}^+$ the unconstrained Schur regression operator, and $S_{B|A} := G_{BB} - G_{BA} G_{AA}^+ G_{AB} \succeq 0$ the Schur complement. For **every** linear operator $W \in \mathbb{R}^{d_B \times d_A}$ and **every** downstream PSD metric $M \succeq 0$ (e.g., $M = I$ for Frobenius KV error, $M = \mathbb{E}[Q^\top Q]$ for Key attention-score error, $M = W_O^\top W_O$ for Value projection error):

1. **Exact Matrix Loewner Identity:** Because $G \succeq 0$ implies $\operatorname{Im}(G_{AB}) \subseteq \operatorname{Im}(G_{AA})$, we have $G_{AA} G_{AA}^+ G_{AB} = G_{AB}$ identically, yielding the exact matrix Pythagorean split:
   $$E(W) := G_{BB} - G_{BA} W^\top - W G_{AB} + W G_{AA} W^\top = S_{B|A} + (W - W^*) G_{AA} (W - W^*)^\top \succeq S_{B|A}.$$
2. **Exact Rank-`r` Minimax Splice Operator:** Define the metric-weighted Schur-whitened cross-covariance
   $$C_M := M^{1/2} G_{BA} (G_{AA}^+)^{1/2} = \sum_{i=1}^p \sigma_i u_i v_i^\top \quad (\sigma_1 \ge \sigma_2 \ge \dots \ge \sigma_p \ge 0),$$
   with $u_i \in \operatorname{Im}(M^{1/2})$ and $v_i \in \operatorname{Im}(G_{AA}^{1/2})$. Then $W_r^* := \sum_{i=1}^r \sigma_i (M^{1/2})^+ u_i v_i^\top (G_{AA}^{1/2})^+$ has $\operatorname{rank}(W_r^*) \le r$ and attains the **exact global minimum** over all rank-$\le r$ maps (even when both $G_{AA}$ and $M$ are singular!):
   $$\min_{\operatorname{rank}(W) \le r} \operatorname{tr}\!\big(M E(W)\big) = \underbrace{\operatorname{tr}(M S_{B|A})}_{\text{irreducible Schur floor}} + \underbrace{\sum_{i > r} \sigma_i^2(C_M)}_{\text{rank-}r\text{ Eckart-Young tail}} = \operatorname{tr}(M G_{BB}) - \sum_{i=1}^r \sigma_i^2(C_M).$$
3. **Exact Linear $R^2$ Ceiling:**
   $$R_{\max}^2(r; M) = \frac{\sum_{i=1}^r \sigma_i^2(C_M)}{\operatorname{tr}(M G_{BB})} \le R_{\max}^2(\infty; M) = 1 - \frac{\operatorname{tr}(M S_{B|A})}{\operatorname{tr}(M G_{BB})}.$$
   *Residual Form (LoRA/Inkling Bridge):* Writing $W = I + \Delta W$ with $\operatorname{rank}(\Delta W) \le r$ applies the exact same theorem to target residual $\Delta X_B := X_B - X_A$, leaving $\operatorname{tr}(M S_{B|A})$ invariant while concentrating rank-$r$ capacity solely on the layer delta!

**Exact-$\mathbb{Q}$ Verification (`verify_spec_splice_exact.py`):**
- Singular $G_{AA}$ (`rank 2` in $\mathbb{Q}^3$): exact Moore-Penrose axioms + matrix Pythagorean identity verified across 4 test maps (`tr(S_sing) = 53/10`).
- Anisotropic witness ($G_{AA} = \operatorname{diag}(100, 1)$, $G_{BA} = \operatorname{diag}(10, 3)$, $G_{BB} = \operatorname{diag}(2, 10)$): full Schur floor `2` (`R^2 = 5/6`) < rank-1 Schur-whitened `3` (`R^2 = 3/4`) < rank-1 unwhitened cross-SVD `11` (`R^2 = 1/12`) < naive skip `W = I` `87`.
- Singular downstream metric witness ($M = \operatorname{diag}(0, 1)$): `M`-weighted rank-1 Schur-Splice achieves **`0`** downstream error vs isotropic rank-1's **`1`**.

### Theorem A1b (`N0`/`N1`): Nested 3-Block Schur-Complement Chain Identity

For any 3-block PSD Gram matrix $G$ on $(A, B, C)$ (modeling anchor state $A = h_{\ell-2}$, intermediate skipped layer $B = h_{\ell-1}$, and target $C = h_\ell$), let $G / A = \begin{pmatrix} S_{B|A} & S_{BC|A} \\ S_{CB|A} & S_{C|A} \end{pmatrix} \succeq 0$. Then:
$$S_{C|A} - S_{C|(A,B)} = S_{CB|A} \, S_{B|A}^+ \, S_{BC|A} \succeq 0.$$
Skipping layer $B$ in addition to $C$ adds the **exact strictly positive non-additive Schur chain penalty** $\operatorname{tr}(M S_{CB|A} S_{B|A}^+ S_{BC|A})$, vanishing iff $S_{CB|A} = 0$ (verified in $\mathbb{Q}$ for both nonsingular and rank-deficient $B$, penalties `358/27` and `269/135`).

### Theorem A2 (`N2`): Threefold Hodge Potential-vs-Curl Skip Asymmetry

Decompose a Markov/reversible attention residual generator $A - I = S + K$ into symmetric dissipative potential $S = S^\top \preceq 0$ and skew-symmetric curl $K = -K^\top$. Comparing homogeneous layers matched at **identical single-layer local error** $\| (T - I) x_0 \|_2 = \delta \|x_0\|_2$ ($\delta \in (0, 1)$):

1. **Compositional Rollout Divergence:** Skipping 1 layer with $m$ downstream layers remaining incurs squared terminal error:
   - Dissipative potential ($T_{\text{pot}} = I - \delta I$): $E_{\text{pot}}(m) = (1 - \delta)^{2m} \delta^2$ (**exponential self-healing**).
   - Exact orthogonal Cayley curl ($R_{\text{cay}} = (I - t J)^{-1}(I + t J) \in SO(2)$): $E_{\text{cay}}(m) = \delta^2$ (**zero damping**).
   - Residual Euler curl ($T_{\text{curl}} = I + \delta J$): $E_{\text{curl}}(m) = (1 + \delta^2)^m \delta^2$ (**exponential blowup**).
   - Exact-$\mathbb{Q}$ witnesses: at $\delta = 1/2, m = 4$, $E_{\text{curl}}(4) / E_{\text{pot}}(4) = \mathbf{625 / 1}$. At $\delta = 14/25$ ($t = 7/24$), $E_{\text{cay}}(4) / E_{\text{pot}}(4) = 152587890625 / 214358881 \approx \mathbf{711.8\times}$ and $E_{\text{curl}}(4) / E_{\text{pot}}(4) \approx \mathbf{2119.5\times}$.
2. **Diagonal / Scalar Splice Blindness of Curl:** Because $\langle x, K x \rangle = 0$ identically for all $x$ and $K_{ii} = 0$, the optimal diagonal approximation $W = \operatorname{diag}(d_1, \dots, d_n)$ to $I + h K$ under isotropic $G_{AA} = I$ is $W^* = I$, capturing **`0%`** of curl energy (vs up to `100%` for aligned potential).
3. **Even-Rank Parity Obstruction:** Every real skew-symmetric $K$ has paired conjugate singular values $(\omega_1, \omega_1, \dots, \omega_p, \omega_p)$. On a single curl plane $K = \gamma J$ ($\|K\|_F^2 = 2\gamma^2$), any rank-1 bridge $A = u v^\top$ satisfies $\|K - A\|_F^2 \ge \|K\|_F^2 - 2\gamma \|A\|_F + \|A\|_F^2 = (\|A\|_F - \gamma)^2 + \gamma^2 \ge \gamma^2$ (**50% irreducible floor**, exact witness `1/4` out of `1/2`), whereas a matched-norm rank-1 potential has `0` error.
4. **Non-Commuting Downstream Amplification ($[S, K] \ne 0$):** Placing an Euler curl layer downstream of a skipped potential layer amplifies upstream skip error by `1 + gamma^2` (exact witness: skipping layer 1 before curl yields `5/16` vs skipping curl last `1/16`, a **`5x`** gap).

### Theorem A3 (`N1`/`N2`): Coupled Multi-Layer Viterbi Splice Selection DP

Because Theorem A1b makes consecutive-skip distortion depend on the last executed anchor layer $a = \ell - s$, exact global layer-skip + engine-placement planning requires DP state $(\ell, e, s) \in \{0,\dots,L\} \times \mathcal{E} \times \{0,\dots,s_{\max}\}$:
$$V_\ell(e, 0) = \tau_{\text{run}}(\ell, e) + \min_{e', s} \Big[ V_{\ell-1}(e', s) + T_{\text{xfer}}(\ell - 1 - s, e' \to e) \Big],$$
$$V_\ell(e, s) = \min_{r \in \mathcal{R}} \Big[ V_{\ell-1}(e, s-1) + \tau_{\text{bridge}}(\ell, r) + \lambda \, \mathcal{E}_{M_\ell}(\ell - s \to \ell; r) \Big] \quad (1 \le s \le s_{\max}).$$
Complexity is $O(L |\mathcal{E}|^2 s_{\max} |\mathcal{R}|)$ (tiny: for Qwen2.5-0.5B with $L=24, |\mathcal{E}|=2, s_{\max}=2, |\mathcal{R}|=3$, under `600` DP operations!). On our exact-$\mathbb{Q}$ 6-layer, 2-engine instance (`5,632` valid schedules enumerated exhaustively):
- Coupled Viterbi DP = brute-force global optimum: **`25`** (`[run e0, skip r1, run e1, run e0, skip r1, run e0]`).
- Additive-skip heuristic (falls into the layers 2+3 super-additive chain trap): **`29`**.
- Latency-only no-skip (`NeuralSplice` baseline): **`33`**; single-engine no-skip: **`37`**; distortion-blind latency skip: **`64`**.

---

## Pillar B: Drought-Proof Adaptive Speculative Decoding (`Spec-Credit`)

### Theorem B1 (`N1`): Variable-Width Renewal Unimodality, Discontinuous Jump, Unbiased MLE, and Harmonic Dominance

Model round cost as $c(0) = 1$ (plain serial, progress $1$) and $c(k) = 1 + \eta + \alpha k$ for $k \in \{1, \dots, K_{\max}\}$ (fixed speculative dispatch/RTT overhead $\eta \ge 0$, per-draft + batched-verify slope $\alpha = c_d + \delta > 0$). Under geometric acceptance $p \in (0, 1)$, expected yield is $Y(k; p) = \sum_{j=0}^k p^j$ and throughput is $S(k; p) = Y(k; p) / c(k)$.

1. **Exact Discrete Marginal Concavity:** Define $g(k) := c(k) p^{k+1} - \alpha Y(k; p)$, so $S(k+1) > S(k) \iff g(k) > 0$. Then:
   $$g(k + 1) - g(k) = -c(k + 1)(1 - p) p^{k+1} < 0 \quad \forall k \ge 1, \, p \in (0, 1).$$
   Hence $S(k; p)$ is **strictly unimodal** on $\{1, \dots, K_{\max}\}$, with unique interior optimum characterized by $p^{k^*+1} < \alpha S(k^*; p) \le p^{k^*}$ (reproducing Wave 1B's exact $k^* = 3, S = 25/16$ at $\eta=0, \alpha=1/4, p=3/4$).
2. **Discontinuous Width-Jump Phase Transition ($\eta > 0$):** When $\eta = 0$, speculation beats plain decoding iff $p > \alpha$ and $k^*(p)$ steps smoothly $0 \to 1 \to 2 \dots$. When $\eta > 0$, $k = 1$ can be strictly dominated by both $k = 0$ and $k = 2$, jumping directly $0 \to k^* \ge 2$ (exact witness at $\eta = 1/2, \alpha = 1/8, p = 3/5$: $S(0) = 1$, $S(1) = 64/65 < 1$, $S(2) = 28/25 > 1$, $k^* = 3$).
3. **Unbiased Ratio-of-EMAs Renewal Estimator (T3 Catch):** For truncated geometric acceptance $a \in \{0, \dots, k\}$, observed trials are $n = \min(k, a + 1)$. While naive per-round averaging $\mathbb{E}[a / n] < p$ is strictly downward-biased (exact witness at $p = 3/4, k = 3$: `39/64 < 3/4`), the **Ratio-of-Expectations** satisfies $\mathbb{E}[a] / \mathbb{E}[\min(k, a + 1)] = p$ **identically** for every $k \ge 1, p \in [0, 1]$.
4. **Token-Dwell Harmonic-Mean Dominance:** Across alternating token-dwell regimes $(p_H, \tau_H)$ and $(p_L, \tau_L)$ ($\tau_H + \tau_L = 1$), inverse throughput is exact linear: $1/S = \tau_H / S(k_H; p_H) + \tau_L / S(k_L; p_L)$, proving decoupled regime optima $(k_H^*, k_L^*)$ strictly dominate every static $k$ whenever $k_H^* \ne k_L^*$ (exact witness: $S_{\text{oracle}} = 50/41 > S_{\text{best static}} = 126/115$).

### Theorem B2 (`N2`): Multi-Width `Spec-Credit` Exact Universal Minimax Theorem (Extending Strike 7)

Write rational cost weights with common denominator $q \in \mathbb{Z}_{>0}$: $\eta = E / q$, $\alpha = A / q$ ($E \ge 0, A \ge 1, q \ge 1$). Define the **exact scaled net economic deficit** of choosing width $k \ge k_{\min}$ and observing $a \in \{0, \dots, k\}$:
$$\Delta(k, a) := q \big(c(k) - (a + 1)\big) = E + A k - q a \in \mathbb{Z}.$$

**Controller (`Spec-Credit(D, R, k_min, K_max)`):** Maintain integer deficit $d \in \{0, \dots, D-1\}$ (active) or cooldown counter $r \in \{0, \dots, R-1\}$ (safe $k = 0$).
- In `active(d)`, **ANY** online width selector (bandit, EMA + Theorem B1, Thompson sampler) may choose any width $k \in \{k_{\min}, \dots, K_{\text{safe}}(d)\}$ obeying the **Exact Credit-Safe Width Envelope**:
  $$K_{\text{safe}}(d) := \min\!\left(K_{\max},\; k_{\min} + \left\lfloor \frac{D - 1 - d}{A} \right\rfloor\right).$$
- Update $d' = d + \Delta(k, a)$: if $d' < 0$, set `active(0)`; if $0 \le d' < D$, set `active(d')`; if $d' \ge D$, enter `cool(0)` for $R$ safe steps ($k = 0$), exiting `cool(R - 1)` directly into **elevated re-entry** `active(D - 1)`.

**Theorem (Universal Causal Lower Bound + Unconditional Minimax Attainment):**
1. **Universal Lower Bound:** For **ANY** deterministic causal online controller (arbitrary/infinite state, arbitrary widths $k_t \in \{0\} \cup \{k_{\min}, \dots, K_{\max}\}$) that takes at most $R$ consecutive safe steps, the all-zero adversary forces:
   $$\liminf_{N \to \infty} \frac{\sum_{t=1}^N c(k_t)}{\sum_{t=1}^N (a_t + 1)} \ge \rho_{\min}(R; k_{\min}) := 1 + \frac{E + A k_{\min}}{q(R + 1)}.$$
2. **Unconditional Minimax Attainment (Eliminating Strike 7's Weight Restriction!):** Set $\varepsilon := \frac{E + A k_{\min}}{R + 1}$ and potential $\Phi(\text{active}(d)) = -d$, $\Phi(\text{cool}(r)) = -(D - 1) - (R - r)\varepsilon$. Because $k \le K_{\text{safe}}(d) \implies d + E + A k \le (D - 1) + E + A k_{\min}$, **EVERY** transition in the automaton satisfies
   $$q c(k) - (q + \varepsilon)(a + 1) + \Phi(s') - \Phi(s) \le 0$$
   **unconditionally for ALL integers $E \ge 0, A \ge 1, q \ge 1, D \ge 1, R \ge 1, K_{\max} \ge k_{\min} \ge 1$!** Summing telescopes to:
   $$\sum_{t=1}^N c(k_t) \le \left(1 + \frac{E + A k_{\min}}{q(R + 1)}\right) \sum_{t=1}^N (a_t + 1) + \frac{D - 1}{q} + \frac{R(E + A k_{\min})}{q(R + 1)}.$$
   Choosing $D \ge 1 + A(K_{\max} - k_{\min})$ gives $K_{\text{safe}}(0) = K_{\max}$ (zero good-regime ceiling!), while unconditionally solving Strike 7's broken-floor point (`(E=0, A=5, q=4, R=8) -> exact 41/36`).
3. **Exact Separation Hierarchy & Envelope Phase Transition** (verified via exact Bellman-Ford max cycle-mean over $\mathbb{Q}$ at $E=0, A=1, q=4, K_{\max}=4, L=4, R=8, D=12$):
   $$\underbrace{2}_{\text{Static }K=4} > \underbrace{8/5}_{\text{Streak-Reset (any }R)} > \underbrace{5/4}_{\text{AIMD (any }R)} > \underbrace{10/9}_{\text{Flat-DCA }K=4} > \underbrace{23/22}_{K_{\text{safe}}(8)+1\text{ breach}} > \underbrace{37/36}_{\textbf{Spec-Credit = Minimax Floor}}!$$

---

## Pillar C: Exact Batched-Verify Distribution-Preservation & Determinism Obstruction

### Theorem C1 (`N0`/`N1`): Exact Maximal Coupling & Wrong-Residual Bias

Given rational draft/target laws $p, q \in \Delta(\mathcal{V})$, accepting $X \sim p$ with $\alpha(X) = \min(1, q(X)/p(X))$ and drawing from $r(y) = (q(y) - p(y))_+ / R$ on rejection ($R = 1 - \sum_x \min(p(x), q(x)) = \operatorname{TV}(p, q)$) satisfies:
$$\mathbb{P}(Y = y) = \min(p(y), q(y)) + R \cdot \frac{(q(y) - p(y))_+}{R} = q(y) \quad \forall y \in \mathcal{V},$$
and attains the maximal coupling ceiling $\mathbb{P}(X = Y) = 1 - \operatorname{TV}(p, q)$. Naively resampling from $q$ on rejection produces exact bias $R q(y) - (q(y) - p(y))_+$ (exact witness TV error `1/16` on $p=(1/2, 1/2), q=(1/4, 3/4)$).

### Theorem C2 (`N2`): Greedy Margin Cliff vs Exact Rational-Square Softmax TV Bound

Suppose batched reduction perturbs serial logits $z$ to $\tilde{z} = z + \delta$ with $\|\delta\|_\infty \le \varepsilon$ (equivalently, positive unnormalized weights $w_i$ satisfy $r^{-1} w_i \le \tilde{w}_i \le r w_i$ with $r = e^\varepsilon \ge 1$).

1. **Exact Rational-Square TV Bound (Pure Algebra, 100% Tight):** Let $q_i = w_i / \sum_j w_j$, $\tilde{q}_i = \tilde{w}_i / \sum_j \tilde{w}_j$, and $p := q(\{i : \tilde{q}_i \ge q_i\}) \in [0, 1]$. Then $\tilde{q}(A) \le \frac{r^2 p}{(r^2 - 1) p + 1}$, and:
   $$\frac{r - 1}{r + 1} - \operatorname{TV}(q, \tilde{q}) \ge \frac{r - 1}{r + 1} - \frac{(r^2 - 1) p (1 - p)}{(r^2 - 1) p + 1} = \frac{(r - 1)\big((r + 1) p - 1\big)^2}{(r + 1)\big((r^2 - 1) p + 1\big)} \ge 0!$$
   Therefore $\operatorname{TV}(q, \tilde{q}) \le \frac{r - 1}{r + 1} = \tanh(\varepsilon / 2) \le \varepsilon / 2$, attained with **exact equality** at $q = (\frac{1}{r+1}, \frac{r}{r+1})$. By triangle inequality, maximal-coupling acceptance rate also shifts by at most $\frac{r-1}{r+1}$.
2. **Greedy Margin Cliff & `35/300` Collapse:** For greedy decoding with top-2 margin $\mu(z) = z_{(1)} - z_{(2)}$: if $\mu(z) < 2\varepsilon$, an explicit perturbation $\|\delta\|_\infty \le \varepsilon$ flips the argmax ($\operatorname{TV} = 1$). At $r = 1001/1000$ ($\varepsilon \approx 10^{-3}$), greedy suffers **`2001x`** higher TV error (`1` vs `1/2001`) than maximal coupling! Over `inkling-selfspec`'s mean answer length $T = 877$ tokens (`262,968 / 300`), a tiny near-tie rate $\pi = 1/408 \approx 0.245\%$ yields $300 (407/408)^{877} \approx \mathbf{34.87 / 300}$ identical sequences while leaving accuracy unchanged.

### Theorem C3 (`N1`/`N2`): Margin-Guarded Deterministic Replay Protocol

**Theorem (Observed Batched-Margin Certification):** Suppose $\|\tilde{z} - z\|_\infty \le \hat{\varepsilon}_W$, and let $i^* = \arg\max_i \tilde{z}_i$ have observed batched top-2 margin $\tilde{\mu} := \tilde{z}_{i^*} - \max_{j \ne i^*} \tilde{z}_j$. If $\tilde{\mu} > 2 \hat{\varepsilon}_W$, then for every $j \ne i^*$:
$$z_{i^*} - z_j = (\tilde{z}_{i^*} - \tilde{z}_j) + (z_{i^*} - \tilde{z}_{i^*}) - (z_j - \tilde{z}_j) \ge \tilde{\mu} - 2 \hat{\varepsilon}_W > 0 \implies \arg\max_i z_i = i^*.$$
**Protocol (Separating Batch Non-Associativity from Sampling Divergence):**
1. *Calibrate* $\hat{\varepsilon}_W = \max_{\text{probe}} \|\tilde{z}^{(W)} - z^{(1)}\|_\infty$ on identical prefixes (Test 1: isolates pure FP non-associativity).
2. *Audit Coupling* on shared serial logits $z^{(1)}$ (Test 2: isolates pure mathematical coupling bugs).
3. *Deploy Guard*: accept batched greedy row $j$ directly iff $\tilde{\mu}_j > 2 \hat{\varepsilon}_W$; otherwise perform guarded scalar replay (`W = 1`, trimming `W - j` cache slots per NeuralSplice) to guarantee `100%` serial-identical greedy sequences at `< 1%` compute overhead.

---

## CPU-Only Empirical Smoke Results (`SMOKE_METRICS_STRIKE10.json`, `4.449s`)

All synthetic CPU checks (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, PyTorch 2.15 + NumPy 2.5.5) passed (`N2` live LLM verification remains open for Round 2 RTX 3080):

| Pillar / Benchmark | Key Baseline(s) | SSC (`Schur-Splice` / `Spec-Credit` / `Guard`) | Verified Gain / Bound |
|---|---|---|---|
| **A1** 12L Rank-8 Splice (`M`-MSE) | Naive `0.9750`, Rand `0.0740`, Unwhit-SVD `0.0422`, Iso-Schur `0.0365` | **`Metric-M Schur`: `0.0203`** (floor `0.0095`) | **`48.0x`** vs naive, **`2.07x`** vs unwhit-SVD |
| **A2** Hodge Rollout (`m=6`, matched local `4.01`) | Potential `0.1271` (diag rec `100%`) | Cayley curl `3.8908`, Euler curl **`8.6128`** (diag `0%`) | **`67.8x`** Euler / **`30.6x`** Cayley curl-to-pot |
| **A3** 12L Skip-4 End-to-End Readout MSE | Naive-Viterbi `1.6654`, Unif-Curl `1.8757`, Unif-Pot `3.3564` | **`Viterbi-Schur`: `0.3357`** (skips `[7,9,10,12]`) | **`4.96x` to `10.0x`** lower terminal MSE |
| **B2** Worst-Case Slowdown (5 Regimes) | Static `2.000`, SR `1.600`, AIMD `1.250`, Flat-DCA `1.111` | **`Spec-Credit-EMA`: `1.0280`** (theory `37/36=1.0278`) | Matches universal causal minimax floor |
| **B1/B2** Bursty Drought / Stationary High | Static `0.825x` / `1.626x`; SR `1.032x` / `1.623x` | **`Spec-Credit-EMA`: `1.191x` / `1.623x`** | **`+44.5%`** drought speedup, **`0.2%`** good overhead |
| **C2/C3** 300x256 Perturbed Verify (`eps=0.005`) | Unguarded greedy **`205/300`** id; Wrong-res MC TV `0.0888` | **Guarded: `300/300`** (`0.68%` replay); MC TV `0.0027` | Max softmax TV `0.00215 <= tanh(eps/2)=0.00250` |

---

## Pure-Math Lean 4 Blueprint (Round 3 Handoff - Zero Domain Jargon)

All five modules below are strictly self-contained pure mathematics over `Rat` / `Int` / `Nat` (Lean 4.36.0, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `propext`/`Classical.choice`/`Quot.sound` only):

1. **`SchurBlock.lean` (Quadratic Completion & Nested Schur Chain):**
   - *Objects:* Finite-dimensional rational matrices `Matrix m n Rat`, symmetric positive-semidefinite predicate `IsPSD M := forall v, 0 <= v^T M v`, block Gram decomposition `G = [[G_AA, G_AB], [G_BA, G_BB]]` satisfying range inclusion `G_AA * G_AA_pinv * G_AB = G_AB`.
   - *Theorem 1.1 (`schur_pythagorean`):* For any matrix `W`, `E(W) = S_{B|A} + (W - W^*) G_AA (W - W^*)^T`, hence `tr(M * E(W)) >= tr(M * S_{B|A})` for every PSD `M` with equality at `W = W^*`.
   - *Theorem 1.2 (`schur_nested_chain`):* For any 3-block PSD matrix on `(A, B, C)` with partial Schur complement `G / A`, `S_{C|A} - S_{C|(A,B)} = S_{CB|A} * S_{B|A}^+ * S_{BC|A}` is PSD (monotone Loewner data-processing).
2. **`SkewSymRollout.lean` (Symmetric NSD vs Skew-Symmetric Discrete Semigroups):**
   - *Objects:* Real/rational `2 x 2` operators `T_pot(d) = (1 - d) I`, `R_cay(t) = (I - t J)^{-1} (I + t J)`, `T_curl(d) = I + d J` with `J = [[0, -1], [1, 0]]`, `0 < d < 1`.
   - *Theorem 2.1 (`rollout_norm_split`):* For every `m : Nat` and vector `v`, `||T_pot(d)^m (T_pot(d) - I) v||^2 = (1 - d)^{2m} d^2 ||v||^2`, `||R_cay(t)^m (R_cay(t) - I) v||^2 = (4 t^2 / (1 + t^2)) ||v||^2`, and `||T_curl(d)^m (T_curl(d) - I) v||^2 = (1 + d^2)^m d^2 ||v||^2`.
   - *Theorem 2.2 (`skew_diagonal_orthogonality`):* For any `n`, any skew matrix `K^T = -K`, and any diagonal matrix `D`, `|| (I + K) - D ||_F^2 = ||I - D||_F^2 + ||K||_F^2 >= ||K||_F^2`.
   - *Theorem 2.3 (`skew_rank1_floor`):* For `K = g J` and any rank-1 matrix `u * v^T` over `Rat`, `||K - u v^T||_F^2 >= g^2` (via rational Cauchy-Schwarz `(<J^T u, v>)^2 <= ||u||^2 ||v||^2`).
3. **`MultiWidthCredit.lean` (Exact Minimax Online Variable-Action Potential Automata - Primary Theorem!):**
   - *Objects:* Integer parameters `E : Nat`, `A q k_min K_max D R : PNat` (`k_min <= K_max`), action cost `c(0) = q`, `c(k) = q + E + A * k` (`k >= 1`), outcome `a in [0..k]`, excess `Delta(k, a) = E + A * k - q * a`.
   - *Envelope:* `K_safe(d) := min K_max (k_min + (D - 1 - d) / A)` for `0 <= d < D`.
   - *Theorem 3.1 (`causal_minimax_lower_bound`):* For ANY stateful causal policy `pi : State -> Nat` with `pi(s) in {0} union [k_min..K_max]` taking at most `R` consecutive zero actions, the all-zero adversary forces `sum c(k_t) >= (q + (E + A*k_min)/(R+1)) * N - const`.
   - *Theorem 3.2 (`envelope_potential_step`):* With `eps = (E + A*k_min) / (R + 1)`, `Phi(active d) = -d`, `Phi(cool r) = -(D - 1) - (R - r) * eps`, EVERY legal transition (`k in [k_min..K_safe(d)]`, `a in [0..k]`) satisfies `c(k) - (q + eps) * (a + 1) + Phi(s') - Phi(s) <= 0` unconditionally for ALL parameter tuples!
   - *Theorem 3.3 (`envelope_finite_horizon_tightness`):* Telescoping gives exact finite-horizon upper bound `<= (1 + (E + A*k_min)/(q*(R+1))) * Progress + C_init`, matched identically by the `(R + 1)`-cycle at `active(D - 1)` with `k = k_min, a = 0`.
   - *Theorem 3.4 (`streak_aimd_separation_and_breach`):* Formalize exact bait-cycle lower bounds `L(q + E + A*K) / (q*(L+1))` (independent of `R`) and the exact `+1` envelope-breach witness `23/22 > 37/36`.
4. **`RenewalUnimodality.lean` (Discrete Fractional Concavity & Stopping-Bias Identity):**
   - *Theorem 4.1 (`marginal_diff_negative`):* For `0 < p < 1`, `g(k + 1) - g(k) = -c(k + 1) * (1 - p) * p^(k + 1) < 0`.
   - *Theorem 4.2 (`truncated_geom_ratio_unbiased`):* `sum_{j=0}^k j * P(j) = p * sum_{j=0}^k min(k, j + 1) * P(j)` for exact truncated geometric weights `P(j)`, whereas `E[j / min(k, j + 1)] < p` for `k >= 2`.
5. **`CouplingTVBound.lean` (Maximal Coupling & Exact Rational-Square TV Inequality):**
   - *Theorem 5.1 (`maximal_coupling_marginal`):* For finite distributions `p, q : Fin V -> Rat`, `min(p y, q y) + max(0, q y - p y) = q y` and `sum_y max(0, q y - p y) = (1/2) * sum_y |q y - p y|`.
   - *Theorem 5.2 (`rational_square_tv_bound`):* For any positive weights `w, w_tilde : Fin V -> Rat` and `r >= 1` with `w i / r <= w_tilde i <= r * w i`, prove `TV(norm w, norm w_tilde) <= (r - 1) / (r + 1)` via the exact algebraic identity `(r - 1)/(r + 1) - (r^2 - 1)*p*(1 - p)/((r^2 - 1)*p + 1) = (r - 1) * ((r + 1)*p - 1)^2 / ((r + 1)*((r^2 - 1)*p + 1)) >= 0`, plus tightness at `w = (1, r)`.
   - *Theorem 5.3 (`margin_guard_invariance`):* If `|z_tilde i - z i| <= eps` for all `i` and `z_tilde i* - z_tilde j > 2 * eps` for all `j != i*`, then `z i* > z j` for all `j != i*`.

---

## RTX 3080 Live GPU Protocol (Round 2 Handoff for `Astra 6.3`)

**Target Offline Checkpoint (Verified Cached, `HF_HUB_OFFLINE=1`):**
- Model: **`Qwen/Qwen2.5-0.5B`** at `$HOME/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987`
- Architecture: `24` Transformer layers, `hidden_size = 896`, `num_attention_heads = 14`, `num_key_value_heads = 2` (GQA, `head_dim = 64`), `intermediate_size = 4864`, `vocab_size = 151936`, BF16 (`988 MB` -> fits `< 3.5 GiB` VRAM on RTX 3080 10 GiB with `torch.cuda.memory_allocated() == 0` audit at exit).
- Calibration / Eval Prompts (Offline Cached): `openai/gsm8k` test split (`64` calibration prompts, `64` disjoint eval prompts) + CPython stdlib files (`32` eval prompts).

### Four Mandatory GPU Experiments & Quantitative Falsification Kill Gates

1. **GPU-1 (`Schur-Splice` Real Layer Calibration on Qwen2.5-0.5B):**
   - Collect per-layer hidden states $h_\ell \in \mathbb{R}^{896}$ and KV pairs $(K_\ell, V_\ell) \in \mathbb{R}^{128}$ across `64` calibration prompts (`~8,192` token vectors).
   - Compute exact empirical per-layer Schur floors $\operatorname{tr}(S_{B|A,\ell})$, theoretical linear ceilings $R_{\max}^2(\ell)$, and downstream readout metric $M_{\text{LM}} = W_{\text{head}}^\top \Sigma_{\text{logit}} W_{\text{head}}$ (or next-layer $Q_{\ell+1}^\top Q_{\ell+1}$).
   - Compare skipping `4/24` and `6/24` layers via: (i) naive identity skip, (ii) random rank-32 bridge, (iii) unwhitened cross-SVD rank-32 bridge, (iv) isotropic `Schur-Splice` rank-32, and (v) metric-$M$ `Schur-Splice` rank-32 on held-out NLL/perplexity and top-1 token agreement with the full 24-layer model.
   - **Kill Gate K1:** Metric-$M$ rank-32 `Schur-Splice` MUST reduce skip-induced KL divergence vs full model by `>= 2.0x` over naive skip AND strictly beat both random rank-32 and unwhitened cross-SVD on held-out eval prompts; else **FALSIFY** Theorem A1's whitening/metric advantage on real Transformers!

2. **GPU-2 (`Hodge-Skip` Correlation & Coupled Viterbi DP on Qwen2.5-0.5B):**
   - For each layer $\ell \in \{1, \dots, 24\}$, measure attention-matrix Hodge curl fraction $\kappa_\ell^{\text{curl}} := \mathbb{E}\big[\|A_\ell - A_\ell^\top\|_F^2 / (\|A_\ell + A_\ell^\top - 2 I\|_F^2 + \|A_\ell - A_\ell^\top\|_F^2)\big]$ AND empirical linear residual Jacobian skew fraction $\|W_\ell - W_\ell^\top\|_F^2 / \|W_\ell\|_F^2$ alongside single-layer Schur floor $\operatorname{tr}(S_{B|A,\ell})$ and real single-layer skip KL spike.
   - Measure 2-step skip Schur chain penalty $\operatorname{tr}(S_{h_{\ell+1}|h_{\ell-1}} - S_{h_{\ell+1}|(h_{\ell-1}, h_\ell)})$ to test whether consecutive skips compound super-additively on real Qwen2.5 layers.
   - Run exact coupled Viterbi DP (`skip 6/24`, $s_{\max}=2$) vs uniform-stride skip vs early-layer skip vs high-curl skip.
   - **Kill Gate K2:** (a) Single-layer skip KL spike must correlate positively (`Spearman rho > 0.45`) with the joint `(Schur floor, curl fraction)` score (or cleanly record which predictor dominates if curl is neutral on causal attention!), AND (b) coupled Viterbi DP + Schur bridges must strictly beat uniform-stride naive skip AND additive-heuristic skip on held-out KL/token-match at identical layer count (`18/24`).

3. **GPU-3 (Live Self-Speculative `Spec-Credit` Throughput & Drought Immunity):**
   - Deploy the Viterbi-selected `18/24`-layer + rank-32 `Schur-Splice` draft pass inside Qwen2.5-0.5B (`24/24` full target verify) on RTX 3080.
   - First measure real wall-clock hardware cost law $c_{\text{verify}}(k)$ and $c_{\text{draft}}(k)$ across $k \in \{0, 1, \dots, 6\}$ (`cuda.synchronize()` median over 200 steps) to calibrate exact integer `(E, A, q)`!
   - Benchmark `plain_serial`, `static_K4`, `streak_reset`, `aimd`, `flat_dca`, and `spec_credit_ema` (using unbiased ratio-of-EMAs $\hat{p}_t = \text{EMA}(a)/\text{EMA}(\min(k, a+1))$!) on: (i) live GSM8K + code decoding, (ii) real interleaved easy-code / hard-math bursty drought stream, and (iii) adversarial bait injection on real GPU kernels.
   - **Kill Gate K3:** `Spec-Credit` MUST (a) retain `>= 97%` of best-static throughput in the high-acceptance regime, (b) strictly beat `static_K4` and `streak_reset` on interleaved easy/hard droughts, and (c) stay within `+2%` of the theoretical minimax slowdown ceiling `1 + (E + A * k_min) / (q * (R + 1))` on the adversarial bait trace!

4. **GPU-4 (Live RTX 3080 BF16/FP16 Batched-Verify Determinism & Margin-Guarded Replay):**
   - On 64 GSM8K prompts (`max_new_tokens = 256`), measure exact BF16 and FP16 RTX 3080 batch-vs-serial logit drift $\hat{\varepsilon}_W = \max \|\tilde{z}^{(W)} - z^{(1)}\|_\infty$ for verify widths $W \in \{2, 4, 5, 8\}$.
   - Compare unguarded greedy batched verify vs **Margin-Guarded Replay** ($\tilde{\mu}_j \le 2 \hat{\varepsilon}_W \implies$ scalar $W=1$ replay) on bit-exact sequence identity (`N_identical / 64`) and scalar replay trigger fraction.
   - Also measure live softmax TV drift $\operatorname{TV}(q^{(1)}, \tilde{q}^{(W)})$ under temperature $1.0$ and check every token against Theorem C2's exact ceiling $\tanh(\hat{\varepsilon}_W / 2)$.
   - **Kill Gate K4 & K5:** (K4) Margin-Guarded Replay MUST achieve `64/64` (`100%`) bit-exact serial greedy identity on RTX 3080 BF16/FP16 with `< 3%` scalar replay overhead (zero misses when $\tilde{\mu}_j > 2\hat{\varepsilon}_W$); (K5) `100%` of measured live softmax TV drifts must satisfy $\operatorname{TV}(q^{(1)}, \tilde{q}^{(W)}) \le \tanh(\hat{\varepsilon}_W / 2) + 10^{-6}$.
