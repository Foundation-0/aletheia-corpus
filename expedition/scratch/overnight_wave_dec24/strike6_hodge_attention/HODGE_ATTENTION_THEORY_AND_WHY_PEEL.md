# Hodge-Split Attention (HSA) & Kernel-Fused Reversible Attention (KF-RevAttn): Theory, Exact-Operator Transfer, and SOP-27 Why-Peel

## 1. Plain-English First-Principles Picture

Think of an attention layer as a table of pressures telling each token `i` how strongly to pull information from token `j`.

1. **One fair (symmetric) table has a shared score.** If token `i` pulls on token `j` with the exact same raw affinity as `j` pulls on `i` ($B_{ij} = B_{ji} > 0$), then moving token representations toward their neighbors strictly lowers a single global smoothness energy. Every round trip around a triangle of tokens has zero net gain.
2. **Row-normalizing (softmax) breaks visible fairness, but a single head can always be repaired.** Softmax divides row `i` by its own total $d_i = \sum_j B_{ij}$. A high-degree "hub" token and a low-degree "leaf" token get divided by different totals, so $A_{ij} = B_{ij}/d_i \ne B_{ji}/d_j = A_{ji}$. On a simple 4-site path $P_4$, that creates a nonzero Euclidean triangle curl of `1/45`. Yet multiplying row `i` back by $d_i$ recovers the exact symmetric table $B$: every single row-normalized symmetric head is **diagonally symmetrizable (reversible)**, has zero Kolmogorov 3-cycle bias, cannot form a rock-paper-scissors preference cycle, and strictly descends a $D$-weighted Lyapunov energy.
3. **Averaging independently softmaxed heads (`Std-MHA`) breaks reversibility irreparably.** Standard multi-head attention normalizes each head separately and then averages them: $A_{\text{post}} = \sum_h w_h D_h^{-1} B^{(h)}$. Each head needs its own degree repair $D_h$, and when two heads have different degree profiles their repairs conflict. Even when EVERY individual head is symmetric and positive, their post-normalized average creates **irreparable Condorcet preference cycles** ($0 \to 1 \to 2 \to 0$) that NO positive row reweighting can remove, and drives **finite-step rotational blowup** when iterated in a looped Transformer!
4. **Fusing kernels BEFORE softmax (`KF-RevAttn`) restores exact reversibility.** Summing the nonnegative symmetric kernels first and normalizing once ($A_{\text{pre}} = D_{\text{mix}}^{-1} \sum_h w_h B^{(h)}$, computed stably in log-space via $\operatorname{softmax}_j(\operatorname{LogSumExp}_h(\log w_h + S^{(h)}))$) is ALWAYS diagonally symmetrizable, has all real eigenvalues in $[0, 1]$, zero preference cycles, and monotone Lyapunov convergence at arbitrary loop depth.
5. **Why pure symmetry is NOT enough, and how Hodge-Split Attention (`HSA`) wins both worlds.** Real world models contain non-reciprocal, directed cyclic transitions (state $A \to B \to C \to A$, group actions, causal clocks). A purely symmetric kernel gives identical weight to forward and backward cycle neighbors, making `KF-RevAttn` provably blind to cycle direction (`50%` coin flip). **Hodge-Split Attention (`HSA`)** splits attention heads explicitly into:
   - a **Potential Bank** (pre-normalized kernel-fused reversible heads giving exact $D_{\text{mix}}$-metric Lyapunov diffusion), and
   - a **Stability-Gated Curl Bank** (exact $D_{\text{mix}}$-skew-symmetric transport heads clamped by an exact discrete-step stability gate derived from our Lean 4 theorem `SimplexCurl.Rotation.step_grows_iff` and its non-commuting generalization).

---

## 2. Exact Mathematical Foundation (`SimplexCurl`, Lean 4 PR #21)

All algebraic primitives rest on our zero-Mathlib Lean 4 library `SimplexCurl` (129 theorems, 585 declarations, `leanchecker --fresh` exit 0, standard 3 axioms only; `Foundation-0/quotient-lp-bounds#21`, commit `b9d59110e4899f51a45283b4b3f4d88ba24e00bd`).

| Lean 4 Theorem | File | Exact Mathematical Law |
|---|---|---|
| `omega_diff`, `zeroCurl_equivalences` | `Curl` | On $T\Delta_n = \{u : \sum_i u_i = 0\}$, $\Omega_A(e_i - e_k, e_j - e_k) = \omega_A(i,j,k) := (A_{ij}-A_{ji})+(A_{jk}-A_{kj})+(A_{ki}-A_{ik})$. Zero curl iff $A_{ij} = S_{ij} + c_i$ (or $S_{ij} + b_j$) with $S = S^\top$. |
| `rectangleWork_eq`, `no_potential_near` | `Potential` | Work around rectangle $(u, v)$ equals $-\Omega_A(u, v)$; one nonzero $\omega_A(i,j,k)$ rules out any potential in every neighborhood of every simplex point. |
| `scaleRows_isReversible`, `scaleRows_no_preferenceCycle` | `RowScaled`, `Mixture` | For any symmetric $B$ with $d_i > 0$, $A = D^{-1} B$ satisfies $D A = B = (D A)^\top$, zero Kolmogorov cycle gap $\Delta_{ijk}(A) := A_{ij}A_{jk}A_{ki} - A_{ik}A_{kj}A_{ji} = 0$, and cannot contain a preference cycle $A_{ij} > A_{ik}, A_{jk} > A_{ji}, A_{ki} > A_{kj}$. |
| `reversible_iff_cycleGap`, `cycleGap_mix_of_reversible` | `Mixture` | Positive $A$ is reversible iff $\Delta_{ijk}(A) = 0$ for all $i,j,k$. For two reversible kernels, $\Delta_{ijk}(u A + v C) = u v (u\,\text{crossGap}(A,C) + v\,\text{crossGap}(C,A))$. |
| `all_mixtures_reversible_iff` | `Mixture` | All positive mixtures $u D_1^{-1} B^{(1)} + v D_2^{-1} B^{(2)}$ stay reversible iff every triangle satisfies one of **4 exact `Compatible` cases**: (1) equal degree ratios $\rho_i = \rho_j = \rho_k$; (2) equal kernel ratios $\sigma_{ij} = \sigma_{jk} = \sigma_{ki}$; (3) exact cancellation $\sigma_{ij}\rho_i\rho_j = \text{const}$ (witness `kernelR/S`); (4) paired degeneracy $\rho_i = \rho_j \wedge \sigma_{jk} = \sigma_{ki}$. |
| `mixture_no_weightedPotential` | `Witnesses` | For symmetric positive `kernelP` and `kernelQ`, `crossGap(P,Q) = 1/21`, `crossGap(Q,P) = 31/420`, $\Delta_{012}(u A_P + v A_Q) = u v(\frac{1}{21} u + \frac{31}{420} v) > 0$. At $u=v=1/2$, $\Delta_{012} = 17/1120$, Kolmogorov ratio $= 435/299 \ne 1$, and `nextPreference = (1/84, 3/40, 1/24) > 0` forms a Condorcet cycle that NO positive row weights can repair! |
| `act_skewHalf_sq`, `unprojected_square_fails`, `dot_act_skewHalf` | `Rotation` | On $T\Delta_3$ with tangent projector $P$: $(P K P)^2 v = -\frac{w^2}{12} v$ and $\langle v, P K P v \rangle = 0$ (projection is mandatory: $K_{ij}=j-i$ has $w=0$ yet $(K^2 v)_0 = -3 \ne 0$). Skew curl does ZERO work in continuous time. |
| `step_length`, `step_grows_iff` | `Rotation` | Under uniform damping $m$ ($A + A^\top = -2m I$) and explicit step $h > 0$: $\|v + h P A v\|_2^2 = \left((1 - h m)^2 + \frac{h^2 w^2}{12}\right) \|v\|_2^2$. Finite-step blowup occurs **if and only if** $12(2m - h m^2) < h w^2$. |

Note on nuance from PR #21 (honest accounting): the earlier `9/128` mixed-field witness (`mixedField`) is NOT an irreparable weighted-potential obstruction because positive row weights `(55, 39, 39, 55)` annihilate its curl (`mixedField_repaired`). The genuine irreparable obstruction is `kernelP/Q`'s Condorcet preference cycle (`mixture_no_weightedPotential`).

---

## 3. Exact-Operator Transfer & SOP-27 Why-Peel (T1-T4)

We enforce Law 5 Exact-Operator Transfer: prove the exact operator match AND expose every exact breaking point where standard neural attention departs from `SimplexCurl`.

### T1. Single-Head Softmax Log-Kolmogorov Identity & Pre-Normalized Log-Space Fusion (`KF-RevAttn`)

Let a single attention head compute $B_{ij} = \exp(Z_{ij}) > 0$ and $A_{ij} = B_{ij} / d_i$ with $d_i = \sum_j B_{ij}$. In the multiplicative Kolmogorov 3-cycle ratio, the row denominators $d_i d_j d_k$ cancel identically:

$$\log \frac{A_{ij} A_{jk} A_{ki}}{A_{ik} A_{kj} A_{ji}} = \log \frac{B_{ij} B_{jk} B_{ki}}{B_{ik} B_{kj} B_{ji}} = (Z_{ij} - Z_{ji}) + (Z_{jk} - Z_{kj}) + (Z_{ki} - Z_{ik}) = \omega_Z(i, j, k).$$

**Theorem 1 (Exact Single-Head Softmax Reversibility):** A single softmax attention head $A = \operatorname{softmax}(Z)$ is diagonally symmetrizable ($\Delta_{ijk}(A) = 0$) **if and only if** $\omega_Z \equiv 0$, i.e., $Z_{ij} = S_{ij} + a_i + b_j$ for some symmetric $S = S^\top$ (`zeroCurl_equivalences`). Row shift $a_i$ cancels in softmax; column shift $b_j$ scales columns by $e^{b_j}$ while preserving diagonal symmetrizability under $d_i e^{-b_i}$.

Now specialize each potential head $h \in \mathcal{P}$ to the symmetric Gram logit:
$$S^{(h)} = \frac{Q_h Q_h^\top + K_h K_h^\top}{2 \tau} = \left(S^{(h)}\right)^\top \succeq 0.$$
By the Schur product theorem, because $S^{(h)} \succeq 0$, its entrywise exponential $B^{(h)} = \exp(S^{(h)}) = \sum_{r=0}^\infty \frac{1}{r!}(S^{(h)})^{\circ r}$ is **symmetric, entrywise strictly positive, AND positive semidefinite** ($B^{(h)} \succeq 0$).

For positive head weights $w_h > 0$, **Pre-Normalized Kernel-Fused Attention (`KF-RevAttn`)** fuses all potential heads BEFORE row normalization:
$$L_{\text{mix}} = \operatorname{LogSumExp}_{h \in \mathcal{P}}\!\left(\log w_h + S^{(h)}\right), \qquad A_{\text{pot}} = \operatorname{softmax}_j(L_{\text{mix}}) = D_{\text{mix}}^{-1} \sum_{h \in \mathcal{P}} w_h B^{(h)}.$$
Because $B_{\text{mix}} = \sum_{h \in \mathcal{P}} w_h B^{(h)}$ is symmetric, entrywise positive, and PSD:
1. $A_{\text{pot}}$ is **exact $D_{\text{mix}}$-reversible** ($\Delta_{ijk}(A_{\text{pot}}) \equiv 0$, Kolmogorov ratio $\equiv 1$, zero preference cycles).
2. $D_{\text{mix}}^{-1/2} B_{\text{mix}} D_{\text{mix}}^{-1/2} \in [0, I]$, so ALL eigenvalues of $A_{\text{pot}}$ are **purely real in $[0, 1]$**, and all eigenvalues of the graph Laplacian $L_{\text{pot}} = I - A_{\text{pot}}$ lie in **$[0, 1]$**!
3. Paired with a symmetric PSD channel map $M_{\text{pot}} \succeq 0$, the looped update
   $$X^{(t+1)} = X^{(t)} - h \left[m(X^{(t)} - X_{\text{in}}) + (I - A_{\text{pot}}) X^{(t)} M_{\text{pot}}\right]$$
   is exact $D_{\text{mix}}$-gradient descent on the strictly convex quadratic Lyapunov potential
   $$\mathcal{E}_{D_{\text{mix}}}(X) = \frac{m}{2}\operatorname{tr}\!\left((X - X_{\text{in}})^\top D_{\text{mix}} (X - X_{\text{in}})\right) + \frac{1}{2}\operatorname{tr}\!\left(X^\top (D_{\text{mix}} - B_{\text{mix}}) X M_{\text{pot}}\right),$$
   and contracts monotonically in $D_{\text{mix}}$-norm whenever $0 < h(m + \|M_{\text{pot}}\|_2) < 2$.

### T2. Why Post-Normalized Multi-Head Mixing (`Std-MHA`) Breaks Reversibility Even for Symmetric Heads

In standard multi-head attention, each head normalizes independently before mixing: $A_{\text{post}} = \sum_h w_h D_h^{-1} B^{(h)}$. Even if every head has symmetric $Q_h = K_h$ (so $\omega_{Z^{(h)}} \equiv 0$) and shared scalar value map, the denominators $d_i^{(h)}$ no longer cancel across heads. By `all_mixtures_reversible_iff`, reversibility fails outside the 4 measure-zero `Compatible` conditions, generating irreparable Condorcet preference cycles (`kernelP/Q`: `cycleGap = 17/1120`, ratio `435/299`, `nextPref = (1/84, 3/40, 1/24)`) and finite-step rotational instability.

### T3. Honest Breaking-Point Audit (Where Standard Attention Breaks `SimplexCurl` & Exact Cures!)

No vocabulary smuggling: here are the **5 exact breaking points** between `SimplexCurl` on $\mathbb{Q}^3$ and a looped multi-channel Transformer on $\mathbb{R}^{N \times D}$, plus our exact architectural remedies (and what remains empirical):

1. **Breaking Point 1: Asymmetric Logits ($Q_h \ne K_h$).**
   Decompose $Z = S + \Omega$ with $S = S^\top, \Omega = -\Omega^\top$. By Theorem 1, $\Omega$ drives exact irreversibility $\omega_Z = \omega_\Omega$. `HSA` explicitly segregates symmetric affinities into the Potential Bank ($\mathcal{P}$) and antisymmetric directional transport into the Curl Bank ($\mathcal{C}$).

2. **Breaking Point 2: Non-Symmetric Value-Output Maps ($W_V W_O \ne (W_V W_O)^\top$).**
   The full token-channel operator is $A \otimes M$. Even if $A$ is reversible, an asymmetric channel matrix $M$ injects channel-space rotation. Worse, for a skew spatial operator $K_D$ paired with a skew channel map $M_{\text{asym}}$, the Kronecker product $K_D \otimes M_{\text{asym}}$ is **symmetric** and can have positive eigenvalues (anti-damping growth even in continuous time! Verified in `verify_hodge_attn_exact_q.py` S4.3: `work_D = -6 != 0`).
   - **Exact Cure:** Parameterize $M_{\text{pot}} = \frac{1}{2 d_{\mathcal{P}}}(W_{V,\mathcal{P}} W_{V,\mathcal{P}}^\top + W_{O,\mathcal{P}}^\top W_{O,\mathcal{P}}) \succeq 0$ (symmetric PSD, clamped to $\|M_{\text{pot}}\|_2 \le \rho_{\text{pot}}$) and $M_{\text{curl},c} = \frac{1}{2\sqrt{d_h}}(W_{V,c} W_{O,c} + W_{O,c}^\top W_{V,c}^\top) = M_{\text{curl},c}^\top$ (symmetric!). Then for any $D$-skew $K_D$:
     $$\langle X, K_D X M_{\text{curl}} \rangle_D = \operatorname{tr}\!\left(X^\top D K_D X M_{\text{curl}}\right) = 0 \quad \forall X \in \mathbb{R}^{N \times D}$$
     (exact zero continuous-time work in full multi-channel space; verified in S2.3!).

3. **Breaking Point 3: Heterogeneous Degrees $D_{\text{mix}} \ne c I$ & Sequence Length $N > 3$.**
   Two traps arise at $N > 3$ with irregular degrees:
   - Naive Euclidean skew $P K P$ is NOT skew-symmetric in the Potential Bank's $D_{\text{mix}}$ inner product.
   - Naive $D_{\text{mix}}^{-1} (P K P)$ IS $D_{\text{mix}}$-skew, but suffers $1 / d_{\min}$ spectral amplification on low-degree nodes!
   - **Exact Cure ($D^{1/2}$-Whitened Tangent Projection + $N$-Site Parseval Curl Identity):**
     Let $\tilde{d}_i = d_{\text{mix},i} / \operatorname{mean}(d_{\text{mix}})$, $u_i = \sqrt{\tilde{d}_i} / \|\sqrt{\tilde{d}}\|_2$, and $P_{\tilde{D}} = I - u u^\top$. For each curl head $c \in \mathcal{C}$ with $\hat{A}_c = \operatorname{softmax}_j(Q_c K_c^\top / \tau)$, define:
     $$\tilde{K}_c := P_{\tilde{D}} \left(\frac{\hat{A}_c - \hat{A}_c^\top}{2}\right) P_{\tilde{D}}, \qquad K_{D,c} := \tilde{D}^{-1/2} \tilde{K}_c \tilde{D}^{1/2}.$$
     This simultaneously enforces **four exact invariants**:
     (i) Exact $D_{\text{mix}}$-skew-symmetry ($D_{\text{mix}} K_{D,c} = -(D_{\text{mix}} K_{D,c})^\top$),
     (ii) Constant invariance ($K_{D,c} \mathbf{1} = 0$),
     (iii) Stationary-measure conservation ($d_{\text{mix}}^\top K_{D,c} = 0$),
     (iv) Degree-free $D$-operator norm ($\|K_{D,c}\|_{D \to D} = \|\tilde{K}_c\|_2 \le 1$, zero $1/d_{\min}$ blowup!).

   Furthermore, we prove the **$N$-Site Exact Curl Parseval Identity** (verified over exact $\mathbb{Q}$ in S2.1 for $N = 3, 4, 5$):
   $$\sum_{i,j,k=1}^N \omega_K(i,j,k)^2 = 12 N \|P_{T\Delta_N} K P_{T\Delta_N}\|_F^2.$$
   Since real skew-symmetric singular values come in equal pairs $\pm i\sigma_r$, $\|P K P\|_2^2 \le \frac{1}{2}\|P K P\|_F^2 = \frac{1}{24N}\sum_{i,j,k} \omega_K(i,j,k)^2$ (with **exact equality** at $N=3$ and for every rank-2 skew head!). Defining the spectral curl $w_{\text{spec}} := \sqrt{12} \|\tilde{K}\|_2$ recovers Opus 5.6's exact $N=3$ triangle curl $|\omega_K(0,1,2)|$ while avoiding the $\sqrt{\operatorname{rank}/2}$ Frobenius slack on full-rank $N$-cycles.

4. **Breaking Point 4 (NEW THEOREM!): Non-Commuting Potential + Curl Destabilization!**
   A subtle trap we caught during exact analysis: suppose the Potential step $I - h(m I + \mathcal{S}_0)$ contracts strictly ($0 \preceq \mathcal{S}_0 \preceq \rho_{\text{pot}} I$) AND the Curl step $I - h m I + h \mathcal{K}$ satisfies Opus 5.6's bare uniform Lean 4 bound $h w^2 \le 12(2m - h m^2)$. Does their sum $I - h(mI + \mathcal{S}_0) + h\mathcal{K}$ necessarily contract?
   **NO!** Exact-$\mathbb{Q}$ counterwitness (verified in S2.5a & S4.4): at $h=1, m=1/2, \rho_{\text{pot}}=1, \mathcal{S}_0 = \operatorname{diag}(1, 0), \mathcal{K} = [[0, -4/5], [4/5, 0]]$:
   - Potential alone contracts by factor $1/4 < 1$;
   - Curl alone contracts by factor $89/100 < 1$ (strictly inside the uniform Lean 4 disc!);
   - Yet on $v = (1, 1)^\top$, the non-commuting cross term $-2 h^2 \langle \mathcal{S}_0 v, \mathcal{K} v \rangle = +8/5 > 0$ drives the joint step to $\|M v\|^2 / \|v\|^2 = 169/100 > 1$ (exponential blowup!).

   **Theorem 2 (Exact Non-Commuting Joint Potential+Curl Contraction Gate):**
   In $D_{\text{mix}}^{1/2}$-whitened coordinates, let $0 \preceq \mathcal{S}_0 = \tilde{L}_{\text{pot}} \otimes M_{\text{pot}} \preceq \rho_{\text{pot}} I$ with $h(2m + \rho_{\text{pot}}) < 2$, and let $\mathcal{K} = -\mathcal{K}^\top$ satisfy $\|\mathcal{K}\|_2 \le w_{\text{spec}} / \sqrt{12}$. Using $\langle v, \mathcal{S}_0 v \rangle \ge \|\mathcal{S}_0 v\|^2 / \rho_{\text{pot}}$, $\langle v, \mathcal{K} v \rangle = 0$, and completing the square in $s = \|\mathcal{S}_0 v\|/\|v\|$:
   $$\|(I - h(mI + \mathcal{S}_0) + h\mathcal{K}) v\|_2^2 \le \left((1 - hm)^2 + h^2 \frac{2(1-hm)}{2(1-hm) - h \rho_{\text{pot}}} \frac{w_{\text{spec}}^2}{12}\right) \|v\|_2^2.$$
   Therefore, **strict non-commuting contraction holds for ALL non-commuting $(\mathcal{S}_0, \mathcal{K})$** whenever:
   $$h w_{\text{spec}}^2 \le 12(2m - h m^2)\left(1 - \frac{h \rho_{\text{pot}}}{2(1 - h m)}\right).$$
   When $\rho_{\text{pot}} = 0$, this reduces identically to Lean 4's `step_grows_iff`. In `HSA-Gated`, we enforce this exact bound with safety margin $\gamma = 0.90$ via the differentiable gate $\eta_{\text{gate}} = \min(1, w_{\max} / (w_{\text{curl}} + \varepsilon))$. (Exact-$\mathbb{Q}$ verified in S2.5b-c: at $h=1, m=1/2, \rho_{\text{pot}}=1/2, k=3/5 < \sqrt{3/8}$, exact $\sigma_{\max}^2 = (9/10)^2 = 81/100 < 1$, analytic upper bound $97/100 < 1$!)

5. **Breaking Point 5 (Honest Nonlinearity Scope Boundary):**
   In a Transformer, $Q(X^{(t)})$ and $K(X^{(t)})$ depend on $X^{(t)}$, so $A_{\text{pot}}(X^{(t)})$, $D_{\text{mix}}(X^{(t)})$, and $K_D(X^{(t)})$ evolve with $t$. Theorem 2 holds rigorously for the **frozen-kernel / per-step linear operator** (and locally around fixed points where kernel Jacobians $\partial A / \partial X$ are small). We anchor queries/keys to $\operatorname{LayerNorm}(X^{(t)} + X_{\text{in}})$ to stabilize topology across $T=48$ loops, while acknowledging honestly that global nonlinear contraction over arbitrary state-dependent $Q(X), K(X)$ is empirically tested rather than algebraically proved.

### T4. Exact Directed-Cycle Expressivity Obstruction & Two-Regime Predictions

Consider opposite directed cycles $C_N^+$ ($i \to i+1 \bmod N$) and $C_N^-$ ($i \to i-1 \bmod N$) with $O(N)$-orthonormal node/successor embeddings $z_i = (e_i, e_{\pi(i)})$ (zero positional encodings).
- **Symmetric Blindness (`KF-RevAttn`):** Any $O(d)$-equivariant symmetric bilinear kernel $S(z_i, z_j) = a\langle e_i, e_j\rangle + b\langle e_{\pi(i)}, e_{\pi(j)}\rangle + c(\langle e_i, e_{\pi(j)}\rangle + \langle e_{\pi(i)}, e_j\rangle)$ evaluates to identical weights on successor $j = \pi(i)$ and predecessor $j = \pi^{-1}(i)$, yielding **bit-identical** attention matrices $A_{\text{pre}}(C_N^+) \equiv A_{\text{pre}}(C_N^-)$ (`||diff||_F^2 = 0` verified over exact $\mathbb{Q}$ in S3.1 for $N=3, 4$).
- **Hodge Separation (`HSA-Gated`):** The directed advection-diffusion generator splits exactly as $I - \alpha P_\pi = (1 - \alpha) I + \alpha(I - \frac{P_\pi + P_\pi^\top}{2}) - \alpha\frac{P_\pi - P_\pi^\top}{2}$. `HSA`'s Potential Bank learns the undirected Laplacian while its stability-gated Curl Bank learns $\frac{P_\pi - P_\pi^\top}{2}$, separating $C_N^+$ vs $C_N^-$ with exact rational margin while contracting monotonically to $u^* = (1-\alpha)(I - \alpha P_\pi)^{-1} s$ (verified over exact $\mathbb{Q}$ in S3.2-S3.3!).

| Architecture (Matched $4D^2+H$ Params) | Regime A: Undirected Equilibrium ($T=6 \to 48$) | Regime B: Directed Cyclic Tracking ($T=6 \to 48$) | Kolmogorov Gap $\Delta_{ijk}(A)$ |
|---|---|---|---|
| `std_mha` (Post-Norm Multi-Head) | Risk of overshoot / divergence at $T=24, 48$ | Tracks direction at $T=6$, risks $T=24, 48$ instability | Nonzero (uncontrolled) |
| `kf_rev_attn` (Pre-Norm Symmetric) | **Stable monotone extrapolation to $T=48$** | **MUST FAIL (`dir_acc ~ 50%`, high MSE floor)** | **Exact 0** |
| `hsa_ungated` (Ablation, $\eta \equiv 1$) | Stable if curl stays tiny; risks blowup if curl grows | Tracks direction at $T=6$, risks blowup at $T=24, 48$ | 0 on $A_{\text{pot}}$, ungated curl |
| **`hsa_gated` (OUR ARCHITECTURE)** | **Stable monotone extrapolation to $T=48$** | **Tracks direction (~95-100%) AND stays stable to $T=48$** | **0 on $A_{\text{pot}}$, Lean-4 gated curl** |

---

## 4. Exact-$\mathbb{Q}$ Certificate Reference

All claims in Sections 2 and 3 are independently checked in `verify_hodge_attn_exact_q.py` (stdlib-only `fractions.Fraction`, 0 bare asserts, 0 float literals, 46/46 checks PASS, 5/5 planted faults rejected, bit-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`).
