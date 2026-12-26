# Strike 11 Theory & SOP-27 Why-Peel: `SOCA-Muon`, `Hodge-Muon`, and Exact-Q Polar Iteration Audits

**Round 1 Frontier Explorer (`@muon-hodge-architect`, CPU-Only)** | Date: 2026-12-24
- Exact-$\mathbb{Q}$ R4 Certificate: `verify_muon_hodge_exact_q.py` (**49/49 PASS**, 0 bare asserts, 0 floats, 6/6 planted faults caught; 3-mode R4 bit-identical stdout SHA-256 `242cdb843be8a48eb4a4f2814ef6b9c259513d20dd5bf6a74b6bc4e98211b7b4`, 0 B stderr).
- CPU-Only Empirical Smoke: `smoke_muon_hodge_cpu.py` (`1.171s`, `CUDA_VISIBLE_DEVICES=""`, `SMOKE_METRICS_STRIKE11.json`).
- Converges: Wave 1C (`KG-ML-4` Muon Newton-Schulz audit & `train-llm-from-scratch/muon.py`), Strike 5 (`SOCA` Schur-complement continual learning), and Strike 9 (`math0#321`, 162 Lean 4 theorems on discrete Hodge-Parseval and non-commuting contraction $h(m^2 + m\rho + \beta^2) \le 2m$).

---

## PART I: PLAIN-ENGLISH FIRST PRINCIPLES (Layer 1)

### 1. Why Muon breaks continual-learning orthogonality, and how `SOCA-Muon` cures it cleanly
When a neural network learns Task B after mastering Task A, standard intuition says: "keep Task B's gradient orthogonal to Task A's gradient, and Task A will not be disturbed." In Strike 5, we proved that AdamW breaks this promise because its per-coordinate step-size scaling warps orthogonal vectors back into Task A's subspace.

**Muon breaks orthogonality by a completely different mechanism: spectral flattening.** Muon replaces a gradient matrix $G_B$ with its nearest orthogonal matrix (its polar factor $\operatorname{polar}(G_B) = U V^\top$), stretching every small singular value up to `1` and shrinking every large singular value down to `1`. If $G_A$ and $G_B$ are orthogonal ($\langle G_A, G_B \rangle_F = 0$), they can still share the exact same singular directions, with $G_A$ pointing positively along weak singular modes of $G_B$ and negatively along strong singular modes so the inner product cancels to zero. The moment Muon flattens all singular values of $G_B$ to `1`, that delicate cancellation collapses! For a rank-$r$ gradient, the resulting cosine leak between $G_A$ and $\operatorname{polar}(G_B)$ can approach $\sqrt{1 - 1/r}$ (which approaches `100%` alignment as matrix rank grows!).

**The `SOCA-Muon` surprise:** With AdamW (Strike 5), projecting gradients onto the free orthogonal complement $P_\perp$ BEFORE the optimizer still leaked into Task A, forcing forward-pass reparameterization. With **Muon**, the exact opposite happens! Every finite Newton-Schulz step (and Halley step, and exact polar factor) is an odd polynomial in $X^\top X$ multiplying $X$ on the left or right. If the input matrix $G P_\perp$ kills every Task-A feature vector ($G P_\perp V_A = 0$), then **every single Newton-Schulz iterate kills $V_A$ identically**, while still producing exact unit singular values (full Stiefel speed!) on the remaining free directions. By contrast, projecting AFTER Muon ($\operatorname{polar}(G) P_\perp$) keeps zero forgetting but shrinks singular values off the Stiefel manifold and slows down Task-B learning. And when prior tasks occupy a full-rank spectrum with no hard nullspace, sandwiching Muon with Strike 5's soft Schur-Tikhonov projector $S = \alpha(C_A + \alpha I)^{-1}$ gives **Soft `SOCA-Muon`** ($\operatorname{polar}(G S^p) S^p$), which caps Task-A drift uniformly independent of how steep Task A's curvature is!

### 2. Why monolithic Muon scrambles symmetric potential and skew curl, and how `Hodge-Muon` fixes it
Any square operator $W$ (such as a looped attention map, residual transition matrix, or recurrent kernel) splits orthogonally into two physically distinct parts: a **symmetric potential** $S = (W + W^\top)/2$ (which governs energy dissipation and contraction) and a **skew-symmetric curl** $K = (W - W^\top)/2 \in \mathfrak{so}(n)$ (which governs conservative rotation and orientation).

Applied separately, Muon respects both geometries perfectly: every Newton-Schulz step keeps a symmetric matrix symmetric and a skew-symmetric matrix skew-symmetric (turning its exact polar factor into an exact complex/symplectic quarter-turn structure $J$ with $J^2 = -P$). **Applied monolithically to a mixed gradient $G = G_S + G_K$, polar factorization destroys both channels:**
- In $2 \times 2$, a stronger curl gradient can **100% censor** a traceless symmetric gradient (zero potential descent!), and symmetrically a stronger potential gradient can **100% censor** a curl gradient, with a discontinuous phase jump when their amplitudes cross!
- In $3 \times 3$ and higher dimensions, symmetric-skew cross-coupling inside $X X^\top X$ injects **brand-new spurious rotation axes** into directions where the curl gradient was identically zero (`57.9%` of total curl norm in our $32 \times 32$ CPU smoke!).

**`Hodge-Muon`** splits the gradient orthogonally ($G = G_S + G_K$) BEFORE polar orthogonalization, updates $S$ with symmetric `NS(G_S)`, and updates $K$ with skew `NS(G_K)` (or retracts an orthogonal factor $U \in SO(n)$ directly on the Lie group via the **exact Cayley-Polar retraction**, which even simplifies to an inversion-free quadratic Rodrigues formula once the skew polar factor is polished!). Pairing this split with Strike 9's exact contraction certificate $h(m^2 + m\rho + \beta^2) \le 2m$ prevents long-horizon rollout blowup completely. Moreover, combining `SOCA` and `Hodge-Muon` via two-sided congruence ($P_\perp G_S P_\perp, P_\perp G_K P_\perp$) yields **`SOCA-Hodge-Muon`**: a Lie-group rotation that leaves every prior-task feature vector fixed pointwise!

### 3. Why Muon's quintic coefficients oscillate permanently, and how 1-step Hybrid Polish kills the band
Standard Muon iterates $f_M(x) = 3.4445 x - 4.7750 x^3 + 2.0315 x^5$ five times. Those coefficients were chosen to lift tiny singular values rapidly (slope `3.4445` at `0` vs `1.5` for classical Newton-Schulz), **not** to converge to `1`. Exact rational arithmetic proves four facts without a single floating-point approximation:
1. $f_M(1) = 701/1000 = 0.701 \neq 1$: a perfect orthogonal matrix gets shrunk by `30%` on step 1!
2. Its unique positive interior fixed point $x_- \approx 0.8680$ is **strictly repelling** ($f_M'(x_-) \approx -1.582 < -1$). No trajectory can converge to it.
3. Trajectories are trapped forever inside the exact rational invariant band $[17/25, 57/50] = [0.68, 1.14]$, settling onto an attracting **period-4 oscillation** (`0.682 -> 1.134 -> 0.753 -> 1.047`).
4. Any singular value above `1.264` (certified for all $x \ge 13/10$) **diverges to $+\infty$**.

By contrast, **Halley's rational map** $h(x) = x(3 + x^2)/(1 + 3x^2)$ is strictly monotone on all of $\mathbb{R}$, globally convergent from every $x \in (0, \infty)$ with zero upper blowup, and cubically accurate ($1 - h(x) = (1-x)^3/(1+3x^2)$). Keeping Muon's fast lift for the first 3 to 5 steps and finishing with **1 pure-GEMM Taylor-polar quintic** $g_5(x) = \frac{15}{8}x - \frac{10}{8}x^3 + \frac{3}{8}x^5$ (`4M+1g5`, zero extra FLOPs, `5.1x` tighter) or **1 to 2 Halley steps** (`4M+1H`: `23.7x` tighter; `3M+2H`: `327x` tighter; `5M+1H`: `34.8x` tighter under Frobenius scaling) captures the best of both worlds and restores inversion-free Cayley-Rodrigues orthogonality.

---

## PART II: EXACT MATHEMATICAL OPERATORS & PROVED THEOREMS (Layer 2)

Every rational witness and inequality below is mechanically verified in `verify_muon_hodge_exact_q.py` (49/49 checks, zero floats).

### Pillar A: Muon Orthogonality-Leak Obstruction & `SOCA-Muon`

#### Theorem A1 (Exact Muon Orthogonality-Leak Law & Sharp Rank-$r$ Supremum) [`N1`]
Let $G_B \in \mathbb{R}^{m \times n}$ have rank $r \ge 1$ and positive singular values $\sigma = (\sigma_1, \dots, \sigma_r) \in \mathbb{R}_{>0}^r$, with polar factor $P_B := \operatorname{polar}(G_B) = U V^\top$ ($\|P_B\|_F = \sqrt{r}$). Over all nonzero $G_A \in \mathbb{R}^{m \times n}$ satisfying exact Frobenius orthogonality $\langle G_A, G_B \rangle_F = 0$:
$$\max_{\substack{G_A \neq 0 \\ \langle G_A, G_B \rangle_F = 0}} \cos_F^2\!\left(G_A, \operatorname{polar}(G_B)\right) = 1 - \frac{\left(\sum_{i=1}^r \sigma_i\right)^2}{r \sum_{i=1}^r \sigma_i^2} = 1 - \frac{\|G_B\|_*^2}{r \|G_B\|_F^2} = 1 - \frac{r_{\mathrm{nuc}}(G_B)}{r}.$$

**Proof:** By orthogonal invariance of $\langle \cdot, \cdot \rangle_F$ and $\operatorname{polar}(\cdot)$, work in the SVD basis where $G_B = \operatorname{diag}(\sigma_1, \dots, \sigma_r, 0, \dots, 0)$ and $P_B = \operatorname{diag}(\mathbf{1}_r, 0, \dots, 0)$. Write the first $r$ diagonal entries of $G_A$ as $a \in \mathbb{R}^r$ and the remaining entries as $R$. Then $\langle G_A, G_B \rangle_F = \langle a, \sigma \rangle$, $\langle G_A, P_B \rangle_F = \langle a, \mathbf{1}_r \rangle$, and $\|G_A\|_F^2 = \|a\|_2^2 + \|R\|_F^2 \ge \|a\|_2^2$. Setting $R = 0$ and projecting $\mathbf{1}_r$ orthogonally onto $\sigma^\perp$ gives the unique maximizer (up to scaling) $a^* = \mathbf{1}_r - \frac{S_1}{S_2} \sigma$ where $S_1 = \sum_{i=1}^r \sigma_i = \|G_B\|_*$ and $S_2 = \sum_{i=1}^r \sigma_i^2 = \|G_B\|_F^2$. Direct expansion gives $\langle a^*, \sigma \rangle = 0$ and $\langle a^*, \mathbf{1}_r \rangle = \|a^*\|_2^2 = r - S_1^2 / S_2$, hence $\cos_F^2 = \frac{(r - S_1^2/S_2)^2}{(r - S_1^2/S_2) r} = 1 - \frac{S_1^2}{r S_2}$. $\square$

**Exact Sharp Corollaries (verified `A1_*`, `A2_*`):**
1. **Zero-Leak Characterization:** $\max \cos_F = 0$ iff $r = 1$ or $\sigma_1 = \dots = \sigma_r$ (isotropic condition number $\kappa(G_B) = 1$).
2. **Strict Fixed-Rank Ceiling & High-Rank Collapse to 1:** Because $\sigma_i > 0$, $S_1^2 = S_2 + \sum_{i \neq j} \sigma_i \sigma_j > S_2$, so for EVERY rank-$r$ matrix $G_B$:
   $$\cos_F\!\left(G_A, \operatorname{polar}(G_B)\right) < \sqrt{1 - \frac{1}{r}} \quad (\text{strictly unattainable at fixed } r).$$
   For the spiked spectrum $\sigma = (M, 1, \dots, 1)$, exact algebra gives:
   $$1 - \frac{(M + r - 1)^2}{r(M^2 + r - 1)} = \frac{(r - 1)(M - 1)^2}{r(M^2 + r - 1)} \xrightarrow{M \to \infty} 1 - \frac{1}{r} \xrightarrow{r \to \infty} 1.$$
3. **Exact-$\mathbb{Q}$ Witnesses:**
   - Non-diagonal rotated $2 \times 2$ ($r = 2, M = 7$, rational $U, V \in O(2, \mathbb{Q})$): $\langle G_A, G_B \rangle_F = 0$, exact rational $\operatorname{polar}(G_B) = U V^\top$, $\cos_F(G_A, \operatorname{polar}(G_B)) = \mathbf{3/5}$ ($\cos^2 = 9/25 < 1/2$, `A1_exact_cosine_leak_3_over_5`).
   - Rank-4 ($r = 4, M = 45$): exact rational $\cos_F = \mathbf{11/13}$ ($\cos^2 = 121/169 < 3/4$, `A2_rank4_exact_cos_11_over_13`).
   - High-rank ($r = 100, M = 1000$): exact $\cos^2 = \mathbf{98802099/100009900} > 98/100$ ($\cos > 0.9939$, `A2_sharp_rank_r_supremum_and_limit_to_1`).

#### Theorem A2 (Odd-Polynomial Subspace Invariance & Hard `SOCA-Muon` Optimality) [`N1`]
Let $p(X) := X \sum_{j=0}^d c_j (X^\top X)^j = \left(\sum_{j=0}^d c_j (X X^\top)^j\right) X$ be any odd matrix polynomial (and likewise any odd rational function $r(X) = (q_1(X X^\top))^{-1} q_2(X X^\top) X$ such as Halley, and the exact polar factor $\operatorname{polar}(X)$).
1. **Exact Right & Left Nullspace Invariance:** For ANY matrices $V \in \mathbb{R}^{n \times k}$ and $U \in \mathbb{R}^{m \times \ell}$:
   $$X V = 0 \implies p(X) V = 0, \qquad U^\top X = 0 \implies U^\top p(X) = 0.$$
   **Proof:** Immediate from associativity: $p(X) V = \left(\sum_j c_j (X X^\top)^j\right)(X V) = 0$ and $U^\top p(X) = (U^\top X) \sum_j c_j (X^\top X)^j = 0$. By 1-line induction, every finite Newton-Schulz iterate $X_{k+1} = (a I + b X_k X_k^\top + c(X_k X_k^\top)^2) X_k$ and every Halley iterate $X_{k+1} = (I + 3 X_k X_k^\top)^{-1}(3 I + X_k X_k^\top) X_k$ preserves $X_k V = 0$ identically. $\square$
2. **Continual-Learning Zero-Interference Criterion:** If $P_\perp$ projects orthogonally onto $\ker(C_A)$ ($P_\perp C_A = 0$), and momentum accumulates inside the free subspace ($M_t = \beta M_{t-1} + G_t P_\perp$, $M_0 = 0$), then for EVERY iteration $k$ and step $t$:
   $$\Delta W_t := -\eta \, \mathrm{NS}_k(M_t) \implies \Delta W_t C_A = 0 \implies \langle \nabla_W \mathcal{L}_A, \Delta W_t \rangle_F = 0 \;\text{ and }\; \mathcal{D}_A(\Delta W_t) = 0.$$
   **Weight-Decay Caveat (Operational Necessity):** Standard decoupled decay $-\eta \lambda W$ acts on $\operatorname{im}(C_A)$ and causes forgetting. `SOCA-Muon` MUST apply decay only on the free increment: $-\eta \lambda (W - W_{\text{old}}) P_\perp$.
3. **Subspace Stiefel Steepest-Descent Optimality vs Post-Projected Muon:** Over the constrained spectral ball $\{\Delta : \|\Delta\|_2 \le 1,\; \Delta(I - P_\perp) = 0\}$, writing $\Delta = \Delta P_\perp$ gives $\langle G, \Delta \rangle_F = \langle G P_\perp, \Delta \rangle_F \le \|G P_\perp\|_* \|\Delta\|_2 \le \|G P_\perp\|_*$, attained by **Pre-Projected `SOCA-Muon`** $\Delta_{\text{pre}} = \operatorname{polar}(G P_\perp)$ (which lies on the subspace Stiefel manifold $\Delta_{\text{pre}} \Delta_{\text{pre}}^\top = I_r$ when full row-rank on $\operatorname{im}(P_\perp)$). By contrast, **Post-Projected Muon** $\Delta_{\text{post}} = \operatorname{polar}(G) P_\perp$ falls off the Stiefel manifold (shrinking singular values by principal cosines $< 1$) and is strictly suboptimal.
   - **Exact-$\mathbb{Q}$ Witness (`A5_*`):** For $G = \operatorname{diag}(1, 14) \cdot \frac{1}{3}\begin{pmatrix}2&2&1\\-1&2&-2\end{pmatrix}$ and $P_\perp = \operatorname{diag}(1, 1, 0)$, both $\Delta_{\text{pre}}$ and $\Delta_{\text{post}}$ have exact zero drift, yet $\Delta_{\text{post}}$ has singular values $\{1, \mathbf{2/3}\}$ and Stiefel defect $\mathbf{25/81}$, whereas $\Delta_{\text{pre}} = \frac{1}{17}\begin{pmatrix}15&8&0\\-8&15&0\end{pmatrix}$ has singular values $\{1, 1\}$, defect `0`, and **`17/13x`** higher Task-B descent (`34/3` vs `26/3`).
   - **AdamW Separation (`A4_*`):** On the exact same non-diagonal $G P_\perp$, coordinate-wise AdamW leaks Task-A drift **`19609/5184 > 0`**, while every Newton-Schulz iterate of `SOCA-Muon` has drift **`0`**.

#### Theorem A3 (Soft `SOCA-Muon` Schur-Polar Family, Exact Conservation Law, & AM-GM Drift Ceiling) [`N1/N2`]
Let $C_A \succeq 0$, ridge $\alpha > 0$, $S := S_{\text{free}}(\alpha) = \alpha(C_A + \alpha I_n)^{-1} \succ 0$, and $r = \operatorname{rank}(G)$. For any power $p > 0$, define the **Soft Schur-Polar update**:
$$\Delta_p(\alpha) := \operatorname{polar}(G S^p) S^p.$$
1. **Metric Steepest-Descent Optimality:** $\Delta_p(\alpha)$ uniquely maximizes $\langle G, \Delta \rangle_F$ over the metric-spectral trust region $\{\Delta : \Delta S^{-2p} \Delta^\top \preceq I_m\}$ (setting $\widetilde{\Delta} = \Delta S^{-p}$ gives $\max_{\|\widetilde{\Delta}\|_2 \le 1} \langle G S^p, \widetilde{\Delta} \rangle_F = \|G S^p\|_*$).
2. **Order $p = 1/2$ (Tikhonov-Energy Sandwich $\Delta_{1/2} = \operatorname{polar}(G S^{1/2}) S^{1/2}$) Exact Conservation Law:**
   Since $S^{-1} = \frac{1}{\alpha}(C_A + \alpha I_n)$ and $\widetilde{\Delta}_{1/2} = \operatorname{polar}(G S^{1/2})$ satisfies $\widetilde{\Delta}_{1/2} \widetilde{\Delta}_{1/2}^\top = P_{\operatorname{col}(G S^{1/2})}$:
   $$\Delta_{1/2} C_A \Delta_{1/2}^\top + \alpha \Delta_{1/2} \Delta_{1/2}^\top = \alpha P_{\operatorname{col}(G S^{1/2})} \preceq \alpha I_m \implies \mathcal{D}_A(\Delta_{1/2}) + \alpha \|\Delta_{1/2}\|_F^2 = \alpha r.$$
   Consequently, $\mathcal{D}_A(\Delta_{1/2}) \le \alpha \min(r, d_{\text{eff}}(C_A; \alpha))$ **uniformly for ALL $\|C_A\|_2$** (whereas Bare Muon scales as $r \|C_A\|_2 \to \infty$).
   *Honest Saturation Caveat:* Because $S^{1/2} C_A S^{1/2}$ has eigenvalues $\frac{\alpha \sigma_i}{\sigma_i + \alpha} \to \alpha$ as $\sigma_i \to \infty$, a full-rank update $\Delta_{1/2}$ plateaus at drift $\approx \alpha$ per occupied forbidden mode rather than vanishing as $\sigma_i \to \infty$.
3. **Order $p = 1$ (Super-Damped AM-GM Sandwich $\Delta_1 = \operatorname{polar}(G S) S$) Exact Ceiling:**
   Since $S C_A S$ has eigenvalues $\frac{\alpha^2 \sigma_i}{(\sigma_i + \alpha)^2} \le \frac{\alpha}{4}$ (from $(\sigma_i + \alpha)^2 - 4\sigma_i \alpha = (\sigma_i - \alpha)^2 \ge 0$),
   $$\mathcal{D}_A(\Delta_1) \le \frac{\alpha}{4} r \quad \text{(tight at } \sigma_i = \alpha \text{), and decays as } O(\alpha^2 / \sigma_i) \to 0 \text{ for } \sigma_i \gg \alpha!$$
4. **Finite-Iteration Preservation:** If $\widetilde{\Delta}_p^{(k)} = p_k(G S^p)$ is any $k$-step odd polynomial with $\|p_k(G S^p)\|_2 \le M_k$, then $\mathcal{D}_A(p_k(G S^p) S^p)$ obeys the exact same ceilings scaled by $M_k^2$. As $\alpha \to 0^+$, both $\Delta_{1/2}$ and $\Delta_1$ converge to Hard `SOCA-Muon` $\operatorname{polar}(G P_\perp)$.
5. **Double-Pythagorean Exact-$\mathbb{Q}$ Witness (`A6_*`):** With $G = \begin{pmatrix}35 & 12 \\ 0 & 0\end{pmatrix}$, $C_A = \operatorname{diag}(48, 0)$, $\alpha = 1$ ($S^{1/2} = \operatorname{diag}(1/7, 1)$, $S = \operatorname{diag}(1/49, 1)$):
   - Drift hierarchy: Bare Muon `58800/1369` (`42.95`) $>$ Post-Soft $\operatorname{polar}(G) S^{1/2}$ `1200/1369` (`0.877`) $>$ Sandwich $\Delta_{1/2}$ `1200/8281` (`0.145`) $>$ Super-Damped $\Delta_1$ `1200/17001481` (`7.06e-5`) $>$ Hard `SOCA-Muon` `0`.
   - Conservation verified identically: $\mathcal{D}_A(\Delta_{1/2}) + \|\Delta_{1/2}\|_F^2 = 1200/8281 + 7081/8281 = 1 = \alpha r$ (and `= 2` on full-rank $r=2$ witness).
   - Task-B descent: $\langle G, \Delta_{1/2} \rangle_F = 13 > 319/37 \approx 8.62 = \langle G, \Delta_{\text{post-soft}} \rangle_F$.

---

### Pillar B: `Hodge-Muon`, Polar-Mixing Obstructions, & Cayley-Polar Retraction

#### Theorem B1 (Odd-Polynomial Symmetry/Skew Invariance & Complex Polar Structure) [`N0/N1`]
Let $p(X) = X \sum_{j=0}^d c_j (X^\top X)^j$ be any odd matrix polynomial (and likewise Halley rational and exact $\operatorname{polar}$).
1. If $X^\top = X$, then $X^\top X = X^2$ commutes with $X$ and is symmetric, so $p(X)^\top = p(X)$ (invariance of $\operatorname{Sym}(n)$), and $Q_S = \operatorname{polar}(S)$ satisfies $Q_S^\top = Q_S$, $Q_S^2 = P_{\operatorname{im}(S)}$.
2. If $X^\top = -X$, then $X^\top X = -X^2$ commutes with $X$ and is symmetric, so $p(X)^\top = \left(\sum_j c_j (-X^2)^j\right)(-X) = -p(X)$ (invariance of $\mathfrak{so}(n)$). Moreover, its exact polar factor $Q_K = \operatorname{polar}(K)$ satisfies:
   $$Q_K^\top = -Q_K, \qquad Q_K^2 = -Q_K^\top Q_K = -P_{\operatorname{im}(K)},$$
   defining an exact **complex/symplectic structure $J$** on the even-dimensional subspace $\operatorname{im}(K)$ (verified `B1_*`, `B2_*` for $n=3$ rank-2 and rotated $n=4$ full-rank).

#### Theorem B2 (Monolithic Polar-Mixing Obstructions: 100% Censoring & Spurious Curl Axes) [`N1/N2`]
For a mixed gradient $G = G_S + G_K$ ($G_S \in \operatorname{Sym}(n)$, $G_K \in \mathfrak{so}(n)$), $\operatorname{polar}(G_S + G_K) \neq \operatorname{polar}(G_S) + \operatorname{polar}(G_K)$, with three sharp structural pathologies:
1. **Exact $2 \times 2$ Closed-Form Formula & 100% Channel-Censoring Phase Transition (`B3_*`):**
   For any $2 \times 2$ matrix $G = \begin{pmatrix}a & b+k \\ b-k & d\end{pmatrix}$ with $\det(G) = \det(G_S) + k^2 > 0$:
   $$\operatorname{polar}(G) = \frac{\operatorname{tr}(G_S) I_2 + 2 G_K}{\sqrt{\operatorname{tr}(G_S)^2 + 4 k^2}},$$
   which **annihilates the entire traceless symmetric part $G_{S,\text{dev}}$**! On the saddle family $G = \begin{pmatrix}s & k \\ -k & -s\end{pmatrix}$ ($s, k > 0$):
   - $s < k$ (witness $s=3, k=4$, $G = J_2 \begin{pmatrix}4&3\\3&4\end{pmatrix}$): $\operatorname{polar}(G) = J_2$, so $\langle G_S, \operatorname{polar}(G) \rangle_F = \mathbf{0}$ (**100% potential censoring** vs `6` unmixed!).
   - $s > k$ (witness $s=4, k=3$, $G = \operatorname{diag}(1,-1)\begin{pmatrix}4&3\\3&4\end{pmatrix}$): $\operatorname{polar}(G) = \operatorname{diag}(1, -1)$, so $\langle G_K, \operatorname{polar}(G) \rangle_F = \mathbf{0}$ (**100% curl censoring** vs `6` unmixed!).
   - $s = k$: discontinuous rank-drop phase transition.
   - Even with $\operatorname{tr}(G_S) > 0$, a pure potential shift $\Delta G_S = \frac{9}{2} I_2$ ($3 I_2 + 4 J_2 \to \frac{15}{2} I_2 + 4 J_2$) alters curl polar amplitude from **`4/5` to `8/17`**.
2. **Exact $n \times n$ Cubic Hodge-Coupling Identity (`B4_exact_cubic_hodge_coupling_identity`):**
   For ALL $n \ge 2$, $S^\top = S$, $K^\top = -K$, and $X = S + K$:
   $$\operatorname{sym}(X X^\top X) = S^3 - (S K^2 + K^2 S - K S K), \qquad \operatorname{skew}(X X^\top X) = -K^3 + (S^2 K + K S^2 - S K S).$$
3. **Exact $3 \times 3$ Spurious Orthogonal Curl-Axis Injection (`B4_3x3_spurious_orthogonal_curl_axis_injection`):**
   Taking $Q = \frac{1}{25}\begin{pmatrix}16&-15&-12\\12&20&-9\\15&0&20\end{pmatrix} \in SO(3, \mathbb{Q})$ and SPD $P = \begin{pmatrix}4&0&3\\0&4&0\\3&0&4\end{pmatrix}$ yields $G = Q P = \frac{1}{25}\begin{pmatrix}28&-60&0\\21&80&0\\120&0&125\end{pmatrix}$, which has **$G_{23} = G_{32} = 0$** (zero symmetric AND zero skew coupling in the $(2,3)$ plane!), yet $\operatorname{skew}(\operatorname{polar}(G))_{23} = \mathbf{-9/50 \neq 0}$! Meanwhile, every `Hodge-Muon` Newton-Schulz and Halley iterate of $G_K$ preserves $(2,3) = \mathbf{0}$ identically.

#### Theorem B3 (`Hodge-Muon` Cayley-Polar Retraction, Inversion-Free Rodrigues, Strike-9 Guard, & `SOCA-Hodge-Muon`) [`N1/N2`]
1. **Exact Cayley-Polar Retraction:** Given Lie-algebra gradient $\Omega = \operatorname{skew}(G_U U^\top) \in \mathfrak{so}(n)$ at $U \in SO(n)$, let $J = \mathrm{NS}_k(\Omega) \in \mathfrak{so}(n)$. Then $I_n + \tau J$ ($\tau = \eta/2$) is always invertible ($\|(I + \tau J)v\|_2^2 = \|v\|_2^2 + \tau^2 \|Jv\|_2^2 \ge \|v\|_2^2$), and $U_{t+1} = \operatorname{Cay}(-\eta J) U_t = (I_n + \tau J)^{-1}(I_n - \tau J) U_t$ stays in $SO(n)$ **identically** ($U_{t+1}^\top U_{t+1} = I_n$, $\det = 1$) at every finite NS iteration (`B5_exact_cayley_general_skew_in_SO3`).
2. **Inversion-Free Cayley-Rodrigues Closed Form for Polar Skew $J$ (`B5_cayley_rodrigues_exact_no_inverse_for_polar_skew`):**
   Whenever $J = \operatorname{polar}(\Omega)$ satisfies $J^2 = -P$ ($P = P^2 = P^\top$, $PJ = JP = J$), $(I_n + \tau J)^{-1} = I_n - \frac{\tau}{1+\tau^2} J + \frac{\tau^2}{1+\tau^2} J^2$, yielding the **zero-inversion** exact Cayley retraction:
   $$\operatorname{Cay}(-\eta J) = I_n - \frac{2\tau}{1 + \tau^2} J + \frac{2\tau^2}{1 + \tau^2} J^2, \qquad \tau = \frac{\eta}{2}.$$
   **Exact Unpolished Defect Law (Braid with Pillar C, `B5_rodrigues_unpolished_orthogonality_defect_identity`):** If $J$ is an unpolished iterate with singular value $\sigma \neq 1$ on a 2D block ($J = \sigma J_0$), then $R(\tau, J) := I - \frac{2\tau}{1+\tau^2} J + \frac{2\tau^2}{1+\tau^2} J^2$ obeys:
   $$R(\tau, \sigma J_0)^\top R(\tau, \sigma J_0) = \left(1 - \frac{4\tau^4 \sigma^2 (1 - \sigma^2)}{(1 + \tau^2)^2}\right) I_2,$$
   quantifying why polishing $\sigma \to 1$ via Pillar C makes inversion-free Rodrigues orthogonal to FP32 precision!
3. **Strike-9 (`math0#321`) Contraction Stability Bridge (`B6_*`):** For an additive Hodge transition $T = I - h(S + K)$ with $m I \preceq S \preceq (m+\rho) I$ and $\|K\|_2 \le \beta$, Strike 9 proved nonexpansiveness iff $h(m^2 + m\rho + \beta^2) \le 2m$. Because `Hodge-Muon` decouples channels with unit spectral updates $\|\mathrm{NS}(G_S)\|_2 \le 1$, $\|\mathrm{NS}(G_K)\|_2 \le 1$, projecting $K$ to $\beta \le \sqrt{2m/h - m^2 - m\rho}$ preserves direction and certifies strict contraction at every step (witness: safe $\beta = 7/10 \implies I - T^\top T \succ 0$ vs leaked $\beta = 4/5 \implies \|Tv\|^2 = 233/100 > 2 = \|v\|^2$).
4. **`SOCA-Hodge-Muon` Unification (`B7_*`):** Applying two-sided congruence projection $P_\perp G_S P_\perp \in \operatorname{Sym}(n)$ and $P_\perp G_K P_\perp \in \mathfrak{so}(n)$ preserves BOTH Hodge symmetry AND exact right/left Task-A nullspace $V_A$ at every Newton-Schulz iterate, AND its Cayley retraction satisfies:
   $$J V_A = 0 \implies \operatorname{Cay}(-\eta J) V_A = (I_n + \tau J)^{-1}(I_n - \tau J) V_A = V_A \quad \text{POINTWISE!}$$

---

### Pillar C: Exact-$\mathbb{Q}$ Muon Quintic Dynamics Audit & Hybrid Polish (`KG-ML-4`)

Let $f_M(x) = a x + b x^3 + c x^5$ with $a = \frac{6889}{2000}$, $b = -\frac{191}{40}$, $c = \frac{4063}{2000}$; $f_{\mathrm{NS}}(x) = \frac{3}{2}x - \frac{1}{2}x^3$; $g_5(x) = \frac{15}{8}x - \frac{10}{8}x^3 + \frac{3}{8}x^5$; and $h(x) = \frac{x(3 + x^2)}{1 + 3x^2}$.

#### Theorem C1 (Exact Zero-Calculus Audit of Muon's Quintic Iteration) [`N1`]
1. **Non-Fixed Point at $x = 1$ (`C1_*`):** $f_M(1) = \mathbf{701/1000}$ and $f_M'(1) = \mathbf{-723/1000}$.
2. **Unique Interior Fixed Point is Strictly Repelling (`C1_*`):** Solving $c u^2 + b u + (a - 1) = 0$ ($u = x^2$) gives discriminant $\Delta = \mathbf{1468309/500000} > 0$, bracketing $x_- \in \left(\frac{868}{1000}, \frac{869}{1000}\right)$ ($x_- \approx 0.868026$). Without derivatives, for all distinct $x, y \in \left[\frac{86}{100}, \frac{87}{100}\right]$:
   $$\frac{f_M(x) - f_M(y)}{x - y} \le a + 3b\left(\frac{86}{100}\right)^2 + 5c\left(\frac{87}{100}\right)^4 = -\frac{53242501057}{40000000000} < -\frac{13}{10} < -1$$
   (and $< -3/2$ on $\left[\frac{868}{1000}, \frac{869}{1000}\right]$; plus all 5 Bernstein coefficients of $-f_M'(x) - 3/2$ are strictly positive on $\left[\frac{86}{100}, \frac{87}{100}\right]$). Thus $x_-$ repels every non-constant orbit!
3. **Exact Zero-Calculus Invariant Oscillation Band (`C2_*`):** $f_M\!\left(\left[\frac{17}{25}, \frac{57}{50}\right]\right) \subset \left(\frac{17}{25}, \frac{57}{50}\right)$ (`[0.68, 1.14]`):
   - *Lower bound (for ALL $x \ge 13/20$):* Expanding around $x_0 = 21/20$ with $t = x - 21/20$ and $u = x - 13/20 \ge 0$ gives the exact polynomial identity $f_M(x) - \frac{17}{25} = 3(t + d_1/6)^2 + (r_0 - d_1^2/12) + t^2(g_0 + g_1 u + g_2 u^2 + g_3 u^3)$ with $r_0 - d_1^2/12 > 0$ and all $g_k > 0$!
   - *Upper bound:* All 6 Bernstein coefficients of $\frac{57}{50} - f_M(x)$ on $\left[\frac{17}{25}, \frac{57}{50}\right]$ are strictly positive!
   - Inside this band, $f_M^k(1)$ oscillates indefinitely (attracting period-4 cycle `{0.6819, 1.1343, 0.7529, 1.0469}`).
4. **Super-Linear Blow-Up Above Upper Basin Boundary (`C2_upper_escape_blowup_certificate_x_ge_13_over_10`):** Expanding $f_M(\frac{13}{10} + u) - (\frac{13}{10} + u)$ yields 6 strictly positive coefficients with constant term $> 1/5$, proving $f_M^k(x) \ge x + k/5 \to +\infty$ for all $x \ge 13/10$.

#### Theorem C2 (Exact Cubic/Quadratic Polish Identities & Zero-Calculus Halley Monotonicity) [`N1`]
1. **Exact Error Factorizations (`C3_*`):**
   $$1 - f_{\mathrm{NS}}(x) = \frac{1}{2}(1 - x)^2(2 + x), \qquad 1 - g_5(x) = \frac{1}{8}(1 - x)^3(8 + 9x + 3x^2), \qquad 1 - h(x) = \frac{(1 - x)^3}{1 + 3x^2}.$$
2. **One-Line Zero-Calculus Global Monotonicity & Global Convergence of Halley (`C3_*`):**
   $$h(y) - h(x) = \frac{(y - x)\Big(3(1 - xy)^2 + (x - y)^2\Big)}{(1 + 3x^2)(1 + 3y^2)}, \qquad x - h(x) = \frac{2x(x^2 - 1)}{1 + 3x^2}.$$
   Since $3(1 - xy)^2 + (x - y)^2 > 0$ for all $x \neq y$, $h$ is **strictly increasing on all of $\mathbb{R}$**, maps $(0, 1) \to (0, 1)$ monotonically upward, and maps $(1, \infty) \to (1, \infty)$ monotonically downward (zero blowup boundary!).
3. **Exact Halley Collapse of Muon's Oscillation Band (`C3_exact_band_collapse_bounds`):**
   By strict monotonicity, for EVERY $x \in \left[\frac{17}{25}, \frac{57}{50}\right]$:
   $$1 - h(x) \le 1 - h\!\left(\frac{17}{25}\right) = \frac{128}{9325} < \frac{1}{72}, \qquad h(x) - 1 \le h\!\left(\frac{57}{50}\right) - 1 = \frac{343}{612350} < \frac{1}{1700},$$
   and two Halley steps crush worst-case error across the entire band below $10^{-6}$ (`C4_*` verifies exact $\mathbb{Q}$ convergence dominance at $\sigma = 1/10, 1/100, 1/1000$).

---

## PART III: SOP-27 RECURSIVE WHY-PEEL, T1-T4 SIEVE, & HONESTY LEDGER

| Claim / Bedrock Candidate | T1 (Mech) | T2 (Assump) | T3 (Counterwitness) | T4 (Cert) | Novelty & Verdict |
|---|---|---|---|---|---|
| "Orthogonal gradients $\implies$ orthogonal Muon steps" | FAIL | non-isotropic $\sigma$ | `A1`: $\cos_F = 3/5$, `A2`: $\to \sqrt{1-1/r} \to 1$ | `A1, A2` | **FALSE** (`N1` sharp theorem) |
| "Projecting $G P_\perp$ before Muon leaks like AdamW" | FAIL | odd polynomial | `A3, A4`: AdamW `19609/5184`, `SOCA-Muon` `0` | `A3, A4` | **FALSE** (`N1` exact invariance) |
| "Post-projected $\operatorname{polar}(G) P_\perp$ equals pre-projected" | FAIL | Stiefel constraint | `A5`: defect `25/81` vs `0`, descent `26/3` vs `34/3` | `A5` | **FALSE** (`N1` steepest descent) |
| "Soft $S^{1/2}$ sandwich drift vanishes as $\sigma \to \infty$" | PARTIAL | full-rank $G$ | `A6`: plateaus at $\alpha$; $p=1$ ($\Delta_1$) decays $O(\alpha^2/\sigma)$ | `A6` | **NUANCED** (`N1/N2` family law) |
| "Monolithic polar respects symmetric vs curl channels" | FAIL | mixed $G_S + G_K$ | `B3`: 100% censoring; `B4`: spurious `-9/50` curl axis | `B3, B4` | **FALSE** (`N1/N2` obstruction) |
| "Exact Cayley on polar skew needs matrix inversion" | FAIL | $J^2 = -P$ | `B5`: closed-form Rodrigues $I - s J + (1-c) J^2$ | `B5` | **FALSE** (`N1` exact identity) |
| "Muon `(3.4445,-4.7750,2.0315)` converges to `1`" | FAIL | $f_M(1)=701/1000$ | `C1, C2`: repelling $x_-$, band `[17/25, 57/50]` | `C1, C2` | **FALSE** (`N1` zero-calc cert) |
| "`4M+1g5` / `4M+1H` improves real LLM perplexity / forgetting" | declared | BF16 + SGD noise | **N2 OPEN** (CPU synthetic only so far) | GPU Kill Gates | **N2 OPEN** (Round 2 Astra) |

**Honesty Ledger:**
- **Proved in exact $\mathbb{Q}$ (49/49 R4):** All algebraic identities, sharp rank-$r$ cosine supremum, nullspace/symmetry invariances, $2\times 2$ and $3\times 3$ polar-mixing witnesses, Cayley-Rodrigues identity & defect law, Strike-9 contraction witness, `SOCA-Hodge-Muon` pointwise fixation, and zero-calculus Bernstein/Taylor-SOS proofs for Muon's quintic and Halley's map.
- **Verified on CPU smoke (`1.171s`, zero GPU):** Synthetic 64x64 continual regression (`soca_muon_hard` `~1e-26` forgetting vs `muon_bare` `0.684`; `soca_muon_soft_one` best `avg=0.03703`, `9.26x` below bare Muon), 32x32 Hodge operator (`57.9%` spurious curl cured to `0.0`; near-boundary $T=48$ MSE cut `8,266x` by `hodge_muon_split` and `3.85e5x` by `hodge_muon_cayley`; well-damped interior honestly ties), and 64x64 condition-number stress ($\kappa = 10..1000$, both `spec` and `fro` scaling).
- **Explicitly N2 Open (NOT claimed proved):** Live BF16 LLM continual learning (`Qwen2.5-0.5B`) and pretraining loss/stability gains of `4M+1g5` / `4M+1H` / `SOCA-Muon` / `Hodge-Muon` on RTX 3080 GPU.

---

## PART IV: PURE-MATH LEAN 4 BLUEPRINT (`ALETHEIA-SCOPE: pure-lean`)

Zero ML jargon, zero Mathlib (pure `Init` / `Rat` / explicit finite matrix algebra, matching `math0#321` style). Target 5 standalone files under a new certificate folder `certificates/odd_poly_polar_hodge/`:

1. **`OddPolySubspace.lean` (Exact Subspace & Symmetry Invariance of Odd Matrix Polynomials)**
   - Define `Mat m n := Fin m -> Fin n -> Rat`, `matMul`, `matT`, `oddPolyIter` ($X_{k+1} = a X_k + b (X_k X_k^\top) X_k + c (X_k X_k^\top)^2 X_k$), and general finite sum `oddPoly c X`.
   - `theorem oddPoly_right_nullspace (X : Mat m n) (V : Mat n k) (h : matMul X V = 0) : matMul (oddPoly c X) V = 0`
   - `theorem oddPoly_left_nullspace (X : Mat m n) (U : Mat m k) (h : matMul (matT U) X = 0) : matMul (matT U) (oddPoly c X) = 0`
   - `theorem oddPoly_sym (X : Mat n n) (h : matT X = X) : matT (oddPoly c X) = oddPoly c X`
   - `theorem oddPoly_skew (X : Mat n n) (h : matT X = -X) : matT (oddPoly c X) = -(oddPoly c X)`
   - `theorem polar_orth_leak_bound (r : Nat) (sigma a : Fin r -> Rat) (hpos : forall i, 0 < sigma i) (horth : dot a sigma = 0) : (dot a ones)^2 * (r * dot sigma sigma) <= (r * dot sigma sigma - (dot sigma ones)^2) * (dot a a * r)` and strict ceiling `(dot sigma ones)^2 > dot sigma sigma` for $r \ge 2$.
2. **`HodgePolarObstruction.lean` (Exact $2 \times 2$ Censoring, Cubic Coupling, & $3 \times 3$ Spurious Axis)**
   - `theorem cubic_hodge_split (S K : Mat n n) (hS : matT S = S) (hK : matT K = -K) : sym (cubic (S + K)) = S^3 - (S*K^2 + K^2*S - K*S*K) /\ skew (cubic (S + K)) = -K^3 + (S^2*K + K*S^2 - S*K*S)`
   - `theorem censoring_2x2_potential` ($s=3, k=4$, $G = J_2 P$, $P \succ 0$, $\operatorname{sym}(J_2) = 0$, $\langle G_S, J_2 \rangle = 0$) & `censoring_2x2_curl` ($s=4, k=3$).
   - `theorem spurious_axis_3x3` ($G = Q P$ with $Q^\top Q = I_3$, $P \succ 0$, $G_{1,2} = G_{2,1} = 0$, $\operatorname{skew}(Q)_{1,2} = -9/50 \neq 0$).
3. **`CayleyRodrigues.lean` (Exact Cayley-Rodrigues Closed Form, Defect Law, & Pointwise Fixation)**
   - `theorem cayley_rodrigues_eq_inv (tau : Rat) (J P : Mat n n) (hskew : matT J = -J) (hsq : J * J = -P) (hPJ : P * J = J) : (I + tau • J) * (I - (tau/(1+tau^2)) • J - (tau^2/(1+tau^2)) • P) = I`
   - `theorem cayley_rodrigues_orth` ($R^\top R = I_n$ when $J^2 = -P$) and `theorem rodrigues_defect_2x2` ($R(\tau, \sigma J_2)^\top R = (1 - \frac{4\tau^4 \sigma^2(1-\sigma^2)}{(1+\tau^2)^2}) I_2$).
   - `theorem cayley_fixes_nullspace (J : Mat n n) (V : Mat n k) (hJ : J * V = 0) : (I - tau • J) * V = V /\ (I + tau • J) * V = V`.
4. **`QuinticOscillationBand.lean` (Zero-Calculus Invariant Band, Repelling Fixed Point, & Escape)**
   - Exact rational polynomial `fM (x : Rat) := (6889/2000)*x - (191/40)*x^3 + (4063/2000)*x^5`.
   - `theorem fM_at_one : fM 1 = 701/1000`.
   - `theorem fM_repelling_divdiff (x y : Rat) (hx : 86/100 <= x /\ x <= 87/100) (hy : 86/100 <= y /\ y <= 87/100) (hne : x != y) : (fM x - fM y) / (x - y) < -13/10`.
   - `theorem fM_band_lower (x : Rat) (hx : 13/20 <= x) : 17/25 < fM x` (1-line proof via exact Taylor-SOS identity at $x_0 = 21/20$!).
   - `theorem fM_band_upper (x : Rat) (hx : 17/25 <= x /\ x <= 57/50) : fM x < 57/50` (1-line proof via our 6 positive Bernstein coefficients!).
   - `theorem fM_escape (x : Rat) (hx : 13/10 <= x) : x + 1/5 < fM x` (1-line proof via 6 positive shifted coefficients!).
5. **`HalleyCubicPolar.lean` (Zero-Calculus Global Monotonicity, Cubic Convergence, & Band Collapse)**
   - `def h (x : Rat) := x * (3 + x^2) / (1 + 3 * x^2)`.
   - `theorem halley_cubic_err (x : Rat) : 1 - h x = (1 - x)^3 / (1 + 3 * x^2)`.
   - `theorem halley_diff_identity (x y : Rat) : h y - h x = (y - x) * (3 * (1 - x*y)^2 + (x - y)^2) / ((1 + 3*x^2) * (1 + 3*y^2))`.
   - `theorem halley_strict_mono (x y : Rat) (hxy : x < y) : h x < h y`.
   - `theorem halley_band_collapse (x : Rat) (hx : 17/25 <= x /\ x <= 57/50) : 1 - 128/9325 <= h x /\ h x <= 1 + 343/612350`.
   - `theorem ns_quad_err` & `theorem g5_cubic_err` ($1 - g_5(x) = \frac{1}{8}(1-x)^3(8 + 9x + 3x^2)$).

---

## PART V: ROUND 2 RTX 3080 GPU KILL GATES (FOR `@astra` / LIVE GPU RUNNER)

All runs offline (`HF_HUB_OFFLINE=1`), peak VRAM `< 6.5 GiB` on RTX 3080 Laptop 8 GiB, exit check `torch.cuda.memory_allocated() == 0`, multi-seed (`>= 3` seeds):

- **Kill Gate K1 (`SOCA-Muon` Continual LLM Adaptation on cached `Qwen/Qwen2.5-0.5B`, snapshot `060db6499f32faf8b98477b0a26969ef7d8b9987`):**
  Sequential 2-task LoRA/full-layer adaptation (e.g., `NuminaMath-LEAN` -> `openai/gsm8k`, rank-16 / `q,v,o,gate,up` or full-matrix MLP blocks) comparing `adamw_bare`, `adamw_grad_proj`, `muon_bare`, `muon_post_proj`, `soca_muon_hard` (with proximal free-subspace weight decay!), and `soca_muon_soft_one` ($\Delta_1 = \operatorname{polar}(M S) S$).
  - **PASS:** `soca_muon_hard` / `soca_muon_soft_one` cuts Task-A perplexity forgetting by **`>= 3x`** vs `muon_bare` AND **`>= 2x`** vs `adamw_grad_proj` while retaining `>= 90%` of `muon_bare` Task-B loss reduction, AND beats `muon_post_proj` on Task-B loss at matched steps. Else falsified -> report honestly!
- **Kill Gate K2 (`Hodge-Muon` Looped Transformer / Recurrent Dynamics Extrapolation):**
  Train a looped attention / residual operator model ($T_{\text{train}} = 8 \to T_{\text{extrap}} = 48$) on directed cyclic + harmonic dynamics comparing `adamw_bare`, `muon_bare`, `hodge_muon_split` (with Strike-9 contraction guard), and `hodge_muon_cayley` (exact $SO(n)$ Cayley-Polar retraction).
  - **PASS:** `hodge_muon_split` / `hodge_muon_cayley` cuts $T=48$ extrapolation MSE by **`>= 10x`** vs `muon_bare` on near-boundary noisy regimes, keeps $\|U^\top U - I\|_F < 10^{-5}$ in FP32 (`< 10^{-3}` in BF16), and maintains exact zero sym<->skew gradient leakage.
- **Kill Gate K3 (`4M+1g5` / `4M+1H` / `5M+1H` Hybrid Polarizer in Live BF16 Pretraining, `KG-ML-4`):**
  Train a tiny modern decoder (`<= 15M` params, matched FLOPs/tokens, BF16 autocast) comparing `muon_5M`, `hybrid_4M_1g5` (same GEMM count!), and `hybrid_4M_1H` / `hybrid_5M_1H`.
  - **PASS (Diagnostic + Performance):** Measure live BF16 singular-value spread of actual step updates (must cut spread by **`>= 2.5x`** for `4M+1g5` and **`>= 5x`** for `4M+1H`/`5M+1H` over `5M` on real gradients!), wall-clock overhead (`<= 1.03x` for `4M+1g5`, `<= 1.15x` for `4M+1H`), and final val BPB (honestly test whether tighter Stiefel convergence helps, ties, or hurts real BF16 LLM pretraining: if `5M`'s spectral jitter acts as implicit regularization and beats polished updates on val BPB, report that falsification loudly!).
