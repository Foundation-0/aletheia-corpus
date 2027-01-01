# Discovery Map: Latent Concept Geometry, Hierarchical Tree Kernels, High-Mode Spectral Writes, Weight-Space Surgery & Re-Entry Audit

**Phase-1 Discovery Ring (`LPI-479` / `SOP-28` / `SOP-27` / `SOP-22`) | 2027-01-01 | `WEIGHTS=0`, `0` Grok, `0` Astra, `SOP-23` Hold (`0` upstream PRs/issues)**
**Exact Verification Probe:** `probe_lcm_spectral_surgery_antifold.py` (pure Python 3 stdlib `int` + `fractions.Fraction`, exit 0, zero floats in every core algebraic & Taylor-interval proof).

---

## Step 0: Anti-Dupe Matrix (Checked `epistemic_rag.sqlite` & `expedition/`)

| Portal | Prior Coverage | Action Taken |
|---|---|---|
| `carl-allen.github.io/latent_structure_part1.html` + `carl-allen/latent-concept-model` | **UNMINED** (`0` RAG hits on `carl-allen`, 2 incidental mentions) | Full Stage A -> Stage B excavation (`lcm/codebook.py`, `lcm/recover.py`, Part I Eq. 1–7) |
| `arxiv.org/html/2605.23821v1` (Nava & Wyart, May 2026) | **UNMINED** (`0` RAG hits) | Full Stage A -> Stage B proof audit (Thms 1–2, Lemmas 6–7, Prop 8, Thm 11) |
| `github.com/danveloper/high-mode-spectral-writes` | **UNMINED** (`0` RAG hits) | Full Stage A -> Stage B operator audit (`rotation.py`, `writer.py`, `test_spectral_writes.py`) |
| `github.com/brianbell-x/surgery` | Partial T0 in `LPI-459` (`ML_PORTALS_T0_SYNTHESIS.md`); `src/microscope/linalg/` & Stage-3 SwiGLU state machine un-audited | Deep linear-algebraic audit (`manifold_math.py`, `ridge.py`, `orthogonal.py`, `clef.py`, `verify.py`, Stage 3 gate math) |
| `attention-motifs.github.io/v2/index.html` | T0-mined in `LPI-459` (`0` theorems on site) | Focused simplex-metric obstruction check + collision with `weft-loom#107` |
| `arxiv.org/html/2502.17779v1` (Williams STOC 2025) | Exhaustively mined in `LPI-460` (`SWARM_CATALYTIC_SQRT_SPACE_REPORT.md`) | Anti-dupe verify; exact AM-GM trade-off check; honest `NO_FORCED_LINK` to tree kernels |
| `antifold.com/` | Verified `NO_FORCED_LINK` in `LPI-460` (`0` theorems/equations) | Confirmed unchanged -> **`NO_FORCED_LINK`** stands |

---

## Pillar A: `arXiv:2605.23821v1` (Nava & Wyart — *Hierarchical Concept Geometry in Language Models Emerges from Word Co-occurrence*)

### Stage A (Author's Terms) -> Stage B (Bare Operators)
- **Model:** Full $s$-ary taxonomy tree $T$ of depth $L$, mean co-occurrence matrix $M^\star_{ij} = f(\mathrm{dist}_T(i, j))$ under Assumption 3.2 ($f > 0$ strictly decreasing). Orthonormal tree Haar basis $\{\phi_\ell\}_{\ell=0}^L \cup \{\psi_{u,r,a}\}$ block-diagonalizes $M^\star \cong A^{\mathrm{sc}} \oplus \bigoplus_u (A^{(h(u))} \otimes I_{s-1})$ (Thm 1 / Thm 11). For $f(d) = \alpha e^{-\beta d}$ (Prop 8), $A^{\mathrm{sc},(h)} = (0 \oplus A^{(h)}) + \alpha (1, q)(1, q)^\top$ gives interlacing $\lambda_1^{\mathrm{sc}} \ge \lambda_1^{(L)} \ge \lambda_2^{\mathrm{sc}} \ge \cdots \ge \lambda_L^{(L)} \ge \lambda_{L+1}^{\mathrm{sc}}$.

### Exact Algebraic Breakthroughs & Falsifications (`probe_lcm_spectral_surgery_antifold.py` `[A1]`–`[A3]`)
1. **Universal Arbitrary-Tree Graph Resolvent Theorem (`N2` — missed by authors):** For **ANY** finite tree $T = (V, E)$ (arbitrary non-symmetric degrees!) and $M_{ij} = t^{\mathrm{dist}_T(i,j)}$ (`0 < t < 1`):
   $$(1 - t^2) M^{-1} = I + t^2 (D_T - I) - t A_T, \qquad \det(M) = (1 - t^2)^{|E|}.$$
   Verified exactly across all $s \in \{2,3,4,5,7\}$, $h = 1..5$, and an irregular 7-node tree (`deg = [3,3,1,1,2,1,1]`). On every $s$-ary tree:
   - $\det(A^{(h)}) = \det(A^{\mathrm{sc},(h)}) = (1 - t^2)^h$ (**completely independent of branching factor $s$!**).
   - Exact closed-form tridiagonal Jacobi inverses:
     $$(1 - t^2)(A^{(h)})^{-1} = \mathrm{Tridiag}\big([1 + s t^2, \dots, 1 + s t^2, 1],\; -\sqrt{s}\, t\big),$$
     $$(1 - t^2)(A^{\mathrm{sc},(h)})^{-1} = \mathrm{Tridiag}\big([1 + (s-1) t^2,\; 1 + s t^2, \dots, 1 + s t^2, 1],\; -\sqrt{s}\, t\big).$$
   - Because $(A^{(h)})^{-1}$ is the **exact bottom-right $h \times h$ principal submatrix** of $(A^{\mathrm{sc},(h)})^{-1}$, Schur-complement block inversion proves Proposition 8 in 3 lines for **ALL $s \ge 2$** AND exposes an exact **3-regime Chebyshev-Laplacian phase transition** at $\beta_c = \frac{1}{2}\ln s$ ($\sqrt{s}\, t = 1$):
     - Subcritical ($\sqrt{s}\,t < 1$): uniformly bounded spectrum $\lambda_k^{(h)} \in [\frac{1-t^2}{(1+\sqrt{s}t)^2}, \frac{1-t^2}{(1-\sqrt{s}t)^2}]$.
     - Critical ($\sqrt{s}\,t = 1$): Neumann discrete 1D Laplacian $\mathrm{Tridiag}(2, -1)$ with leaf `1` -> exact Chebyshev spectrum $\lambda_k^{(h)} = \frac{1-1/s}{4\sin^2((2k-1)\pi/(4h+2))}$, scaling quadratically as $\lambda_1^{(h)} \sim \frac{4(s-1)}{\pi^2 s} h^2$.
     - Supercritical ($\sqrt{s}\,t > 1$): evanescent bound state peeling off the Toeplitz bulk, $\lambda_1^{(h)} = \Theta((s t^2)^h)$.
   - **Direct Corpus Collision:** Exact Jacobi tridiagonal resolvent + Neumann-Chebyshev boundary collides directly with `math0#683` (AKLT/Hankel tridiagonal), `weft-loom#107` (Chebyshev-Cesaro Toeplitz), and `math0#684` (Kreiss tridiagonal).
2. **Universal Hankel Defect Theorem (`N2` — Direct Collision with `math0#683` & `kernels#134`):** For **ANY** distance kernel $f : \mathbb{N} \to \mathbb{R}$, any $s \ge 2$, and any depth $h \ge 1$:
   $$A^{\mathrm{sc},(h)} - \big(0 \oplus A^{(h)}\big) = D_s\, H_f^{(h)}\, D_s, \qquad (H_f^{(h)})_{r,c} = f(r + c) \;\;(0 \le r, c \le h), \qquad D_s = \mathrm{diag}(s^{r/2}).$$
   Proposition 8's rank-1 relation is precisely the rank-1 Hankel special case $f(d) = \alpha t^d$.
3. **Exact PSD Falsifications of Assumption 3.2:** Positive strictly decreasing $f$ does **NOT** imply $M^\star \succeq 0$:
   - Binary star (`L=1, s=2`): $f = [1, 4/5, 1/5]$ gives $\det(A^{\mathrm{sc}}) = -2/25 < 0$. Sharp $K_{1,s}$ PSD threshold: $s f(1)^2 \le f(0)(f(0) + (s-1)f(2))$.
   - Gaussian kernel $f(d) = e^{-\beta d^2}$ on ternary star $K_{1,3}$ (`L=1, s=3`): fails PSD for all $0 < \beta < \frac{1}{2}\ln 2$; exact rational witness $f(d) = (4/5)^{d^2}$ has $\det(A^{\mathrm{sc}}) = -63/625 < 0$ (tree metrics embed in $\ell_1$, not Euclidean $\ell_2$).
4. **Zero-Float Strictly-PD Counterexample to Proposition 8 Interlacing (`N2`):** On `L = 2, s = 2` (7-node binary tree), take strictly positive, strictly decreasing $f = [1,\; 7/10,\; 12/25,\; 13/100,\; 1/10]$:
   - Entire 7-node matrix $M^\star$ is **strictly positive definite**: leading principal minors of $A^{\mathrm{sc}}$ are $[1,\; 1/2,\; 41159/125000] > 0$, of $A^{(2)}$ are $[13/25,\; 79/5000] > 0$, and $A^{(1)} = 13/25 > 0$.
   - Hankel $2 \times 2$ minor $f(0)f(2) - f(1)^2 = -1/100 < 0$ (not completely monotone).
   - At exact rational separator $\mu = 1/10$: leading minors of $A^{\mathrm{sc}} - \frac{1}{10}I$ are $[9/10,\; 131/500,\; 33293/250000] > 0$, while $\det(A^{(2)} - \frac{1}{10}I) = -771/5000 < 0$, certifying zero-float $\lambda_3^{\mathrm{sc}} (\approx 0.2189) > 1/10 > \lambda_2^{(2)} (\approx 0.0088)$ (**24.8× violation of Prop 8!**).
   - **Open Sharp Conjecture:** Across 2,500+ completely monotone Stieltjes kernels (multi-exp mixtures + power laws $1/(1+d)^p$, where $H_f^{(h)} \succeq 0$), 1-step interlacing held 100% (`min gap = +8.18e-10 > 0`).

---

## Pillar B: `carl-allen/latent-concept-model` & `latent_structure_part1.html`

### Stage A -> Stage B Bare Operators
- **Softmax Factorization (`Eq. 2, 5`):** $\mathring{W}^\top C \approx \mathring{P}^\top L + \mathring{b}\mathbf{1}^\top$, with $P \in \{0,1\}^{K \times V_w}$ ($K = 16269 \gg d = 2560$), linear compression $\mathring{W} \approx M \mathring{P}$, dual context representation $C \approx M^{+\top} L$, and uncompressed shear gauge group $S_\delta: (L, b) \mapsto (L - \delta\mathbf{1}^\top,\; b + P^\top\delta)$ (`Eq. 2.7`).
- **Recovery (`lcm/recover.py`):** 5-stage tempered context-Gram ($\Sigma_C$) MacKay EB-ARD variational EM + CosGap bisection + Boltzmann `TreeGated-DAG` prior $E_{\text{tree}}(p) = J \sum_{(a\to u)} p_u(1 - p_a)$ + analytical Hybrid KL fine-tuning with off-diagonal $\Sigma_C$-coherence penalty.
- **Cross-Model Bridges (`lcm/codebook.py`):** $T^{(W)} = (\mathring{W}_A \mathring{W}_A^\top + \lambda I)^{-1}\mathring{W}_A \mathring{W}_B^\top$ vs $T^{(P)} = (M_A M_A^\top + \lambda I)^{-1} M_A M_B^\top$.

### Exact Algebraic Breakthroughs (`probe_lcm_spectral_surgery_antifold.py` `[B1]`–`[B3]`)
1. **Spontaneous Shear-Gauge Breaking by Rank-$d$ Compression (`N2` — Explains Allen's Empirical PMI Discovery!):**
   - In the uncompressed model ($d = K$), $S_\delta$ is an exact symmetry ($\Delta_{\text{logit}} = 0$).
   - Under rank-$d$ compression ($d < K$), $\mathring{W}^\top C = \mathring{P}^\top \Pi_{\mathrm{row}(M)} L$ where $\Pi_{\mathrm{row}(M)} = M^\top (M M^\top)^{-1} M$ has rank $d < K$, so applying $S_\delta$ injects exact residual logit distortion:
     $$\Delta_{\text{logit}}(\delta) = \mathring{P}^\top (I_K - \Pi_{\mathrm{row}(M)}) \delta \mathbf{1}^\top \neq 0 \quad (\text{exact witness } d=2, K=4, V=5: \|\Delta_{\text{logit}}\|_F^2 = 66).$$
   - By the exact Pythagorean decomposition ($Q_\perp := I_K - \Pi_{\mathrm{row}(M)}$):
     $$\|Q_\perp (L - \delta\mathbf{1}^\top)\|_F^2 = \|Q_\perp (L - \bar{L}\mathbf{1}^\top)\|_F^2 + N \|Q_\perp(\bar{L} - \delta)\|^2$$
     (exact witness: `58` at $\delta=0$ vs `10` at $\delta^\star = \bar{L}$ vs `88` shifted!), the **UNIQUE** minimum-distortion gauge in $\ker(M)$ is the zero-centered PMI gauge $\delta^\star = \bar{L}$. This proves from linear algebra alone why Allen observed `Qwen3-4B` sitting flat at zero (slope `+0.011`, mean `-0.02`) out of the infinite shear family!
2. **Exact LCM $\leftrightarrow$ Nava–Wyart Tree-Haar Equivalence (`N2`):** When $P \in \{0,1\}^{K \times 2^L}$ is the binary ancestor-indicator matrix of a depth-$L$ tree (Allen's Stage 2 `TreeGated-DAG`) with depth-dependent log-odds covariance $\Sigma_L = \mathrm{diag}(w_d)$, the LCM $\Sigma_C$-invariant Gram matrix $W^\top \Sigma_C W = P^\top \Sigma_L P$ is **EXACTLY diagonalized by Nava–Wyart's Haar basis**, with explicit strictly-monotone PSD eigenvalues $\lambda(h) = \sum_{k=L-h+1}^L 2^{L-k} w_k$ (`[45, 29, 17, 17, 7, 7, 7, 7]` for $w = (2,3,5,7)$ at $L=3$). Allen's binary tree codebook $P$ is literally the exact Cholesky factor of Nava–Wyart's tree kernel!
3. **Procrustes Obstruction & $T^{(P)}$ vs $T^{(W)}$ Conditioning:** Non-orthogonal shear $T_0 = \mathrm{diag}(2, 1/2)$ imposes an irreducible $O(2)$ Procrustes error floor $\min_{Q\in O(2)} \|Q - T_0\|_F^2 = 5/4 > 0$ vs `0` for linear $GL(2)$ bridges; moreover $T^{(W)}$ weights concepts by the ill-conditioned word-count Gram matrix $\mathring{P}\mathring{P}^\top$ (condition number $\Theta(2^L)$ on hierarchical codebooks), which $T^{(P)}$ explicitly whitens out via $(\mathring{P}\mathring{P}^\top + \lambda_p I)^{-1}$.

---

## Pillar C: `danveloper/high-mode-spectral-writes` × `brianbell-x/surgery`

### Stage A -> Stage B Bare Operators
- **`high-mode-spectral-writes` (`rotation.py`, `writer.py`):** Symmetrized first-order causal ablation operators $S_c = \mathbb{E}[\frac{1}{2}(gh^\top + hg^\top)]$; Stiefel manifold optimization $R = [R_1, \dots, R_K] \in \mathrm{St}(d, Kb)$ with polar SVD retraction; double-sided projected MLP write $\Delta W_{\text{down}}^{(\ell)} = (I - P_{\text{prot}} P_{\text{prot}}^\top)\Delta W_{\text{raw}}^{(\ell)}(I - U_t^{(\ell)} U_t^{(\ell)\top})$ with growing QR input key-lock $U_t$.
- **`brianbell-x/surgery` (`ridge.py`, `manifold_math.py`, `orthogonal.py`, `README.md`):** Dual-Gram Woodbury covariance-protected ridge `(C_cal + alpha C_prot + lam I)^{-1}` and whitened direction `(C_prot + lam I)^{-1}(\mu_+ - \mu_-)`; rank-$r_m$ SVD-Woodbury Mahalanobis manifold filter; Stage-3 SwiGLU saturating step state machine $\phi_\delta(z) = \mathrm{SiLU}(z) - \mathrm{SiLU}(z - \delta)$ feeding `flag_signal + flag_mode - 1.5`.

### Exact Algebraic Breakthroughs & Falsifications (`probe_lcm_spectral_surgery_antifold.py` `[C1]`–`[C5]`)
1. **Exact Indefinite Spectrum of $A(g, h)$ & Optimizer Bias Explaining Negative Collateral Drops (`N2`):**
   - For any $g, h \in \mathbb{R}^d$, $A(g,h) = \frac{1}{2}(gh^\top + hg^\top)$ satisfies $\det(A|_{\mathrm{span}(g,h)}) = -\frac{1}{4}\|g \wedge h\|^2 \le 0$ and $\lambda_\pm = \frac{1}{2}(g^\top h \pm \|g\|\|h\|)$. Whenever $g, h$ are linearly independent, $\lambda_- < 0$ strictly (ablating $u_-$ *increases* margin!).
   - In `rotation.py` line 358, `coeff = (3.0 * where(dv > 0, 1.0, 0.15) + 1.5 * dv) * off_mask` is the gradient of $L_{\text{off}}(d) = 3\max(d,0) + 0.45\min(d,0) + 0.75 d^2$, whose **unique global minimum is $d^\star = -3/10 < 0$**, NOT `0`! Thus `fit_rigid_rotation` intentionally steers $R_{\text{Recall}}$ into negative eigenspaces of $S_{\text{other}}$, directly explaining Danveloper's negative collateral knockout drops (`-3%`, `-7%` on `Qwen3.8-27B` / `Qwen3.5-2B`).
2. **Exact $O(d)$ Commutator Obstruction vs $GL(d)$ Whitening Resolution (Unifying Danveloper, Allen & Bell!):**
   - For non-commuting symmetric operators (`[S_1, S_2] != 0`), rigid $O(d)$ rotations incur a strictly positive off-diagonal floor: on $S_1 = \mathrm{diag}(2,1),\; S_2 = \begin{pmatrix}2&1\\1&2\end{pmatrix}$ ($\|[S_1,S_2]\|_F^2 = 2$), **EVERY** $R(\theta) \in O(2)$ obeys $\|\mathrm{off}(R^\top S_1 R)\|_F^2 + \|\mathrm{off}(R^\top S_2 R)\|_F^2 = \frac{1}{2} + \frac{3}{2}\cos^2(2\theta) \ge \frac{1}{2} > 0$.
   - Passing from $O(d)$ to $GL(d)$ covariance whitening (Allen's $\Sigma_C$ & Bell's `solve_whitened_direction`) achieves **EXACT ZERO** simultaneous cross-talk for any pair with $S_1 \succ 0$: on $S_1 = \mathrm{diag}(1,4),\; S_2 = \begin{pmatrix}5&4\\4&8\end{pmatrix}$ ($\|[S_1,S_2]\|_F^2 = 288$), $T = \begin{pmatrix}4&-1\\1&1\end{pmatrix}$ gives $T^\top S_1 T = \mathrm{diag}(20,5)$ and $T^\top S_2 T = \mathrm{diag}(120,5)$ (`0` cross-talk!).
3. **Exact Tikhonov Limit (`Bell -> Danveloper`) + Multi-Layer Commutator Leakage (`N2`):**
   - Bell's dual-Gram Woodbury formulas in `ridge.py` are verified **exact rational identities (`0` error)**, and in the sharp-protection limit $\lim_{\lambda \to 0^+} \lambda (C_{\text{prot}} + \lambda I)^{-1} = I - P_{\text{prot}} P_{\text{prot}}^\top$, Bell's `solve_whitened_direction` collapses identically into Danveloper's Left Null-Space Shield!
   - **Critical Gap in Danveloper's `0.00000` Drift Claim:** $\|P_{\text{prot}}^\top \Delta W^{(\ell)}\|_F = 0$ enforces zero **layer-$\ell$** activation drift ONLY. Layer $\ell + 1$ leaks $P_{\text{prot}}^\top \Delta h^{(\ell+1)} = P_{\text{prot}}^\top J^{(\ell+1)} \Delta W^{(\ell)} k^{(\ell)}$ whenever $[J^{(\ell+1)}, \Pi_{\text{prot}}] \neq 0$ and $k^{(\ell)} \notin \mathrm{span}(U_t)$ (exact rational 2-layer witness: L1 drift = `0`, L2 drift = `1 != 0`). This directly explains why Danveloper's Table 3/5 shows nonzero `ΔNLL = +0.139` / `-0.153` despite `0.00000` weight drift!
4. **Zero-Float Exact SwiGLU Step-Gate Symmetry & Fan-In Ceiling (`N2` — Bell Stage-3 State Machine):**
   - For $\phi_\delta(z) = \mathrm{SiLU}(z) - \mathrm{SiLU}(z - \delta)$, using $\mathrm{SiLU}(x) - \mathrm{SiLU}(-x) = x$ gives the exact 2-line point-symmetry identity:
     $$\phi_\delta(z) + \phi_\delta(\delta - z) = \delta \quad \forall z, \delta \in \mathbb{R}, \qquad \lim_{z \to +\infty} \phi_\delta(z) = \delta.$$
   - Any $\delta \neq 1$ shifts the plateau to $\delta$, immediately breaking Bell's literal `flag_signal + flag_mode - 1.5` threshold (e.g., at $\delta = 2$, even 1 ON + 1 OFF gives $2 + 0 - 1.5 = +0.5 > 0$!).
   - At $\delta = 1$, exact zero-float alternating Taylor brackets prove $\phi_1(29/10) \in (1.09596077, 1.09596078) > 10959/10000$ and $\phi_1(-19/10) = 1 - \phi_1(29/10) < -959/10000$.
   - **Exact Universal Fan-In Ceiling $m_{\max} = 6$:** For an $m$-way SwiGLU Stage-3 `AND` gate $\sum_{j=1}^m \phi_1(z_j) - (m - 1/2)$ with $m - 1$ flags ON at $z = 29/10$ and 1 flag OFF ($0$):
     - $m = 6$: upper bound $-0.020196 < 0$ (barely safe),
     - $m = 7$: lower bound $+0.075765 > 0$ (**strict false-positive firing!** Contrast ReLU step $\in [0, 1]$ monotonically, $m_{\max} = \infty$).

---

## Pillar D: Re-Entry Audit (`attention-motifs v2`, `arXiv:2502.17779v1`, `antifold.com`)
- **`attention-motifs.github.io/v2`:** Already T0-mined in `LPI-459` (0 theorems on site). Exact simplex-metric obstruction: $p = (1-\varepsilon, \varepsilon, 0)$ vs $q = (1-\varepsilon, 0, \varepsilon)$ has $\|p - q\|_2^2 = 2\varepsilon^2 \to 0$ while $\mathrm{KL}(p\|q) = +\infty$, showing Euclidean PCA on raw attention rows misses zero-mass support shifts; dominant empirical motifs (sink/diagonal/prev-token) map directly to `weft-loom#107` Cesaro-phase/attention-sink operators.
- **`arXiv:2502.17779v1` (Williams STOC 2025):** Exhaustively mined in `LPI-460`; AM-GM optimum $b^\star = \sqrt{c_2 t \log t / c_1}$ yields $O(\sqrt{t\log t})$ space. **NO forced spectral link** to Pillar A tree kernels (Cook-Mertz catalytic evaluation over $\mathbb{F}_{2^q}$ vs symmetric tree distance kernels).
- **`antifold.com`:** Confirmed unchanged from `LPI-460` (`0` theorems, `0` algorithms, `0` formulas) -> **`NO_FORCED_LINK`**.

---

## `SOP-27` Recursive T1–T4 Why-Peel (Grand Unification Across Pillars A–C)

| Tier | Surface Phenomenon (T1) | Underlying Root Law (T4) |
|---|---|---|
| **Tree Kernels (Pillar A)** | Prop 8 interlacing holds for $e^{-\beta d}$, fails by 24.8× for strictly PD $f = [1, 7/10, 12/25, 13/100, 1/10]$ | Universal Hankel Defect $A^{\mathrm{sc}} - (0\oplus A^{(h)}) = D_s H_f^{(h)} D_s$ + Arbitrary-Tree Resolvent $(1-t^2)M^{-1} = I + t^2(D_T - I) - t A_T$ (rank-1 Hankel $\iff$ local graph Markov inverse) |
| **LCM Gauge & Bridges (Pillar B)** | `Qwen3-4B` empirically picks PMI out of $S_\delta$; $T^{(P)}$ beats Procrustes & $T^{(W)}$ | Rank-$d$ bottleneck projector $Q_\perp = I_K - \Pi_{\mathrm{row}(M)}$ spontaneously breaks $S_\delta$ with unique Pythagorean minimum $\delta^\star = \bar{L}$; $T^{(P)}$ whitens $\Theta(2^L)$ concept-count skew in $P P^\top$ |
| **Spectral Writes & Surgery (Pillar C)** | Negative collateral drops (`-3%/-7%`), nonzero `ΔNLL` despite `0.00000` weight drift, SwiGLU multi-condition fragility | Indefinite $\det(\frac{1}{2}(gh^\top+hg^\top)) = -\frac{1}{4}\|g\wedge h\|^2 \le 0$ + penalty min $d^\star = -3/10$; $O(d)$ commutator floor vs $GL(d)$ whitening; 2-layer leakage $P_{\text{prot}}^\top J^{(\ell+1)}\Delta W^{(\ell)} k^{(\ell)}$; SwiGLU overshoot $\phi_1(2.9) > 1.0959 \implies m_{\max} = 6$ |

---

## `SOP-22` Forward Unlocks (`U-1..U-5`)

- **`U-1` (Phase-2 Pure-`Init` Lean `4.37.1` Graduation Candidate -> `Foundation-0/math0` or `Moissanite-Labs/weft-loom`):** Formalize the **4-Way Unification Core**: (1) Universal Arbitrary-Tree Resolvent $(1-t^2)M^{-1} = I + t^2(D_T-I) - t A_T$ + Universal Hankel Defect $A^{\mathrm{sc}} - (0\oplus A^{(h)}) = D_s H_f^{(h)} D_s$ + Zero-Float Strictly-PD Prop 8 Counterexample; (2) Spontaneous Shear-Gauge Breaking + Unique PMI Pythagorean Selection + LCM-Tree Haar Diagonalization; (3) Indefinite $A(g,h)$ + $O(2)$ Commutator Floor vs $GL(2)$ Whitening + Tikhonov Limit + 2-Layer Commutator Leakage; (4) Zero-Float SwiGLU Point-Symmetry $\phi_\delta(z)+\phi_\delta(\delta-z)=\delta$ + Exact Fan-In Ceiling $m_{\max} = 6$!
- **`U-2` (Stieltjes / Completely-Monotone Interlacing Conjecture):** Prove or falsify whether $H_f^{(h)} \succeq 0$ and $H_f^{[1]} \succeq 0$ (Stieltjes moment sequence) unconditionally forces 1-step interlacing $\lambda_k^{(h)} \ge \lambda_{k+1}^{\mathrm{sc}}$ for ALL $s \ge 2, h \ge 1$ (2,500+ tested mixtures had `min gap > 0`, while non-Hankel strictly PD kernels broke by 24.8×).
- **`U-3` (Fix `fit_rigid_rotation` & Multi-Layer Invariant-Subspace Shield):** Replace asymmetric off-target penalty ($d^\star = -3/10$) with symmetric $d^2$ ($d^\star = 0$) AND upgrade rigid $O(d)$ rotation to $\Sigma_C$-whitened generalized eigen-bands (eliminating the $O(d)$ commutator floor) + add Jacobian commutator guard $\|P_{\text{prot}}^\top J^{(\ell+1)} (I - P_{\text{prot}}P_{\text{prot}}^\top)\|_F$ for multi-layer stability.
- **`U-4` (Zero-Overshoot SwiGLU State Machines in Weight-Space Programming):** Replace raw $\mathrm{SiLU}(z) - \mathrm{SiLU}(z-\delta)$ with ReLU-clamped or threshold-compensated $m$-way `AND` gates (`threshold = m - 1/2 + (m-1)*0.097` or normalized $\phi_\delta/\delta$) to break past the $m_{\max} = 6$ false-positive wall.
- **`U-5` (Offline Draft Notice — `SOP-23` Held):** Exact findings for `arXiv:2605.23821v1` (resolvent/Hankel theorem + PSD/Prop-8 counterexamples), `danveloper/high-mode-spectral-writes` ($d^\star = -3/10$ bias + L2 commutator leakage), and `brianbell-x/surgery` (SwiGLU $m_{\max}=6$ ceiling) remain strictly local under `SOP-23` (`0` upstream PRs/issues).
