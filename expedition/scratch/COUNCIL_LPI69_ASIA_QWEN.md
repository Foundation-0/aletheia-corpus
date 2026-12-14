# COUNCIL LPI-69 — ASIA SEAT (Qwen): Mathematical Theory & Exact-Operator Monograph

**Commission:** `EXP-TUBEGUARD-1` — Macroscopic Wilkinson Tube Unification
**Vectors unified:** #4 (binary64 silent sign-flip discriminant cliffs) and #5 (low-bit LLM quantization cliffs: `PC-WSC` Hessian Cholesky, MoE top-$k$ routing, autoregressive logit-margin argmax flips, Blackwell `NVFP4` E2M1 block-16 microscaling).
**Role:** Mathematical Theory & Exact-Operator Specialist.
**Method contract:** Every claim below is either (i) an **exact operator equivalence / sharp inequality** with explicit assumptions and equality witnesses, or (ii) explicitly flagged as a **heuristic or false analogy** with a sharp obstruction. No empirical claims are made; all witnesses are exact rational ($\mathbb{Q}$) or closed-form. Model parameters ($E=256$, $k=8$, $d=2048$, $B=16$, $L=64\dots512$) are taken as given commission inputs, not verified facts about any released checkpoint.

---

## Notation and standing assumptions

- $u$ = unit roundoff of the working float format; $\gamma_k := ku/(1-ku)$ for $ku<1$ (standard Higham notation).
- $\|\cdot\|_2$ is the spectral norm on matrices and Euclidean norm on vectors; $\|\cdot\|_F$ Frobenius; $\|\cdot\|_\infty$ the entrywise max on vectors.
- $z_{(1)} \ge z_{(2)} \ge \dots$ denotes decreasing order statistics; $S_k(g)$ the index set of the top-$k$ entries of $g$ (assumed unique unless stated).
- A **tube** of radius $\rho$ around a discriminant hypersurface $\Sigma$ is $T_\rho(\Sigma) = \{x : \mathrm{dist}(x,\Sigma) \le \rho\}$ in a stated norm. "Tube ejection" means certifying $x \notin T_\rho(\Sigma)$.
- **Wilkinson principle (the only true content of the analogy):** a backward-stable floating-point operator computes the *exact* answer of a *perturbed* input; failure is governed by the distance from the input to the discriminant locus where the exact answer is discontinuous or undefined. This principle transfers to quantization **only** when the perturbation model (norm, direction, distribution) is matched. Sections 1–4 build the exact transfers; Section 5 proves where they break.

---

# Section 1 — Calibration Hessian Cholesky/Schur Cliff (`PC-WSC`: $H_a = H + aI$)

## 1.1 Setup and the exact breakdown locus

Let $H_\ell = \frac{1}{N} X_\ell^\top X_\ell \in \mathbb{R}^{d\times d}$ be the per-layer calibration Hessian (PSD by construction), with eigenvalues $\lambda_1 \ge \dots \ge \lambda_d \ge 0$, $\lambda_{\min} := \lambda_d$, $\bar\lambda := \mathrm{tr}(H_\ell)/d = \mathrm{mean}(\mathrm{diag}(H_\ell))$, and $\kappa(H_\ell) = \lambda_1/\lambda_d$ ($=\infty$ if $\lambda_d = 0$).

**Cholesky–Schur recursion.** Write the leading block $A_k := H_{1:k,1:k}$. The $k$-th Cholesky pivot is the Schur complement
$$
s_k \;=\; h_{kk} \;-\; H_{k,1:k-1}\, A_{k-1}^{-1}\, H_{1:k-1,k}
\;=\; \frac{\det A_k}{\det A_{k-1}}, \qquad (\det A_0 := 1),
$$
valid whenever $A_{k-1} \succ 0$. Cholesky of a PSD matrix runs to completion iff every $s_k > 0$; it **breaks down** at the first $k$ with $s_k = 0$ (zero pivot: division by zero in the off-diagonal update) or, under perturbation, $s_k < 0$ (square root of a negative number — the *sign-flip cliff*).

**Definition 1.1 (Wilkinson discriminant tube, $a=0$).**
$$
\Sigma_{\mathrm{PSD}} \;=\; \bigcup_{k=1}^{d} \{H : \det H_{1:k,1:k} = 0\}.
$$
For PSD $H$ this equals $\{H \succeq 0 : \lambda_{\min}(H) = 0\} \cup \{\text{leading-block rank deficiencies}\}$; in particular every singular PSD matrix lies in $\Sigma_{\mathrm{PSD}}$ (its full determinant vanishes), and the *nearest* breakdown point in spectral norm is governed by $\lambda_{\min}$:

**Lemma 1.2 (exact tube radius).** For $H \succ 0$,
$$
\mathrm{dist}_2\big(H,\ \{S = S^\top : \det S = 0\}\big) \;=\; \lambda_{\min}(H),
$$
attained by the rank-one deflation $S^\star = H - \lambda_d v_d v_d^\top$ ($v_d$ = unit min-eigenvector).

*Proof.* Lower bound: if $Sv = 0$ for a unit $v$, then $\|H - S\|_2 \ge \|(H-S)v\|_2 = \|Hv\|_2 \ge \lambda_{\min}$. Upper bound: $\|H - S^\star\|_2 = \lambda_d$ and $S^\star v_d = 0$. $\square$

This is the **exact operator equivalence** with Vector #4: the binary64 discriminant sign-flip cliff at $\det = 0$ and the Cholesky breakdown cliff are the *same* hypersurface, and the spectral-norm tube radius is *exactly* $\lambda_{\min}$, not an estimate.

**Lemma 1.3 (damping monotonicity of pivots).** For $a \ge 0$ with $A_{k-1} + aI \succ 0$,
$$
s_k(a) \;\ge\; s_k(0) + a,
$$
where $s_k(0)$ uses the pseudo-inverse limit if $A_{k-1}$ is singular (for PSD $H$, $H_{1:k-1,k} \in \mathrm{range}(A_{k-1})$, so the limit exists).

*Proof.* $(A+aI)^{-1} \preceq A^{-1}$ in the Loewner order on the range (eigenwise $1/(\lambda+a) \le 1/\lambda$), hence $s_k(a) = h_{kk} + a - b^\top (A+aI)^{-1} b \ge h_{kk} + a - b^\top A^{-1} b = s_k(0) + a$. $\square$

So damping ejects *every* Schur pivot from the cliff by at least $a$, uniformly in $k$ — a genuinely exact, dimension-free ejection mechanism.

## 1.2 Perturbation model and the exact tube-ejection boundary

Let the computed/quantized Hessian be $\widehat H = H_\ell + \Delta H$ with
$$
\|\Delta H\|_2 \;\le\; \varepsilon_H\, \|H_\ell\|_2 \;=\; \varepsilon_H \lambda_1 .
$$
Two sources instantiate $\varepsilon_H$:
1. **Floating-point Cholesky backward error** (Wilkinson/Higham): if Cholesky of $A$ runs to completion in arithmetic with roundoff $u$, the computed factor $\widehat R$ satisfies $\widehat R^\top \widehat R = A + E$ with $|E| \le \gamma_{d+1} |\widehat R|^\top |\widehat R|$ entrywise; a sufficient spectral consequence is $\|E\|_2 \le c\, d\, u\, \|A\|_2$ for a small absolute constant $c$. Thus $\varepsilon_H^{\mathrm{fp}} = c\,d\,u$.
2. **Weight/activation quantization at $b$ bits:** relative per-coordinate noise $\varepsilon_b$ (e.g. uniform quantization step $\Delta_b \propto 2^{-b}$ gives $\varepsilon_b^2 = \Delta_b^2/12$ per coordinate relative to scale); propagated through $X^\top X$ this induces $\varepsilon_H = \Theta(\varepsilon_b)$ with a data-dependent constant. We keep $\varepsilon_H$ symbolic and exact.

**Theorem 1.4 (sharp worst-case tube-ejection boundary).** Under $\|\Delta H\|_2 \le \varepsilon_H \lambda_1$, the damped matrix $H_a + \Delta H$ is guaranteed positive definite (Cholesky survives, all pivots $>0$) **iff**
$$
\boxed{\;a \;>\; a_c \;:=\; \max\big(0,\ \varepsilon_H \lambda_1 - \lambda_{\min}\big).\;}
$$
The boundary is sharp in both directions.

*Proof.* Sufficiency: Weyl's inequality gives $\lambda_{\min}(H_a + \Delta H) \ge \lambda_{\min} + a - \varepsilon_H\lambda_1 > 0$. Necessity (sharp obstruction): if $a < a_c$, choose the *aligned* perturbation $\Delta H = -\varepsilon_H \lambda_1\, v_d v_d^\top$ (admissible: spectral norm exactly $\varepsilon_H\lambda_1$). Then $\lambda_{\min}(H_a + \Delta H) = \lambda_{\min} + a - \varepsilon_H\lambda_1 < 0$: the matrix is indefinite and Cholesky hits a negative pivot. At $a = a_c$ the same witness gives a singular PSD matrix — a zero pivot, i.e. exact membership in $\Sigma_{\mathrm{PSD}}$. $\square$

**Corollary 1.5 (well-conditioned vs ill-conditioned dichotomy).** If $\kappa(H_\ell) < 1/\varepsilon_H$ then $a_c = 0$: the layer needs *no* damping for worst-case survival. Damping is required precisely when $\kappa(H_\ell) \ge 1/\varepsilon_H$ (or $\lambda_{\min}=0$). The cliff is a **condition-number $\times$ noise-level** phenomenon, not a mean-diagonal phenomenon.

## 1.3 Exact closed-form optimal damping $a_\ell^*(H_\ell, \varepsilon_b)$

Stability (Theorem 1.4) is a floor, not an optimum: any $a > a_c$ survives, but large $a$ biases the calibration solve. We now derive the exact bias–variance optimum.

**Model (stated assumptions, exact within the model).** `PC-WSC`-style calibration solves $H_\ell w = g$ for a compensation/reconstruction vector (e.g. $g = \frac1N X_\ell^\top y$). Quantization injects noise into the calibration right-hand side: $\widehat g = g + \eta$ with
$$
\mathbb{E}[\eta] = 0, \qquad \mathrm{Cov}(\eta) = \varepsilon_b^2\, H_\ell .
$$
(Covariance $\propto H_\ell$ is *exact* when the noise enters through the activations: $g = \frac1N X^\top y$, activation noise of relative variance $\varepsilon_b^2$ per sample gives $\mathrm{Cov} = \varepsilon_b^2 \frac1N X^\top X = \varepsilon_b^2 H_\ell$ under sample-independence. This is an assumption, flagged as such; Section 5(a) shows what breaks when it fails.) The damped solve is $\widehat w_a = (H_\ell + aI)^{-1} \widehat g$. In the eigenbasis of $H_\ell$, with true solution components $w_i = g_i/\lambda_i$ (range modes only):
$$
\widehat w_{a,i} - w_i \;=\; \frac{\eta_i - a\, w_i}{\lambda_i + a},
\qquad
J(a) \;:=\; \mathbb{E}\|\widehat w_a - w\|_2^2
\;=\; \sum_{i:\,\lambda_i>0} \frac{a^2 w_i^2 + \varepsilon_b^2 \lambda_i}{(\lambda_i + a)^2}.
$$
This is exactly the advertised balance: **bias$^2 \propto a^2$** against **inverse-Hessian noise amplification $\propto \varepsilon_b^2\,\mathrm{tr}(H_a^{-2} H_\ell)$**.

**Theorem 1.6 (per-mode optimum, exact).** Each summand $J_i(a) = (a^2 w_i^2 + \varepsilon_b^2\lambda_i)/(\lambda_i+a)^2$ has the unique minimizer
$$
\boxed{\;a_i^* \;=\; \frac{\varepsilon_b^2}{w_i^2} \;=\; \frac{\varepsilon_b^2\,\lambda_i^2}{g_i^2}\;}
$$
independent of $\lambda_i$ in the first form.

*Proof.* $J_i'(a) = 2\lambda_i\,(a w_i^2 - \varepsilon_b^2)/(\lambda_i+a)^3$, negative for $a < a_i^*$, positive for $a > a_i^*$. $\square$

**Theorem 1.7 (global scalar optimum: exact bracket and fixed point).** Let $W := \sum_i w_i^2$. The global minimizer $a_{\mathrm{stat}}^*$ of $J$ on $[0,\infty)$ satisfies
$$
\min_i a_i^* \;\le\; a_{\mathrm{stat}}^* \;\le\; \max_i a_i^*,
$$
and is a root of the exact weighted-mean fixed point
$$
a_{\mathrm{stat}}^* \;=\; \frac{\sum_i \frac{\lambda_i}{(\lambda_i+a)^3}\,\varepsilon_b^2}{\sum_i \frac{\lambda_i w_i^2}{(\lambda_i+a)^3}}
\;=\; \sum_i \omega_i(a)\, a_i^*, \qquad \omega_i(a) = \frac{\lambda_i w_i^2/(\lambda_i+a)^3}{\sum_j \lambda_j w_j^2/(\lambda_j+a)^3}.
$$

*Proof.* $J'(a) = 2\sum_i \lambda_i(a w_i^2 - \varepsilon_b^2)/(\lambda_i+a)^3$. Every term is $<0$ for $a < \min_i a_i^*$ and $>0$ for $a > \max_i a_i^*$, giving the bracket and existence of an interior stationary point; rearranging $J'(a)=0$ gives the weighted mean. (Uniqueness of the root is *not* claimed in general — the fixed point is a contraction in the isotropic limit; the bracket is always exact.) $\square$

**Corollary 1.8 (isotropic closed form).** If $\lambda_i \equiv \lambda$ on the active modes, then exactly
$$
a_{\mathrm{stat}}^* \;=\; \frac{\varepsilon_b^2\, d}{\|w\|_2^2} \;=\; \frac{\varepsilon_b^2}{\overline{w^2}} .
$$

**Definition 1.9 (exact per-layer tube-ejection damping).**
$$
\boxed{\;
a_\ell^*(H_\ell, \varepsilon_b)
\;=\;
\max\Big\{\, a_{\mathrm{stat}}^*(H_\ell,\varepsilon_b),\;\; \underbrace{\max(0,\ \varepsilon_H\lambda_1 - \lambda_{\min})}_{a_c:\ \text{Cholesky stability floor}} \,\Big\}
\;+\; \delta_{\mathrm{margin}},
\;}
$$
with any fixed $\delta_{\mathrm{margin}} > 0$ (e.g. $\gamma_{d+1}\lambda_1$) to make the stability inequality strict and absorb the floating-point floor $\varepsilon_H^{\mathrm{fp}} = c\,d\,u$ inside $\varepsilon_H$. All ingredients are computable from the eigenspectrum (or Lanczos estimates with one-sided error control) and the bit-width through $\varepsilon_b^2 \propto 2^{-2b}$.

**Scaling law (exact contrast with the heuristic).** The heuristic $a_{\mathrm{heur}} = 0.15\,\bar\lambda$:
- is **independent of $b$**: as $b \to \infty$ ($\varepsilon_b \to 0$), $a_{\mathrm{stat}}^* \to 0$ but $a_{\mathrm{heur}}$ stays at $0.15\bar\lambda$, leaving an irreducible bias floor $J(a_{\mathrm{heur}}) \to (0.15\bar\lambda)^2 \sum_i w_i^2/(\lambda_i + 0.15\bar\lambda)^2 > 0$, while $J(a^*) \to 0$. The asymptotic suboptimality ratio is **unbounded**.
- is **blind to $\kappa$**: it is worst-case-safe iff $\varepsilon_H \le (0.15\,\bar\lambda + \lambda_{\min})/\lambda_1$. For near-singular layers ($\lambda_{\min}\approx 0$) this fails whenever the spike ratio $\lambda_1/\bar\lambda > 0.15/\varepsilon_H$ — e.g. any $\lambda_1/\bar\lambda > 1.5$ at $\varepsilon_H = 0.1$. Real calibration Hessians have outlier channels with $\lambda_1/\bar\lambda \gg 1.5$; the heuristic then *under-damps into the cliff*.
- is **blind to the solve target $w$**: the statistical optimum depends on $g$ through $w_i = g_i/\lambda_i$; no diagonal-mean statistic can capture this.

## 1.4 Exact rational witnesses ($\mathbb{Q}$)

**W1 — Schur sign flip at $a=0$ and exact ejection.**
$H = \begin{pmatrix}1&1\\1&1\end{pmatrix}$ (PSD, rank 1, $\lambda_{\min}=0$: *on* $\Sigma_{\mathrm{PSD}}$, tube radius $0$ by Lemma 1.2).
- $a=0$: $s_1 = 1$, $s_2 = 1 - 1 = 0$ → zero-pivot breakdown.
- Admissible perturbation $\Delta H = \mathrm{diag}(0, -\tfrac{1}{100})$, $\|\Delta H\|_2 = \tfrac{1}{100}$: $s_2 = \tfrac{99}{100} - 1 = -\tfrac{1}{100} < 0$ → **negative pivot, sign-flip cliff**, exactly the binary64 discriminant pathology of Vector #4.
- $a = \tfrac{1}{100}$: $H + \Delta H + aI = \begin{pmatrix}101/100 & 1\\ 1 & 1\end{pmatrix}$, $s_2 = 1 - \tfrac{100}{101} = \tfrac{1}{101} > 0$. Ejected, with the exact margin predicted by Lemma 1.3 ($s_2 \ge 0 + a$ is tight here up to the perturbation alignment).

**W2 — fixed $a=0.15$ over-damps a well-conditioned layer (exact ratio).**
Scalar layer $H = [1]$, $g = [1]$, $w = 1$, $\varepsilon_b^2 = \tfrac{1}{100}$. Then $J(a) = (a^2 + \tfrac{1}{100})/(1+a)^2$.
- Optimum (Theorem 1.6): $a^* = \tfrac{1}{100}$, $J(a^*) = \tfrac{1}{101}$ (exact identity $J(a^*) = \varepsilon_b^2/(1+\varepsilon_b^2)$ in the unit scalar case).
- Heuristic: $a_{\mathrm{heur}} = \tfrac{3}{20}$, $J = \tfrac{9/400 + 1/100}{(23/20)^2} = \tfrac{13}{529}$.
- **Exact suboptimality ratio:** $\dfrac{J(a_{\mathrm{heur}})}{J(a^*)} = \dfrac{13 \cdot 101}{529} = \dfrac{1313}{529} \approx 2.482$.
- At $\varepsilon_b^2 = 10^{-4}$ (higher bits): $J(a^*) = \tfrac{1}{10001}$ while $J(a_{\mathrm{heur}}) = \tfrac{9/400 + 1/10000}{(23/20)^2} = \tfrac{226}{52900}\cdot\tfrac{1}{1}\!\cdot\!\tfrac{400}{400} = \tfrac{901}{52900}$; ratio $= \tfrac{901 \cdot 10001}{52900} \approx 170.3$, growing $\propto 2^{2b}$ — the unbounded asymptotic penalty made concrete.

**W3 — fixed $a=0.15$ under-damps a pathological layer (exact sign flip).**
$H = \mathrm{diag}(1, 0)$, $\bar\lambda = \tfrac12$, $a_{\mathrm{heur}} = \tfrac{3}{40}$; noise $\varepsilon_H = \tfrac{1}{10}$ (so $\varepsilon_H\lambda_1 = \tfrac{1}{10} > a_{\mathrm{heur}} + \lambda_{\min} = \tfrac{3}{40}$: the safety condition of §1.3 fails). Admissible aligned witness $\Delta H = \mathrm{diag}(0, -\tfrac{1}{10})$:
$$
H + a_{\mathrm{heur}} I + \Delta H = \mathrm{diag}\big(\tfrac{43}{40},\ -\tfrac{1}{40}\big):
$$
second pivot $-\tfrac{1}{40} < 0$ → Cholesky sign flip **despite** heuristic damping. The exact floor $a_c = \tfrac{1}{10}$ (Theorem 1.4) with any margin, e.g. $a = \tfrac{11}{100}$, gives min eigenvalue $\ge \tfrac{11}{100} - \tfrac{1}{10} = \tfrac{1}{100} > 0$ for *every* admissible $\Delta H$. Hence $a_\ell^*$ is strictly optimal-or-safe where the heuristic is strictly broken, and W2 shows strict statistical optimality where the heuristic is merely safe.

**Verdict for Section 1:** the Cholesky cliff is *exactly* the Vector #4 discriminant cliff (Lemma 1.2, Theorem 1.4 — true operator equivalence). The heuristic $0.15\,\bar\lambda$ is a heuristic with two sharp, rational failure modes; $a_\ell^*$ is exact within the stated noise model.

---

# Section 2 — MoE Router Top-$k$ Wilkinson Cliff ($E=256$, $k=8$, $d=2048$)

## 2.1 The routing discriminant

Router logits $g(h) = W_g h \in \mathbb{R}^E$, $W_g \in \mathbb{R}^{256 \times 2048}$. The top-$k$ set map $g \mapsto S_k(g)$ is piecewise constant; its discontinuity locus is the hyperplane arrangement
$$
\Sigma_{\mathrm{route}} \;=\; \{g : g_{(k)} = g_{(k+1)}\} \;=\; \bigcup_{i<j} \{g_i = g_j\}\Big|_{\text{rank-}k\text{ boundary}} \;\subset\; \bigcup_{i<j}\{g_i = g_j\},
$$
a sub-arrangement of the braid arrangement ($\binom{256}{2} = 32640$ hyperplanes total; only the $k(E-k) = 8 \cdot 248 = 1984$ *cross pairs* $i \in S_k,\ j \notin S_k$ can change the selected set at a given chamber).

**Lemma 2.1 (exact tube radius).** For $g$ with unique top-$k$ and gap $\Delta_{\mathrm{router}} := g_{(k)} - g_{(k+1)} > 0$:
$$
\mathrm{dist}_\infty(g, \Sigma_{\mathrm{route}}) = \frac{\Delta_{\mathrm{router}}}{2},
\qquad
\mathrm{dist}_2(g, \Sigma_{\mathrm{route}}) = \frac{\Delta_{\mathrm{router}}}{\sqrt{2}} .
$$

*Proof.* $\mathrm{dist}_\infty(g, \{g_i = g_j\}) = |g_i - g_j|/2$ (move both coordinates by half the gap; any tie requires $\max(|\delta_i|,|\delta_j|) \ge |g_i-g_j|/2$). $\mathrm{dist}_2 = |g_i-g_j|/\sqrt2$ (split the gap equally). The nearest hyperplane is the critical pair $((k),(k+1))$ since all other pairs have gap $\ge \Delta_{\mathrm{router}}$. $\square$

## 2.2 Exact invariance certificates (sufficient, and sharp)

Let $\tilde g = g + \delta g$ (from $\delta W_g\, h + W_g\, \delta h + \delta W_g\, \delta h$).

**Theorem 2.2 (sharp certificates).**
1. **Directed pairwise (tightest local form):** $S_k(\tilde g) = S_k(g)$ if
$$
\Delta_{\mathrm{router}} \;>\; \max_{i \in S_k,\ j \notin S_k} \big(\delta g_j - \delta g_i\big).
$$
This is *exact* (necessary and sufficient with $\ge$ for tie-free invariance) when the max is taken over the realized perturbations: the post-perturbation critical gap is $\tilde\Delta = \Delta_{\mathrm{router}} + \delta g_{(k)} - \delta g_{(k+1)}$ and every cross pair must stay ordered.
2. **Symmetric $\ell_\infty$ form:** $\Delta_{\mathrm{router}} > 2\|\delta g\|_\infty$ suffices, since $\delta g_j - \delta g_i \le 2\|\delta g\|_\infty$. **Sharp:** $g$ with $g_{(k)} = \tfrac{\Delta}{2},\ g_{(k+1)} = -\tfrac{\Delta}{2}$ (others far away), $\delta g_{(k)} = -\tfrac{\Delta}{2},\ \delta g_{(k+1)} = +\tfrac{\Delta}{2}$ has $\|\delta g\|_\infty = \Delta/2$ and produces an exact tie; any larger $\ell_\infty$ budget flips. Equality witness lives in $\mathbb{Q}$ for rational $\Delta$.
3. **$\ell_2$ form:** $\Delta_{\mathrm{router}} > \sqrt{2}\,\|\delta g\|_2$ suffices (Lemma 2.1); sharp by the same split-gap witness.

The directed form (1) can be up to a factor $2$ tighter than (2) (one-sided noise), and arbitrarily tighter when the noise is supported off the critical pair — the exact statement of "tight pairwise difference bound" requested.

## 2.3 Flip probability near the boundary (exact Gaussian, sub-Gaussian scaling)

Model $\delta g_i$ independent, mean-zero, sub-Gaussian with variance proxy $\sigma^2$ (exact for $\delta g = \delta W_g h$ with i.i.d. mean-zero sub-Gaussian$(\sigma_w)$ entries: $\sigma = \sigma_w \|h\|_2$; stochastic rounding makes quantization noise exactly mean-zero — see §5(a) for the failure under round-to-nearest).

**Theorem 2.3.** Let $\Delta = \Delta_{\mathrm{router}}$.
- **Union bound (all cross pairs):** $\Pr[\text{flip}] \le \sum_{i\in S_k, j\notin S_k} \exp\!\big(-(g_i-g_j)^2/(4\sigma^2)\big) \le 1984\, e^{-\Delta^2/(4\sigma^2)}$, since $\delta g_j - \delta g_i$ is sub-Gaussian with proxy $2\sigma^2$.
- **Exact Gaussian critical pair:** for i.i.d. $\mathcal{N}(0,\sigma^2)$ noise, the critical-pair inversion probability is exactly
$$
p_{\mathrm{crit}}(\Delta) \;=\; Q\!\Big(\frac{\Delta}{\sqrt{2}\,\sigma}\Big), \qquad Q(x) = \int_x^\infty \frac{e^{-t^2/2}}{\sqrt{2\pi}}\,dt,
$$
and $p_{\mathrm{crit}} \le \Pr[\text{flip}] \le p_{\mathrm{crit}} + \text{(non-critical union tail)}$. With correlation $\rho$ between the two coordinates, replace $2\sigma^2$ by $2\sigma^2(1-\rho)$ — positively correlated router noise *suppresses* flips (common-mode cancels in differences), an exact and often-missed fact.
- **Boundary scaling (sharp):** as $\Delta \to 0^+$,
$$
p_{\mathrm{crit}}(\Delta) \;=\; \frac12 \;-\; \frac{\Delta}{2\sigma\sqrt{\pi}} \;+\; O\!\big(\Delta^3/\sigma^3\big).
$$
So the flip probability approaches $\tfrac12$ *linearly* in the gap at the cliff — the router tube is a **soft probabilistic cliff** whose width is $\Theta(\sigma)$, in exact contrast to the hard deterministic binary64 cliff. The equivalence is at the level of the discriminant geometry (§2.1–2.2), not the failure statistics.

## 2.4 The $O(1)$ jump shock vs the $O(\varepsilon)$ smooth bound (with post-top-$k$ renormalization)

MoE output (Qwen-style: softmax over the *selected* logits, i.e. post-top-$k$ renormalized):
$$
y \;=\; \sum_{e \in S_k} p_e\, f_e(h), \qquad p_e = \frac{e^{g_e}}{Z}, \quad Z = \sum_{e' \in S_k} e^{g_{e'}} .
$$
A flip swaps $e_{\mathrm{out}} = (k)$ for $e_{\mathrm{in}} = (k+1)$. Write $u = e^{g_{\mathrm{out}}}$, $v = e^{g_{\mathrm{in}}}$, $C = \sum_{e \in S_k \cap \tilde S_k} e^{g_e}$, so $Z = C+u$, $\tilde Z = C+v$.

**Theorem 2.4 (exact shock algebra).** Extending $p, \tilde p$ by zero to $\mathbb{R}^E$ and $F := \max_{e \in S_k \cup \tilde S_k} \|f_e(h)\|_2$:
$$
\|\tilde y - y\|_2 \;\le\; \|\tilde p - p\|_1\, F,
\qquad
\|\tilde p - p\|_1 \;=\; \frac{u}{C+u} + \frac{v}{C+v} + \frac{C\,|u-v|}{(C+u)(C+v)} \;\le\; 2 .
$$
**Exact boundary limit:** at the crossing $g_{\mathrm{out}} = g_{\mathrm{in}}$ (so $u=v$, $\tilde Z = Z$, common weights unchanged),
$$
\boxed{\;\lim_{\text{flip at boundary}} \|\tilde y - y\|_2 \;=\; p_{(k)}\, \big\| f_{e_{\mathrm{in}}}(h) - f_{e_{\mathrm{out}}}(h) \big\|_2 \; =: \; J_{\mathrm{flip}} . \;}
$$
This is **$O(1)$ in the perturbation size $\varepsilon$** (it does not vanish as $\varepsilon \to 0$: an arbitrarily small $\delta g$ triggers a finite jump), but its *magnitude* is modulated by the boundary softmax mass $p_{(k)}$ — see §5(c) for when $J_{\mathrm{flip}} = \Theta(1)$ vs $O(p_{(k)}) \ll 1$.

**Theorem 2.5 (in-chamber smooth bound).** If $S_k$ is invariant, then with the softmax Jacobian $J_p = \mathrm{diag}(p) - pp^\top$, $\|J_p\|_2 \le \tfrac12$ (sharp: $p = (\tfrac12,\tfrac12,0,\dots)$ attains $\tfrac12$), and expert Lipschitz constants $L_e$:
$$
\|\tilde y - y\|_2
\;\le\; \underbrace{\frac{k}{2}\, F\, \|\delta g\|_\infty}_{\text{gate reweighting}}
\;+\; \underbrace{\Big(\textstyle\sum_e p_e L_e\Big) \|\delta h\|_2}_{\text{expert smoothness}}
\;=\; O(\varepsilon).
$$
*Proof.* $\|\delta p\|_1 \le \sqrt{k}\,\|\delta p\|_2 \le \sqrt{k}\cdot\tfrac12\|\delta g_{S_k}\|_2 \le \tfrac{k}{2}\|\delta g\|_\infty$; combine with Theorem 2.4's transport bound and the expert Lipschitz terms. $\square$

**The dichotomy is exact:** inside a chamber the router is a smooth $O(\varepsilon)$ operator with explicit constant $\tfrac{k}{2}F\|W_g\| + \bar L$; across $\Sigma_{\mathrm{route}}$ it is a finite jump of size $J_{\mathrm{flip}}$, independent of $\varepsilon$. This is the genuine operator-level analogue of a discriminant sign flip — with the crucial caveat (§5(c)) that the jump amplitude, not its existence, is what softmax placement controls.

---

# Section 3 — Autoregressive Logit-Margin Percolation & the `TubeGuard` Certificate

## 3.1 Exact trajectory survival and the absorbing-error transition

Let the reference (full-precision) greedy trajectory be $L$ tokens ($L = 64\dots512$ for a formal Lean proof). Define $p_{\mathrm{flip},t} := \Pr[\arg\max \tilde z^{(t)} \ne \arg\max z^{(t)} \mid \text{prefix}_{1:t-1} \text{ matches reference}]$ — a *conditional* per-step flip probability.

**Theorem 3.1 (exact product formula).** By the chain rule of probability, the reference-trajectory survival probability is exactly
$$
P_{\mathrm{survive}}(L) \;=\; \prod_{t=1}^{L} \big(1 - p_{\mathrm{flip},t}\big).
$$
No independence assumption is needed: the conditional definition makes this an identity.

**Model caveat (stated, not hidden):** a deterministic Lean kernel is an *absorbing* verifier for a fixed tactic script — one invalid tactic rejects the proof. But the *task* success probability is not identical to reference survival: (i) other valid proofs exist (survival is a lower bound on task success), and (ii) a flipped token may be recoverable by later tokens (absorbing model over-penalizes). The product formula is exact for *reference fidelity*; treating it as task success requires the absorbing-error assumption, which we flag as a modeling choice, not a theorem about Lean.

**Corollary 3.2 (sharp compounding window).** Homogeneous $p$: $P = (1-p)^L$ with the exact two-sided bound
$$
e^{-pL/(1-p)} \;\le\; (1-p)^L \;\le\; e^{-pL}.
$$
In the scaling $p = c/L$, $P \to e^{-c}$: a **sharp phase transition at $p_c \asymp 1/L$** (this is exact bond percolation on a path graph — the one lattice where percolation is elementary and the "transition" is a finite-size crossover, not a thermodynamic singularity; flagged to avoid over-claiming).
- $L = 512$: $p_c \approx 1/512 \approx 1.95\times10^{-3}$. For $P \ge 0.99$: $p \le -\ln(0.99)/512 \approx 1.96\times10^{-5}$ — per-token flip rates must be **below two in one hundred thousand**.
- $L = 64$: $p \le -\ln(0.99)/64 \approx 1.57\times10^{-4}$ for $P \ge 0.99$.
- Expected surviving prefix (geometric case): $\mathbb{E}[T] = (1-p)/p$; at $p = 10^{-3}$, $\mathbb{E}[T] = 999$ tokens — a 512-token proof is marginal, a 4096-token proof is hopeless. The compounding is *exact*, not heuristic.

## 3.2 The exact margin certificate (order-statistic Lipschitz, not "Weyl" literally)

Let $z = W_{\mathrm{head}} h$, $\tilde z = (W_{\mathrm{head}} + \Delta W)(h + \delta h) = z + \delta z$ with
$$
\delta z \;=\; \underbrace{\Delta W\, h}_{\text{head-only}} \;+\; \underbrace{W_{\mathrm{head}}\, \delta h}_{\text{backbone drift}} \;+\; \underbrace{\Delta W\, \delta h}_{\text{second order}} .
$$

**Lemma 3.3 (order statistics are 1-Lipschitz in $\ell_\infty$; exact).** $|\tilde z_{(i)} - z_{(i)}| \le \|\delta z\|_\infty$ for every $i$.
*Proof.* Componentwise $z - \varepsilon\mathbf{1} \le \tilde z \le z + \varepsilon\mathbf{1}$ with $\varepsilon = \|\delta z\|_\infty$; order statistics are monotone under componentwise domination and shift-equivariant. Sharp: $\delta z = (+\varepsilon, -\varepsilon, 0, \dots)$ on the top-two coordinates saturates the gap shrinkage $\tilde\Delta \ge \Delta - 2\varepsilon$. $\square$
(Terminology discipline: Weyl's inequality is the *eigenvalue* analogue used in §1; here the correct exact tool is Lemma 3.3. Calling this "Weyl" is a loose analogy; the inequality itself is exact.)

**Theorem 3.4 (sharp argmax certificate).** Let $\Delta_{\mathrm{logit}} = z_{(1)} - z_{(2)}$. Then $\arg\max \tilde z = \arg\max z$ whenever
$$
\Delta_{\mathrm{logit}} \;>\; \rho_{\mathrm{quant}} \;:=\; \max_{j \ne (1)} \Big[ (\Delta w_j - \Delta w_{(1)})^\top h \;+\; (w_j - w_{(1)})^\top \delta h \;+\; (\Delta w_j - \Delta w_{(1)})^\top \delta h \Big],
$$
and the crude norm-split sufficient form is
$$
\Delta_{\mathrm{logit}} \;>\; 2\|\Delta W\|_2 \|h\|_2 \;+\; 2\|W_{\mathrm{head}}\|_2 \|\delta h\|_2 \;+\; 2\|\Delta W\|_2 \|\delta h\|_2 .
$$
The pairwise form is sharp (equality witnesses as in Lemma 3.3); the norm form loses the row-difference structure and can be loose by $\sqrt{V}$-scale factors — use it only as a coarse pre-filter.

**Head-only vs backbone drift — the operational split.**
- **Head-only** ($\delta h = 0$, e.g. quantize only the LM head): $\rho_{\mathrm{head}} = \max_j (\Delta w_j - \Delta w_{(1)})^\top h \le \big(\|\Delta w_{(1)}\|_2 + \max_j \|\Delta w_j\|_2\big)\|h\|_2$. Row norms $\|\Delta w_j\|_2$ (and pairwise difference norms for a cached candidate list) are **precomputable offline**; per token the check costs $O(1)$ per candidate pair given $\|h\|_2$ and the top-2 indices (a full-vocab scan is $O(V)$ but negligible next to the backbone). This is the honest meaning of "$O(1)$ from local norms".
- **Backbone drift** ($\delta h \ne 0$): $\delta h^{(L)}$ obeys the exact layer recursion $\|\delta h^{(\ell+1)}\| \le (1+\kappa_\ell)\|\delta h^{(\ell)}\| + \eta_\ell$ ($\kappa_\ell$ = block Lipschitz excess, $\eta_\ell$ = local quantization injection), giving the discrete Grönwall bound
$$
\|\delta h^{(L)}\|_2 \;\le\; \sum_{\ell=1}^{L} \eta_\ell \prod_{m=\ell+1}^{L} (1+\kappa_m) \;\le\; \sum_\ell \eta_\ell\, e^{\sum_{m>\ell}\kappa_m}.
$$
Residual streams keep $\kappa_\ell$ small but *positive on average*; the bound grows exponentially in depth in the worst case. **A head-only certificate is sound only under the explicit assumption $\delta h = 0$.** Applying it with an untracked $\delta h$ is exactly the false-safe failure proved in §5(b).

---

# Section 4 — Blackwell `NVFP4` (E2M1, $B=16$) Microscaling Tube Factor $\Phi_{16}$

## 4.1 The tube factor: exact bounds and equality characterization

**Theorem 4.1.** For $x \in \mathbb{R}^{16}\setminus\{0\}$, $\Phi_{16}(x) := \dfrac{4\|x\|_\infty}{\|x\|_2}$ satisfies
$$
1 \;\le\; \Phi_{16}(x) \;\le\; 4,
$$
with **exact equality characterizations**:
- $\Phi_{16}(x) = 4 \iff x$ is 1-sparse ($x = c\,e_i$). Witness: $x = e_1$.
- $\Phi_{16}(x) = 1 \iff |x_1| = \dots = |x_{16}|$ (flat *magnitude*; signs arbitrary). Witness: $x = \mathbf{1}_{16}$; also every $\pm1$ sign vector.

*Proof.* $\|x\|_\infty \le \|x\|_2 \le \sqrt{16}\,\|x\|_\infty$; the left equality iff one nonzero coordinate, the right iff all magnitudes equal. $\square$

**E2M1 quantizer (exact grid).** E2M1 magnitudes: $\{0, \tfrac12, 1, \tfrac32, 2, 3, 4, 6\}$. NVFP4 uses a per-block scale $s$ (stored in E4M3) times a per-tensor FP32 scale. **Standing idealization:** $s = \|x\|_\infty / 6$ exactly (E4M3 rounding of $s$ is treated in §4.4). Quantize $\hat x = s\, Q(x/s)$, $Q$ = nearest grid point.

**Lemma 4.2 (exact error geometry).** Grid half-gaps: $\tfrac14$ on $[0,2]$ (spacing $\tfrac12$), $\tfrac12$ on $[2,4]$ (spacing $1$), $1$ on $[4,6]$ (spacing $2$). Hence for every coordinate
$$
|\hat x_i - x_i| \;\le\; s \cdot 1 \;=\; \frac{\|x\|_\infty}{6},
$$
sharp at $x_i/s = 5$. The **dead zone** is $|x_i| < s/4 = \|x\|_\infty/24$: such coordinates quantize to $0$ (100% relative error on that coordinate).

**Theorem 4.3 (exact $\Phi^2$ distortion inflation).**
$$
\frac{\|\hat x - x\|_2^2}{\|x\|_2^2} \;\le\; \frac{16\, s^2}{\|x\|_2^2} \;=\; \frac{4}{9}\cdot\frac{\|x\|_\infty^2}{\|x\|_2^2} \;=\; \frac{\Phi_{16}(x)^2}{36}.
$$
At fixed block energy $\|x\|_2$, the worst-case MSE bound for a spike ($\Phi=4$) is exactly $\big(\tfrac{4}{1}\big)^2 = \mathbf{16\times}$ the bound for a flat block ($\Phi=1$): $4/9$ vs $1/36$. This is the exact content of "16× quadratic MSE / Hessian inflation" — a statement about *bounds at fixed energy*, realized operationally by dead-zone annihilation:

**Witness W4 (annihilation).** $x = e_1 + \tfrac{1}{100}\sum_{i=2}^{16} e_i$: $s = \tfrac16$, dead zone $\tfrac{1}{24} > \tfrac{1}{100}$ ⇒ all 15 tail coordinates → $0$; $\mathrm{MSE} = \tfrac{15}{10^4}$, relative MSE $= \tfrac{15}{10015}$. The peak itself is exact ($6s = \|x\|_\infty$), so the inflation is borne entirely by the small coordinates — precisely the channels a Hessian-weighted objective cares about when the spike is an outlier activation.

## 4.2 FWHT: exact contraction, exact duality, and the no-universal-flattener obstruction

Let $H := H_{16} = \tfrac14 S_{16}$ (Sylvester $\pm1$ Hadamard, orthonormal: $H^\top H = I$, $H^2 = I$). Then $H\mathbf{1} = 4e_1$ and $He_1 = \tfrac14\mathbf{1}$.

**Theorem 4.4 (exact spike–flat duality).**
$$
\Phi_{16}(e_1) = 4 \;\longmapsto\; \Phi_{16}(He_1) = 1,
\qquad
\Phi_{16}(\mathbf{1}) = 1 \;\longmapsto\; \Phi_{16}(H\mathbf{1}) = 4.
$$
FWHT is an isometric involution that **perfectly flattens spikes and perfectly spikifies flats**. It is not a flattener; it is a *rotation of the tube-factor landscape*.

**Theorem 4.5 (exact contraction bound and equality condition).** For all $x$,
$$
\Phi_{16}(Hx) \;=\; \frac{4\|Hx\|_\infty}{\|x\|_2} \;\le\; \frac{\|x\|_1}{\|x\|_2} \;=:\; \Psi(x) \in [1,4],
$$
since each row of $H$ is a $\pm\tfrac14$ pattern: $|(Hx)_i| \le \tfrac14\|x\|_1$. Equality iff some Hadamard row sign-pattern aligns with $\mathrm{sign}(x)$ on its support. In particular FWHT contracts $\Phi$ whenever $\Psi(x) < \Phi_{16}(x)$, i.e. whenever the peak coordinate does not already carry the sign-aligned $\ell_1$ mass — spikes contract maximally ($4 \to 1$), flats expand maximally ($1 \to 4$).

**Theorem 4.6 (sharp obstruction: no universal flattener).** For *every* orthogonal $U \in O(16)$ there exists $x \ne 0$ with $\Phi_{16}(Ux) = 4$: take $x = U^\top e_1$. Hence no fixed rotation (Hadamard or otherwise) can bound $\Phi$ below 4 uniformly; flattening is necessarily *distributional*.

**Theorem 4.7 (randomized Hadamard: exact high-probability contraction).** Let $D = \mathrm{diag}(\pm1)$ i.i.d. Rademacher, $y = HDx$. Each $y_i = \tfrac14\sum_j \pm x_j$ is sub-Gaussian with proxy $\|x\|_2/4$, so:
$$
\mathbb{E}\,\Phi_{16}(HDx) \;\le\; \sqrt{2\ln 16} \;\approx\; 2.36,
\qquad
\Pr\Big[\Phi_{16}(HDx) > \sqrt{2\ln(32/\delta)}\Big] \;\le\; \delta .
$$
*Proof.* Hoeffding per coordinate + union over 16; expectation via the standard sub-Gaussian maximum bound. $\square$
So randomization replaces the worst-case 4 by $\approx 2.36$ in expectation — a genuine, exact contraction *in distribution*, purchased with the side-channel of $D$ (in practice a fixed shared seed / structured rotation, which reintroduces data-dependent worst cases — flagged).

## 4.3 Mean-Centered FWHT: the exact strict-improvement condition

Split $x = \bar x\,\mathbf{1} + x_c$, $x_c \perp \mathbf{1}$. Since row 0 of $H$ is $\tfrac14\mathbf{1}^\top$:
$$
(Hx)_0 = 4\bar x, \qquad (Hx_c)_0 = 0, \qquad (Hx)_i = (Hx_c)_i \ (i \ge 1).
$$
**All DC energy concentrates exactly into coordinate 0** ($H\mathbf{1} = 4e_1$). Write $d := 4|\bar x|$, $m := \|Hx_c\|_\infty$, $\|x\|_2^2 = 16\bar x^2 + \|x_c\|_2^2$.

**Theorem 4.8 (exact DC re-spike).** If $d \ge m$ then
$$
\Phi_{16}(Hx) \;=\; \frac{16|\bar x|}{\sqrt{16\bar x^2 + \|x_c\|_2^2}} \;\xrightarrow[\ \|x_c\|\to 0\ ]{}\; 4 .
$$
Un-centered FWHT **re-creates a $\Phi = 4$ spike** on any near-flat (large-DC) block: the transform-domain peak is the DC coordinate, the block scale inflates to $s = d/6$, and the AC dead zone widens to $d/24$.

**Theorem 4.9 (exact strict-improvement condition for Mean-Centered FWHT).** Store $\bar x$ in a high-precision side channel (assumption: DC exact; e.g. folded into the FP32 tensor scale or an FP16 side value) and quantize $Hx_c$ with its own block scale $s_c = m/6$. Then:
1. **Scale contraction:** $s_{\mathrm{unc}} = \max(d,m)/6 \ge s_c$, with strict inequality **iff $d > m$**, i.e. iff $4|\bar x| > \|Hx_c\|_\infty$. The worst-case MSE bound ratio is exactly
$$
\frac{\mathrm{MSE}^{\mathrm{bound}}_{\mathrm{cent}}}{\mathrm{MSE}^{\mathrm{bound}}_{\mathrm{unc}}} \;=\; \Big(\frac{m}{\max(d,m)}\Big)^2 \;<\; 1 \iff d > m .
$$
2. **Strict actual improvement** (not just bound improvement) holds iff additionally some AC coefficient lies in the *rescue window* $\big[\tfrac{m}{24}, \tfrac{d}{24}\big)$ — annihilated by the un-centered dead zone, preserved by the centered one — or some coefficient's rounding error strictly shrinks with $s$.
3. **Sharp obstruction (when centering does NOT help):** if $d \le m$, the block peak is already AC-dominated, $s_{\mathrm{cent}} = s_{\mathrm{unc}}$, and centering buys nothing while paying DC storage/precision overhead; if the DC side channel is itself coarsely quantized, centering can be *strictly worse* (DC error $\times 16$ energy amplification: an error $\delta_{\mathrm{DC}}$ in $\bar x$ contributes $16\,\delta_{\mathrm{DC}}^2$ to block MSE). The claim "mean-centering always beats plain FWHT" is **false**; the exact condition is $4|\bar x| > \|Hx_c\|_\infty$ plus a nonempty rescue window plus sufficiently precise DC storage.

**Witness W5 (exact rational, infinite improvement ratio).** $x = \mathbf{1} + \tfrac18(e_1 - e_2)$, so $\bar x = 1$, $x_c = \tfrac18(e_1-e_2)$, $\|x_c\|_2^2 = \tfrac{1}{32}$.
- $Hx_c$ entries: $\tfrac18(H_{i1} - H_{i2}) \in \{0, \pm\tfrac{1}{16}\}$, so $m = \tfrac{1}{16}$; $d = 4 > m$. ✓ condition.
- **Un-centered:** peak $= 4$, $s = \tfrac23$, dead zone $\tfrac16 > \tfrac{1}{16} \ge$ every AC coefficient ⇒ *all* AC annihilated; reconstruction $= \mathbf{1}$; $\mathrm{MSE} = \|x_c\|_2^2 = \tfrac{1}{32}$.
- **Centered:** $s_c = \tfrac{1}{96}$; nonzero AC coefficients map to $\tfrac{1/16}{1/96} = 6$ — **exactly representable** in E2M1; zeros exact; DC exact ⇒ $\mathrm{MSE} = 0$.
- Tube factors: $\Phi_{16}(Hx) = 16/\sqrt{513/32} \approx 3.995$ (the re-created near-spike, Theorem 4.8) vs $\Phi_{16}(Hx_c) = 4\cdot\tfrac{1/16}{\sqrt{2}/8} = \sqrt{2} \approx 1.414$.
Exact, rational, and the improvement ratio is unbounded ($\tfrac{1}{32} \to 0$).

## 4.4 E4M3 scale caveat (robustness of the idealization)

The stored block scale is E4M3 (3 mantissa bits): relative half-ulp $\le 2^{-4}$. With $\hat s = s(1+\theta)$, $|\theta| \le 2^{-4}$, the peak coordinate is no longer exact and every bound above inflates by at most $(1+2^{-4})$ multiplicative factors (plus a coherent per-block bias $\theta\,x$). All theorems are stated under exact $s$; the inflation constants are explicit and small, but the *coherent* (non-mean-zero) nature of $\theta$ matters for §5(a).

---

# Section 5 — Where the Analogy BREAKS: Law 3/4/5 Adversarial Obstructions

This section proves the exact failures of naive binary64→quantization tube unification. Each obstruction is a theorem with a witness, not a caution.

## 5(a) Incoherent JL Cancellation — worst-case radii are vacuous

**Theorem 5.1 (exact worst-case vs stochastic radius gap).** Let $\delta w \in \mathbb{R}^d$ be a quantization error row, $h \in \mathbb{R}^d$.
- **Entrywise worst case** $|\delta w_i| \le \varepsilon$: $\;|\langle \delta w, h\rangle| \le \varepsilon \|h\|_1$, **attained exactly** by $\delta w = \varepsilon\,\mathrm{sign}(h)$ (coherent alignment). For flat-magnitude $h$, $\|h\|_1 = \sqrt{d}\,\|h\|_2$: radius $O(\sqrt d\,\varepsilon\|h\|_2)$; in the $\ell_\infty$-coordinate model ($\|h\|_\infty$ fixed) it is $O(d\,\varepsilon)$.
- **Stochastic** (i.i.d. mean-zero Rademacher$\times\varepsilon$, e.g. stochastic rounding): $\langle\delta w, h\rangle$ is sub-Gaussian with proxy $\varepsilon\|h\|_2$, typical magnitude $\Theta(\varepsilon\|h\|_2)$ — **dimension-free**. Exact variance $\varepsilon^2\|h\|_2^2$.
- **Gap factor:** $\|h\|_1/\|h\|_2 \in [1,\sqrt d]$. At $d = 2048$: up to $\sqrt{2048} \approx 45.25$.
- **Matrix version (the $O(d\varepsilon)$ vs $O(\sqrt d\,\varepsilon)$ claim):** entrywise-bounded $\Delta H$: worst case $\|\Delta H\|_2 \le d\,\varepsilon$, attained exactly by the rank-one coherent witness $\Delta H = \varepsilon\,\mathbf{1}\mathbf{1}^\top$; i.i.d. mean-zero symmetric noise: $\|\Delta H\|_2 \approx 2\varepsilon\sqrt d$ (semicircle edge). Gap $\sqrt d / 2$.

**Corollary 5.2 (exact vacuity calculation).** Suppose logit gaps are $\mathrm{Exp}(\text{mean }\mu)$ and the RMS-calibrated radius is $\rho_{\mathrm{rms}} = \mu/10$: escalation fraction $1 - e^{-0.1} \approx 9.5\%$. The worst-case radius $\rho_{\mathrm{wc}} = \sqrt{d}\,\rho_{\mathrm{rms}} = 4.525\,\mu$ escalates $1 - e^{-4.525} \approx 98.9\%$ of tokens — **the naive worst-case TubeGuard escalates essentially everything and is operationally vacuous**, exactly as the commission states. The fix is exact: calibrate $\hat\rho$ as (i) an empirical high quantile of measured $|\delta z_{(1)} - \delta z_j|$ on a calibration set, or (ii) a sub-Gaussian radius $\hat\rho = \hat\sigma\sqrt{2\ln(2m/\delta)}$ union-bounded over the $m$ *candidate* runners-up (not all $V$; the pairwise certificate of Theorem 3.4 only needs pairs that could plausibly overtake).

**Sharp assumption failure (why cancellation is not free).** Round-to-nearest is deterministic and *biased*: witness $h = \mathbf{1}$, $\Delta w = -\tfrac{\varepsilon}{2}\mathbf{1}$ (every weight rounds down by half a step — realizable by construction): $\langle\Delta w, h\rangle = -\tfrac{d\varepsilon}{2}$, **coherent $O(d\varepsilon)$ drift with no cancellation**. Stochastic rounding restores exact mean-zero independence (martingale differences along layers ⇒ Azuma concentration for accumulated drift); RTN does not, and Hessian-aware rounding (GPTQ-style) deliberately *correlates* errors with the data. **The stochastic tube is a theorem only under an explicit noise model; under RTN the worst-case radius is the honest one.** This is the precise boundary between Vector #4 (deterministic, adversarial-aligned roundoff) and Vector #5 (often stochastic, sometimes coherent) — the unification holds for the *geometry* of the discriminant, never automatically for the *statistics* of the perturbation.

## 5(b) Upstream Drift Blindspot — false-safe tokens (exact impossibility)

**Witness W6 (minimal, exact, $\mathbb{Q}$).** $V = 2$, $d_h = 1$, $W_{\mathrm{head}} = \begin{pmatrix}1\\-1\end{pmatrix}$, head unquantized ($\Delta W = 0$).
- Reference hidden state $h = 1$: $z = (1,-1)$, $\arg\max = 1$, $\Delta_{\mathrm{logit}} = 2$.
- An early-layer router/attention flip drives $\tilde h = -1$ (a sign flip of a single feature — e.g. swapping two experts whose outputs differ by $2$ along this feature). Then $\tilde z = (-1, 1)$: $\arg\max = 2 \ne 1$, yet the **quantized output margin is $\tilde\Delta_{\mathrm{logit}} = 2$** — as large as the reference margin, arbitrarily far outside any output tube of radius $\rho < 2$. The head-only certificate computes $\rho_{\mathrm{head}} = \|\Delta W\|\,\|\tilde h\| = 0$ and declares "safe". **False-safe.** Scaling $\tilde h = -M$ makes the false margin $2M$ arbitrarily large.

**Theorem 5.3 (impossibility of output-only guards).** Any guard $G$ that is a function of output-side observables alone — $(\tilde z,\ \widetilde W_{\mathrm{head}},\ \|\tilde h\|,$ local head norms$)$ — cannot decide reference fidelity.
*Proof (indistinguishability).* Instance A: clean network, reference $h = -1$, output $\tilde z = (-1,1)$, margin 2, **no flip**. Instance B: drifted network (W6), reference $h = +1$, same output $\tilde z = (-1,1)$, same head, same norms, margin 2, **flip**. All observables identical ⇒ $G$ outputs the same verdict ⇒ wrong on at least one instance. $\square$

**Corollary 5.4.** Sound `TubeGuard` requires either (i) certified bounds on $\|\delta h^{(\ell)}\|$ propagated through the Grönwall recursion of §3.2 (interval/Lipschitz tracking), or (ii) **mid-network guards** at the discontinuity loci themselves — router-margin guards $\Delta_{\mathrm{router}} > 2\|\delta g\|_\infty$ at every MoE layer (§2), since router flips are the dominant $O(1)$ injectors of $\delta h$ (Theorem 2.4). Output-margin certificates alone are *provably incomplete*, not merely imperfect. This is the sharpest structural break with Vector #4: in a single binary64 discriminant evaluation there is no "upstream" — the input is the input; in a deep network the discriminant is *layered*, and fidelity is a property of the *composition*, not of the final margin.

## 5(c) Continuous Softmax Smoothing vs Hard Sign Flip — the jump is $O(p_{(k)})$, not always $O(1)$

Return to the exact shock algebra of §2.4. At the crossing, the jump is exactly $J_{\mathrm{flip}} = p_{(k)} \|f_{\mathrm{in}} - f_{\mathrm{out}}\|_2$ with $p_{(k)}$ the boundary softmax mass.

**Theorem 5.5 (softmax placement modulates the jump; exact formulas).** Let $b := g_{(k)} = g_{(k+1)}$ at the boundary, $C$ the common selected mass, $Z_{\mathrm{all}} = \sum_{e=1}^{E} e^{g_e}$.
- **Post-top-$k$ softmax (renormalized; Qwen-style):** $p_b^{\mathrm{post}} = e^b/(C + e^b)$; jump $J^{\mathrm{post}} = p_b^{\mathrm{post}}\|\Delta f\|_2$.
- **Pre-top-$k$ softmax (softmax over all $E$, then select, no renorm):** $p_b^{\mathrm{pre}} = e^b/Z_{\mathrm{all}}$; jump $J^{\mathrm{pre}} = p_b^{\mathrm{pre}}\|\Delta f\|_2$.
- **Exact ratio:** $J^{\mathrm{post}}/J^{\mathrm{pre}} = Z_{\mathrm{all}}/(C+e^b) \ge 1$, with equality iff the non-selected experts carry zero mass. Renormalization *amplifies* the jump by the leaked-mass factor; pre-top-$k$ softmax is strictly softer.
- **Gating peakedness dichotomy (exact):** if one expert dominates, $p_b \approx e^{-(g_{(1)} - b)}$ is exponentially small in the logit gap ⇒ $J_{\mathrm{flip}} = O(p_b) \ll 1$: the "cliff" is a *soft ripple*, and treating it as an $O(1)$ catastrophe over-escalates. If gating is flat, $p_b \approx 1/k = 1/8$ ⇒ $J_{\mathrm{flip}} = \Theta(\|f_{\mathrm{in}}-f_{\mathrm{out}}\|/8)$: a genuine $O(1)$ shock. **The jump amplitude is a measurable scalar ($p_b\|\Delta f\|$), not a universal constant.**
- **What softmax does NOT do:** it does not remove the discontinuity. For any $p_b > 0$ and $f_{\mathrm{in}} \ne f_{\mathrm{out}}$, the routing map has a genuine jump across $\Sigma_{\mathrm{route}}$ (the two one-sided limits differ by $p_b\|\Delta f\|_2 > 0$; Theorem 2.4). Only the *dense soft mixture* $y = \sum_{e=1}^E p_e f_e$ (no hard top-$k$) is globally smooth — there the discriminant disappears entirely and the tube analogy has no object. Note also that the *common-expert* renormalization factor $(C+u)/(C+v) \to 1$ at the crossing: the jump is carried purely by the swapped pair, exactly.

**False analogy flagged:** "softmax smooths the router, so quantization flips are benign" is false in general (flat gating gives $\Theta(1)$ jumps); "every router flip is an $O(1)$ catastrophe" is equally false (peaked gating gives $O(p_b)$ ripples). The exact operator statement is Theorem 2.4 + Theorem 5.5: **discontinuity always, amplitude $p_b\|\Delta f\|_2$, placement ratio $Z_{\mathrm{all}}/(C+e^b)$.**

---

# Closing Ledger — Exact Equivalences vs False Analogies

| # | Claim | Status | Sharp content |
|---|-------|--------|---------------|
| 1 | Cholesky breakdown locus = PSD discriminant; spectral tube radius | **EXACT** | $\mathrm{dist}_2(H,\Sigma) = \lambda_{\min}$ (L1.2); ejection iff $a > (\varepsilon_H\lambda_1 - \lambda_{\min})_+$ (T1.4), sharp both directions |
| 2 | Optimal damping | **EXACT (in model)** | $a_i^* = \varepsilon_b^2/w_i^2$ (T1.6); bracket + weighted-mean fixed point (T1.7); $a_\ell^* = \max(a_{\mathrm{stat}}, a_c) + \delta$ (D1.9) |
| 3 | $a = 0.15\,\bar\lambda$ heuristic | **HEURISTIC, two sharp failures** | over-damp ratio $1313/529$ (W2), unbounded as $b\to\infty$; under-damp sign flip at $\varepsilon_H=1/10$ (W3); safe iff $\varepsilon_H \le (0.15\bar\lambda+\lambda_{\min})/\lambda_1$ |
| 4 | Router tube radius & certificates | **EXACT** | $\mathrm{dist}_\infty = \Delta/2$, $\mathrm{dist}_2 = \Delta/\sqrt2$ (L2.1); $\Delta > 2\|\delta g\|_\infty$ sharp; directed pairwise form tightest (T2.2) |
| 5 | Router flip statistics | **EXACT (Gaussian), flagged model** | $Q(\Delta/(\sqrt2\sigma))$; boundary $\tfrac12 - \Delta/(2\sigma\sqrt\pi)$; correlation $\rho$ suppresses flips |
| 6 | Router jump vs smooth bound | **EXACT** | jump $= p_{(k)}\|f_{\mathrm{in}}-f_{\mathrm{out}}\|$ at crossing (T2.4); in-chamber $\tfrac{k}{2}F\|\delta g\|_\infty + \bar L\|\delta h\|$ (T2.5); softmax Jacobian $\tfrac12$ sharp |
| 7 | Trajectory survival & percolation window | **EXACT identity; finite-size crossover** | $\prod(1-p_t)$ (T3.1); $p_c \asymp 1/L$; $p \le 1.96\times10^{-5}$ for 99% at $L=512$; absorbing-model caveat stated |
| 8 | Logit-margin certificate | **EXACT** | order-stat 1-Lipschitz (L3.3, *not* literally Weyl); pairwise $\rho$ sharp; head-only $O(1)$ valid **only** if $\delta h = 0$ |
| 9 | $\Phi_{16}$ bounds & 16× inflation | **EXACT** | $1\le\Phi\le4$, equality iff 1-sparse / flat-magnitude (T4.1); MSE bound $\Phi^2/36$ (T4.3); dead-zone witness W4 |
| 10 | FWHT flattens everything | **FALSE** | spike↔flat duality (T4.4); no universal flattener (T4.6); randomized $\mathbb{E}\Phi \le \sqrt{2\ln16}\approx2.36$ (T4.7) |
| 11 | Mean-centering always helps | **FALSE** | strict gain iff $4|\bar x| > \|Hx_c\|_\infty$ + rescue window + precise DC (T4.9); DC re-spike $\Phi\to4$ (T4.8); witness W5: $\tfrac{1}{32}\to0$ |
| 12 | Worst-case radius ≈ typical radius | **FALSE** | gap $\|h\|_1/\|h\|_2$ up to $\sqrt d \approx 45.25$; vacuity 9.5%→98.9% (C5.2); RTN coherent counterexample exact |
| 13 | Output margin certifies fidelity | **FALSE (impossibility)** | W6 false-safe with margin 2 and $\rho=0$; indistinguishability theorem T5.3 ⇒ mid-network guards necessary |
| 14 | Softmax removes / always softens the cliff | **FALSE both ways** | jump always exists; amplitude $p_b\|\Delta f\|$; post/pre ratio $Z_{\mathrm{all}}/(C+e^b)\ge1$ (T5.5) |

**Unification thesis (precise form).** Vectors #4 and #5 share an *exact* geometry: both are backward-perturbation problems around discriminant hypersurfaces ($\det = 0$, $g_i = g_j$, $z_i = z_j$), with exact tube radii ($\lambda_{\min}$, $\Delta/2$, $\Delta/2$) and sharp ejection certificates. They do **not** share perturbation statistics (deterministic aligned roundoff vs mixed stochastic/coherent quantization noise), locality (single operator vs layered composition with upstream blindspots), or failure amplitudes (hard sign flip vs $p_b$-modulated jump). A sound `TubeGuard` is therefore a *per-locus, per-noise-model* certificate stack — Cholesky floor $a_c$, router-margin guards, calibrated head margins, and $\Phi$-aware block transforms — not a single macroscopic radius. Every constant above is exact or explicitly flagged; every witness is rational or closed-form.

*— Asia seat, Qwen. End of monograph.*
