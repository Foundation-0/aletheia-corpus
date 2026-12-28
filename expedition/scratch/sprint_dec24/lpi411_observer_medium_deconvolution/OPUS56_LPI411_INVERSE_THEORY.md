# Point-Observer Medium Deconvolution and Channel-Noise Inversion

**LPI-411, Track A: exact inverse theory, classification theorem, and why-peel**

An observer at one place records

$$y = H(x) + \eta ,$$

where $x$ is the remote source, $H$ is the medium plus instrument, and $\eta$ is noise. This document states what can be recovered about $x$, by which mechanism, at what cost, and what cannot be recovered at all.

**Verification.** Tags such as `[M3.2]` refer to checks in `verify_inverse_theory.py`, which uses only integers and `fractions.Fraction`. A check marked NEG is a negative control: it certifies that a stronger version of a claim is false. Digests are in §5. Proofs in the text are general; the script checks exact instances and, for M4.1 and M4.2, symbolic exponents.

**Novelty.** Every theorem here is classical or a short exercise on classical results (level `N0`). The contribution is the assembly, the sharp conditions, and the counterexamples.

---

## 0. Summary and corrections to the brief

**Main result.** For $y=Hx+\eta$ with $\eta\sim N(0,\Sigma)$ and $x$ otherwise unrestricted, every linear quantity $c^{\mathsf T}x$ falls into exactly one of three classes (Theorem C, §2):

| Class | Condition | Worst-case mean-square error |
|---|---|---|
| Exact | $c\in H^{\mathsf T}(\ker\Sigma)$ | $0$ from a single record |
| Finite | $c\in\operatorname{ran}H^{\mathsf T}$, not exact | $v(c)>0$; becomes $v(c)/n$ after $n$ independent records |
| Lost | $c\notin\operatorname{ran}H^{\mathsf T}$ | $\infty$, for every estimator and every $n$ |

All eight mechanisms work by moving a quantity up this table. They do so by adding rows to $H$, by exposing a kernel in $\Sigma$, by restricting the set $x$ lives in, or by asking for a smaller quantity.

**Ten statements in the brief are too strong as worded.** The corrected forms are used below.

| # | Brief | Correction | Evidence |
|---|---|---|---|
| 1 | Wiener strictly beats raw $y$ and $H^{-1}y$ | Strict against $H^{-1}y$ iff $\Sigma_\eta\ne0$. Strict against raw $y$ iff $\Sigma_\eta\ne(I-H)\Sigma_xH^*$ | `[M1.4]` `[M1.5]` |
| 2 | $u^{\mathsf T}v$ is strictly suboptimal whenever $\Sigma_\eta\ne\sigma^2I$ | False if the template is an eigenvector of $\Sigma_\eta$. True statement: $\Sigma_\eta\neq\sigma^2I$ iff *some* template gains, and then almost every template does | `[M3.2]` `[M3.3]` |
| 3 | Closure quantities cancel all medium gains | They cancel all *per-station* nonzero gains. Baseline-dependent errors and thermal noise survive | `[M4.7]` |
| 4 | Diminishing returns begin when $\Delta P_t$ falls below the noise floor | For a static target, returns diminish strictly from the first look. For a moving target $P_t$ can rise. "Below the noise floor" is the threshold $s<(1+\sqrt5)/2$, which has no optimality meaning | `[M5.2]` `[M5.7]` `[M5.8]` |
| 5 | Blaschke factors are *the* obstruction to phase recovery | Singular inner factors, including pure delay in continuous time, are a second obstruction | `[M6.6]`, §1 M6 |
| 6 | Varying geometry makes the stack invertible | Only if $\bigcap_i\ker H_i=\{0\}$. In the continuum no finite set of views suffices | `[M7.1]` `[M7.6]` |
| 7 | Colored noise is "recoverable" | Noise is removed exactly only on $\ker\Sigma$. Otherwise structure lowers the error without making it zero | `[C.1]` `[C.2]` |
| 8 | White noise is fundamentally irreversible | Per record, yes. Independent repeats reduce it as $1/n$. What is bounded is the rate, $I(X;Y)\le C$ | `[C.11]` |
| 9 | A point observer reconstructs the universe to parts per billion | True of phase, time and frequency *ratios*. Untrue of most remote quantities | §3.2 |
| 10 | The pinhole trade-off is in *Kitāb al-Manāẓir*; al-Bīrūnī cancelled zero-point bias with paired opposite azimuths | The quantitative pinhole condition is in the separate treatise *On the Shape of the Eclipse*. I found no source for the second claim; the documented equal-altitude method is the nearest match | §1 M8 |

**Notation.** $A^*$ is the conjugate transpose. $A\succeq B$ means $A-B$ is positive semidefinite. $\kappa$ is the ratio of extreme eigenvalues. Signal and noise are uncorrelated and zero-mean unless stated otherwise.

---

## 1. The eight mechanisms as bare operators

| | Operator applied | Information the raw reading does not use | What it cannot do |
|---|---|---|---|
| M1 | $\Sigma_xH^*(H\Sigma_xH^*+\Sigma_\eta)^{-1}$ | second moments of signal and noise | restore modes with $H=0$ |
| M2 | estimate $H$ from $y_p=Hp+\eta_p$, then equalize | a source whose value is known | correct a path the beacon did not sample |
| M3 | $\Sigma_\eta^{-1}s$ | noise correlations | help an eigenvector template |
| M4 | invariants of a group acting on the data | errors have fewer dimensions than data | recover what the group also moves |
| M5 | Riccati recursion, innovations | the law of motion | beat the process-noise floor |
| M6 | Hilbert transform, outer factor | $h(t)=0$ for $t<0$ | see all-pass factors |
| M7 | stacking; $\ell_1$ minimization | several kernels; sparsity | remove a common kernel |
| M8 | half-differences, reversal, equal altitudes | symmetry of the instrument | remove errors with the wrong parity |

### M1. Regularized deconvolution

**Theorem 1.1 (excess risk).** Let $S=H\Sigma_xH^*+\Sigma_\eta$ be invertible and $W=\Sigma_xH^*S^{-1}$. For every matrix $G$,

$$E\|Gy-x\|^2=\operatorname{tr}(\Sigma_x-WH\Sigma_x)+\operatorname{tr}\big((G-W)\,S\,(G-W)^*\big).$$

*Proof.* The left side is $\operatorname{tr}(GSG^*-GH\Sigma_x-\Sigma_xH^*G^*+\Sigma_x)$. Substitute $\Sigma_xH^*=WS$ and complete the square. $\square$ `[M1.2]`

Consequences:

- $W$ is the unique best linear estimator. For jointly Gaussian $(x,\eta)$ it is the conditional mean, so it is best among all estimators.
- The minimum error covariance is $\Sigma_x-WH\Sigma_x=(\Sigma_x^{-1}+H^*\Sigma_\eta^{-1}H)^{-1}$ when the inverses exist. `[M1.3]`
- *Against the naive inverse* (square invertible $H$): $W=H^{-1}$ iff $\Sigma_\eta=0$. So Wiener is strictly better exactly when noise is present. `[M1.5]`
- *Against raw data* (square $H$): $W=I$ iff $\Sigma_\eta=(I-H)\Sigma_xH^*$. This can happen: with $H=\tfrac12$, $\sigma_x^2=1$, $\sigma_\eta^2=\tfrac14$, the raw reading is already optimal, with error $\tfrac12$. `[M1.4]`

**Exact example.** $H=\begin{pmatrix}1&1\\1&1+\epsilon\end{pmatrix}$, $\Sigma_x=I$, $\Sigma_\eta=\tfrac1{100}I$. `[M1.1]`

| $\epsilon$ | Wiener | Raw $y$ | Naive $H^{-1}y$ |
|---|---|---|---|
| $1/10$ | $47/58$ | $203/100$ | $421/100$ |
| $1/100$ | $1$ | $20201/10000$ | $40201/100$ |
| $1/1000$ | $446889/445789$ | $2020001/1000000$ | $4002001/100$ |

The naive error is $\tfrac{1}{100}\,(3+(1+\epsilon)^2)/\epsilon^2$ and diverges. The Wiener error tends to $1+\tfrac1{401}$. The $1$ is the prior variance of the direction that $H$ destroys as $\epsilon\to0$; the filter does not recover it, it declines to amplify noise there.

**Spectral form and breakdown.** For stationary signals and convolution,

$$W(\omega)=\frac{\overline{H}S_x}{|H|^2S_x+S_\eta},\qquad \text{error density}=\frac{S_xS_\eta}{|H|^2S_x+S_\eta}.$$

As $|H(\omega)|\to0$ the Wiener error tends to $S_x$, meaning nothing was learned, while the naive error $S_\eta/|H|^2$ is unbounded. Observation cuts a mode's prior variance by more than half iff $|H|^2S_x>S_\eta$. That inequality is a practical definition of the usable bandwidth. `[M1.6]`

**Theorem 1.2 (bias against variance).** For fixed $x$, white noise of variance $\sigma^2$, and singular values $s_i>0$, the Tikhonov estimator $(H^*H+\alpha I)^{-1}H^*y$ has

$$\mathrm{MSE}(\alpha)=\sum_i\frac{\overbrace{\alpha^2x_i^2}^{\text{bias}^2}+\overbrace{\sigma^2s_i^2}^{\text{variance}}}{(s_i^2+\alpha)^2},\qquad \mathrm{MSE}'(0)=-2\sigma^2\sum_is_i^{-4}<0 .$$

So some regularization always beats none. Each mode is best at $\alpha=\sigma^2/x_i^2$. It beats $\alpha=0$ exactly for $0<\alpha<2\sigma^2s_i^2/(x_i^2s_i^2-\sigma^2)$ if $x_i^2s_i^2>\sigma^2$, and for every $\alpha>0$ otherwise. `[M1.7]` The best $\alpha$ depends on the unknown $x$, so in practice it comes from a prior or from the data.

**Richardson-Lucy.** For Poisson counts $y_i\sim\mathrm{Poisson}((Hx)_i)$,

$$x_j\leftarrow\frac{x_j}{\sum_iH_{ij}}\sum_iH_{ij}\frac{y_i}{(Hx)_i}$$

is the EM iteration. By Jensen's inequality the likelihood never decreases. Positivity is preserved, and total flux equals $\sum_iy_i$ after one step when the columns of $H$ sum to one. `[M1.8]` It has no built-in noise control, so stopping early acts as the regularizer.

**Blind deconvolution.** If $H$ is also unknown, $y=h*x$ is a polynomial factorization. In one dimension the factors can be regrouped: $(1+2z)(1+3z)(1+5z)$ splits into a degree-2 blur and a degree-1 source in three ways. `[M1.9]` In two or more dimensions generic polynomials are irreducible, so the split is generically unique up to scale and shift, and up to exchanging the roles of $h$ and $x$. Uniqueness does not imply stability.

**Nonlinear $H$.** Locally, replace $H$ by its Jacobian $J$. If $J$ is injective, unbiased estimators satisfy $\operatorname{Cov}\succeq(J^{\mathsf T}\Sigma_\eta^{-1}J)^{-1}$. Global uniqueness is a separate question.

### M2. Beacons and phase conjugation

**Theorem 2.1 (pilots).** Send known columns $P\in\mathbb C^{n\times T}$ and record $Y=HP+N$, where $H$ is $m\times n$ and $N$ has independent entries of variance $\nu$.

1. $H$ is identifiable iff $\operatorname{rank}P=n$. If not, $H$ and $H+A(I-\Pi_P)$ give the same data for every $A$, where $\Pi_P$ projects onto $\operatorname{ran}P$. One beacon in one state fixes $H$ on one direction only. `[M2.1]` `[M2.2]`
2. Least squares $\hat H=YP^*(PP^*)^{-1}$ has $E\|\hat H-H\|_F^2=\nu m\operatorname{tr}(PP^*)^{-1}\ge\nu mn^2/\mathcal E$, with $\mathcal E=\operatorname{tr}PP^*$ the pilot energy. Equality holds iff the pilots are orthogonal with equal energy. `[M2.3]`

*Proof of 2.* With eigenvalues $\mu_i>0$ of $PP^*$, Cauchy-Schwarz gives $\sum\mu_i^{-1}\sum\mu_i\ge n^2$, with equality iff all $\mu_i$ are equal. $\square$

**Theorem 2.2 (anisoplanatic limit).** Let the target path have aberration $\varphi_t$ and the beacon path $\varphi_b$. Both have variance $s^2$ and their correlation is $\rho$. The beacon measurement adds noise of variance $\nu$. The residual variance is

$$\underbrace{2s^2(1-\rho)+\nu}_{\text{apply full correction}},\qquad \underbrace{s^2\Big(1-\frac{\rho^2s^2}{s^2+\nu}\Big)}_{\text{apply optimally scaled correction}} .$$

*Full correction helps iff $\rho>\tfrac12+\nu/(2s^2)$. Below that it makes the image worse than no correction.* The scaled version never hurts, and it becomes useless as $\rho\to0$. `[M2.4]`

*Proof.* Expand $E(\varphi_t-c(\varphi_b+n))^2=s^2-2c\rho s^2+c^2(s^2+\nu)$ at $c=1$ and at its minimum $c=\rho s^2/(s^2+\nu)$. $\square$

For Kolmogorov turbulence the uncorrected difference at angle $\theta$ is a structure function, $\sigma^2(\theta)=(\theta/\theta_0)^{5/3}$, with

$$\theta_0=\Big[2.914\,k^2(\sec\zeta)^{8/3}\int C_n^2(h)\,h^{5/3}\,dh\Big]^{-3/5},$$

and in time $\sigma^2(\tau)=(\tau/\tau_0)^{5/3}$. (Standard results, not verified here. Pure Kolmogorov statistics have infinite $s^2$, so Theorem 2.2 needs a finite outer scale.) High layers dominate $\theta_0$ through the $h^{5/3}$ weight. A laser beacon has two further gaps: it samples a cone and not a cylinder, and its upward path hides overall tilt.

**Phase conjugation is a matched filter, not an inverse.** Re-emitting the conjugated field through a reciprocal medium applies $H^*H$.

- $H^*H=cI$ iff $H$ is a multiple of an isometry. A lossless medium with full capture is inverted exactly. `[M2.5]`
- Otherwise the result is a focus with sidelobes. `[M2.6]`
- Among unit-norm transmissions into a row channel $h$, $w=h^*/\|h\|$ maximizes received power, with gain $\|h\|^2$ (Cauchy-Schwarz).

**Where to correct.** Post-equalization by $H^{-1}$ gives noise covariance $H^{-1}\Sigma_\eta H^{-*}$. Pre-compensation leaves the noise alone and costs transmit power $\operatorname{tr}(H^{-1}\Sigma_xH^{-*})$. Neither helps at a zero of $H$.

**Sensor kernel.** A wavefront sensor measures slopes, which are differences of phase. Differences along grid edges miss only the constant (piston). The common Fried layout averages corner differences and also misses the checkerboard "waffle" mode: rank 14 of 16 on a $4\times4$ grid. `[M2.7]`

### M3. Whitening and the matched filter

**Theorem 3.1 (optimal detection).** Test $y=\eta$ against $y=s+\eta$ with $\eta\sim N(0,\Sigma)$, $\Sigma\succ0$. The most powerful test at every false-alarm rate thresholds $s^{\mathsf T}\Sigma^{-1}y$, and

$$P_D=Q\big(Q^{-1}(P_F)-d\big),\qquad d^2=s^{\mathsf T}\Sigma^{-1}s .$$

For any linear statistic $u^{\mathsf T}y$, $\ \mathrm{SNR}(u)=(u^{\mathsf T}s)^2/(u^{\mathsf T}\Sigma u)\le d^2$, with equality iff $u\propto\Sigma^{-1}s$.

*Proof.* The log-likelihood ratio is $s^{\mathsf T}\Sigma^{-1}y-\tfrac12d^2$; apply the Neyman-Pearson lemma. For the bound, write $u^{\mathsf T}s=(\Sigma^{1/2}u)^{\mathsf T}(\Sigma^{-1/2}s)$ and use Cauchy-Schwarz. $\square$ `[M3.3]`

**Theorem 3.2 (exact gain over the Euclidean filter).** With $u=s$,

$$G(s,\Sigma)=\frac{(s^{\mathsf T}\Sigma^{-1}s)(s^{\mathsf T}\Sigma s)}{(s^{\mathsf T}s)^2},\qquad 1\le G\le\frac{(\kappa+1)^2}{4\kappa}.$$

- $G=1$ iff $s$ is an eigenvector of $\Sigma$. `[M3.2]` `[M3.3]`
- The upper bound is attained at $s=e_{\min}+e_{\max}$ (unit eigenvectors). `[M3.4]`
- Hence $\Sigma=\sigma^2I$ iff no template gains. If $\Sigma\ne\sigma^2I$, the templates with no gain form a finite union of proper subspaces, which has measure zero.
- The maximal gain is at least $\kappa/4$, so it is unbounded.

*Proof.* The lower bound is Cauchy-Schwarz for $\Sigma^{1/2}s$ and $\Sigma^{-1/2}s$; equality forces $\Sigma s\propto s$. For the upper bound let $m\le\lambda\le M$ be the eigenvalues, weighted by $p_i=s_i^2/\|s\|^2$. From $(\lambda-m)(M-\lambda)\ge0$ we get $mM\lambda^{-1}+\lambda\le m+M$. Average, then apply AM-GM: $E[\lambda]\,E[\lambda^{-1}]\le(m+M)^2/(4mM)$. $\square$

Exact values for $\Sigma=\operatorname{diag}(1,\kappa)$, $s=(1,1)$ `[M3.1]`:

| $\kappa$ | 1 | 2 | 4 | 10 | 100 | $10^4$ | $10^8$ |
|---|---|---|---|---|---|---|---|
| $G$ | $1$ | $\frac98$ | $\frac{25}{16}$ | $\frac{121}{40}$ | $\frac{10201}{400}$ | $\frac{100020001}{40000}$ | $\frac{10000000200000001}{400000000}$ |

**Signal and noise separation (generalized Karhunen-Loève).** Choose $V$ with $V^{\mathsf T}\Sigma_\eta V=I$ and $V^{\mathsf T}\Sigma_xV=\operatorname{diag}(\lambda_i)$. In these coordinates the Wiener gain is $\lambda_i/(1+\lambda_i)$ `[M3.7]`, and for Gaussian signals $I(x;y)=\tfrac12\sum\log(1+\lambda_i)$. The $\lambda_i$ are the only coordinate-free measure of what is signal and what is noise. A large-variance direction is not noise unless its $\lambda_i$ is small, which is why projecting out leading principal components can delete signal.

**Failure modes.**

- *Signal in the noise estimate.* If $\Sigma$ is replaced by $\Sigma+a\,ss^{\mathsf T}$, the exact-template filter is only rescaled, by $1/(1+a\,d^2)$, so nothing is lost. `[M3.5]` If the template is slightly wrong, the same contamination makes the filter cancel the true signal. In the example, SNR falls from an optimum of $45/23$ to $1369/315322782$. `[M3.6]`
- *Estimated covariance.* With $N$ complex Gaussian training vectors in dimension $n$, the expected fraction of optimal SNR retained is $(N+2-n)/(N+1)$ (Reed-Mallett-Brennan; standard, not verified here). About $2n$ samples are needed to lose no more than half.
- *Non-Gaussian transients.* The linear statistic is then no longer the likelihood ratio.

### M4. Invariant cancellation

**Bare form.** A group $\mathcal G$ of unknown instrument states acts on the data. A function constant on orbits is unaffected by the state, whatever it is. It also carries no information about anything the group can imitate.

**Theorem 4.1 (closure quantities).** Let $V'_{ij}=g_i\overline{g_j}V_{ij}$ with arbitrary $g_i=a_ie^{i\theta_i}\ne0$, and $V_{ji}=\overline{V_{ij}}\ne0$. Then

$$V'_{ij}V'_{jk}V'_{ki}=|g_ig_jg_k|^2\,V_{ij}V_{jk}V_{ki},\qquad \frac{|V'_{ij}||V'_{kl}|}{|V'_{ik}||V'_{jl}|}=\frac{|V_{ij}||V_{kl}|}{|V_{ik}||V_{jl}|}.$$

So the closure phase $\phi_{ij}+\phi_{jk}+\phi_{ki}$ and the closure amplitude are exactly independent of every $g$.

*Proof.* Each station in the triangle contributes $g$ once and $\bar g$ once, a positive factor. In the amplitude ratio each $a$ appears once above and once below. $\square$ This is an identity of monomials, checked symbolically by exponents `[M4.1]` `[M4.2]` and with zero residual on 600 triangles and 300 quadrangles under random Gaussian-rational gains `[M4.3]` `[M4.4]`.

**Cohomological form.** Station phases are a 0-cochain $\theta$ on the complete graph. They perturb baseline phases by the coboundary $(\delta\theta)_{ij}=\theta_i-\theta_j$. Closure phase is the next coboundary, and $\delta\delta=0$.

**Theorem 4.2 (nothing else is invariant).** For $N\ge4$ stations and nonzero $V,V'$, all closure phases and amplitudes agree **iff** $V'=g\cdot V$ for some station gains $g$, unique up to one global phase.

*Proof.* Let $r_{ij}=\log|V'_{ij}/V_{ij}|$. Equal closure amplitudes give $r_{ik}+r_{jl}=r_{il}+r_{jk}$. Hence $\alpha_i=\tfrac12(r_{ij}+r_{ik}-r_{jk})$ does not depend on $j,k$, and $\alpha_i+\alpha_j=r_{ij}$. For phases, equal closure means $\beta=\arg(V'/V)$ satisfies $\beta_{ij}+\beta_{jk}+\beta_{ki}=0$, so $\theta_i=\beta_{i1}$ gives $\beta_{ij}=\theta_i-\theta_j$. This is $H^1=0$ for the full simplex. $\square$ `[M4.5]`

**Counting.** There are $\binom{N-1}{2}$ independent closure phases and $N(N-3)/2$ independent closure amplitudes. `[M4.6]` Of $N(N-1)$ real data, $2N-1$ go to gains and the rest are clean. The clean fraction tends to 1 as $N$ grows.

**What is lost or left.**

- Absolute position is lost: moving the source multiplies $V_{ij}$ by $e^{i(u_i-u_j)\cdot\xi}$, which is itself a coboundary. Overall flux scale is lost too.
- Baseline-dependent errors are not coboundaries and pass straight through. `[M4.7]`
- Thermal noise is not reduced. A closure phase carries the summed noise of three baselines.

**Dark and flat frames.** With pixel response $y=qx+d$, dark $D=d$ and flat $F=qc+d$ (known uniform illumination $c$),

$$\frac{y-D}{F-D}=\frac{x}{c}$$

for every gain $q\ne0$ and offset $d$. `[M4.8]` The left side is the simple ratio, which is invariant under the affine group acting on each pixel. With $r=x/c$ and independent noise, the variance is to first order $[\sigma_y^2+r^2\sigma_F^2+(1-r)^2\sigma_D^2]/(F-D)^2$. A stale dark frame leaves a residual whenever $x\ne c$. `[M4.9]` An uneven flat is indistinguishable from structure in the source.

**Lock-in and difference schemes.** Weights with vanishing moments cancel polynomial drift. $(+,-)$ cancels a constant, $(+,-,-,+)$ a linear drift, and the eight-term Thue-Morse pattern a quadratic drift; each stops there. `[M4.10]` A balanced Wheatstone bridge, $R_1R_4=R_2R_3$, reads zero for any supply voltage. `[M4.11]`

**Two-frequency combination.** For a dispersive delay $\tau+k/f^2$, $\ (f_1^2\tau_1-f_2^2\tau_2)/(f_1^2-f_2^2)=\tau$ for every $k$. `[M4.13]`

**Price.** Subtracting a reference with noise correlation $r$ to the signal channel leaves variance $2(1-r)\sigma^2$. It pays iff $r>\tfrac12$. `[M4.12]` This is the threshold of Theorem 2.2 again. A reference is useful only when it shares more than half of the disturbance.

### M5. State-space filtering

Model: $x_t=Fx_{t-1}+w_t$, $y_t=Cx_t+v_t$, with covariances $Q,R$.

$$P_t^-=FP_{t-1}F^{\mathsf T}+Q,\quad S_t=CP_t^-C^{\mathsf T}+R,\quad K_t=P_t^-C^{\mathsf T}S_t^{-1},\quad P_t=P_t^--K_tS_tK_t^{\mathsf T}.$$

This is Theorem 1.1 applied recursively, so $K_t$ minimizes the posterior covariance in the Loewner order over all gains. `[M5.6]` The covariances do not depend on the data, so any stopping rule based on them can be computed in advance. The data enter through the innovations $\nu_t=y_t-CF\hat x_{t-1}$. If the model is right these are white with $\nu^{\mathsf T}S^{-1}\nu\sim\chi^2_m$, which is a test of the model and not of precision.

**Steady state.** For $F=C=1$, $P^-_\infty=\tfrac12\big(Q+\sqrt{Q^2+4QR}\big)$.

- $Q=1,R=2$ gives the rational point $P^-=2$, $K=\tfrac12$, $P=1$. The quantity $(P^--2)/(P^-+1)$ shrinks by exactly $\tfrac14$ per step. `[M5.1]`
- For constant-velocity motion with $Q=\begin{pmatrix}1/4&1/2\\1/2&1\end{pmatrix}$, $R=1$: $P^-=\begin{pmatrix}3&2\\2&2\end{pmatrix}$ and $K=(\tfrac34,\tfrac12)^{\mathsf T}$. `[M5.3]`–`[M5.5]`
- Convergence for general $P_0$ holds if $(F,C)$ is detectable and $(F,Q^{1/2})$ is stabilizable.
- The covariance need not fall. Starting from $P=0$ it rises monotonically to the same limit. `[M5.2]`

**Theorem 5.1 (value of one measurement).** For a scalar observation let $s_t=CP_t^-C^{\mathsf T}/R$ be the innovation SNR. The variance removed along $C$ and the information gained are

$$\Delta_t=R\,\frac{s_t^2}{1+s_t},\qquad \tfrac12\log(1+s_t).$$

Both increase with $s_t$. `[M5.7]`

**Theorem 5.2 (static target: strictly diminishing returns and optimal stopping).** Let $F=I$, $Q=0$, $J=C^{\mathsf T}R^{-1}C$. Then $P_t=(P_0^{-1}+tJ)^{-1}$ and

$$P_{t+1}-P_{t+2}\preceq P_t-P_{t+1}\quad\text{for all }t\ge0,$$

strictly if $J\succ0$. In the scalar case $P_t-P_{t+1}=P_0^2R/[(R+tP_0)(R+(t+1)P_0)]$. If each measurement costs $c$, the total $\operatorname{tr}P_n+cn$ is minimized by stopping at the first $n$ for which the next reduction is at most $c$.

*Proof.* $\frac{d^2}{dt^2}(A+tJ)^{-1}=2XJXJX\succeq0$ with $X=(A+tJ)^{-1}$, so second differences are positive semidefinite. A decreasing reduction makes the total cost convex in $n$, so the first non-profitable step is the optimum. $\square$ `[M5.8]` `[M5.9]`

**On the noise-floor rule.** $\Delta_t<R$ iff $s_t^2<1+s_t$, i.e. $s_t<(1+\sqrt5)/2$. `[M5.7]` Nothing changes at that point: returns were diminishing before it and continue after it. The defensible rule compares the marginal gain with a stated cost. For a moving target in steady state ($F=C=1$) each measurement removes exactly $Q$ forever. Those measurements maintain precision and do not improve it, and stopping lets the error grow again.

**Smoothing (Rauch-Tung-Striebel).** With $G_t=P_tF^{\mathsf T}(P_{t+1}^-)^{-1}$,

$$\hat x_{t|T}=\hat x_t+G_t(\hat x_{t+1|T}-F\hat x_t),\qquad P_{t|T}=P_t+G_t(P_{t+1|T}-P_{t+1}^-)G_t^{\mathsf T}.$$

This equals the batch Gaussian posterior given all the data. `[M5.10]`

### M6. Causality and dispersion

**Theorem 6.1 (causality couples the two parts).** Let $h\in\ell^1$ be real with $h_n=0$ for $n<0$. Then $\operatorname{Re}H$ determines $h$, and hence $\operatorname{Im}H$.

*Proof.* $\operatorname{Re}H$ is the transform of the even part $e_n=\tfrac12(h_n+h_{-n})$. By causality $h_0=e_0$ and $h_n=2e_n$ for $n>0$. $\square$ `[M6.1]` Without causality the same $\operatorname{Re}H$ allows many $\operatorname{Im}H$. `[M6.2]`

The continuous version (Titchmarsh) for square-integrable $\chi(\omega)=\int_0^\infty\chi(t)e^{i\omega t}dt$ is

$$\operatorname{Re}\chi(\omega)=\frac1\pi\,\mathrm{PV}\!\!\int\frac{\operatorname{Im}\chi(\omega')}{\omega'-\omega}d\omega',\qquad \operatorname{Im}\chi(\omega)=-\frac1\pi\,\mathrm{PV}\!\!\int\frac{\operatorname{Re}\chi(\omega')}{\omega'-\omega}d\omega'.$$

A response that does not decay needs subtractions, and a conductor needs its pole at $\omega=0$ treated separately.

**Phase from amplitude.** This is a stronger demand, because it uses only $|H|$. For $H$ in the Hardy space $H^2$ of the disk, $H\not\equiv0$, there is a factorization

$$H=\underbrace{B}_{\text{Blaschke: zeros}}\cdot\underbrace{S_\mu}_{\text{singular inner}}\cdot\underbrace{O}_{\text{outer}},\qquad O(z)=\exp\Big(\frac1{2\pi}\int\frac{e^{i\theta}+z}{e^{i\theta}-z}\log|H(e^{i\theta})|\,d\theta\Big)$$

up to a constant phase. Both inner factors have modulus 1 on the boundary. So **amplitude determines phase iff $B\,S_\mu$ is constant**, i.e. iff $H$ is outer ("minimum phase"). A causal $H$ with a given amplitude exists only if $\int|\log|H||\,d\theta<\infty$ (Szegő). On the real line the condition is $\int|\log|H||/(1+\omega^2)\,d\omega<\infty$ (Paley-Wiener), so a causal filter cannot vanish on a band.

**Size of the obstruction.**

- For a polynomial with $m$ distinct real zeros off the unit circle, none a reciprocal of another, each can be reflected independently, giving $2^m$ real causal filters with one amplitude. Verified for $m=3$: eight distinct filters, one autocorrelation. `[M6.3]`
- Pure delay is also invisible in $|H|$. `[M6.6]` In discrete time it is the Blaschke factor $z$. In continuous time $e^{i\omega T}$ has no zeros and is singular inner.

**Recovery.** Cepstral coefficients of $\log|H|^2$, folded onto $n>0$, exponentiate to the minimum-phase factor, whichever of the eight filters produced the data. `[M6.5]`

**Energy delay.** Among filters with equal amplitude the minimum-phase one delivers energy earliest. *Proof for one real zero.* Compare $p=(1-az)g$ and $p'=(z-a)g$ with $|a|<1$. Then $\sum_{n\le k}(p_n^2-p_n'^2)=(1-a^2)\sum_{n\le k}(g_n^2-g_{n-1}^2)=(1-a^2)g_k^2\ge0$. Repeat for each zero. $\square$ `[M6.4]`

**Failure.** The relations need the whole frequency axis. Extending from a finite band is analytic continuation, which is unique but unstable. Near a zero of $|H|$, $\log|H|$ amplifies relative noise without bound.

### M7. Many views and sparsity

**Theorem 7.1.** For stacked views, $\ker[H_1;\dots;H_m]=\bigcap_i\ker H_i$. With independent noise the information matrices add: $J=\sum_iH_i^{\mathsf T}\Sigma_i^{-1}H_i$. A new view helps with a lost direction iff that direction is outside its own kernel. Repeating a view never does. `[M7.1]`

**Tomography.** The projection of $f$ at angle $\theta$ has transform $\widehat{P_\theta f}(\sigma)=\hat f(\sigma\theta)$, so each view fills one line through the origin of Fourier space. All angles determine $f$. Inversion multiplies by $|\sigma|$, which amplifies high-frequency noise.

**Theorem 7.2 (finitely many views never suffice in the continuum).** For any ray directions $d_1,\dots,d_m$ there is a nonzero $f\in C_c^\infty$ whose projections along all of them vanish.

*Proof.* Take $\psi\in C_c^\infty$, $\psi\ne0$, and $f=\prod_j(d_j\cdot\nabla)\psi$. Integrating along $d_j$ integrates an exact derivative, giving 0. And $\hat f=\prod_j(i\xi\cdot d_j)\hat\psi\not\equiv0$. $\square$

The discrete analogue replaces derivatives by differences. `[M7.6]` On an $n\times n$ grid, integer directions $(p_j,q_j)$ determine every image iff $\sum|p_j|\ge n$ or $\sum|q_j|\ge n$ (Katz), confirmed by exact rank on 30 view sets. `[M7.7]` So finite-view tomography always relies on resolution limits or a prior.

**Theorem 7.3 (sparse recovery).** Let $\Sigma_k$ be the vectors with at most $k$ nonzeros.

1. Every $x\in\Sigma_k$ is determined by $Hx$ iff $\ker H\cap\Sigma_{2k}=\{0\}$, i.e. iff every $2k$ columns are independent. This needs $m\ge2k$.
2. $\ell_1$ minimization recovers every $x\in\Sigma_k$ iff $\|z_S\|_1<\|z_{S^c}\|_1$ for all $z\in\ker H\setminus\{0\}$ and $|S|\le k$ (nullspace property).

*Proof of 1.* Differences of $k$-sparse vectors are exactly the $2k$-sparse vectors. *Proof of 2.* ($\Rightarrow$) $z_S$ and $-z_{S^c}$ have the same data, and $z_S$ must be the strict minimizer. ($\Leftarrow$) If $x$ is supported on $S$, $Hx'=Hx$ and $z=x-x'\ne0$, then $\|x\|_1\le\|z_S\|_1+\|x'_S\|_1<\|z_{S^c}\|_1+\|x'_S\|_1=\|x'\|_1$. $\square$

- *Sharp count.* A $4\times8$ Vandermonde matrix has all 70 maximal minors nonzero, so every 2-sparse signal is unique. `[M7.2]` With 3 rows, $(-1,3,0,0,\dots)$ and $(0,0,3,-1,0,\dots)$ give the same data. `[M7.3]`
- *Condition 2 is strictly stronger.* If $\ker H=\operatorname{span}(3,1,1)$, 1-sparse signals are unique, yet for $x=(3,0,0)$ the $\ell_1$ minimizer is $(0,-1,-1)$, of norm $2<3$. `[M7.5]` If $\ker H=\operatorname{span}(1,-1,1,1,-1)$, $\ell_1$ recovers all 2-sparse signals. `[M7.4]`
- *Restricted isometry.* $\delta_{2k}<1/\sqrt2$ suffices for condition 2 (Cai-Zhang), and random matrices achieve it with $m\gtrsim k\log(n/k)$ (standard, not verified here). Verifying it for a given matrix is computationally hard in general.

### M8. Historical precursors, on their own terms

The instruments and quantities below are the authors' own. The algebra of parity and bias is modern commentary and is not attributed to them.

**Ibn al-Haytham: aperture and image.**

*Sources.* Sabra's *Dictionary of Scientific Biography* article places the quantitative condition in the separate treatise *On the Shape of the Eclipse* (*Maqāla fī ṣūrat al-kusūf*), not in *Kitāb al-Manāẓir*. Book I of the *Optics* has the candles-and-aperture experiment, whose purpose is to show that lights crossing at an opening do not mix.

*Question asked.* Why does a small round hole cast a crescent for the partly eclipsed sun but a circle for the crescent moon?

*Condition.* Sabra reports that it compares $m_a/m_s$ with $d_a/d_s$: aperture diameter to object diameter, against screen-to-aperture distance to screen-to-object distance. (The formula is an image on the page I read, so I could not read the inequality sign.) In the quoted translation, the crescent appears only while the aperture is narrow, and a wide circular aperture always gives a circular patch.

*Modern check.* With aperture $a$, object size $s$ at distance $L$, and screen at $f$, the blur is $a(L+f)/L$ and the image size $sf/L$. They are equal exactly when $a/s=f/(L+f)$, which is his ratio. `[M8.4]` The opposite limit is later physics: with a diffraction blur $c/a$ added in quadrature, the best aperture is $a^2=c$. `[M8.5]`

**Ibn al-Haytham: refraction as a medium bias.** *Optics* VII, 4.28–4.35 (Smith's translation) describes a test. Track with an armillary sphere a star that passes through or near the zenith. Its distance from the celestial pole is found to be *less* at rising than overhead. Since the star keeps to one circle, the change is assigned to refraction at the boundary between air and heavens.

In bare form, a conserved quantity (polar distance) turns the medium's effect into a measurable residual, and the zenith, where refraction vanishes by symmetry, serves as the reference. Two limits: Lehn and van der Werf judge that he followed Ptolemy almost exactly here, and note that he recorded no measured refraction values. It is a test for the bias, not a numerical correction.

**Al-Bīrūnī: symmetric pairs.** I found no source for "paired opposite-azimuth cancellation of zero-point bias". What the sources support is this:

| Procedure | Cancels | Does not cancel |
|---|---|---|
| *Half the difference* of summer and winter solstitial noon altitudes gives the obliquity (the method ancient scholars held most reliable, according to Karamati) | a constant altitude offset `[M8.1]` | an offset that changes between solstices: error $(b_1-b_2)/2$ `[M8.7]` |
| *Equal altitudes* morning and afternoon (the "Indian circle", *al-Qānūn al-Masʿūdī* IV.15) give the meridian as the bisector | any constant altitude offset, since the pair stays symmetric `[M8.6]` | solar declination drift |

- He knew that equal altitudes need a correction. Geyik reports that he calls the Indian circle exact only on equinox days and constructs a correction for other days. This does not fit the simple drift model of `[M8.6]`, in which the error follows the *rate* of change of declination, largest at the equinoxes and zero at the solstices. I report the statement and cannot resolve the difference without the Arabic text.
- He also knew that an offset can change between observations. In the *Taḥdīd* he attributes al-Khujandī's error in the obliquity to his great sextant having settled by about one span during the observations. That is the case $b_1\ne b_2$.
- A *half-sum* behaves in the opposite way. The mean of upper and lower culminations of a circumpolar star removes the star's polar distance but keeps the instrument offset. `[M8.1]`

**Al-Bīrūnī: dip of the horizon.** From a hill of height $h$ with dip $d$, $\ R=h\cos d/(1-\cos d)$. `[M8.2]` Gomez reports his Nandana data as $h=652.055$ cubits and $d=34'$, and his stated radius as $12{,}851{,}369.845$ cubits.

- *Arithmetic.* With the sine value Gomez quotes from the *Masʿūdic Canon*, read as $0;59,59,49,2,28$, exact arithmetic gives $12{,}851{,}369$ cubits, his stated result. `[M8.8]` The text extraction of Gomez's paper drops a digit in this number; 49 is my reading, and the match confirms it. A correct $\cos34'$ gives $13{,}331{,}728$ cubits. `[M8.9]`
- *Conditioning.* $R\propto d^{-2}$, so one arcminute changes $R$ by $-5.6\%$ or $+6.2\%$. `[M8.10]`
- *Refraction.* With refraction coefficient $k$ the small-dip formula overestimates $R$ by $1/(1-k)$. For $k=\tfrac16$ that is a factor of $\tfrac65$ `[M8.3]`, matching the factor Gomez computes for a modelled sea horizon at the same site.
- *Reversal would not help.* Observing two opposite horizons and halving the difference would cancel a zero-point error, which is odd under reversal. It would leave refraction, which is even. `[M8.1]`

In Gomez's conversion the sine error lowered the result from $6572.5$ km to the stated $6335.7$ km. The closeness of the stated value to modern ones therefore owes something to that error and does not measure the method's accuracy.

---

## 2. Classification: what a local observer can and cannot invert

### 2.1 Linear functionals under Gaussian noise

**Theorem C (trichotomy).** Let $y=Hx+\eta$, $\eta\sim N(0,\Sigma)$, $\Sigma\succeq0$ possibly singular, $x\in\mathbb R^n$ unrestricted. Define

$$v(c)=\min\{a^{\mathsf T}\Sigma a:\ H^{\mathsf T}a=c\}\qquad(+\infty\text{ if infeasible}).$$

Then $v(c)$ is the minimax mean-square error for $c^{\mathsf T}x$ over *all* estimators, and

- $v(c)=0$ iff $c\in H^{\mathsf T}(\ker\Sigma)$;
- $0<v(c)<\infty$ iff $c\in\operatorname{ran}H^{\mathsf T}\setminus H^{\mathsf T}(\ker\Sigma)$;
- $v(c)=\infty$ iff $c\notin\operatorname{ran}H^{\mathsf T}$.

After $n$ independent records, $v$ is replaced by $v/n$.

*Proof.* **Upper bound.** If $H^{\mathsf T}a=c$, then $a^{\mathsf T}y-c^{\mathsf T}x=a^{\mathsf T}\eta$ has mean-square $a^{\mathsf T}\Sigma a$ for every $x$.

**Lower bound.** The worst case is at least the Bayes risk under $x\sim N(0,\tau^2I)$. In this Gaussian model that is attained by a linear estimator, so it equals $r_\tau=\min_a\{a^{\mathsf T}\Sigma a+\tau^2\|H^{\mathsf T}a-c\|^2\}$. If $c\notin\operatorname{ran}H^{\mathsf T}$, then $r_\tau\ge\tau^2\operatorname{dist}(c,\operatorname{ran}H^{\mathsf T})^2\to\infty$. Otherwise this is a quadratic penalty for a feasible convex quadratic program, and $r_\tau\uparrow v(c)$ as $\tau\to\infty$.

**Zero case.** The minimum is attained, and $a^{\mathsf T}\Sigma a=0$ iff $\Sigma a=0$.

**Repeats.** Averaging $n$ records is sufficient and has covariance $\Sigma/n$. $\square$

*Exact instances.*

- Functionals of all three kinds in one system: errors $0$, $\tfrac23$, and infeasible. `[C.1]`
- Rank-one noise of power $10^9$ is removed exactly by three sensors for two unknowns. `[C.2]`
- Under common-mode noise of variance $10^6$, $x_1-x_2$ is exact while $x_1$ stays at $10^6$. `[C.3]`
- Kernel witness: $H=\begin{pmatrix}1&2&3\\2&4&6\\1&0&1\end{pmatrix}$ maps $(2,-1,5)$ and $(-5,-8,12)$ to the same data. `[C.4]`

**Independence matters.** If the records share a bias of variance $b$, the error falls only to a floor. For one unknown of prior variance $\sigma_x^2$ the floor is $\sigma_x^2b/(\sigma_x^2+b)$, whatever $n$ is. `[C.11]` Repetition removes noise. It does not remove a medium error that repeats.

### 2.2 Restricted signals and bounded errors

**Theorem D (fibres).** With no noise and $x\in\mathcal S$, a quantity $\tau(x)$ is recoverable iff it is constant on each fibre $\{x\in\mathcal S:H(x)=y\}$. Otherwise every estimator errs by at least half the spread of $\tau$ on some fibre. For linear $H$, all of $x$ is recoverable iff $\ker H\cap(\mathcal S-\mathcal S)=\{0\}$.

*Proof.* Two points of a fibre give identical data, and one number cannot be within less than half their separation of both. For linear $H$, two points share a fibre iff their difference lies in $\ker H$. $\square$

Subspace, sparse and known-support priors are choices of $\mathcal S$. In the kernel example, the fibre through $(2,-1,5)$ meets the three coordinate planes in three different points. "Two of three entries nonzero" is therefore not enough; the support must be specified. `[C.5]`

**Theorem E (stability).** Let $\mathcal S$ be convex and symmetric about 0, let the error satisfy $\|\eta\|\le\delta$, and let $\omega(\delta)=\sup\{\|x\|:x\in\mathcal S,\|Hx\|\le\delta\}$. The best worst-case error $e(\delta)$ satisfies $\omega(\delta)\le e(\delta)\le2\omega(\delta)$.

*Proof.* If $\|Hx\|\le\delta$, both $\pm x$ can produce the data $y=0$, so $e\ge\|x\|$. Conversely, return any $\hat x\in\mathcal S$ consistent with $y$. Then $z=\tfrac12(x-\hat x)\in\mathcal S$ has $\|Hz\|\le\delta$, so $\|x-\hat x\|\le2\omega(\delta)$. $\square$

This separates *injective* from *usable*. A compact $H$ on an infinite-dimensional space can have $\ker H=\{0\}$, but its inverse is unbounded, so $\omega(\delta)=\infty$ without a restriction. Most real deconvolutions are of this kind.

### 2.3 Unknown medium states

**Theorem F (gauge).** Let $y=g\cdot H(x)$ with $g$ an arbitrary unknown element of a group $\mathcal G$. A quantity $\tau(x)$ is recoverable iff $\tau(x)=\tau(x')$ whenever $H(x')\in\mathcal G\cdot H(x)$. Every recoverable quantity is a function of a maximal invariant of the data.

*Proof.* Apply Theorem D with unknown $(g,x)$. The points compatible with $y$ are those whose image lies on the orbit of $y$. $\square$

For station gains the maximal invariant is the set of closures (Theorem 4.2). "Recoverable up to gauge" means exactly that: position and flux scale are not in it.

### 2.4 Information bounds

**Theorem G (data processing).** For any processing $g$, $\ I(X;g(Y))\le I(X;Y)$. When $I(X;Y)<\infty$, equality holds iff $g(Y)$ is sufficient for $X$.

*Proof.* $I(X;Y)=I(X;Y,g(Y))=I(X;g(Y))+I(X;Y\mid g(Y))$. The last term is nonnegative, and is zero iff $X$ and $Y$ are independent given $g(Y)$. $\square$ Checked on a rational channel by comparing integer powers, with no logarithms: on one channel every merging of outputs loses information strictly; on a second, merging two outputs with equal likelihood ratios loses nothing. `[C.7]`

Invertible corrections, whitening, and the matched filter (for a signal of known shape and unknown amplitude) are equality cases. They make information *usable* and create none.

**Proposition H (why calibration does not violate Theorem G).** A dark frame or beacon $Z$ is new data, not processing:

$$I(X;Y,Z)=I(X;Y)+I(X;Z\mid Y).$$

The second term can be positive even when $Z$ alone says nothing about $X$. Extreme case: $X,N$ independent fair bits, $Y=X\oplus N$, $Z=N$. Then $I(X;Y)=I(X;Z)=0$ but $I(X;Y,Z)=1$ bit. `[C.8]` Gaussian case: if $Y=X+N$ and $Z=N+\text{noise}$, with variances $\nu$ and $\epsilon$, the effective noise falls from $\nu$ to $\nu\epsilon/(\nu+\epsilon)$. With $\sigma_x^2=1$, $\nu=100$, $\epsilon=\tfrac1{1000}$, the error falls from $\tfrac{100}{101}$ to $\tfrac{100}{100101}$. `[C.9]`

**Proposition I (isotropic noise is the worst case).** For an isotropic Gaussian signal of variance $\sigma^2$ and noise eigenvalues $\nu_i$ of fixed sum, $I=\tfrac12\sum\log(1+\sigma^2/\nu_i)$ is smallest iff all $\nu_i$ are equal. It diverges as any $\nu_i\to0$.

*Proof.* $\nu\mapsto\log(1+\sigma^2/\nu)$ is strictly convex; apply Jensen. $\square$ `[C.12]` This is the precise sense in which structure in the noise helps: at fixed noise power, any departure from isotropy raises the available information.

**Capacity.** For power constraint $\mathcal P$ over a channel of capacity $C$, $I(X;Y)\le C$. To identify one of $M$ equally likely sources, Fano's inequality gives $P_e\ge1-(I(X;Y)+\log2)/\log M$. For a scalar Gaussian source, rate-distortion gives $E(\hat X-X)^2\ge\sigma^2e^{-2I(X;Y)}$. These bounds hold for every algorithm. More looks, power or bandwidth raise $C$; computation does not.

### 2.5 The boundary

| Distortion | Status | Exact condition | What is needed |
|---|---|---|---|
| Invertible, well-conditioned $H$ | reversible | $\omega(\delta)$ small | Wiener filter |
| Injective, ill-conditioned $H$ | unstable | $\omega(\delta)$ large or infinite | prior on $\mathcal S$ |
| Noise confined to a subspace | exact outside it | $c\in H^{\mathsf T}(\ker\Sigma)$ | projection |
| Full-rank colored noise | reduced, never zero | gain $\le(\kappa+1)^2/(4\kappa)$ over the Euclidean filter | whitening |
| Per-station or per-pixel gain | exact up to gauge | Theorem F | closures, dark/flat frames |
| Slowly varying unknown $H$ | partly reversible | correlation with beacon $>\tfrac12$ for full correction | pilots |
| Sparse or low-dimensional $x$ | exact | $\ker H\cap(\mathcal S-\mathcal S)=\{0\}$ | support search or $\ell_1$ |
| White noise | averages as $1/n$ | independent looks | time or aperture |
| Shared unmodelled bias | **floor** | floor $\sigma_x^2b/(\sigma_x^2+b)$ | a different kind of measurement |
| Component in $\ker H$ | **lost** | $c\notin\operatorname{ran}H^{\mathsf T}$ | another view, or a prior |
| Aliasing | **lost** | two frequencies, same samples `[C.10]` | anti-alias filter, known band, or sparsity |

**Priors fill, they do not recover.** For a coordinate in $\ker H$ with an independent prior, the posterior variance equals the prior variance. With prior correlation $\tfrac45$ to an observed coordinate it falls from $1$ to $\tfrac{61}{125}$. `[C.6]` All of that improvement came from the assumed correlation. If the correlation is wrong, the estimate is wrong, and no residual in $y$ will show it.

---

## 3. Future-back inversion and the why-peel (SOP-27)

### 3.1 Looking back from solved instrumentation

Suppose inversion were routine. Each default below would then look like an omission. For each I give the operator that replaces it and the test that would show the replacement unnecessary.

| Current default | Replacement | Unnecessary if |
|---|---|---|
| Distances in raw coordinates are treated as Euclidean | $\langle u,v\rangle=u^{\mathsf T}\Sigma_\eta^{-1}v$ | measured $G(s,\Sigma)$ is 1 within error for the templates in use |
| Repeatable medium error is reported as random scatter | split the variance into a part that falls as $1/n$ and a floor $b$ | error keeps falling as $1/n$ at the largest $n$ available |
| Quantities are measured absolutely, then corrected | measure the invariant (closure, ratio, difference) first | the reference shares half or less of the disturbance |
| Channels ship without a reference | pair each with a beacon or dark frame; measure $\rho$ | $\rho\le\tfrac12+\nu/(2s^2)$ |
| More data is taken until time runs out | stop when the marginal gain equals its cost | the floor is already reached, in which case change the measurement |
| A clean reconstruction is taken as evidence | report $\ker H$ and which features the prior supplied | $\ker H\cap(\mathcal S-\mathcal S)=\{0\}$ has been shown |

The last row matters most. The first five improve an estimate. The sixth says which parts of it are measured.

### 3.2 Five-layer peel

**Question.** *Why can a point-bound observer reconstruct the non-local universe to parts per billion without leaving its light cone?*

**Scope.** The premise holds for quantities reducible to time, phase or frequency ratios. For example, a $10$ ps delay error is $3$ mm, about $3\times10^{-10}$ of a $10^7$ m baseline. It fails for most other remote quantities, such as distances and masses of far galaxies. Nor is anything outside the past light cone reconstructed: no signal from it reaches the observer, so $H$ has no row for it.

The sieve follows `tools/sop27_generative_gate.py:70-75`. **T1** asks whether the answer is an artifact of tooling. **T2** asks whether it survives a change of basis or metric. **T3** asks whether it survives the dual or inverse question. **T4** asks for a certificate, or marks the layer as false bedrock.

**Layer 1. Why parts per billion?** *Because the observer compares two local things and counts.* If phase is resolved to $\epsilon$ cycles after $N$ cycles, the relative precision is $\epsilon/N$. The large factor is $N$, not the quality of the sensor.
- T1: Not a tooling artifact; the same scaling holds for clocks, fringes and pulsar timing.
- T2: A ratio is unchanged by the choice of units.
- T3: Inverse question: which quantities do *not* reach this precision? Those with no countable phase, as the scope note says.
- T4: **False bedrock.** Counting explains precision of the local record. It does not explain why the record concerns something remote.

**Layer 2. Why does a local phase say anything about a remote source?** *Because propagation is a known operator with few free parameters.* Wave equations carry data along characteristics, and the laws are taken to be the same here and there. Causality removes further freedom: half of the response fixes the other half (Theorem 6.1).
- T1: Not an artifact, but it is an *empirical* premise. The uniformity of the laws is tested, not proved.
- T2: Characteristics do not depend on coordinates.
- T3: Drop causality and the coupling disappears `[M6.2]`. Keep causality but use amplitude only, and $2^m$ media fit `[M6.3]`.
- T4: Theorem 6.1 is a certificate *given* causality. **Not terminal**, because the medium between is still unknown.

**Layer 3. Why does the unknown medium not ruin it?** *Because its errors have fewer dimensions than the data.* $N$ stations have $2N-1$ gain parameters and $N(N-1)$ data. A dispersive delay has one parameter and two frequencies expose it.
- T1: Holds for any gains, not a chosen model of them.
- T2: This layer *is* gauge invariance: closures are the functions that survive every change of station phase.
- T3: The dual statement is the cost. Whatever the gauge group can imitate, including absolute position, is lost with it.
- T4: **Certified.** $\delta\delta=0$, completeness by $H^1=0$ (Theorem 4.2), and the general Theorem F. Terminal for the errors of this kind, not for baseline errors and noise.

**Layer 4. Why does the remaining noise not dominate?** *Because it is either structured or independent.* Structure leaves directions with little noise (Theorem 3.2, Proposition I). Independence makes the average converge.
- T1: The gains are exact rational identities, not simulation results.
- T2: Whitening is a change of basis. The invariant content is the set of generalized eigenvalues $\lambda_i$.
- T3: Inverse question: what noise defeats both? Isotropic within a record, and shared between records. That gives the floor of §2.1.
- T4: **Certified**, by Cauchy-Schwarz, Kantorovich and Jensen. Independence itself is an assumption to be tested, and it is where real experiments usually fail.

**Layer 5. Why does it stop where it stops?** *Because recovery is a statement about fibres.* Two sources that give the same data distribution cannot be told apart by any procedure. Sources that give close distributions can be told apart only at the rate the mutual information allows.
- T1: No instrument or algorithm appears in the statement.
- T2: Fibres and mutual information are unchanged by invertible recoding of $y$.
- T3: Turned around, it says exactly when recovery *is* possible: when the fibre is a point, or when $\tau$ is constant on it.
- T4: **Terminal.** Theorems C, D and G. Asking "why?" again asks why equal inputs give equal outputs, which is what "function" means.

**Answer.** The observer does not reconstruct the universe. It measures locally a few countable ratios (1). A propagation law assumed uniform ties them to remote parameters (2). The unknown medium enters through too few dimensions to hide them (3). The remaining noise is structured or averages away (4). Everything else lies in a fibre and stays unknown (5). Layers 3 to 5 are mathematics. Layer 2 is physics and could in principle be wrong.

**Rejected as false bedrock:** "better detectors" (fails T1), "white noise is the natural noise" (fails T2, since whiteness depends on the metric), "more data always helps" (fails T3, because of the shared floor), and "the inverse exists because $\ker H=0$" (fails T4 in infinite dimensions, by Theorem E).

---

## 4. Limits of this document

- **Not proved here, quoted as standard:** the Kolmogorov constants and $\theta_0$; the Reed-Mallett-Brennan loss; Hardy-space factorization and the Titchmarsh, Szegő and Paley-Wiener theorems; the Katz criterion; restricted-isometry thresholds; generic irreducibility of multivariate polynomials; Riccati convergence conditions; Fano's inequality and the Gaussian rate-distortion bound.
- **Finite checks.** Random-instance checks support the general proofs in the text and do not replace them. The Katz criterion is confirmed on 30 view sets, not proved.
- **SymPy** is not installed in this environment, so everything uses `Fraction`. M4.1 and M4.2 are symbolic through integer exponents.
- **History.** I read Smith's Book VII translation, Sabra's article, and the papers of Lehn and van der Werf, Gomez, Geyik and Karamati in part, mostly by targeted extracts. I did not read any Arabic text, Raynaud's critical edition, or the *Taḥdīd* itself. The sextant-settling report is through MacTutor.
- **Gaussian models.** Theorem C's minimax statement is for Gaussian noise. The upper bound holds for any noise with covariance $\Sigma$.

---

## 5. Verification receipt

| Item | Value |
|---|---|
| Script | `verify_inverse_theory.py`, standard library only |
| Script SHA-256 | `05f81c9b98defb6cf6e02d4a6e78358a843177618bd70bf97e76b1839cf7d9ef` |
| Stdout SHA-256, all three modes | `d7a58b291bc7aa73c7e3b0901c389d06e4c256f0c35d55e34401e6967a11928e` |
| Result | 86 checks, 18 of them negative controls, 0 failed |
| Exit status | 0 under `python3 -I -B`, `-I -O -B`, `-I -B -W error` |
| `assert` statements, float literals, `float()` calls | 0, 0, 0 (checked by the script on its own syntax tree, `[A.1]`) |
| Interpreter | Python 3.14.8 |

**The checks can fail.** Eighteen faults were injected one at a time, such as a wrong conjugate in the bispectrum, a changed Riccati step, a flipped cepstral sign, an added `assert`, and an added float literal. Seventeen were caught at first. The survivor showed that the view sets in M7.7 were too symmetric to test both halves of the Katz condition. Asymmetric sets were added, and faults in either half are now caught.

**Where the required items are checked**

| Required item | Checks | Lines |
|---|---|---|
| Wiener beats raw and naive | M1.1–M1.5 | `verify_inverse_theory.py:230-252` |
| Whitened against Euclidean, several $\kappa$ | M3.1–M3.4 | `verify_inverse_theory.py:376-407` |
| Closure phase and amplitude; dark/flat | M4.1–M4.9 | `verify_inverse_theory.py:446-513` |
| Riccati fixed point; innovation-SNR monotonicity | M5.1–M5.9 | `verify_inverse_theory.py:552-616` |
| Nullspace non-recoverability | M7.3, C.4, C.5 | `verify_inverse_theory.py:707`, `verify_inverse_theory.py:898-901` |

Reproduce:

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2
for m in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $m verify_inverse_theory.py | sha256sum
done
```

## Sources for M8

- A. I. Sabra, "Ibn al-Haytham", *Dictionary of Scientific Biography*, via [encyclopedia.com](https://www.encyclopedia.com/science/dictionaries-thesauruses-pictures-and-press-releases/ibn-al-haytham-abu)
- A. Mark Smith, *Alhacen on Refraction*, vol. 2 (2010), Book VII 4.28–4.35, [archive.org text](https://archive.org/stream/TAPhS100-3/TAPhS%20100,%203,%20Secc.%202,%20A.%20Mark%20Smith%20-%20Alhacen%20on%20Refraction%20Volume%202,%20English%20Text_djvu.txt)
- W. H. Lehn and S. van der Werf, "Atmospheric refraction: a history", *Applied Optics* 44 (2005), [PDF](https://home.cc.umanitoba.ca/~lehn/_Papers_for_Download/history_of_refr.pdf)
- "What shall We Tell our Students about Ibn al-Haytham?", Sezgin Symposium proceedings (2021), quoting Raynaud's 2016 translation, [PDF](https://cdn.istanbul.edu.tr/file/JTA6CLJ8T5/4EA1DD3216904B6F86C546CD843532C4)
- A. Gomez, "Biruni's Measurement of the Earth", *IJSR* 12(3) (2023), [PDF](https://www.ijsr.net/archive/v12i3/SR23326005322.pdf)
- H. Geyik, on meridian methods in *al-Qānūn al-Masʿūdī* (2024, in Turkish), [PDF](https://dergipark.org.tr/tr/download/article-file/4478247)
- Y. Karamati, "Determination of Obliquity of the Ecliptic by Observing Solstices in Medieval Islam" (2025), [abstract](https://jihs.ut.ac.ir/article_103687.html?lang=en)
- MacTutor, [al-Khujandī](https://mathshistory.st-andrews.ac.uk/Biographies/Al-Khujandi/), for the settling of the sextant
