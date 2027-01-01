# Dynamic Tupu / Arnold SDiff — Phase-1 findings

Script: `sdiff_caustic/sdiff_caustic_lab.py`. Numbers: `sdiff_caustic/results.json` (float64). Static Takebe baseline reproduced to the published digits before any kinetic claim.

## Verdict

The moving chart that keeps a caustic spectrally small is the cumulative of the singular density, recentered on \(x_*(t)\). Quadratic \(x=x_*\pm s^2\) is the right chart only for a true square-root branch, and it is not a diffeomorphism. On Burgers the chart that stays \(C^\omega\) up to shock formation is the Lagrangian (characteristic) coordinate, whose computational advection is identically zero. A fitted arcsinh Tupu is second. Stereographic \(\xi=\tan\) compactifies the algebraic line; quadratic Tupu compactification puts the branch point back.

Jacobian stiffness cancels the static \(3.53\times 10^8\) gain only when a critical quadratic chart is used as an explicit evolution mesh on a layer a diffeomorphism can already flatten. For the arcsinh diffeomorphism the measured advective and diffusive work to a fixed tolerance stays below the uniform Chebyshev work at every tested \(\varepsilon\in[10^{-6},10^{-1}]\).

## Charts

Let the caustic sit at \(x_*(t)\) in \([a,b]\).

**Endpoint Tupu (static, LPI-501).** \(x=1-u^2\) on the model integral \(\int_0^1\sqrt{1-x^2}\,dx\). The pulled-back integrand \(2u^2\sqrt{2-u^2}\) is analytic on \([0,1]\).

**Interior square-root branch.** Split at \(x_*\). On the right, \(x=x_*+s^2\) with \(s\ge 0\) gives \(\sqrt{|x-x_*|}=s\), a polynomial in the panel coordinate. Same on the left. Degree 1. Chebyshev and Legendre tails drop to roundoff for degree \(\ge 1\). The chart has \(\Phi'=0\) at \(x_*\). It lies outside \(\mathrm{Diff}\).

**Smoothed cusp in the brief,** \(f=\sqrt{(x-x_*)^2+\varepsilon^2}\). Branch points at \(x_*\pm i\varepsilon\). The Radon–Nikodym density \(((x-x_*)^2+\varepsilon^2)^{-1/2}\) has cumulative \(\operatorname{arcsinh}((x-x_*)/\varepsilon)\). The diffeomorphism
\[
\Phi(z)=x_*+\varepsilon\sinh\big(\alpha+(\beta-\alpha)(z+1)/2\big),\qquad z\in[-1,1],
\]
with \(\alpha=\operatorname{arcsinh}((a-x_*)/\varepsilon)\) and \(\beta=\operatorname{arcsinh}((b-x_*)/\varepsilon)\), pulls \(f\) back to \(\varepsilon\cosh(u(z))\). Distance from the real \(u\)-segment to the nearest singularity \(u=\pm i\pi/2\) is \(\pi/2\), so after rescaling onto \([-1,1]\) the Chebyshev rate is set by \(\lambda=(\beta-\alpha)/2\approx\log(2/\varepsilon)\). Measured: \(N=24\) already reaches \(10^{-14}\) at \(\varepsilon=10^{-6}\) (\(\lambda\approx 14.5\)).

\(\Phi'(z)=\varepsilon\cosh(u)\cdot(\beta-\alpha)/2\). Center value \(\Phi'(0)=\varepsilon\cdot(\beta-\alpha)/2\). At \(\varepsilon=10^{-3}\), span \(\beta-\alpha=15.202\), \(\Phi'_{\min}=7.601\times 10^{-3}\). Matches the node measurement.

**Burgers.** \(u_t+uu_x=0\), \(u(x,0)=-\sin x\) on \([-\pi,\pi]\), \(t_{\mathrm{crit}}=1\), shock fixed at \(0\) by oddness. Characteristics \(X(\xi,t)=\xi-t\sin\xi\), \(\tilde u(\xi,t)=-\sin\xi\), \(X_\xi=1-t\cos\xi\). The pullback is stationary. \(\max|u_x|=1/(1-t)\). The breaking profile is the cubic fold \(u\sim -\operatorname{sgn}(x)|x|^{1/3}\), desingularized by \(x\propto z^3\) (pullback exactly linear) and not by \(x\propto z^2\).

**Line compactification** of \(U=(1+\xi^2)^{-\alpha/2}\).
- \(\xi=\tan(\pi\zeta/2)\) gives \(U=\cos(\pi\zeta/2)^\alpha\).
- Quadratic Tupu \(\xi=u/\sqrt{1-u^2}\) gives \(U=(1-u^2)^{\alpha/2}\).

**SDiff shear lift** of a 1D compression, area-preserving:
\[
(X,Y)=\big(\Phi(\xi),\;\eta/\Phi'(\xi)\big),\qquad \det D\Phi=\Phi'\cdot(1/\Phi')=1.
\]
This is the equal-area extension of the 1D chart. It is not a numerically solved Monge–Ampère BVP. The normal spacing still sets the CFL.

## 0. Static reproduction

Takebe \(4^k\) Richardson on trapezoids \(N=4,8,16,32,64\), same recurrence as LPI-501.

| grid | corner value error vs \(\pi/4\) |
|---|---|
| uniform | \(1.89918\times 10^{-4}\) |
| \(x=1-u^2\) | \(5.38458\times 10^{-13}\) |

Ratio \(3.527\times 10^8\). Published pair was \(1.90\times 10^{-4}\to 5.38\times 10^{-13}\), ratio \(3.53\times 10^8\).

## (a) Moving cusp

### Quadrature, Takebe corner, \(N\le 64\), domain \([-1,1]\)

Off-center caustic \(x_*=0.6\), the case uniform Richardson cannot cancel.

| \(\varepsilon\) | uniform | static endpoint \(x=1-s^2\) | dynamic quadratic split | arcsinh + Takebe |
|---|---|---|---|---|
| \(10^{-2}\) | \(1.063\times 10^{-4}\) | \(3.534\times 10^{-5}\) | \(5.123\times 10^{-8}\) | \(1.517\times 10^{-7}\) |
| \(10^{-4}\) | \(1.529\times 10^{-4}\) | \(1.248\times 10^{-5}\) | \(1.537\times 10^{-8}\) | \(3.035\times 10^{-5}\) |
| \(10^{-6}\) | \(1.529\times 10^{-4}\) | \(1.243\times 10^{-5}\) | \(6.117\times 10^{-12}\) | \(4.670\times 10^{-4}\) |

Dynamic quadratic vs uniform at \(\varepsilon=10^{-6}\), \(x_*=0.6\): **\(2.50\times 10^7\)**. Static endpoint grading, aimed at \(x=+1\), leaves an error \(1.24\times 10^{-5}\). At \(x_*=0\), \(\varepsilon=10^{-6}\), that static chart is worse than uniform (\(1.304\times 10^{-4}\) vs \(1.905\times 10^{-8}\)).

Takebe on the arcsinh integrand gets worse as \(\varepsilon\) falls (raw \(N=64\) trapezoid \(8.92\times 10^{-2}\) at \(\varepsilon=10^{-6}\), \(x_*=0.6\)). The same chart integrated by Clenshaw–Curtis at 65 Lobatto nodes:

| \(\varepsilon\) | \(x_*\) | CC uniform | CC arcsinh | \(\beta-\alpha\) |
|---|---|---|---|---|
| \(10^{-2}\) | \(0.6\) | \(4.858\times 10^{-5}\) | \(2.67\times 10^{-15}\) | \(10.151\) |
| \(10^{-6}\) | \(0.6\) | \(1.091\times 10^{-4}\) | \(4.44\times 10^{-16}\) | \(28.571\) |
| \(10^{-6}\) | \(0\) | \(4.016\times 10^{-4}\) | \(0.0\) | \(29.017\) |

CC arcsinh / CC uniform at \(\varepsilon=10^{-6}\), \(x_*=0.6\): **\(2.46\times 10^{11}\)**. The \(4^k\) accelerator is the wrong finisher once derivatives scale as \(\lambda^{2k}\) with \(\lambda\sim\log(1/\varepsilon)\).

### Spectral \(L^\infty\), total degree \(N=64\), \(x_*=0.25\)

| \(\varepsilon\) | uniform Chebyshev | split linear | split quadratic | split cubic | arcsinh | \(\kappa(\Phi')\) | \(\Delta x_{\min}\) arcsinh | \(\Delta x_{\min}\) quadratic |
|---|---|---|---|---|---|---|---|---|
| \(10^{-1}\) | \(7.675\times 10^{-6}\) | \(4.581\times 10^{-9}\) | \(1.107\times 10^{-9}\) | \(2.986\times 10^{-9}\) | \(1.11\times 10^{-15}\) | \(12.53\) | \(2.70\times 10^{-3}\) | \(4.35\times 10^{-6}\) |
| \(10^{-2}\) | \(4.833\times 10^{-3}\) | \(2.111\times 10^{-5}\) | \(3.446\times 10^{-7}\) | \(1.562\times 10^{-7}\) | \(1.22\times 10^{-15}\) | \(125.0\) | \(2.61\times 10^{-3}\) | \(4.35\times 10^{-6}\) |
| \(10^{-3}\) | \(7.040\times 10^{-3}\) | \(2.064\times 10^{-4}\) | \(2.315\times 10^{-6}\) | \(5.745\times 10^{-7}\) | \(2.67\times 10^{-15}\) | \(1242\) | \(3.74\times 10^{-4}\) | \(4.35\times 10^{-6}\) |
| \(10^{-6}\) | \(7.076\times 10^{-3}\) | \(8.362\times 10^{-7}\) | \(1.734\times 10^{-7}\) | \(7.864\times 10^{-8}\) | \(2.89\times 10^{-15}\) | \(1.210\times 10^{6}\) | \(7.29\times 10^{-7}\) | \(4.35\times 10^{-6}\) |
| \(0\) (kink \(\lvert x-x_*\rvert\)) | \(7.076\times 10^{-3}\) | \(4.44\times 10^{-16}\) | \(6.66\times 10^{-16}\) | \(4.44\times 10^{-16}\) | — | — | — | \(4.35\times 10^{-6}\) |

A kink is a polynomial on each side of a split. Quadratic grading is unnecessary for it, and \(\Delta x_{\min}\) collapses to \(4.35\times 10^{-6}\) because \(\Phi'(x_*)=0\).

### Genuine moving branch \(\sqrt{|x-x_*|}\)

Chebyshev \(L^\infty\):

| \(N\) | uniform | split linear | split quadratic |
|---|---|---|---|
| 16 | \(2.151\times 10^{-1}\) | \(4.158\times 10^{-2}\) | \(1.254\times 10^{-14}\) |
| 64 | \(7.056\times 10^{-2}\) | \(1.029\times 10^{-2}\) | \(1.437\times 10^{-14}\) |
| 128 | \(6.790\times 10^{-2}\) | \(3.952\times 10^{-3}\) | \(2.991\times 10^{-14}\) |

Quadratic / uniform at \(N=64\): **\(4.91\times 10^{12}\)**. Legendre-Gauss, same split, \(N=64\): uniform \(9.107\times 10^{-2}\), one quadratic panel \(1.033\times 10^{-14}\), ratio **\(8.82\times 10^{12}\)**. Split linear is still algebraic (\(1.03\times 10^{-2}\) at \(N=64\)). The square-root branch needs the critical chart.

Takebe on \(\int_{-1}^{1}\sqrt{|x|}\,dx=4/3\):

| | corner error |
|---|---|
| uniform row \(N=4\to 64\) | \(2.22\times 10^{-3},\ 8.97\times 10^{-4},\ 7.88\times 10^{-4},\ 7.65\times 10^{-4},\ 7.593\times 10^{-4}\) (stalled) |
| quadratic \(x=\pm u^2\), two sides | \(6.51\times 10^{-4},\ 0,\ 0,\ 0,\ 0\) |

Simpson's column integrates \(2u^2\) exactly. Float64 corner error is \(0.0\).

### Tracking lag

Arcsinh and quadratic recentered at \(x_*+\delta\), truth at \(x_*=0\), \(\varepsilon=10^{-3}\), \(N=64\).

| \(\delta/\varepsilon\) | quadratic \(L^\infty\) | arcsinh \(L^\infty\) |
|---|---|---|
| 0 | \(2.10\times 10^{-6}\) | \(1.22\times 10^{-15}\) |
| 1 | \(1.43\times 10^{-5}\) | \(1.94\times 10^{-7}\) |
| 10 | \(1.05\times 10^{-3}\) | \(2.68\times 10^{-4}\) |
| 100 | \(4.29\times 10^{-3}\) | \(6.95\times 10^{-3}\) |

Uniform Chebyshev at this \(\varepsilon\) is \(7.04\times 10^{-3}\). By \(\delta\sim 100\varepsilon\) the arcsinh gain has fallen into that floor. The chart has to track the caustic to a fraction of the layer width.

## (b) Burgers, characteristic solve

Bisection on \(X(\xi)=\xi-t\sin\xi\), 70 steps. Residual at \(t=0,0.5,0.99\): \(\le 8.9\times 10^{-16}\). (Newton leaves the sheet once \(X'\) is small; that path was discarded.)

\(L^\infty\) of the Eulerian field, sampled on the Lagrangian image so the caustic is resolved. Lagrangian column is the pullback \(-\sin\xi\).

### \(N=64\)

| \(t\) | Chebyshev | Fourier | Lagrangian | quad split | cubic split | arcsinh \(\varepsilon=1-t\) | arcsinh \(\varepsilon=(1-t)^{3/2}\) | \(\kappa_{\mathrm{Lag}}\) |
|---|---|---|---|---|---|---|---|---|
| 0 | \(1.17\times 10^{-15}\) | \(7.22\times 10^{-16}\) | \(7.77\times 10^{-16}\) | \(1.38\times 10^{-15}\) | \(1.33\times 10^{-15}\) | \(1.75\times 10^{-15}\) | \(1.75\times 10^{-15}\) | 1 |
| 0.5 | \(7.41\times 10^{-6}\) | \(2.08\times 10^{-8}\) | \(7.77\times 10^{-16}\) | \(6.24\times 10^{-10}\) | \(2.90\times 10^{-9}\) | \(1.25\times 10^{-14}\) | \(2.17\times 10^{-15}\) | 3 |
| 0.9 | \(1.06\times 10^{-1}\) | \(5.41\times 10^{-2}\) | \(7.77\times 10^{-16}\) | \(6.87\times 10^{-6}\) | \(1.88\times 10^{-6}\) | \(2.30\times 10^{-4}\) | \(9.37\times 10^{-11}\) | 19 |
| 0.99 | \(3.03\times 10^{-1}\) | \(2.50\times 10^{-1}\) | \(7.77\times 10^{-16}\) | \(3.57\times 10^{-4}\) | \(1.34\times 10^{-4}\) | \(1.66\times 10^{-2}\) | \(2.52\times 10^{-7}\) | 199 |
| 0.999 | \(3.30\times 10^{-1}\) | \(2.83\times 10^{-1}\) | \(7.77\times 10^{-16}\) | \(5.08\times 10^{-3}\) | \(7.37\times 10^{-4}\) | \(2.62\times 10^{-2}\) | \(1.57\times 10^{-6}\) | 1999 |

Lagrangian tail energy (upper half of Chebyshev modes) stays \(4\times 10^{-32}\) at every \(t\). Chebyshev tail at \(t=0.999\) is \(2.74\times 10^{-3}\).

Lagrangian / Chebyshev \(L^\infty\) at \(t=0.999\), \(N=64\): **\(4.25\times 10^{14}\)**.

Geometric width beats the Jacobian width by orders of magnitude (\(t=0.99\): \(2.52\times 10^{-7}\) vs \(1.66\times 10^{-2}\)). At \(N=256\), \(t=0.999\), geometric arcsinh reaches \(7.05\times 10^{-15}\); Chebyshev is still \(0.205\); Fourier \(0.174\); cubic split \(5.73\times 10^{-8}\); quadratic split \(1.22\times 10^{-5}\).

### Limiting fold \(u=-\operatorname{sgn}(x)|x|^{1/3}\)

| \(N\) | Chebyshev | quadratic split | cubic split | global \(x=\pi z^3\) |
|---|---|---|---|---|
| 32 | \(0.231\) | \(6.64\times 10^{-3}\) | \(4.44\times 10^{-16}\) | \(6.66\times 10^{-16}\) |
| 64 | \(0.183\) | \(2.64\times 10^{-3}\) | \(4.44\times 10^{-16}\) | \(8.88\times 10^{-16}\) |
| 256 | \(0.116\) | \(2.04\times 10^{-4}\) | \(6.66\times 10^{-16}\) | \(8.88\times 10^{-16}\) |

The cubic chart is exact because \(|\pi z^3|^{1/3}\operatorname{sgn}=\pi^{1/3} z\). The quadratic chart leaves an algebraic tail.

### Computational velocity

ALE identity: \(\tilde u_t+\big((\tilde u-\Phi_t)/\Phi_\xi\big)\tilde u_\xi=0\).

- Characteristic map: \(\Phi_t=u\), so \(\tilde u_t=0\). Measured Lagrangian \(L^\infty\) is flat in \(t\). No CFL tax on the march. \(\kappa=(1+t)/(1-t)\) appears when an Eulerian derivative is formed, and that derivative is the physical \(\max|u_x|=1/(1-t)\).
- Frozen arcsinh centered on the stationary shock, width \(1-t\), \(\Phi_t=0\): residual \(v_\xi=u/\Phi_\xi\). At \(N=64\), \(\max|v_\xi|=0.322,\ 0.434,\ 1.00,\ 3.65,\ 13.8\) for \(t=0,0.5,0.9,0.99,0.999\). Explicit Chebyshev step \(0.5\,\Delta z_{\min}/\max|v_\xi|\) goes from \(1.87\times 10^{-3}\) at \(t=0\) to \(4.36\times 10^{-5}\) at \(t=0.999\). Uniform-grid \(\Delta t\) at the same \(N\) stays \(1.89\times 10^{-3}\) because its smallest gap is the endpoint gap, and its solution error is \(0.33\). Penalty at equal \(N\) is \(43\times\). Error ratio Chebyshev / geometric-arcsinh is \(2.10\times 10^{5}\). Net, per step, the fitted chart still leads by about \(4.8\times 10^{3}\). The characteristic chart leads by the whole CFL factor, because its step is not restricted.

## (c) Algebraic profile on \(\mathbb{R}\)

Chebyshev zeros, degree \(N\). Truncation column is \(L^\infty\) inside \([-L,L]\), \(L=100\).

| \(\alpha\) | \(N\) | \(\tan\) \(L^\infty\) | Tupu \((1-u^2)^{\alpha/2}\) | trunc \(L=100\) | \(U(L)\) |
|---|---|---|---|---|---|
| \(1/2\) | 64 | \(1.108\times 10^{-2}\) | \(7.758\times 10^{-2}\) | \(0.198\) | \(0.100\) |
| \(1\) | 32 | \(2.86\times 10^{-15}\) | \(2.464\times 10^{-2}\) | \(0.554\) | \(10^{-2}\) |
| \(1\) | 64 | \(5.77\times 10^{-15}\) | \(1.251\times 10^{-2}\) | \(0.356\) | \(10^{-2}\) |
| \(3/2\) | 64 | \(6.05\times 10^{-6}\) | \(1.190\times 10^{-3}\) | \(0.476\) | \(10^{-3}\) |
| \(2\) | 64 | \(6.38\times 10^{-15}\) | \(7.44\times 10^{-15}\) | \(0.567\) | \(10^{-4}\) |

\(\alpha=1\): \(\tan\) produces \(\cos(\pi\zeta/2)\), entire on the closed interval. Error ratio against quadratic Tupu at \(N=64\): **\(2.17\times 10^{12}\)**. The quadratic compactification is \(\sqrt{1-u^2}\), the same branch that stalls uniform Takebe at \(1.90\times 10^{-4}\). \(\alpha=2\): both charts are band-limited (ratio \(\approx 1\)). \(\alpha=1/2\): both algebraic; \(\tan\) is \(7.0\times\) tighter at \(N=64\). Truncation at \(L=100\) remains \(O(10^{-1})\) for every tested \(\alpha\).

Self-similar Navier–Stokes decay \(U\sim|\xi|^{-1}\) is the \(\alpha=1\) row.

## SOP-27 — work to a tolerance

Work proxy, one unit of simulated time, explicit stability:
\[
W_{\mathrm{adv}}=N\log_2 N\big/\Delta x,\qquad W_{\mathrm{diff}}=N\log_2 N\big/\Delta x^2.
\]
\(\Delta x\) is the minimum adjacent spacing of the nodes that first meet the tolerance. For uniform Chebyshev that minimum sits at the endpoints (\(\sim 1/N^2\)), while the interior gap that actually sees a centered layer is \(\pi/N\). Both are reported. No viscous time march was run; these are mesh penalties on the exact profiles.

### Equal-tolerance, \(\varepsilon=0.1\), both charts hit inside \(N\le 256\)

| tol | \(N\) uniform | \(N\) arcsinh | \(W^{\mathrm{unif}}_{\mathrm{adv}}/W^{\mathrm{ar}}\) | \(W^{\mathrm{unif}}_{\mathrm{diff}}/W^{\mathrm{ar}}\) | \(W^{\mathrm{unif}}_{\mathrm{adv}}/W^{\mathrm{quad}}\) | \(W^{\mathrm{unif}}_{\mathrm{diff}}/W^{\mathrm{quad}}\) |
|---|---|---|---|---|---|---|
| \(10^{-4}\) | 48 | 8 | 739 | \(4.89\times 10^{4}\) | 0.297 | 0.0403 |
| \(10^{-6}\) | 96 | 12 | 2350 | \(3.76\times 10^{5}\) | 0.0766 | \(2.62\times 10^{-3}\) |
| \(10^{-8}\) | 128 | 12 | 5921 | \(1.68\times 10^{6}\) | 0.0432 | \(8.32\times 10^{-4}\) |

Arcsinh is \(10^3\)–\(10^6\) times cheaper than uniform. Singular quadratic is more expensive than uniform on every row in this table.

### Smaller \(\varepsilon\), tolerance \(10^{-6}\)

Uniform \(L^\infty\) measured up to \(N=2048\):

| \(\varepsilon\) | \(N=512\) | \(N=2048\) | arcsinh \((N, W_{\mathrm{adv}})\) |
|---|---|---|---|
| \(10^{-2}\) | \(3.36\times 10^{-6}\) | \(1.04\times 10^{-13}\) | \(12,\ 2.33\times 10^{3}\) |
| \(10^{-3}\) | \(6.07\times 10^{-4}\) | \(2.27\times 10^{-5}\) | \(16,\ 3.06\times 10^{4}\) |
| \(10^{-4}\) | \(1.09\times 10^{-3}\) | \(2.25\times 10^{-4}\) | \(16,\ 1.89\times 10^{5}\) |
| \(10^{-6}\) | — | — | \(24,\ 3.39\times 10^{7}\) |

Bernstein scale for the uniform chart is \(N\gtrsim \log(1/\mathrm{tol})/\varepsilon\). Using that scale and interior gap \(\pi/N\):

| \(\varepsilon\) | \(N_{\mathrm{unif}}\) used | \(W_{\mathrm{adv}}\) uniform (interior gap) | \(W_{\mathrm{adv}}\) arcsinh | ratio |
|---|---|---|---|---|
| \(10^{-2}\) | 512 (measured hit) | \(7.51\times 10^{5}\) | \(2.33\times 10^{3}\) | \(3.2\times 10^{2}\) |
| \(10^{-3}\) | \(\approx 3.7\times 10^{3}\) (measured slope \(N=1024\to 2048\)) | \(\approx 5.2\times 10^{7}\) | \(3.06\times 10^{4}\) | \(1.7\times 10^{3}\) |
| \(10^{-4}\) | \(\sim 10^{5}\) | \(\sim 10^{11}\) | \(1.89\times 10^{5}\) | \(\sim 10^{5}\) |
| \(10^{-6}\) | \(\sim 10^{7}\) | \(\sim 10^{15}\) | \(3.39\times 10^{7}\) | \(\sim 10^{7}\) |

Diffusive ratios are larger, not smaller. At \(\varepsilon=10^{-6}\), arcsinh \(W_{\mathrm{diff}}=1.04\times 10^{13}\) against a uniform Bernstein estimate \(\sim 10^{21}\).

**Crossover.** Singular quadratic vs uniform, fixed \(N=64\), diffusive figure \((\text{error ratio})/(\Delta x_{\mathrm{unif}}/\Delta x_{\mathrm{quad}})^2\). Here \(\Delta x_{\mathrm{quad}}=4.35\times 10^{-6}\) and \(\Delta x_{\mathrm{unif}}=1.205\times 10^{-3}\), so the spacing penalty is \(277\) and the diffusion penalty is \(7.68\times 10^{4}\), independent of \(\varepsilon\).

| \(\varepsilon\) | error ratio unif/quad | net advective | net diffusive |
|---|---|---|---|
| \(10^{-1}\) | \(6.9\times 10^{3}\) | quad ahead \(\times 25\) | uniform ahead \(\times 11\) |
| \(10^{-2}\) | \(1.4\times 10^{4}\) | quad ahead \(\times 50\) | uniform ahead \(\times 5.5\) |
| \(10^{-3}\) | \(3.0\times 10^{3}\) | quad ahead \(\times 11\) | uniform ahead \(\times 25\) |
| \(10^{-6}\) | \(4.1\times 10^{4}\) | quad ahead \(\times 150\) | uniform ahead \(\times 1.9\) |
| \(0\) (kink) | \(1.1\times 10^{13}\) | quad ahead \(\times 4\times 10^{10}\) | quad ahead \(\times 10^{8}\) |

Explicit diffusion on the critical chart costs more than uniform Chebyshev for every smoothed hyperbola tested. It costs less only when the target is a genuine kink or square-root branch, where the uniform error stalls above \(10^{-2}\) and the ratio clears \(10^{5}\). The arcsinh diffeomorphism does not enter that losing regime in the tested window.

The static \(3.53\times 10^{8}\) factor is a fixed-\(N\) quadrature ratio with no time step. Repeating that protocol on the moving hyperbola, arcsinh Clenshaw–Curtis at \(N=64\) gains \(10^{11}\) over uniform Clenshaw–Curtis, and the spacing penalty at that \(N\) (\(\varepsilon=10^{-3}\): \(\Delta x\) ratio \(3.2\)) does not absorb it.

## SDiff lift, \(\varepsilon=10^{-3}\)

On a uniform computational lattice, \(\max|\det-1|=1.11\times 10^{-16}\). Minimum normal spacing \(3.040\times 10^{-5}\). Tangential spacing at that site \(6.58\). The time step binds on the normal gap. Penalty against \(\Phi'=1\) on the same lattice: **\(131.6=1/\Phi'_{\min}\)**. Area preservation relocates length into the tangent; it does not restore the normal CFL. A vortex-sheet mesh pays the 1D penalty in the sheet-normal direction.

## Killed or narrowed

- Quadratic \(x=1-u^2\) as a global diffeomorphism of an interval that contains the caustic. \(\Phi'(x_*)=0\). Measured \(\Delta x_{\min}=4.35\times 10^{-6}\) at degree 64.
- Static endpoint Tupu once \(x_*\) leaves \(x=+1\). At \(x_*=0\), \(\varepsilon=10^{-6}\), its Takebe error is \(1.30\times 10^{-4}\) against \(1.91\times 10^{-8}\) uniform.
- Takebe \(4^k\) as the finisher on the arcsinh chart. At \(x_*=0.6\) the corner error grows from \(5.89\times 10^{-10}\) at \(\varepsilon=0.1\) to \(4.67\times 10^{-4}\) at \(\varepsilon=10^{-6}\), while Clenshaw–Curtis on the same pullback is \(4.44\times 10^{-16}\).
- Quadratic grading as the Burgers desingularizer. At the fold, cubic \(L^\infty\sim 10^{-15}\), quadratic \(2.6\times 10^{-3}\) (\(N=64\)).
- Quadratic compactification of \((1+\xi^2)^{-1/2}\). It rebuilds \(\sqrt{1-u^2}\). \(\tan\) is roundoff.
- Any claim that the SDiff constraint removes the CFL penalty. Determinant is 1; the penalty is \(1/\Phi'_{\min}\).
- Tracking coarser than \(\sim 10\varepsilon\). At \(\delta=100\varepsilon\) the arcsinh \(L^\infty\) is \(7.0\times 10^{-3}\), the uniform floor.

## Alive

- Dynamic arcsinh RN chart for \(\sqrt{(x-x_*)^2+\varepsilon^2}\), with \(x_*\) known to a fraction of \(\varepsilon\). Spectral \(L^\infty\sim 10^{-15}\) at \(N=64\) for every tested \(\varepsilon\ge 10^{-6}\), and lower work than uniform Chebyshev on both advection and diffusion proxies.
- Split quadratic chart for an interior \(\sqrt{|x-x_*|}\). Chebyshev and Legendre both fall to \(\sim 10^{-14}\) at modest \(N\). Evolution in that coordinate needs an implicit diffusion treatment or a formulation in the \(s\)-coordinate, where the pullback is linear.
- Lagrangian coordinate for inviscid Burgers up to but not past \(t_{\mathrm{crit}}\). Pullback error is the error of \(-\sin\xi\) for every \(t<1\).
- Cubic chart for the Whitney fold at breaking.
- \(\xi=\tan(\pi\zeta/2)\) for algebraic decay with \(\alpha\ge 1\).

## Open

Viscous Burgers was not time-marched. The diffusion column is a mesh-penalty bound, \(\Delta t\propto\Delta x^2\), on exact profiles. A shocked viscous run would test whether the transformed diffusion coefficient \(\nu/\Phi_\xi^2\), after the chain-rule zeros of a desingularized \(\tilde u\), is milder than \(1/\Delta x_{\min}^2\). The bound above is the conservative one.
