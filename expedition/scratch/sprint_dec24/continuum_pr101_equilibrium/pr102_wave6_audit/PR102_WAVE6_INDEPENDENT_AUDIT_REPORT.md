# Independent audit of continuum PR 102, wave 6

**The six equal-mass solutions all give positive four-dimensional excess flux in the stated scattering calculation.** The large angular modes approach the new thermal spectrum. Most of the excess comes from the first three modes. Equal mass survives as a classical result. The divergence has strong numerical support. A proof for the full stress tensor still needs control of high frequencies and angular momenta together across a junction of finite smoothness.

**The late affine-length ratio is exactly $1/3$ in the limit.** It can exceed one early. I find a constant-radius solution at the exact threshold for expansion, and a counterexample to the reported minimum there.

| Pinned claim | Verdict | Scope of the result |
|---|---|---|
| `ANGULAR_WAVES.md` sections 1–3, overall inference | PARTIAL | Mode equation, state factors and six numerical signs reproduced. A uniform estimate for the renormalized horizon limit is missing. |
| `ANGULAR_WAVES.md` section 2, fixed positive frequency | VERIFIED | Thermal limit for the matched vacuum. I derive and test the leading oscillating correction below. |
| `ANGULAR_WAVES.md` section 4, minimum at edge and ordinary extremal exit | FALSIFIED | The sampled edge need not minimize the excess. Exact rest at the threshold gives a constant sphere. |
| `ANGULAR_WAVES.md` sections 4–5, sign brackets | VERIFIED | Both displaced one-turn brackets and the ordinary charged-hole control. No uniqueness or full-range exclusion follows. |
| `CLOCK_WALL.md` Thm 8 and following estimate | SHARPENED_TO_PROOF | Finite length for longitudinal momentum different from zero. Universal asymptotic ratio and explicit finite-turn bounds. |
| `CLOCK_WALL.md` Thm 9 | VERIFIED | Future causal completeness with fixed positive two-sided radiation. |
| `MATTER_CLOCK.md` Thm 2 | VERIFIED | Radial null focusing up to a centre or the end of the generator in spherical Einstein gravity. |
| `MATTER_CLOCK.md` Thm 3 | VERIFIED | Rest in the auxiliary-field formulation, including the degeneracy of the clock equation. |
| `MATTER_CLOCK.md` Thm 4 | VERIFIED | Strict expansion at the stop. The metric is $C^3$ and generally fails to be $C^4$. No Israel layer. |
| `QUANTUM_ENERGY.md` Thm 1 | VERIFIED | For the stated two-dimensional model with $r_{\min}^2\ge8q$ and $\mu\ge0$, the classical lower bound holds. |
| `QUANTUM_ENERGY.md` Thm 2 | VERIFIED | Completeness for $\mu>0$ in that model. The estimates below work on the full parameter interval. |
| `QUANTUM_ENERGY.md` Thm 3 | VERIFIED | Existence by reflection and continuity. All 14 published charges reproduced. Uniqueness remains open. |
| `ROTATING_INTERIOR.md` and `CLOCK_WALL.md`, spin | PARTIAL | Reproduced the four equal-spin 5D samples. An infinite sequence in 5D and the rotating 4D limit remain unproved. |

## Evidence and conventions

The source is [commit 232730ce7c40cdebc4b7d0a4e78564d216de43be](https://github.com/Foundation-0/continuum/commit/232730ce7c40cdebc4b7d0a4e78564d216de43be), under `studies/entropic-madelung-equilibrium/`. All eight files are in [the flat archive](t0_232730ce/). I decoded the contents API responses at the requested ref and matched each Git blob ID. [Git IDs](git-blobs.tsv), [byte digests](t0.sha256) and [commit data](commit.json) accompany the files.

The [local checkouts](local-check.txt) did not contain that commit or the [eight matching objects](local-objects.txt). I used no fetch into a checkout and made no clone. The independent [verifier](verify_pr102_wave6_independent.py) neither executes nor imports the archived programs. Their source supplies comparison conventions, numerical targets and the locations of the implementation issues. The numerical methods below were written independently.

Set $G=c=M=1$ for the numerical results, with $z$ normalized by the original asymptotic Killing time. Write $H=\dot a/a=K/3+2s$, $G_r=\dot r/r=K/3-s$, $\theta=w\phi$, $w^2=2/(3E_c)$, $E=E_c\sin^2\theta$ and $K=-\sin\theta\cos\theta/w$. One turn is $\Delta\theta=\pi$. Lengths start at the first $K=0$ join, with $|p_z|=1$ for a radial null ray.

## 1. Four-dimensional waves

### Operator, state and scattering

On $ds^2=a^2(-d\eta^2+dz^2)+r^2d\Omega^2$, $d\eta=dt/a$, the scalar action has kinetic weight $r^2$ and angular weight $a^2$. Inserting $e^{ikz}Y_{\ell m}$ into $\Box\Phi=0$ gives

$$
(r^2\Phi')'+[k^2r^2+a^2\ell(\ell+1)]\Phi=0,\qquad
\psi''+[k^2+(a/r)^2\ell(\ell+1)-r''/r]\psi=0,\quad \psi=r\Phi .
$$

Primes here are conformal derivatives. In particular $r''/r=a^2[G_r(H+G_r)+\dot K/3-\dot s]$. Even $\ell=0$ sees a potential. The strictly two-dimensional conformal theory omits this term.

For $f=1-2m/r+Q^2/r^2$ and $dr_*/dr=1/f$, the exterior equation is $\psi_{,r_*r_*}+[k^2-f(\ell(\ell+1)/r^2+f_{,r}/r)]\psi=0$ in standard exterior time units. A unit wave sent out from the past horizon has reflected amplitude $\rho$ at that horizon and transmitted amplitude $T$ at infinity. The conserved current gives $|\rho|^2+|T|^2=1$.

At fixed $k$ the forbidden exterior interval contributes the WKB factor $\exp[-2\int\sqrt{V-k^2}\,dr_*]$ to $|T|^2$. Inside, $f<0$ and the large angular term raises the squared time frequency. The exterior transmission describes coupling to infinity. It is not an extra factor in the interior evolution. The interior Wronskian gives $|\alpha|^2-|\beta|^2=1$ for an initial $e^{-ik\eta}$ reaching $\alpha e^{-ik\eta}+\beta e^{ik\eta}$.

With $k>0$ write $n_j=(e^{2\pi k/\kappa_j}-1)^{-1}$. In the Hartle–Hawking state both incoming channels have occupation $n_L$. Analytic continuation across the original horizon pairs opposite momenta with squeeze amplitude $e^{-\pi k/\kappa_L}$. Only the reflected part of the partner returns, so the anomalous covariance is $\rho\sqrt{n_L(n_L+1)}$ in a common tortoise phase convention.

The annihilator transforms as $b_k=\alpha a_k+\beta^*a^\dagger_{-k}$ in a real harmonic basis. Taking its number expectation gives the paper's $2\operatorname{Re}(\alpha\beta\rho)\sqrt{n_L(n_L+1)}$ cross term. The independent code uses the equivalent positive expression

$$
n_{\rm out}=\left|\alpha\rho\sqrt{n_L}+\beta^*\sqrt{1+n_L}\right|^2+
|\alpha|^2 n_L |T|^2 .
$$

The two-sided state and the phase of $\rho$ matter. Removing the correlation, substituting the Boulware vacuum (singular at the incoming horizon), or emptying just the incoming bath changes the calculation. An evaporating Unruh state has inequivalent streams. A time reversal of the regular outgoing state would give regular outgoing data by construction, without in general giving the prescribed incoming state.

On the white side $a=C\sqrt{-f}$ with $C=a_n/(-r_ns_n)>0$. Thus $\eta=-r_*/C+\mathrm{const}$ there. The surface gravity in common units is $\kappa_R=C\sqrt{M_n^2-Q^2}/r_{+,n}^2=|\dot a|_{\rm hor}$. The sign change reverses the positive-frequency matching. Using a negative Planck temperature or dropping $C$ gives the wrong answer.

For a check on both the state and the subtraction, [Zilberman, Levi and Ori, Eqs. 6–13 and p. 3](https://arxiv.org/pdf/1906.11303) use $A=\beta$, $B=\alpha$ on ordinary Reissner–Nordström (RN). Their constant angular subtraction is exactly the integrated thermal difference since $\int_0^\infty k n_j\,dk=\kappa_j^2/24$. Their thermal sign change is near **0.9675**. The independent RN run gives $+0.000731319$ at 0.9675 and $-0.008389643$ at 0.9680 in the normalized units below.

### What diverges

Define $\mathcal D=\sum_{\ell\ge0}(2\ell+1)\int_0^\infty k(n_{\rm out}-n_R)\,dk$ and $D=24\mathcal D/\kappa_L^2$. For $u=\eta-z$, $v=\eta+z$, a null derivative kills the opposite free wave. The angular addition theorem gives $(2\ell+1)/(4\pi)$, and the continuum wave normalization is $1/\sqrt{4\pi k}$. The two number contractions yield, for a single real field,

$$
\Delta T_{uu},\Delta T_{vv}\ \longrightarrow
\frac{\hbar\mathcal D}{8\pi^2 r_{+,n}^2},\qquad
\Delta T_{\hat t\hat t}\sim\frac{\hbar\mathcal D}{4\pi^2 a^2r_{+,n}^2}
\quad(\mathcal D\ne0).
$$

Here the reference is a regular thermal state on the same final RN patch. These limits assume an admissible state difference and exchange of the frequency integral, angular sum and horizon limit. The formula follows directly for finite cutoffs away from $k=0$. The anomalous terms cancel in the leading free energy, even though the earlier anomalous covariance enters $n_{\rm out}$.

The exact dividing condition for **this leading term** is $\mathcal D=0$. Finiteness of the full flux is stronger. On a branch with $U=-e^{-\kappa_R u}\to0$ at fixed regular nonzero partner coordinate, $T_{UU}=T_{uu}/(\kappa_R U)^2$. Hence bounded crossing flux there is equivalent to $T_{uu}=O(U^2)=O(a^4)$, with the corresponding condition on the other branch. Bounded mixed component requires $T_{uv}=O(a^2)$ there. For slice energy alone the condition is $T_{uu}+2T_{uv}+T_{vv}=O(a^2)$.

A zero of the integrated moment cannot by itself impose these rates or regular angular stresses. No claim of a finite four-dimensional horizon at the two displaced zeros follows.

### Large angular momentum and the clock joins

Put $L=\ell+1/2$, $g=a/r$, $d\xi=dt/r=g\,d\eta$ and $Y=\sqrt{g}\,\psi$. The exact optical equation is

$$
Y_{\xi\xi}+(L^2+W)Y=0,\quad
W=\frac{k^2-r''/r}{g^2}-\frac14-\frac{g_{\xi\xi}}{2g}
+\frac{g_\xi^2}{4g^2}.
$$

If $d$ is the optical distance to a simple horizon, $g=\kappa_j d+O(d^3)$ and $W=(\nu_j^2+1/4)/d^2+O(1)$ with $\nu_j=k/\kappa_j$. In the layer $Ld=O(1)$ the leading solutions are $\sqrt d\,J_{\pm i\nu_j}(Ld)$. This treatment keeps the layer where a naive fast-wave expansion fails.

At entry, take $Ld\sim A e^{\kappa_L\eta}$. The normalized $J_{-i\nu_L}$ solution has phase $P/|P|$ with $P=\Gamma(1-i\nu_L)(A/2)^{i\nu_L}$. Its two oscillatory coefficients inside have modulus ratio $e^{-\pi\nu_L}$ and phases $\arg P\pm\pi/4$. The decaying exterior solution $K_{i\nu_L}$ gives $\rho\sim-P^*/P$ by its small-argument expansion. Substitution in the positive square cancels the entry mixing at leading order. A thermal number alone misses this cancellation.

On the exit side the positive local wave is proportional to $e^{i\pi/4-\pi\nu_R/2}\sqrt d\,H^{(1)}_{i\nu_R}(Ld)$ since $d$ decreases. Using
$H^{(1)}_{i\nu}=(e^{\pi\nu}J_{i\nu}-J_{-i\nu})/\sinh(\pi\nu)$ gives $|V/U|=e^{-\pi\nu_R}$ for its two horizon coefficients. Thus $|V|^2=n_R$, $|U|^2=1+n_R$, and $UV=-i/[2\sinh(\pi\nu_R)]$ when the incident phase is $e^{iLd}$.

**Leading correction from the two nonsmooth joins.** Use the fourth derivative jump derived in section 3 below. For a join $j$ let $D_j=(2-Q^2/r_j^2)/r_j^2$, $\sigma_j=+1$ on entering the clock and $-1$ on leaving. The leading jump is isotropic, so $g$ has no fourth derivative jump. In the optical coordinate,

$$
[W_{\xi\xi}]_j=-\sigma_j\frac43 w^2 D_j^3r_j^4,\qquad
b_j=-[W_{\xi\xi}]_j/16=\sigma_j\frac{(2-Q^2/r_j^2)^3}{18E_c r_j^2}.
$$

The local adiabatic frequency through third inverse order is $L+W/(2L)-(W^2+W_{\xi\xi})/(8L^3)$. Matching the value and derivative of the normalized wave across the jump gives a reflected fraction in amplitude $b_j/L^4$. Equivalently integrate the oscillatory first reflection integral $i\int W e^{-2iL\xi}d\xi/(2L)$ by parts on each smooth piece, away from the horizon layers.

Let $d_j$ be the optical distance from the join to the final horizon. It is $\arccos((r_n-M_n)/\sqrt{M_n^2-Q^2})$ for the final join and increases by $\int_{\rm wall}dt/r$ for the first. Transport to the exit adds the phase $e^{2iLd_j}$. Interference with $V$ gives the following fixed-$k$ contribution. In fact the coefficient of the conjugate local wave is $B=\sum_j b_j e^{2iLd_j}/L^4$ to this order. The linear term in $|V+B U^*|^2$ is $2\operatorname{Re}[(UV)^* B]$.

$$
\boxed{\displaystyle
(n_{\rm out}-n_R)_{\rm join,leading}=
-\frac{\sum_j b_j\sin(2Ld_j)}{L^4\sinh(\pi k/\kappa_R)} .}
$$

This is an additive asymptotic prediction for the junction contribution. At a zero of the numerator it gives no relative error estimate. It assumes the smooth RN sections carry their local regular vacuum to the required adiabatic order. The leading Bessel match alone does not prove the fourth-order remainder. At fixed nonzero $k$ the occupation approaches the new temperature, while the raw Bogoliubov coefficient can remain large.

Independent checks at $E_c=100$, one turn and $k=\kappa_L/10$ give

| $Q$ | $\kappa_R/\kappa_L$ | $n_{\rm out}/n_R$, $\ell=4$ | 8 | 12 | 16 |
|---|---|---|---|---|---|
| 0.40 | 5.209182 | 0.9650080 | 0.9996337 | 1.0000276 | 1.0000020 |
| 0.55 | 0.363375 | 1.0701361 | 0.9981867 | 0.9999742 | 1.0000059 |

For $Q=0.4,\ell=16$, $|T|^2\simeq 1.01\times10^{-100}$ while $|\beta|^2\simeq44.2$. At $\ell=50$ the predicted excess is $-1.40466\times10^{-8}$ and the measured one is $-1.40742\times10^{-8}$. At $\ell=64$ these are $-3.60902\times10^{-9}$ and $-3.57449\times10^{-9}$. The [run output](receipts/normal.stdout) gives seven tests from 32 through 92 for each charge.

### Convergence and the state qualification

* At fixed $\ell$ the static exterior potential is positive outside a nonextreme hole. A bounded zero-energy resonance would contradict the integral of $|\psi'|^2+V|\psi|^2$ between the two ends. The low-frequency reflected wave tends to $-1$. The possible $1/k$ terms in $\alpha$ and $\beta^*$ agree, from propagating real zero-frequency data. With $\rho+1=O(k)$ and $T=O(k)$ or smaller, the positive square gives $n_{\rm out}=O(1/k)$. Logarithms in a threshold expansion would still be integrable with the $k$ weight.
* At fixed $k>0$ the angular weight turns the predicted fourth inverse power into a summable third inverse power. Formally integrating this term gives $-12(\kappa_R/\kappa_L)^2\sum_j b_j\sin(2Ld_j)/L^3$ per angular number in $D$, since $\int_0^\infty k/\sinh(\pi k/\kappa_R)\,dk=\kappa_R^2/4$.
* For large simultaneous $k,L$ the join frequency is $\Omega_j^2=k^2+L^2g_j^2$. The local mixing scales as $\Omega_j^{-4}$ because the fourth derivative jump cancels in $g$. Its square is ultraviolet integrable with the three-dimensional energy weight. A sufficient uniform estimate on the occupation difference for large $k+L$ would be a constant times $(1+k+L)^{-8}+(1+k+L)^{-4}/\sinh(c k)$ with $c>0$. Each part is integrable against $k L\,dk$ and the angular sum. This estimate is a target for the joint limit, distinct from the fixed-$k$ calculation.
* Point splitting subtracts the same local singularity for two Hadamard states on the smooth final patch. A $C^3$ join does not automatically preserve that hypothesis. Power-law mixing also enters anomalous correlations **linearly**. Absolute counting for two derivatives there can be marginal, $\int p^3 p^{-4}dp$, before using phases or cancellations. See [Junker and Schrohe on adiabatic order](https://arxiv.org/abs/math-ph/0109010) and [finite regularity in an ultrastatic setting](https://arxiv.org/abs/2207.01429). Neither establishes propagation for this metric.

Consequently the blanket inference at `ANGULAR_WAVES.md` lines 30–34 needs either a controlled point-split difference through the limit or a specified smooth switching family with an estimate uniform in its width. The finite signs below agree strongly with the divergence mechanism. A finite number of waves, even with exact Wronskians, cannot certify the infinite renormalized limit.

### Numerical comparison and discrepancies

The verifier integrates the rescaled wave with a determinant-preserving fourth-order Magnus transfer using two Gauss nodes and a diagonal Padé exponential. The RN coordinate is $\log(|r-r_h|/(r_+-r_-))$ down to $-41$. The outgoing exterior solution starts at $r_{+}+(180+8\sqrt{\ell(\ell+1)})/k$ with local frequency and first amplitude derivative. The exterior correlation is omitted above $12\kappa_L$ where its thermal factor is below $5\times10^{-17}$. RN interior propagation is direct even at high frequency.

At equal mass, reflection about the exact midpoint supplies the right mode. The integration variable is $k=0.6\min(\kappa_L,\kappa_R)\sinh t$. The two grids use maximum $\ell$ of 12 and 25, step parameters 0.105 and 0.062, 7 and 11 Gauss nodes per panel, and upper frequencies 6 and 11 times the largest of the two surface gravities and the sampled maximum of $a\sqrt{E_c}$. These changes test joint sensitivity. They are not interval bounds.

| Turns | $E_c$ | $Q$ | $D$ coarse | $D$ fine | First three shares in percent |
|---|---|---|---|---|---|
| 1 | 1 | 0.888173966142 | 90.43623 | 90.44069 | 86.37, 12.86, 0.79 |
| 1 | 10 | 0.692519219104 | 3087.13335 | 3087.13347 | 85.08, 14.57, 0.33 |
| 1 | 100 | 0.494232709053 | 129436.640 | 129436.641 | 61.28, 34.86, 3.68 |
| 1 | 1000 | 0.341997566481 | 5785143.48 | 5785150.97 | 35.31, 44.28, 16.88 |
| 2 | 10 | 0.383819633630 | 36649.6572 | 36649.6585 | 37.96, 37.17, 17.95 |
| 2 | 100 | 0.189535670511 | 1293359.96 | 1293361.08 | 31.05, 31.75, 18.52 |

The worst relative grid shift was $4.93\times10^{-5}$. Maximum interior Wronskian defect was $1.37\times10^{-10}$ or less, and the exterior current residual was below $1.3\times10^{-13}$. The $\ell>16$ net contribution through 25 never exceeded 0.0063 in $D$. The quoted six positive values in `ANGULAR_WAVES.md` agree to their displayed precision.

The author's `verify_angular_waves.py` uses horizon series and a high-frequency approximation (lines 17–92), outward exterior propagation (95–134), and time stepping in the unrescaled field (168–202). I find no missing conjugation or sign in the stated expanding regime. The following distinctions matter.

1. **Charges and tolerances.** Lines 262–264 use six-decimal charges. Line 315 permits $0.1\%$ grid change, while the text reports $0.02\%$ observed. Lines 300–302 test a wider RN bracket than the prose. The independent midpoint solves and grid comparisons above avoid both ambiguities.
2. **Small numerical overstatement.** At two turns, $E_c=100$, the middle alone has $a=13.4240753168$. Thus the physical moment divided by $\max(a^2 E_c)$ is at most $1293361.08\,\kappa_L^2/(24\cdot100\cdot13.4240753168^2)=0.18687$. The lower limit 0.2 at line 60 works only after rounding. Here the physical moment is $\mathcal D$, obtained from the table's dimensionless $D$ by multiplying by $\kappa_L^2/24$.
3. **Exit branch.** Lines 181–190 and 254–259 infer $C$ from a square root with no sign guard. With $Q=0.1,E_c=30,n=1$, $r_n=0.220250029$ and $r_ns_n=+0.514411397$. The radius is shrinking. The formula would return a positive white-hole $\kappa_R\simeq32.88$ for a continuation that fails the extrinsic curvature match. This does not affect the six expanding cases.
4. **Minimum.** At one turn, $E_c=1$, the scan's first charge 0.6885 gives $D=357.77$ through $\ell=20$. The equal-mass value is 90.44. The claimed edge minimum on line 66 fails even within the reported range. The two-turn rows in the draft give the same contradiction. The physical distinction at exact threshold is derived in section 3.
5. **Displaced zeros.** The following values use the full wall, 8 nodes per panel, step parameter 0.085 and frequency multiplier 7. They support the reported sign changes under continuous dependence. The angular cutoff matters more near cancellation. A finite sign scan cannot count all roots or exclude others in the unscanned range. Positivity of occupations alone gives no such exclusion after thermal subtraction.

| $E_c$ | $Q$ | $M_n$ | $D$ through 16 | $D$ through 20 |
|---|---|---|---|---|
| 100 | 0.2060 | 0.206851 | −4526 | −4448 |
| 100 | 0.2065 | 0.207404 | 8365 | 8442 |
| 1000 | 0.1010 | 0.101756 | −1176851 | −1175702 |
| 1000 | 0.1020 | 0.102899 | 1279407 | 1280118 |

## 2. Why successive affine lengths approach one third

### Expansion and an exact bound for any late turn

For zero radiation use the constraint and the clock equation together,

$$
3s^2=E/2+(1-Q^2/r^2)/r^2,\quad
\dot\phi=3E/2+(2-Q^2/r^2)/r^2,\quad
\dot s=-Ks+(1-2Q^2/r^2)/(3r^2).
$$

At a zero of $s$ one has $r\le |Q|$ and $\dot s<0$. At whole phases $r\ge |Q|$. For $r\ge |Q|$, $|s|\ge\sqrt{E/6}$ whereas $|K|/3=\sqrt{E/6}\,|\cos\theta|$. Thus for $s>0$ the radius decreases there and for $s<0$ it increases. A fixed subinterval about half phase gives a strictly positive lower bound on the magnitude of the log-radius change, since $\dot\phi$ is bounded above.

If $s$ stayed positive, following each whole phase backwards would keep the preceding turn at $r\ge |Q|$ and force a fixed fractional decrease each turn. The lower floor forbids this. Once $s$ has crossed, start at the next whole phase. From then on $r\to\infty$ and $H\le-|s|$ drives $a\to0$. Passage of all phases follows from the estimate below for the clock, valid also at $\mu=0$.

For $r>\sqrt 2|Q|$ on this branch put $X=-ar^2s>0$. Product differentiation cancels the $Ks$ term and yields

$$
-3\dot X=a(1-2Q^2/r^2).
$$

Choose successive fixed phase cuts $t_j$, write $R_j=r(t_j)$, $X_j=X(t_j)$, $\Delta_j=X_j-X_{j+1}$, $c_j=1-2Q^2/R_j^2$ and $\lambda_j=\int_{t_j}^{t_{j+1}}a\,dt$. Monotonicity gives the finite, computable brackets

$$
\frac{3\Delta_j}{c_{j+1}}\le\lambda_j\le\frac{3\Delta_j}{c_j},\qquad
\frac{c_j}{c_{j+2}}\frac{\Delta_{j+1}}{\Delta_j}
\le\frac{\lambda_{j+1}}{\lambda_j}
\le\frac{\Delta_{j+1}}{\Delta_j}.
$$

The relative spread vanishes at least as fast as $O(Q^2/R_j^2)$. Already $\int_{t_j}^\infty a\,dt\le3X_j/c_j$ proves incompleteness for nonzero $p_z$. The momentum condition matters. A comoving timelike observer has proper time $t$. A purely angular null ray with $p_z=0$ has affine differential $r\,dt/|J_{\rm ang}|$.

### The two contributions to $\log 3$

Take a whole turn beginning at $R=R_j$ large. On a small fixed phase interval at each end let $x$ denote the positive distance in $\phi$ from that end. Set $\sigma=+1$ at entry and $-1$ at exit, $y=rx$, $u=Q^2/r^2$, $S=\sin(wx)/(wx)$, $C_x=\cos(wx)$, $B=\sqrt{3(1-u)+y^2 S^2}$, and $d\tau=dt/r$. Then

$$
-rs=B/3,\quad rK=-\sigma y S C_x,\quad
P=r^2\dot\phi=2-u+y^2 S^2,\quad
-\frac{d\log X}{d\tau}=\frac{1-2u}{B},
$$

$$
\sigma\frac{dy}{d\tau}=P-\frac{y^2SC_x}{3}+\sigma\frac{yB}{3}=F_\sigma .
$$

For $u=wx=0$ in the coefficients, put $z=y/\sqrt{3+y^2}$. Then $F_\sigma=(2+\sigma z)/(1-z^2)$. At either end traverse the integral outward from $y=0$ when computing its positive loss, reversing the integration direction for the exit. The limiting measure is

$$
\frac{dy}{\sqrt{3+y^2}\,F_\sigma}=\frac{dz}{2+\sigma z}.
$$

The substitution also controls the limit. Choose a small fixed $\delta$ and restrict to $wx\le\delta$. The limiting $F_\sigma/(1+y^2)$ has strictly positive infimum even for the minus sign. Since $u\le Q^2/R^2$ and $S,C_x=1+O((wx)^2)$, the same is true for the exact denominator for large $R$. Thus $y$ is monotone on each end and reaches at least $R\delta/w$.

The difference between exact and limiting loss densities is bounded by a constant times
$[Q^2/R^2+(wy/R)^2](1+y^2)^{-3/2}$ up to $y=R\delta/w$. Beyond this value the integrable majorant is $O(y^{-3})$. On the remaining middle interval $E$ is bounded away from zero, so $|d\log X/d\phi|=O(R^{-2})$. This proves, for fixed $Q,E_c$,

$$
\log(X_j/X_{j+1})
=\underbrace{\log(3/2)}_{\rm entry}+\underbrace{\log 2}_{\rm exit}
+O\!\left(\frac{Q^2+w^2[1+\log(R/w)]}{R^2}\right).
$$

Consequently $X_{j+1}/X_j\to1/3$, $\lambda_j\sim 2X_j$, and **$\lambda_{j+1}/\lambda_j\to1/3$** with the same order of error. A cut at half phase takes the exit contribution first and the entry contribution next. Their sum is unchanged. The same proof works at any fixed interior phase cut. There is no exception to late contraction for fixed $0<|Q|<M$, finite $E_c>0$. The onset is not uniform as parameters approach excluded endpoints.

Since $X\to0$, the remaining length from any sufficiently late cut lies between $3X$ and $3X/c$. At $Q=0.9,E_c=30$ the numerical phase-2 state has $r\simeq238762.33$, accumulated length $1.01302200$ and total **$1.09714226\,M$** after applying the tail bound. The analytic bracket at the computed state is about $2.4\times10^{-12}$ wide. That width excludes numerical integration error.

| $Q$ | $E_c$ | Ratio from three successive half-phase samples |
|---|---|---|
| 0.9 | 30 | 0.33683336 |
| 0.9 | 300 | 0.33371433 |
| 0.5 | 30 | 0.33447539 |
| 0.2 | 300 | 0.33472740 |

The first two rows use phases 0.5, 1.5, 2.5 and the others 1.5, 2.5, 3.5, matching the sampling in `verify_matter_clock.py` lines 256–269. The individual $X$ factors at $Q=0.9,E_c=30$ from phase 1 are 0.66802805, 0.50000500, 0.66666667.

**Early counterexample.** At $Q=0.1,E_c=30$ the first whole-turn lengths are 2.811728616 and 5.458653248, a ratio of 1.941386952. The half-phase convention gives 3.840100178 and 7.164769731, a ratio of 1.865776776. The shear is still positive at phase 2. The sentence after Thm 8 needs an asymptotic qualifier.

The longitudinal null Ricci contraction is $-(4/3)\sin^2\theta\,\dot\phi\,p_z^2/a^2$ in the source conventions. At half phases $\dot\phi\ge E_c$. This is unbounded along the ray despite bounded slice curvature. For a timelike geodesic with $p_z\ne0$ the same growing longitudinal boost dominates bounded trace terms. Fixed angular momentum contributes a decaying transverse speed in the slice frame.

### Steady positive streams and spin

For $\mu\ge0$, the constraint gives $r\ge r_{\min}>0$ and bounded rates. If the clock asymptotes to a finite phase, $E$ must tend to zero. Let $x$ be the distance remaining and $y=rx$. Near that phase use $|K|\le x$, $E\ge x^2/2$, and $x|s|-3s^2\le x^2/12$. Then $\dot y\le-1/r$. Bounded $y$ and the shear constraint bound $\dot r$ above, so $r$ grows at most linearly. This contradicts nonnegative $y$ since $\int dt/r$ diverges.

For $\mu>0$, $ar\ge c_0=\sqrt{2\mu/(E_c+2/r_{\min}^2)}$. Hence $dt/d\lambda=\sqrt{m^2+p_z^2/a^2+J_{\rm ang}^2/r^2}\le C r$. With $x$ now measured forward from a whole phase, $dy/d\tau\le 2+y/\sqrt3+5y^2/3<5$ up to $y=1$. Every turn supplies at least $\min(1,r_{\min}\pi/w)/5$ to $\int dt/r$, proving future completeness.

For $Q=0.9,E_c=30,\mu=10^{-4}$ I integrated in proper time with 42-digit decimal arithmetic. Taylor coefficients of $1/r,s,\sin(w\phi)/w,\cos(w\phi),\mu/(ar)^2,a,\lambda$ come from power-series convolution. Polynomial zero finding localizes each turn. The initial RN values of $a,r$ are held fixed and the constraint fixes positive $s$. This is an interior test with radiation, without an assumed smooth switch from an empty exterior.

| Turn | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| $\lambda$ | 0.872425 | 1.333108 | 1.832149 | 4.306224 | 6.588186 | 10.299878 | 14.635309 | 15.267333 |
| $r$ | 12.078 | 1.025 | 22.218 | 0.973 | 69.263 | 0.929 | 28.757 | 3.945 |

Orders 25 and 31 took 991 and 604 steps. The largest length difference was $6.71\times10^{-26}$, and the maximum monitored residual was $3.81\times10^{-27}$ or less. The proof supplies the infinite-time conclusion. The oscillating radii give no monotonic growth law.

In 5D the equal-spin sector with zero fibre momentum permits a longitudinal ray with affine differential $a\,dt/|p_z|$ after compensating frame dragging. I evolved the trace-free rates using half the projected log-scale gradient of $8/r^2-2b^2/r^4-2J^2/(rb)^4$, with multiplicities $1,2,1$ and dilution $-K\sigma_i$.

For $J=2,E_c=30$ the 5D half-phase lengths are 0.382130278, 0.619079838, 0.630089847 and 0.630409075. They match `CLOCK_WALL.md` line 131. Four values suggest convergence. The spherical proof does not carry over to two independent shears. `ROTATING_INTERIOR.md` lines 17 and 115–122 leave the 4D question open, with only one case followed to phase 1.9.

## 3. Matter, the stopped clock and the junction

### Null focusing and rest

For a two-dimensional base metric $h$ warped by a round sphere of radius $r$, $R_{ab}=R_{ab}(h)-2\nabla_a\nabla_b r/r$ on the base. Its intrinsic Ricci term is proportional to $h_{ab}$. Contracting with a radial affine null tangent gives $8\pi G T_{kk}=G_{kk}=-2r_{,\lambda\lambda}/r$. Under the null energy condition $r'$ cannot increase before a centre or termination. If $r'_0<0$, $r=0$ or an endpoint occurs within $r_0/|r'_0|$.

This forbids a smooth positive-radius reversal on those generators. A centre can also be a caustic in a regular spacetime. A global singularity argument requires the usual additional hypotheses. For minimally coupled scalars with a positive kinetic matrix $T_{kk}$ is a nonnegative quadratic form in the derivatives along the ray. A potential drops out. The running clock evades this test because its radial null stress has the opposite sign.

Write the continuous phase displacement as $x=\phi-n\pi/w$. Then $\psi'=1-\cos(2wx)=2\sin^2(wx)$, $V=-E_c\sin^4(wx)$ and $V'=-4wE_c\sin^3(wx)\cos(wx)$. All three vanish at zero. Constant $\psi$ multiplies a divergence, so the clock contributes no bulk source at rest. In particular **$\psi$ itself need not vanish**. The equation $\psi'(K-k)=0$ allows arbitrary $K$ on an interval of rest. A continuous join to the running solution with a continuous normal has $K=0$ at the join.

This uses the covariant formulation with a unit timelike auxiliary field. Solving for that field by dividing by a vanishing scalar gradient is invalid there. The rest continuation does not follow from keeping the original running equation $\dot\phi>0$ across the stop.

### Matching for $s_n<0$

At phase $n$ put $R=r_n$, $A=a_n$, $v=-Rs_n>0$. The constraint reads $3v^2=1-Q^2/R^2$. On RN take $\dot r=+\sqrt{-f}$ and $a=C\sqrt{-f}$. From $-f(R)=v^2$ and $C=A/v$ one obtains

$$
M_n=\frac{2R^2+Q^2}{3R},\qquad M_n-|Q|=\frac{(R-|Q|)(2R-|Q|)}{3R}>0.
$$

The sphere lies strictly between the two RN horizons. In the same future normal convention the induced metric is $A^2dz^2+R^2d\Omega^2$ and the mixed extrinsic curvature on the running side is $\operatorname{diag}(2s_n,-s_n,-s_n)$. On the RN side $G_r=v/R=-s_n$ and $H=-f_{,r}(R)/(2v)=-2v/R=2s_n$. Thus both fundamental forms match. The Israel tensor proportional to $[K_{ij}]-h_{ij}[K]$ vanishes. The same oriented electric flux gives no surface charge.

The radial integral $\int_R^{r_{+,n}}dr/\sqrt{-f}$ converges at the outer simple zero. With finite conserved momenta the geodesics reach the horizon in finite parameter, and the classical metric extends in regular coordinates. A geodesic with zero Killing momentum may hit the bifurcation surface. Finite passage is distinct from a claim that every angular orbit subsequently escapes to infinity.

### Smoothness one order further

Compare the running side to a local RN solution using a dummy general-relativity clock $x_{\rm GR}=-K_{\rm GR}$, with $E_{\rm GR}=2x_{\rm GR}^2/3$. Write $T=t-t_n$ and $D_n=(2-Q^2/R^2)/R^2$. The initial derivatives of both running parameters are $D_n$. Expanding the running functions gives

$$
E=\frac23 x^2-\frac29 w^2x^4+O(x^6),\qquad
K=-x+\frac23 w^2x^3+O(x^5).
$$

The shear and log-scale equations first differ in their right sides at cubic order. Thus the differences in $s,\log r,\log a$ start at fourth order, and the clock rate differs first at fourth order, so $x-x_{\rm GR}=O(T^5)$. In particular

$$
\log(a/a_{\rm GR})=\log(r/r_{\rm GR})+O(T^5)
=\frac{w^2D_n^3}{18}T^4+O(T^5).
$$

The same comparison holds at the start. The fourth derivative mismatch in each log scale is $4w^2D_n^3/3$ in magnitude. The continuous $\phi$ can have a kink, but $\psi-\psi_n=O(T^3)$ and the clock pressure vanishes quadratically. There is no distributional matter layer. This also supplies the coefficient for the optical wave calculation.

### Exact threshold

At $s_n=0$ the constraint gives $R=|Q|$, $\dot r=\dot a=0$, $A>0$. The exact ordinary electrovac evolution from these data is

$$
r(t)=|Q|,\qquad a(t)=A\cos((t-t_n)/|Q|).
$$

The two-dimensional factor has Ricci scalar $2\ddot a/a=-2/Q^2$, the sphere has $+2/Q^2$, and the electric field supports both. This is the [Bertotti–Robinson product](https://arxiv.org/pdf/hep-th/0306194#page=4). Local uniqueness of the regular homogeneous electrovac equations fixes this branch. The extremal RN exterior has no open interval with $f<0$ and cannot furnish these spacelike homogeneous data at finite $C$.

Approach the threshold from expansion with $v\downarrow0$. Then $R=|Q|/\sqrt{1-3v^2}$, $M_n=|Q|(1+v^2/2+O(v^4))$, $\sqrt{M_n^2-Q^2}\sim|Q|v$, and $C=A/v$. Thus $\kappa_R\to A/|Q|$ in the common coordinates even as the unit-normalized exterior gravity goes to zero. The distinction explains the hot samples near the edge.

The zero-shear equation for this threshold at phase $n$ is the midpoint condition for $2n$ turns. Thus its root set is precisely the set of **mirror** charges for $2n$. For $E_c=1,10,100,1000$ the one-turn thresholds found are 0.688087362856, 0.383819633630, 0.189535670511 and 0.089867339446. At two turns and $E_c=10,100$ they are 0.186045124289 and 0.073319267349. The inequality $s_n<0$ in Thm 4 protects that theorem. The exact edge is outside its domain.

## 4. The two-dimensional quantum model and equal masses

### Thms 1 and 2

For a homogeneous balanced state on a noncompact axis, conservation $\dot\rho_2+H(\rho_2+p_2)=0$ and trace $p_2-\rho_2=N\hbar\ddot a/(12\pi a)$ integrate to $\rho_2=N\hbar(\kappa_s^2-\dot a^2)/(24\pi a^2)$. The normal-ordered chiral stream is nonnegative for a translation-invariant occupation measure. This assumes a fixed vacuum subtraction and excludes a compact-axis Casimir term. It does not require independent occupation variables.

Set $q=N\hbar/(12\pi)$, $\mu=q\kappa_s^2$, $b=q/r^2$, $\rho=\mu/(ar)^2-bH^2$ and $A_2=\ddot a/a$. The constraint and spatial equations in the source normalization reduce to

$$
6s^2+2Q^2/r^4+2\rho=E+2/r^2,\quad
\dot s=-Ks+(1/r^2-2Q^2/r^4+\rho+2b A_2)/3,\quad
\dot\phi=D_0+b A_2,\quad D_0=E+3s^2+1/r^2 .
$$

The pressure correction $2bA_2$ follows from the trace. Differentiating the constraint and using conservation gives the clock equation on the running branch, extended continuously through $K=0$. With $c=\cos 2\theta$, $\dot K=-c\dot\phi$ and $A_2=H^2+\dot K/3+2\dot s$ these equations are a linear solve for $A_2$. The determinant factor is $1-(4-c)b/3$. This yields the displayed rate in `QUANTUM_ENERGY.md` lines 50–54.

Since $H^2\le 2K^2/9+8s^2$, the constraint implies

$$
(6-16b)s^2+2Q^2/r^4+2\mu/(ar)^2
\le E+(4b/9)K^2+2/r^2 .
$$

The $E$ part on the right increases up to $E_c$ because its derivative is at least $1-2b/3$. This gives $r^2\ge r_{\min}^2=2Q^2/(1+\sqrt{1+2E_cQ^2})$. For a first-crossing argument the same inequality holds on a small collar below the proposed floor, even at equality $r_{\min}^2=8q$. The bound need not be attained for a particular state. At equality of the floor the constraint would require $s=K=\mu=0$.

For $0\le b\le1/8$ eliminate $A_2$ and use $\rho\ge-bH^2$. The numerator of the clock rate over denominator $1-(4-c)b/3$ is at least

$$
(1-2b)(E+1/r^2)+3s^2+
b(4s^2-2Ks/3+K^2/9-2bH^2).
$$

The parenthesis is bounded below by $4s^2-2Ks/3+K^2/9-H^2/4=3(s-K/6)^2$. Consequently $\dot\phi\ge (6/7)(E+1/r^2)+3s^2$. This replaces the discriminant grid in `verify_quantum_energy.py` with an inequality over the full interval. All rates stay bounded and $a,r$ stay positive for finite future time.

Near an approaching whole phase use $E\ge3x^2/5$. Then $dy/d\tau\le-6/7$ since $1/3+1/12<18/35$. The argument of section 2 proves passage of every phase. On departure with $y\le1$, $|rs|^2\le49/72$ by the constraint and $|rK|\le1$. Directly bounding the displayed rate gives

$$
\frac{dy}{d\tau}\le
\frac{6+27(49/72)+9+(1+6\sqrt{49/72})/8}{3(3-5/8)}
+\frac13+\sqrt{49/72}<6 .
$$

For positive $\mu$ the same $ar$ floor proves completeness. In equilibrium with a simple incoming horizon $\mu=q\kappa_L^2>0$ for $q>0$. There is no assertion here about an extremal input or a self-consistent four-dimensional outgoing state.

| $Q$ | $E_c$ | $q$ | $\lambda(1)$ | $\lambda(4)$ | $\lambda(8)$ |
|---|---|---|---|---|---|
| 0.9 | 30 | 0.01 | 0.979325 | 11.962774 | 29.425810 |
| 0.5 | 30 | 0.01 | 3.097453 | 21.657360 | 149.871285 |
| 0.5 | 30 | 0.0001 | 3.066203 | 5.471361 | 8.960031 |

The separate acceleration solve gave a maximum normalized constraint residual below $1.81\times10^{-11}$. For a stopped classical trajectory the exact two-dimensional density has leading coefficient proportional to $\kappa_L^2-\kappa_R^2$. In the final RN patch $\dot a^2=C^2 f_{,r}^2/4=\kappa_R^2+O(a^2)$, so equality suffices for bounded slice energy in this model.

### Thm 3

At phase $n/2$ the clock has $K=0$. If also $s=0$, the involution $t\mapsto-t$, $\phi\mapsto n\pi/w-\phi$, $s\mapsto-s$ about that slice preserves the vacuum equations. Uniqueness of the running system restores $r,a$ at the end and reverses the initial shear. Thus $M_n=M$, $C=1$ and both temperatures agree. The constraint at the midpoint fixes $r=r_{\min}$ for odd $n$ and $r=|Q|$ for even $n$.

At $Q=M$ take the limit in the reduced equations for $r,s,\phi$, which have no $a$. The starting $s=0$ has $\dot s=-1/(3M^2)$, so later shear is negative. At $Q=0$ positive initial shear cannot vanish. Even if $r$ reaches zero, bounded $|\dot r|$ near zero forces $\int dt/r^2=\infty$ before that endpoint, so any fixed finite phase is attained first. Otherwise the whole-phase argument applies. Continuous dependence at the finite midpoint proves a root strictly between 0 and $M$ for each $E_c>0,n\ge1$.

The numerical solve used $r,a,rs,\lambda$ with reflected angle on alternate quadrants, an adaptive eighth-order method and a bracketed zero of $rs$. Each root was evolved across the **full** trajectory to test the reflected endpoint independently of the wave calculation.

| $E_c M^2$ | $Q_1/M$ | $Q_2/M$ | $Q_3/M$ |
|---|---|---|---|
| 1 | 0.888173966142 | 0.688087362856 | 0.536615409361 |
| 10 | 0.692519219104 | 0.383819633630 | 0.253746171371 |
| 100 | 0.494232709053 | 0.189535670511 | 0.108834833670 |
| 1000 | 0.341997566481 | 0.089867339446 | 0.045178629476 |
| 10000 | 0.234322141172 | 0.042022971840 | outside the source table |

The largest relative deviation among midpoint radius, mass and surface gravity was about $1.1\times10^{-12}$. This establishes numerical agreement at every listed charge. It leaves open uniqueness of each root and whether any asymmetric exit has equal temperature.

### What positive radiation does in four dimensions

The endless solution has no second horizon at finite proper time. Its affine completeness proof controls an integral and $ar$, while a longitudinal quantum has local frequency $|k|/a$. A fixed comoving stream has density proportional to $1/(ar)^2$ and is bounded by the constraint. Individual frequencies can grow if $a$ shrinks, and the accumulated production, vacuum polarization and interference of a four-dimensional state need not act like that fixed stream.

In particular, positivity of $|\beta|^2$ does not prove positivity of the renormalized stress or constancy of $\mu$. The stopped-hole divergence mechanism is absent on the endless branch. The late four-dimensional stress and its back-reaction remain undetermined.

## 5. Reproduction and checksums

The verifier is self-contained apart from NumPy, SciPy and a C++17 compiler. It builds an embedded CPU transfer kernel inside a temporary subdirectory of the audit directory and removes it. I used the existing `/tmp/venv-ci/bin/python3` because system isolated Python lacked the scientific packages. [Environment versions](receipts/environment.txt) record Python 3.14.8, NumPy 2.5.5, SciPy 1.18.1 and GCC 16.2.1. All integrations and checks ran locally on CPU.

From the audit directory the commands are

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
(cd t0_232730ce && sha256sum --check ../t0.sha256)
PATH=/tmp/venv-ci/bin:$PATH bash run_r4.sh
sha256sum --check receipts/r4.sha256
sha256sum --check receipts/draft.sha256
python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict PR102_WAVE6_PINGPONG_COMMENT_DRAFT.md
```

The [R4 harness](run_r4.sh) checked the syntax tree for bare assertions and ran the full verifier three times. All exited zero with empty stderr. The three stdout files are byte-identical at 4,890 bytes each. [R4 3/3 log](receipts/r4.log) and [digest file](receipts/r4.sha256) cover `-I -B`, `-I -O -B` and `-I -B -W error`.

| Artifact | SHA-256 |
|---|---|
| Independent script | `829ca219838ee8dc08579d6581f3fe788001dc0671a595bc915b8bb73be0e8a3` |
| Each complete stdout | `efabf51b559321f2b68f151eca2d3fcf1c7ebcb3f00fdc6b797b2304b4fee2e7` |
| [Local reply draft](PR102_WAVE6_PINGPONG_COMMENT_DRAFT.md) | `966f9ac876ca7e9de1b6c6746a67657d0945ef27317a396d7736e576dea24e88` |

The final draft passed [apros strict duplicate checking](receipts/apros.log) with **0 failures and 0 warnings**. No remote changes or comments were made. Completion refers to the audit. The edge findings and the outstanding uniform stress estimate qualify the scientific claims.

# VERDICT: PR102_WAVE6_AUDIT_COMPLETE
