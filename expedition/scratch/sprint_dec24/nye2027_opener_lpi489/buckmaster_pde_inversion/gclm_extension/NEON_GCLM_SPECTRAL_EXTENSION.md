# Pushing the De Gregorio Skew-Weight / Hausdorff Machine to Forced gCLM ($a\in\mathbb{R}$) & 2D Euler Kolmogorov Flow

**Scope note (equilibrium check):** For $\omega_t + a u\omega_x = u_x\omega$ ($u_x = H\omega$), $\omega_* = -\sin(nx)$ ($u_* = \sin(nx)/n$) yields $u_*'\omega_* - a u_*\omega_*' = \frac{a-1}{2}\sin(2nx)$, so $-\sin(nx)$ is an **unforced** steady state iff $a = 1$. For general $a \in \mathbb{R}$, $-\sin(nx)$ is the exact steady state of the **forced gCLM/OSW equation** $\omega_t + a u\omega_x = u_x\omega + \frac{1-a}{2}\sin(2nx)$ (direct 1D analog of forced Kolmogorov flow). Pure CPU stdlib verifier: `neon_verify_gclm_extension.py` (`python3 -I -B`, GPU idle).

## 1. Exact Closed-Form Links, Gamma Skew-Weight & Natural Space $H^{\frac{1}{2}+\frac{1}{a}}$

Linearizing $L_a\eta = C_0\eta - S H\eta - a(S/n)\eta_x + a n C_0\partial_x^{-1}H\eta$ on Fourier modes $s = |k|/n$ ($k\equiv r\bmod n$) gives:
$$o_s(a) = 1 - \frac{a}{2}\Big(s+\frac{1}{s}\Big) = -\frac{a}{2s}(s-\rho_+)(s-\rho_-), \qquad b_s(a) = \frac{a(s^2-1)}{2s}, \qquad \rho_\pm(a) = \frac{1\pm\sqrt{1-a^2}}{a}\;(\rho_+\rho_-=1).$$
The internal link product is $c_s(a) = -o_s(a)b_{s+1}(a) = \frac{a^2(s-\rho_+)(s-\rho_-)(s+2)}{4(s+1)}$, and the central link ($x=r/n, y=1-x, p=xy$) is $D(a) = b_x(a)b_y(a) = \frac{a^2(2+p)}{4}$. Because $a$ cancels from $-b_{s+1}(a)/o_s(a) = \frac{s^2(s+2)}{(s+1)(s-\rho_+)(s-\rho_-)}$, the **exact closed-form skew-weight** $w_{s+1}o_s + w_s b_{s+1} = 0$ and **exact factorization** $c_s(a) = f_s(a)f_{s+1}(a)$ are:
$$w_s(a) = \frac{\Gamma(s)^2(s+1)}{\Gamma(s-\rho_+)\Gamma(s-\rho_-)} \sim s^{1+2/a}, \qquad f_s(a) = |a|\frac{\Gamma(\frac{s+1-\rho_+}{2})\Gamma(\frac{s+1-\rho_-}{2})\Gamma(\frac{s+3}{2})\Gamma(\frac{s+1}{2})}{\Gamma(\frac{s-\rho_+}{2})\Gamma(\frac{s-\rho_-}{2})\Gamma(\frac{s+2}{2})^2} \sim \frac{|a|}{2}s.$$
- **Natural skew-symmetrized Sobolev space:** $\mathcal{H}_a = H^{\frac{1}{2}+\frac{1}{a}}(\mathbb{T})$ ($w_s(a) > 0$ globally on $s>0$ for **all $a\in(-\infty,0)\cup(1,\infty)$**, plus $s\ne 1$ at $a=1$, where $w_s(1)=(s-1)^2(s+1)$ on $H^{3/2}$ and $w_s(-1)=(s+1)/s^2$ on $H^{-1/2}$!).
- **Exact endpoint identity:** Since $\rho_+\rho_- = 1$, $f_0(a)f_1(a) = c_0(a) = a^2/2 = D(a)|_{x=0}$ identically.
- **Exact skew-breakdown window $a\in(0,1)$:** $\rho_\pm(a)$ split into two positive real roots $0 < \rho_- < 1 < \rho_+$; on $s\in(\rho_-,\rho_+)$, $c_s(a) < 0$ (symmetric links!). For $s > \rho_+$, $c_s(a) > 0$ remains skew-adjoint, permitting an exact **pollution-free infinite-tail Fredholm determinant** (`fredholm_det_gclm`). *(By contrast, naive finite-matrix truncation of $L_a$ creates severe spectral pollution — e.g. 3–5 spurious complex pairs even at $a=\pm 1$!)*

## 2. Exact Hausdorff Positivity Boundary ($|a|\le 1$) & CCF Stability Theorem

Log-differentiation of $1/f_s(a)$ via $\psi(\frac{w+1}{2})-\psi(\frac{w}{2}) = 2\int_0^\infty \frac{e^{-wu}}{1+e^{-u}}\,du$ yields the exact Laplace kernel:
$$-\frac{d}{ds}\log\frac{1}{f_s(a)} = \int_0^\infty \frac{e^{-su}}{1+e^{-u}}\,K_a(u)\,du, \qquad K_a(u) := e^{\rho_+ u} + e^{\rho_- u} - e^{-u} + e^{-2u}.$$
- **Theorem A (Exact Hausdorff Boundary):**
  1. For **$a \in [-1, 0)$**: $\rho_+ \in [-1,0)$ is real, so $e^{\rho_+ u} \ge e^{-u} \Rightarrow K_a(u) > 0\;\forall u\ge 0$. Hence $v_j(a) = 1/f_{s+j}(a)$ is **log-completely monotone (positive Hausdorff moment sequence on $[0,1]$) for ALL $s > 0$** (starting directly at $s=x,y$)!
  2. For **$a = +1$ (De Gregorio)**: $K_1(u) = 2e^u - e^{-u} + e^{-2u} > 0$, Hausdorff-positive for $s > 1$.
  3. For **ALL $|a| > 1$**: $\rho_\pm = \cos\phi \pm i\sin\phi$ ($\sin\phi = \sqrt{a^2-1}/|a|>0$), so $K_a(\pi/\sin\phi) = -2e^{\pi\cot\phi} - e^{-\pi/\sin\phi} + e^{-2\pi/\sin\phi} < 0$. Hausdorff positivity of $1/f_s(a)$ **fails for every $|a|>1$**! Thus **$a = +1$ is the unique positive parameter** where both global skew-symmetrization and Hausdorff positivity hold simultaneously.
- **Theorem B (Proved Spectral Stability at CCF $a=-1$, and Window $a\in[-1,0)$):** At $a=-1$, $f_s(-1)=(s+1)/2$, $v_j(-1) = \frac{2}{s+j+1} = \int_0^1 r^j(2r^s\,dr)$ is Hausdorff-positive for all $s>0$, giving $|R_x(z)|<1, |R_y(z)|<1$ on $\Re z>0$. Since $f_x(-1)f_y(-1)=D(-1)$ identically, $|m_x(z)m_y(z)| = \frac{D(-1)}{|R_x(z)||R_y(z)|} > D(-1)$ on all of $\Re z>0$, proving **$\sigma(L_{-1}) = i\mathbb{R}$ (unstable index $0$ on $H^{-1/2}$ for all $n\ge 2$)**! On $(-1,0)$, Theorem A gives $|R_x|,|R_y|<1$ and verified $f_x(a)f_y(a) > D(a)$ extends stability ($\sigma(L_a)=i\mathbb{R}$) across the entire interval $[-1,0)$.

## 3. Global 4-Regime Spectral Phase Diagram & Sharp $H^2$ Vanishing Cliff

| Regime of $a$ | Skew Weight $w_s>0$ | Hausdorff $1/f_s$ | Class $r=0$ RHP | Class $0<r<n$ RHP (pollution-free) | $H^2$ Unstable Dim ($n\ge 2$) |
|---|---|---|---|---|---|
| **$a\in(-\infty,-1)$** | All $s>0$ ($H^{\frac{1}{2}+\frac{1}{a}}$) | Fails ($|a|>1$) | `0` | **`1` simple real**, `0` cplx $\Rightarrow$ index $n-1$ | **`0`** ($s_{\max}<1<2$) |
| **$a\in[-1,0)$** (incl. CCF) | All $s>0$ ($H^{\frac{1}{2}+\frac{1}{a}}$) | **Holds all $s>0$** | `0` | **`0`** ($\sigma = i\mathbb{R}$, exact bifurcation at $-1$) | **`0`** |
| **$a\in(0,1)$** (sub-DG) | Breaks on $(\rho_-,\rho_+)$ | Tail $s>\rho_+$ | `1,1,2,4` ($\sim 1/a$) | **Purely real cascade** (`2..8`, `0` cplx!) | All modes in $H^2$ for $a\le 2/3$ |
| **$a\in[1,\infty)$** (DG+) | $s\ne 1$ ($a=1$), all ($a>1$) | Holds ONLY $a=1$ | `0` | **`1` simple real**, `0` cplx $\Rightarrow$ index $n-1$ | $n-1-2\lfloor n\theta_*(a)\rfloor$ ($a<a^*_{H^2}$); **`0`** ($a\ge a^*_{H^2}$) |

- **Exact Sobolev Regularity & $H^2$ Vanishing Cliff:** Growing eigenmodes decay as $|\hat\eta_{s+j}| \asymp j^{-1-\frac{1}{a}-\frac{\lambda_x}{|a|}}$, so $\eta\in H^s \iff s < \frac{1}{2} + \frac{1}{a} + \frac{\lambda_x(a)}{|a|}$. For $a \ge 1$, the $H^2$ cutoff $\theta_*(a)$ rises rapidly: $\theta_*(1) = 0.22205618$, $\theta_*(1.02) = 0.26547489$, $\theta_*(1.05) = 0.35371981$, hitting $\theta_* = 1/2$ at the **exact universal cliff $a^*_{H^2} = 1.0689465\dots$**. For all $a \ge a^*_{H^2}$, **zero $H^2$ unstable eigenmodes survive for any $n\ge 2$** despite $H^{\frac{1}{2}+\frac{1}{a}}$ index remaining $n-1$.
- **No Hopf Bifurcation in Forced gCLM:** Pollution-free winding scans across $a\in[-3,3]$ (including $a=0.25$ with 8 real roots matching total winding $+8.00$, and $a=0.99$ where a 2nd real root `0.0134` emerges from $z=0$) find **zero complex-conjugate unstable eigenvalues** anywhere on the tested grid.

## 4. Contrast: 2D Euler Kolmogorov Flow $\psi_* = -\cos(ny)$ on $\mathbb{T}_{2\pi/\alpha}\times\mathbb{T}_{2\pi}$

For horizontal mode $k_x = m\alpha$, $\beta = k_x/n$, Fourier links are $\dot c_s = -\gamma_{s-1}c_{s-1} + \gamma_{s+1}c_{s+1}$ with $\gamma_s = 1 - (\beta^2+s^2)^{-1}$.
- **Closed-form Arnold weight** $w_s = |\gamma_s| \to 1$ acts on $L^2$ (bounded operator; essential spectrum $[-i n k_x, +i n k_x]$, Carleman trivial) and equips $L_{\text{Kolm}}$ with a **Pontryagin $\Pi_{\kappa_-}$ structure**, $\kappa_- = \#\{j : \beta^2+(x+j)^2 < 1\} \in \{0,1,2\}$:
  - $\kappa_-=0$ ($\beta=1.05, x=0$): `0` roots. $\kappa_-=1$ ($\beta=0.80, x=0.25$): `1` real root, `0` cplx (Pontryagin $\Pi_1$; no Hausdorff machine needed).
  - $\kappa_-=2$ ($\beta=0.50, x=0.50$): **genuine complex Hopf pair** $z^* = 0.496446036 \pm 0.703441529 i$ (`0` real roots; residual $<10^{-11}$ at Meshalkin–Sinai CF depths `200` and `400`).
- **Why De Gregorio's Hausdorff machine stops at unbounded skew tails:** In 2D Euler, $v_j = 1/\gamma_{s+j} = 1 + \frac{1}{(s+j)^2-(1-\beta^2)}$ carries a $\delta_1$ atom ($\sum v_j^2 = \infty$, diverging $T^m 1$), even though $v_j - 1$ IS a positive Hausdorff moment sequence for $\beta<1$ (density $r^{s-1}(r^{-a_0}-r^{a_0})/(2a_0)\ge 0$). Conversely, gCLM ($a\ge 1$ or $a<-1$) has strictly positive weights ($\Pi_0$) plus a rank-2 symmetric link, explaining why Pontryagin theory fails and Hausdorff moments are uniquely decisive at $a=\pm 1$.

**Replay:** `CUDA_VISIBLE_DEVICES="" python3 -I -B neon_verify_gclm_extension.py` -> `NEON_GCLM_EXTENSION_VERIFY=ALL_PASS` (`rc=0`).
