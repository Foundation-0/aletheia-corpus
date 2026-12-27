# Unified Wick-Bernoulli Continuum Theorem & $\varphi$-vs-$\pi$ Keystone Audit (`PI #39, #40, #42-44`)

**Verifier:** `verify_wick_continuum_phi.py` (CPU-only pure stdlib, **`0` Python floats**, `0` GPU/`lake build`, `0` bare asserts, `3x R4` stdout `687343379015`, payload `dbfd576bd1f8`).

## 1. Unified Wick-Bernoulli Operator & Sign-Flip Crossover (`PI #40, #42-44`)
Define $\mathcal{K}(\kappa; u) = (u\sqrt{\kappa}/\sin(u\sqrt{\kappa}))^2 = \sum_{n\ge 0} c_n (\kappa u^2)^n$ ($|\kappa| u^2 < \pi^2$) with exact Bernoulli coefficients $c_0=1$, $c_n = (2n-1) 2^{2n} |B_{2n}|/(2n)! > 0$: **`1, 1/3, 1/15, 2/189, 1/675, 2/10395, 1382/58046625`**.
- **Sign-Flip Crossover at $\kappa=0$ (`u=1/5`):** Elliptic Steklov ($\kappa=+1$: `1.01344068 > 1`, monotone $\searrow 1$); Flat equilibrium ($\kappa=0$: `1` identically, `0` bias); Hyperbolic `Q5`/`FPC-CAC` ($\kappa=-1$: `0.98677266 < 1`, alternating signs $\nearrow 1$, two-sided rational brackets!).
- **Exact $O(1/B^4)$ Constants:** For EIM-1 `Q5` ($\min_t f(t)\mathcal{K}(-1; t/(2B))$, $t_0=2(1-e^{-t_0})\approx 1.5936242600$, $\kappa_{\text{Q5}}=1/(t_0(2-t_0))\approx 1.5441386524$), Legendre minimizer shift $t_1^* = t_0^3/(12(t_0-1))$ flips the sign of $c_2 = +1/15$:
  $$C_4^{(\text{Q5})} = \frac{t_0^3(3 t_0 - 8)}{720(2-t_0)(t_0-1)} \approx \mathbf{-0.075010840} \quad (\text{vs Steklov } C_4^{(\text{Steklov})} = +\frac{2\pi^2}{15} \approx \mathbf{+1.3159473}!).$$
  Exact-$\mathbb{Q}$ $B^4$ remainder converges $4\times$/doubling: `B=2..64` errs `0.0103146 -> 0.0022742 -> 0.0005526 -> 0.0001372 -> 0.0000342 -> 0.0000086` (`Steklov N=100`: `1.3161534`).
- **Dissipative Equilibrium Clock-Rate Law (`mu=1/2, L=3/2, eta=1`):** $\dot{\Sigma}_k = (V(x_k)-V(x_{k+1}))/\eta \ge (1-L\eta/2)\|\nabla V(x_k)\|_2^2 \ge 0$ decays exact $\rho^{2k}=(1/4)^k$ (`21/4 -> 21/65536 = 1/16384`), vanishing **iff** $x_k = x^*$ (equilibrium).

## 2. $\varphi$-Keystone vs $\pi$-Keystone Exact-$\mathbb{Q}$ Audit (`PI #39`, Strict `Law-4`)
- **W1 (`PHI_STRICTLY_WINS` — Prefix Discrepancy & Aliasing):** On $N\in\{21,34,55,89\}$, $\{k\varphi^{-1}\bmod 1\}$ cuts star discrepancy $D_N^*$ **`0.06789 -> 0.01124`** (`100%` unique) vs rational `1/16` stuck at `16` unique (`0.22619 -> 0.10674`).
- **W2 (`PHI_STRICTLY_WINS` — Hurwitz KAM Floor, `q=1..113`):** $\min q\|q\alpha\|_{\mathbb{T}}$ is **`0.381966`** (`q=1`, $\varphi^{-2}$; `liminf=1/\sqrt{5}`) vs $\pi$ **`0.003406`** (`q=113`, `355/113`) — **`112.13x`** higher floor (rational `1/16` hits `0` at `q=16`).
- **L1 (`PHI_STRICTLY_LOSES` — `Law-4` KILL, Quadrature & Laplacian):** Integrating $\cos(2\pi x)$ on $N\in\{16,32,55,64\}$: uniform $\pi$-grid error **`0`** (`<1e-12`) vs $\varphi$-grid **`0.015185, 0.018966, 0.000192, 0.016191`** (`O(1/N)`); `N=13` 2-gap ratio **`1.61803399`** (`\varphi`) breaks circulant DFT eigenbasis.
- **L2 (`PHI_STRICTLY_LOSES` — `Law-4` KILL, Adelic Base & `V120`):** Two-base $(\pi,\varphi)$ rescaling collapses to scalar `rescale_slope_iff`; `V120` covering norm $N(2+3\varphi)=1$ (`2 \nmid 3`) blocks Niven $\pi$-rationality.

## 3. Lean-Ready Theorem Signatures for `[REDACTED_SECRET:private_org_ref]` (`Lean 4.36`, pure-`Init`)
```lean
theorem wick_bernoulli_sign_flip (u : Rat) (hu : 0 < u) (s_ell s_hyp : Rat)
    (he : s_ell = u * u) (hh : s_hyp = -(u * u)) :
    (1 + (1/3 : Rat) * s_hyp) < (1 : Rat) ∧ (1 : Rat) < (1 + (1/3 : Rat) * s_ell)
theorem q5_c4_variational_identity (t : Rat) (h1 : 1 < t) (h2 : t < 2) :
    (1 / (t * (2 - t))) * t^4 * ((1/240 : Rat) - 1 / (144 * (t - 1))) =
    t^3 * (3 * t - 8) / (720 * (2 - t) * (t - 1))
theorem dissipative_clock_rate_vanishes_iff (μ L η g2 : Rat) (hμ : 0 < μ) (hη : 0 < η)
    (hstep : L * η < 2) (hg : 0 ≤ g2) :
    ((1 - L * η / 2) * g2 = 0) ↔ g2 = 0
```
