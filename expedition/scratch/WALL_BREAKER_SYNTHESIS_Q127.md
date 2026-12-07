# `EXP-Q127` Stage-1 Synthesis & Steelman Spec — Wall-Breaker Tomography (`W1`–`W3` + Pisot vs. Period)

- **Timestamp:** `2026-12-02 03:20Z` (`SOP-12` Automatic PI Insight Capture — Zero-Drop Preregistration)
- **Novelty Tag (`Law 4`):** `N0` (default pending full-text prior-art audit on nonlinear $p$-Laplacian Calderón / $Y$–$\Delta$ inverse problems, non-Archimedean Bruhat–Tits $p$-capacity/zeta identities, and magnetic/Hall Calderón reciprocity)
- **Oracle Verification Artifact:** `scratch/wall_breaker_sanity_check.py` (`sha256:3f09da924e7150a0a6cf9e4d616ae58f3a11c067df296ec7f51be6ba04cb51e9`, pure stdlib `Fraction` + `Decimal(prec=80)`, R4 `-I -B` / `-I -O -B` / `-I -B -W error` `PASS`, `0` bare `assert`s, `audit-check --safety-scan --include-host-hygiene` `PASS`)

---

## 1. Core Structural Thesis: The Codimension-1 Blind Wall (`Law 5` Domain-Stripped)

Classical harmonic network tomography operates on a **codimension-1 degenerate submanifold** of boundary-to-boundary response operators:
1. **Quadratic / Linear Exponent ($r = 2$):** Dirichlet energy $E_2(u) = \frac{1}{2}\sum c_{ij}(u_i - u_j)^2$ admits exact Schur-complement elimination of interior nodes, rendering a hidden interior $d$-star $K_{1,d}$ **100% indistinguishable** from an interior-free complete boundary mesh $K_d$ with edge conductance $g = 1/d$.
2. **Single Archimedean Place (Static Finite Metric):** Restricting to one real metric place collapses prime-indexed ultrametric hierarchies and hides global arithmetic Euler products.
3. **Symmetric / Reciprocal 1-Probe Power ($\beta = 0$ or $P(V) = V^T I(V)$):** Diagonal quadratic power annihilates every skew-symmetric (Hall / magnetic / chiral) operator component $G_{\mathrm{skew}} = \beta J$ identically ($V^T J V \equiv 0$).
4. **Algebraic vs. Period Rigidity (`Pisot vs. Period`):** Confusing algebraic scaling ratios (Pisot eigenvalues $\theta > 1$ with all Galois conjugates $|\theta_i| < 1$, producing pure-point Bragg/Fourier locks modulo $1$) with transcendental Kontsevich–Zagier transfer periods ($\zeta(2)=\pi^2/6$, $\zeta(3)$, $\zeta(4)=\pi^4/90$, Sobolev capacities) collapses two structurally incompatible spectral classes.

Moving **infinitesimally off** this degenerate wall along four orthogonal exact-operator axes (`W1`, `W2`, `W3`, `W4`) shatters cloaking with provable, coordinate-free invariants and explicit scope obstructions.

---

## 2. Independent Exact-Oracle Verification Results (`wall_breaker_sanity_check.py`)

All nonlinear Kirchhoff equilibria below were solved **directly from scratch** (high-precision bisection, coupled tridiagonal Newton–Raphson, and exact `Fraction` tridiagonal Thomas elimination — zero closed-form shortcutting in the solvers) and cross-checked against closed-form expressions + variational optimality + R5 negative controls.

### 2.1 Candidate `W1`: $r = 2$ Is the Unique Blind Spot for $K_{1,d}$ vs. $K_d$ Cloaking (`exact` + `sampled`)

- **Setup:** Compare $K_{1,d}$ (1 hidden interior node $u_0$, unit legs) against $K_d$ (no interior node, uniform conductance $g > 0$) under nonlinear $W^{1,r}$ Kirchhoff law $\sum_j c_{ij}|u_i - u_j|^{r-2}(u_i - u_j) = I_i$, $r > 1$, via the scale-free current ratio $R(r) := I_1(V^{(B)}) / I_1(V^{(A)})$ on $V^{(A)} = (1, 0, \dots, 0)$ and $V^{(B)} = (1, -1, 0, \dots, 0)$:
  $$R_{K_{1,d}}(r) = \left(1 + (d-1)^{-1/(r-1)}\right)^{r-1}, \qquad R_{K_d}(r) = \frac{2^{r-1} + d - 2}{d - 1}.$$
- **Verified $d = 3$ ($Y$ vs. $\Delta$) Sweep** (bisection Kirchhoff solver matches closed form to $< 10^{-50}$; Kirchhoff conservation $< 10^{-50}$; strict variational energy minimum verified at every point):
  - Exact coincidence **only** at $r = 2$: $R_Y(2) = R_\Delta(2) = \frac{3}{2}$ (`Fraction` exact; verified across dense grid on $(1, 100]$).
  - Clean sign flip across $r = 2$: $R_Y(r) < R_\Delta(r)$ for all $1 < r < 2$ (`r=1.1: -3.5789e-2`, `r=4/3: -8.9919e-2`, `r=3/2: -8.9073e-2`) and $R_Y(r) > R_\Delta(r)$ for all $r > 2$ (`r=3: +4.1421e-1`, `r=4: +1.2710e+0`, `r=10: +1.0796e+2`, `r=50: +1.1708e+14`).
  - Exact gap at $r = 3$: $R_Y(3) - R_\Delta(3) = \sqrt{2} - 1 = 0.4142135623730950488016\dots$ (`|err| = 2.00e-79`).
  - Exact large-$r$ ratio limit: for general $d \ge 3$, $\lim_{r \to \infty} R_{K_{1,d}}(r)/R_{K_d}(r) = \sqrt{d-1}$; specifically for $d = 3$:
    $$\frac{R_Y(r)}{R_\Delta(r)} = \sqrt{2}\left(1 + \frac{(\ln 2)^2}{8(r-1)} + O\!\left((r-1)^{-2}\right)\right) \xrightarrow{r\to\infty} \sqrt{2} = 1.4142135623730950488\dots$$
    Bisection-verified at $r = 100$ (`1.4150717289`, $+8.58\times 10^{-4}$), $r = 1000$ (`1.4142985828`, $+8.50\times 10^{-5}$), $r = 10000$ (`1.4142220565`, $+8.49\times 10^{-6}$, $O(r^{-2})$ residual $1.80\times 10^{-11}$). General $\sqrt{d-1}$ verified at $r = 10000$ for $d \in \{4, 5, 6, 8\}$.
- **New Exact Closed-Form Discovery — Transverse Crossing Slope $S_d$ at $r = 2$:**
  $$S_d := \left.\frac{d}{dr}\!\left(R_{K_{1,d}}(r) - R_{K_d}(r)\right)\right|_{r=2} = \frac{1}{d-1}\ln\!\left(\frac{d^d}{4(d-1)^{d-1}}\right) = \frac{d\ln d - (d-1)\ln(d-1) - 2\ln 2}{d-1}.$$
  Verified against central finite differences of the bisection Kirchhoff solver ($h = 10^{-20}$) to `< 5e-42` across $d \in \{2, 3, 4, 5, 6, 7, 8\}$:
  - $d = 2$ (R5 control, series resistor): $S_2 = 0$ (exact cloaking for all $r > 1$).
  - $d = 3$: $S_3 = \frac{1}{2}\ln(27/16) = 0.26162407188227391825\dots$ (`err = 1.40e-42`).
  - $d = 4$: $S_4 = \ln(4/3) = 0.28768207245178092743\dots$ (**unique integer maximum**, `err = 3.59e-42`).
  - $d = 5$: $S_5 = \frac{1}{4}\ln(3125/1024) = 0.27892943914276219470\dots$ (`err = 4.44e-42`).
  - $d = 6$: $S_6 = \frac{1}{5}\ln(11664/3125) = 0.26341457841558750260\dots$ (`err = 4.53e-42`).
  - $d = 7$: $S_7 = \frac{1}{6}\ln(823543/186624) = 0.24741997781649541867\dots$ (`err = 4.25e-42`).
  - $d = 8$: $S_8 = \frac{1}{7}\ln(4194304/823543) = 0.23255241841880052449\dots$ (`err = 3.80e-42`).
  - **Sharp Structural Finding (Non-Monotonic yet Strictly Injective):** $S_d > 0$ for every $d \ge 3$, peaks at $d = 4$, decreases strictly as $\frac{\ln d + 1 - \ln 4}{d-1} \to 0^+$ for $d \ge 4$, and **strictly separates every integer degree $d \ge 2$** infinitesimally near $r = 2$ because $S_7 < S_3 < S_6 < S_5 < S_4$ (smallest gap $S_6 - S_3 = 0.0017905065 > 0$; $S_3 - S_7 = 0.0142040941 > 0$).
- **Asymmetric Positive-Weights Obstruction ($d = 3, r = 3$):** Matching the full boundary current vectors $I^\Delta(V) = I^Y(V)$ across the 3 probes $(1,0,0), (0,1,0), (1,-1,0)$ yields a $9 \times 3$ linear system $Ag = b$ with **exact Farkas/nullspace obstruction** $y^T A = 0$ identically and $y^T b = 10\sqrt{2} - 14 = 0.1421356237309504\dots \ne 0$, proving **no** $(g_{12}, g_{23}, g_{31}) \in \mathbb{R}^3$ (in particular none $> 0$) can match symmetric $Y$; global minimum L2 residual is `0.0646516429639804` (vs. `1.0e-80` at $r = 2$ with $g = (1/3,1/3,1/3)$). **Law-4 scope honesty:** reading only 3 single-port scalars $(I_1(1,0,0), I_2(0,1,0), I_1(1,-1,0))$ admits an asymmetric positive fit $g_{12}=(4\sqrt{2}-5)/3 \approx 0.21895$, $g_{23}=g_{31}=(23-16\sqrt{2})/3 \approx 0.12419$, which is immediately refuted by off-port current $|I_2^\Delta(1,0,0) - I_2^Y(1,0,0)| = 0.04737854$.

### 2.2 Candidate `W2`: Adelic $W^{1,r}$ Bruhat–Tits Tree Euler Product $= \zeta(r^*)$ (`exact` + `sampled`)

- **Setup:** Rooted $L$-level $p$-ary tree with $N_k = p^k$ parallel edges of metric length $\ell_k = p^{-k}$ ($W^{1,r}$ weight $w_k = \ell_k^{1-r} = p^{k(r-1)}$, layer conductance $G_k = p^{kr}$), $u_0 = 1$, $u_L = 0$, Hölder conjugate $r^* = r/(r-1)$.
- **Independent Solvers:**
  - Exact `Fraction` tridiagonal Thomas elimination (`p in {2,3,5}`, `r in {4/3, 3/2, 2}`, `L in {1,2,4,8,12}`): **`45/45` EXACT** matches to $R_{p,r}^{(L)} = C_{p,r}^{(L)\,-1/(r-1)} = \frac{1 - p^{-L r^*}}{1 - p^{-r^*}}$.
  - Coupled nonlinear tridiagonal Newton–Raphson (`p in {2,3,5}`, `r in {4/3, 3/2, 2, 3, 4}`, `L in {1,3,6,10}`): **`60/60` PASS**, max relative error `9.38e-80`, strict variational energy minimum verified at every case.
  - R5 negative control (unweighted tree $\ell_k = 1$, $p=2, r=2, L=6$): $R_{\text{unweighted}} = 63/32 \ne 1365/1024 = R_{\text{BT}}$.
- **Euler Product & Regimes** ($\prod_{p \le 20000} R_{p,r}^{(\infty)}$ over `2,262` primes vs. Euler–Maclaurin $\zeta(r^*)$):
  - $r = 4/3 \implies r^* = 4$: `prod_20k = 1.0823232337111337`, $\zeta(4) = \pi^4/90 = 1.082323233711138191$ (`rel_tail = 4.08e-15`, EM vs. $\pi^4/90$ err `1.3e-47`).
  - $r = 3/2 \implies r^* = 3$: `prod_20k = 1.2020569030149522`, Apéry $\zeta(3) = 1.202056903159594285$ (`rel_tail = 1.20e-10`, EM err `1.2e-45`).
  - $r = 2 \implies r^* = 2$: `prod_20k = 1.6449264790234337`, $\zeta(2) = \pi^2/6 = 1.644934066848226436$ (`rel_tail = 4.61e-6`, EM err `4.1e-44`).
  - $r = 3 \implies r^* = 3/2$: `prod_20k = 2.6092070661215223`, $\zeta(3/2) = 2.612375348685488343$ (`rel_tail = 1.21e-3`).
  - $r = 4 \implies r^* = 4/3$: `prod_20k = 3.5689790375089943`, $\zeta(4/3) = 3.600937750458862421$ (`rel_tail = 8.88e-3`).
  - $r \to 1^+$ ($r = 1.01 \implies r^* = 101$): $\zeta(101) - 1 = 3.9443045261 \times 10^{-31} = 2^{-101}$.
  - $r \to \infty$ (simple pole at $s = 1$): $\zeta(r^*) = (r - 1) + \gamma + O(1/(r-1))$; at $r = 10000$, $\zeta(r^*)/(r-1) = 1.000057728067$ and $|\zeta(r^*) - (r-1) - \gamma| = 7.28\times 10^{-6}$.
- **Law-5 Scope Obstruction:** Real positive $W^{1,r}$ exponents $r \in (1, \infty)$ map bijectively onto $r^* \in (1, \infty)$ — strictly the absolute-convergence half-plane $\operatorname{Re}(s) > 1$. Positive real conductances **cannot** directly continue into the critical strip $0 < \operatorname{Re}(s) < 1$ without signed/complexified (non-passive) phase weights.

### 2.3 Candidate `W3`: Symmetric vs. Antisymmetric / Hall Complementary Blindness (`exact`)

- **Setup:** 3-node boundary operator $I(V) = (G_{\mathrm{sym}} + \beta J) V$ with symmetric Laplacian $G_{\mathrm{sym}}$ (tested on both unit symmetric and general asymmetric weights $g_{12}=3/2, g_{23}=7/5, g_{31}=11/3$) and cyclic skew-symmetric zero-row-sum Hall matrix $J$ ($J^T = -J, J\mathbf{1}=0$).
- **Exact `Fraction` Results:**
  - **Quadratic Power Blindness:** $P(V; \beta) = V^T I(V; \beta) \equiv V^T G_{\mathrm{sym}} V$ (`84/84` EXACT, `0` error across all probes and $\beta$; Kirchhoff conservation & gauge shift invariance exact).
  - **Nonlinear Radial Symmetric Power $\Phi(V; \beta) = \sum |I_i V_i|$:** `14/14` EXACT $\Phi(V; \beta) = \Phi(V; -\beta)$ on symmetric probes ($V^{(A)}=(1,0,0) \implies \Phi \equiv 2$ for all $\beta$; $V^{(B)}=(1,-1,0) \implies \Phi \equiv 6$ for $|\beta| \le 3$). **Law-4 scope boundary:** on asymmetric chiral probe $V = (1, 2, 0)$, $\Phi(+1) = 6 \ne 10 = \Phi(-1)$ (confirming probe symmetry is required for $\Phi$, whereas $P(V;\beta)$ is blind on *all* probes).
  - **Antisymmetric Two-Probe Reciprocity Defect:** $D(V^{(1)}, V^{(2)}) := V^{(1)T} I(V^{(2)}) - V^{(2)T} I(V^{(1)}) = 2\beta\, V^{(1)T} J V^{(2)}$ recovers $\hat{\beta} = \beta$ with `0` error across **`42/42` EXACT** tests (both symmetric & asymmetric $G_{\mathrm{sym}}$; R5 control $\beta = 0 \implies D = 0$).

### 2.4 Axis `W4` (`Pisot vs. Period` — Operator-Spectrum Dichotomy, `Law 5` Clean)

Comparing `W2`'s period-valued adelic tree capacities ($\zeta(2), \zeta(3), \zeta(4)$) against algebraic-scaling networks exposes a sharp **spectral dichotomy** (formulated strictly via transfer operators, zero numerology):
- **Pisot Scaling Regime:** When layer dilation factor $\theta > 1$ is a Pisot–Vijayaraghavan number (algebraic integer with $|\theta_i| < 1$ for all conjugates), powers $\theta^n \bmod 1$ converge exponentially to $0$, yielding discrete pure-point diffraction / arithmetic sublattice locks.
- **Period / Adelic Regime:** Prime-indexed Bruhat–Tits capacities integrate across all places $p$ into Kontsevich–Zagier periods $\zeta(r^*)$ whose non-algebraic local-to-global entanglement requires full multi-place products and cannot be captured by a single algebraic Pisot eigenvalue.

---

## 3. `EXP-Q127` Stage-1 Steelman Protocol & Kill Gates

### Planned Stage-1 Arms (Zero-Shared-Code Oracles; Non-Claude Policy if ML/Opt Touched)
1. **Arm 1 (`arm1_nonlinear_calderon_star_mesh`):** Analytic proof (Lean 4 pure-`Init` or exact symbolic certificate) that $r = 2$ is the **unique** root of $R_{K_{1,d}}(r) = R_{K_d}(r)$ on $(1, \infty)$ for all $d \ge 3$ and that $\{S_d\}_{d \ge 2}$ is globally injective; extend numerical Kirchhoff tomography to multi-interior-node trees/planar meshes with asymmetric weights and measurement noise.
2. **Arm 2 (`arm2_adelic_bt_euler_pisot`):** Exact `Fraction` + nonlinear Newton $W^{1,r}$ Bruhat–Tits capacity suite extended to (a) Dirichlet character twists $\chi(p)$ probing $L(r^*, \chi)$ obstructions (documenting where signed weights break strict convexity), and (b) Pisot-inflation vs. prime-branching tree spectra (`W4` Pisot vs. Period falsification test).
3. **Arm 3 (`arm3_nonreciprocal_nonlinear_tomography`):** Joint $(r \ne 2, \beta \ne 0)$ nonlinear Hall–Kirchhoff inverse solver testing simultaneous recovery of hidden interior topology ($K_{1,d}$ vs. $K_d$) AND skew-symmetric magnetic coupling $\beta J$ from multi-probe boundary current data + R5 controls ($\beta = 0$, $r = 2$, single-probe power).
4. **Arm 4 (`arm4_prior_art_law4_audit`):** Full-text literature survey of nonlinear $p$-Laplacian Calderón inverse problems (Salo–Zhong, Brander–Kar–Salo, $Y$–$\Delta$ for $p$-Laplacian), $p$-adic Bruhat–Tits $p$-capacity, and magnetic/non-reciprocal electrical impedance tomography before any `N0 -> N1/N2` upgrade.

### Stage-1 Kill Gates (`KG-0..KG-6`)
- **`KG-0` (Hygiene & R4 Parity):** Pure-stdlib exact oracles (`0` bare `assert`s, `-I -B` / `-I -O -B` / `-I -B -W error` parity, `audit-check --safety-scan --include-host-hygiene` `PASS`, `0` host paths).
- **`KG-1` (`W1` Uniqueness & Slope Injectivity):** Machine-checked or exact interval proof of uniqueness of $r=2$ root for all $d \ge 3$ AND global injectivity of $S_d$; falsified if any $d \ge 3$ admits a second crossing $r \ne 2$ or $S_a = S_b$ for $a \ne b$.
- **`KG-2` (`W1` Beyond-Symmetry Robustness):** Full-DtN nonlinear separation at $r \in \{3/2, 3\}$ achieves positive Farkas/NNLS margin on asymmetric $K_{1,d}$ vs. $K_d$ (`d=3..6`) and beats $r=2$ (which has `0` separation) under R5 matched nulls.
- **`KG-3` (`W2` Adelic Exactness & Obstruction Honesty):** Exact `Fraction` + nonlinear Newton identity $R_{p,r}^{(L)} = (1 - p^{-L r^*})/(1 - p^{-r^*})$ across all tested $(p, r, L)$, explicit critical-strip obstruction logged, and `W4` Pisot vs. Period spectral separation quantified without smuggling.
- **`KG-4` (`W3` Joint Non-Reciprocal Separation):** Exact recovery of $\beta$ to `< 1e-12` (exact `0` in `Fraction` at $r=2$) under simultaneous interior-node cloaking + asymmetric $G_{\mathrm{sym}}$, while R5 1-probe power remains identically blind (`0` Fisher information in $\beta$).
- **`KG-5` (`Law 4` Novelty Accounting):** Default `N0` until full-text prior-art verification completes in Arm 4.
- **`KG-6` (`SOP-11` Independent Multi-Arch Audit):** Blinded external-CLI verification `PASS` (`0 P0 / 0 P1`) before any Stage-2 promotion or public posting.
