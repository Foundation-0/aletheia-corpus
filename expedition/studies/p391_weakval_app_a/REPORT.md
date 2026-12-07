# Verification Report: `EXP-P391-WEAKVAL-APP-A` (`arXiv:2602.12266v3` Appendix A & BMV No-Go)

- **Study ID:** `EXP-P391-WEAKVAL-APP-A` (`Portal 391`)
- **Target Paper:** P. L. Saldanha, C. Marletto, and V. Vedral, *"Repulsive gravitational force as a witness of the quantum nature of gravity"*, *Phys. Rev. A* **114**, 062201 (2026), DOI `10.1103/df22-8kb6`, `arXiv:2602.12266v3` (verified verbatim against arXiv e-print source `Quantum-force-gravity-ressub.tex`)
- **Novelty Tier (`Law 4`):** **`N0`** (independent external paper verification, exact algebraic & numerical dual-oracle audit, Law-2 steelmanning, and `SOP-23` erratum triage)
- **Execution Regime:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, zero PyTorch/GPU imports, `<= 150 MiB` RSS, 100% pure Python stdlib default verifier with optional NumPy/SciPy cross-validation)
- **Verifier Script:** [`verify_p391_weakval.py`](verify_p391_weakval.py) | **Machine-Readable Results:** [`results.json`](results.json)
- **Canonical Payload Digest:** `canonical_sha256` = `08b7cbb4c428c0ebf7fa3ce0f9f1dbecf9fae178f32d31741c7bf2c6b46297f3`

---

## 1. Executive Verdict (Steelman-First Adjudication)

1. **Qualitative Physics & §IV BMV No-Go: `CONFIRMED_PASS`.**
   - The core physical claim of `arXiv:2602.12266v3` and its v3 Appendix A is **sound**: weak-value gravitational repulsion ($\delta'_{ef} \approx -100.26\,\delta_a < 0$) persists robustly when $x_A = 3W$ ($W$ and $x_A$ of the same order of magnitude).
   - Finite-width averaging of the $1/(x - x_A)^2$ force over $|\phi(x)|^2 \propto \exp(-2x^2/W^2)$ increases the single-path attractive kick by **`+9.80%`** relative to the point-mass limit ($\delta_{A,\text{pt}}/\Delta p = 1.406427e-05 \to \delta_a/\Delta p = 1.544272e-05$), while preserving the weak-value amplification ratio to within $0.002\%$ (`-100.2614` vs exact Eq. (5) `-100.263391`).
   - Under any classical/incoherent gravitational mixture (visibility $V = 0$, §IV BMV no-go), identical post-selection yields strictly attractive momentum transfer $\langle\hat{p}\rangle_{ps}^{\text{class}} = \alpha^2 \delta_a = +0.495038\,\delta_a > 0$, and full ensemble averaging over both interferometer ports strictly conserves Newtonian attraction ($P_{ps}^-\langle\hat{p}\rangle_{ps}^- + P_{ps}^+\langle\hat{p}\rangle_{ps}^+ = \alpha^2\delta_a > 0$).
2. **Appendix A Reported Numerics (`1.6e-5` and `-104`): `GENUINE_NUMERIC_DISCREPANCY` (NOT Benign Standard Rounding or Higher-Order Physics).**
   - **$\delta_a / \Delta p$ (`1.6e-5` vs exact `1.544272e-05`, offset `+3.61%`):** Under CODATA 2010/2014/2018/2022 and standard 3-sig-fig (`6.67e-11 / 1.05e-34`) or 2-sig-fig (`6.7e-11 / 1.1e-34`) constants, $\delta_a/\Delta p$ rounds to **`1.5e-5`**, NOT `1.6e-5`. Only asymmetric coarse constant truncation (e.g., `G=6.7e-11, hbar=1.05e-34` $\to 1.557\times 10^{-5}$, or `hbar=1e-34` $\to 1.627\times 10^{-5}$) rounds to `1.6e-5`.
   - **$\delta'_{ef} / \delta_a$ (`-104` vs exact `-100.2614`, offset `+3.73%`; implied $|\delta'_{ef}/\Delta p| = 1.664\times 10^{-3}$ vs exact `1.5483e-3`, offset `+7.47%`):** We prove an **Exact Algebraic Upper Bound Theorem** showing that for **every** real probe wavefunction $\phi(x)$, **every** attractive potential ($-\hbar\theta'(x) \ge 0$), **every** integration domain $D \subset \mathbb{R}\setminus\{x_A\}$, **every** constant set $(G,\hbar,M,m,T,W,x_A)$, **every** global phase offset, and **every** positive-weight quadrature rule:
     $$-\frac{\delta'_{ef}}{\delta_a} \le \frac{\alpha}{\beta - \alpha} = 100.263391 < 104.$$
     Thus `-104` is **strictly mathematically impossible** under Eq. (12)–(13) with $\beta = 1/\sqrt{2} + 0.0035$; it cannot represent a genuine finite-width enhancement beyond Eq. (5) (`-100 -> -104`). Steelmanning identifies the only plausible non-exact origins as a `~0.035%` normalization asymmetry between analytic $\phi$ and box-truncated numeric $\phi_a$ (e.g., $L \approx 1.69W$ gives `-104.084`) amplified `100x` by the small denominator $\beta - \alpha = 0.0070174$, or 3-decimal truncation $\beta = 0.707 + 0.0035 = 0.7105$ (which gives `-103.44`, though that would shift Eq. (5) as well).
3. **Self-Audit Correction (Prior Scout Report $P_{ps}$ Factor of 2):**
   - Appendix A writes the unnormalized post-selected wavefunction $\phi_{p.s.}(x) = \beta\phi(x) - \alpha\phi_a(x)$ (omitting the $1/\sqrt{2}$ from $|\Psi_f^-\rangle = (-|A\rangle + |B\rangle)/\sqrt{2}$), whose squared norm is $\|\phi_{p.s.}\|^2 = (\beta - \alpha)^2 = 4.924405e-05$. The true physical post-selection probability is $P_{ps}^- = |\langle\Psi_f^-|\Psi_i\rangle|^2 = (\beta - \alpha)^2/2 = 2.462203e-05$ (correcting the factor-of-2 conflation in `PORTAL_390_392_REPORT.md` line 78).
4. **`SOP-23` Erratum Status:** `STAGED_POLITE_NOTE_ONLY_NO_UNSOLICITED_POST` (staged in §8 below; zero external emails or posts sent).

---

## 2. Verbatim Reconstruction of `arXiv:2602.12266v3` Equations

From the arXiv e-print source `Quantum-force-gravity-ressub.tex`:

- **Initial State (Eq. 1, L70):** $|\Psi(0)\rangle = [\alpha|A\rangle + \beta|B\rangle] \otimes \int dp\,\psi(p)|p\rangle$, with $\phi(x) \propto \exp(-x^2/W^2)$, $\psi(p) \propto \exp(-p^2 W^2 / (4\hbar^2))$, exact Gaussian uncertainties $\Delta x = W/2$ and $\Delta p = \hbar/W$ ($\Delta x \Delta p = \hbar/2$).
- **Gravitational Entanglement (Eq. 2–3, L81–85):** Branch momentum kicks $\delta_j = GMmT / x_j^2$ ($j \in \{A, B\}$).
- **Post-Selected Probe State & Weak Value (Eq. 4–6, L91–108):** Post-selecting source on $|\Psi_f^-\rangle = (-|A\rangle e^{i\phi_A} + |B\rangle e^{i\phi_B})/\sqrt{2}$ yields $\psi_{p.s.}(p) \propto \beta\psi(p-\delta_B) - \alpha\psi(p-\delta_A)$ and small-kick effective momentum transfer:
  $$\delta_{ef} = \delta_B - \frac{\alpha}{\beta - \alpha}(\delta_A - \delta_B) = \delta_B + (\delta_A - \delta_B)\langle\hat{\Pi}_A\rangle_W, \qquad \langle\hat{\Pi}_A\rangle_W = -\frac{\alpha}{\beta - \alpha}.$$
- **Heisenberg Hamiltonian & Weak Value (Eq. 7–10, L115–128):** $\hat{H} = \hat{P}^2/(2M) + \hat{p}^2/(2m) - GmM/|\hat{X} - \hat{x}|$, yielding $\langle\Delta\hat{p}\rangle_W = (\beta\delta_B - \alpha\delta_A)/(\beta - \alpha) = \delta_{ef}$.
- **Appendix A Non-Asymptotic Numerical Test (Eq. 12–13, L165–171):** Setting $x_B \gg x_A$ ($\delta_B = 0$), $M = 10^{-14}\text{ kg}$, $m = 10^{-20}\text{ kg}$, $W = 0.5\,\mu\text{m}$, $x_A = 3W = 1.5\,\mu\text{m}$, $T = 1\text{ s}$, $\beta = 1/\sqrt{2} + 0.0035$, $\alpha = \sqrt{1 - \beta^2}$:
  $$\phi_a(x) \propto \exp\!\left(-\frac{x^2}{W^2}\right)\exp\!\left(\frac{-iGMmT}{\hbar(x - x_a)}\right), \qquad \delta_a = \int \phi_a^*(x)\frac{\hbar}{i}\frac{d\phi_a(x)}{dx}\,dx,$$
  with $\phi_{p.s.}(x) = \beta\phi(x) - \alpha\phi_a(x)$. Appendix A reports $\delta_a = 1.6\times 10^{-5}\Delta p$, Eq. (5) $\delta_{ef} = -100\,\delta_a$, and numerical $\delta'_{ef} = -104\,\delta_a$.

---

## 3. Oracle A: Exact Symbolic / Rational & 70-Digit Decimal Audit

### 3.1 Exact Scales, Weak Value, and Hadamard Finite Part

Using exact CODATA 2018/2022 rationals (`G = 66743/10^15`, `hbar = 1054571817/10^43`) and 70-digit `Decimal` arithmetic:

| Quantity | Exact Formula / Expression | Oracle A Exact Value | Paper Reported | Rel. Offset |
|---|---|---|---|---|
| Point-limit kick $\delta_{A,\text{pt}}/\Delta p$ | $GMmWT/(\hbar x_A^2)$ | `1.406427e-05` (`1.4064265267e-05`) | — | — |
| Dimensionless coupling $c = C/W$ | $GMmT/(\hbar W)$ | `1.2657838741e-04` | — | — |
| Origin gravitational phase $\theta(0)$ | $GMmT/(\hbar x_A)$ | `4.2192795802e-05` rad | — | — |
| Finite-width H.f.p. $\delta_a/\Delta p$ | $4c(2b D(b) - 1),\; b=3\sqrt{2}$ | **`1.544272e-05`** (`1.5442717357e-05`, 2sf: `1.5e-5`) | `1.6e-5` | **`+3.61%`** |
| Finite-width enhancement factor | $\delta_a / \delta_{A,\text{pt}}$ | `1.0980109564` (`+9.80%`) | — | — |
| Exact weak value $\langle\hat{\Pi}_A\rangle_W$ | $-\alpha/(\beta - \alpha)$ | **`-100.263391`** (`-100.2633905864`) | `-100` (Eq. 5) | `-0.26%` (benign) |
| Post-selected ratio $\delta'_{ef}/\delta_a$ | Exact Eq. (12)–(13) / Eq. (4) | **`-100.2614`** (lit.) / **`-100.2633`** (aligned) | `-104` (num.) | **`+3.73%`** |
| Implied post-selected shift $\delta'_{ef}/\Delta p$ | $(\delta'_{ef}/\delta_a)(\delta_a/\Delta p)$ | **`-1.548339e-03`** | `-1.664e-03` | **`+7.47%`** |
| Physical $P_{ps}^-$ vs unnorm. $\|\phi_{p.s.}\|^2$ | $(\beta-\alpha)^2/2$ vs $(\beta-\alpha)^2$ | `2.462203e-05` vs `4.924405e-05` | — | — |

**Mathematical Note on the Pole at $x = x_A = 3W$:** Because $\phi_a^*(x)(-i\hbar\,d\phi_a/dx)$ has real part $|\phi(x)|^2 GMmT/(x - x_A)^2$, the integral over all $\mathbb{R}$ formally diverges at the unphysical point-mass singularity $x = x_A = 3W$. However, $|\phi(3W)|^2 \propto e^{-18} \approx 1.52\times 10^{-8}$, so its exact analytical Hadamard finite part in terms of Dawson's integral $D(3\sqrt{2}) = 0.1214456255\ldots$ (computed to 70 digits via a 147-term strictly positive series with zero cancellation) is $\mathrm{H.f.p.}\,\mathbb{E}[(u-3)^{-2}] = 4(2bD(b) - 1) = 0.1220012174$, matching exact rational Taylor moments through order $u^{20}$ (`1.0980028338 / 9`) and converged truncated-domain integrals on $[-5W, 2.9W]$ to `4.46e-7` relative error!

### 3.2 Proof of the Exact Algebraic Upper Bound Theorem (`-104` Impossibility)

Let $\phi(x)$ be **any** real wavefunction normalized on domain $D$, and let $\phi_a(x) = \phi(x)e^{-i\theta(x)}$ with strictly attractive force $F(x) = -\hbar\theta'(x) \ge 0$ on $D$ (which holds for Eq. (12)'s $\theta(x) = C/(x - x_a)$ everywhere on $\mathbb{R}\setminus\{x_a\}$, since $F(x) = GMmT/(x - x_a)^2 > 0$). For $\phi_{p.s.}(x) = \beta\phi(x) - \alpha\phi_a(x)$ with $\beta > \alpha > 0$:
$$\mathrm{Re}\!\left(\phi_{p.s.}^*(x)\frac{\hbar}{i}\phi_{p.s.}'(x)\right) = -|\phi(x)|^2\,\alpha\big(\beta\cos\theta(x) - \alpha\big)\,F(x),$$
$$|\phi_{p.s.}(x)|^2 = |\phi(x)|^2\Big[(\beta - \alpha)^2 + 2\alpha\beta\big(1 - \cos\theta(x)\big)\Big].$$
Since $\cos\theta(x) \le 1$ and $1 - \cos\theta(x) \ge 0$ pointwise everywhere on $D$, integrating against any positive measure or quadrature weights $w_i \ge 0$ yields:
$$-\langle\phi_{p.s.}|\hat{p}|\phi_{p.s.}\rangle \le \alpha(\beta - \alpha)\,\delta_a\,\|\phi\|^2, \qquad \|\phi_{p.s.}\|^2 \ge (\beta - \alpha)^2\,\|\phi\|^2,$$
and therefore:
$$-\frac{\delta'_{ef}}{\delta_a} \le \frac{\alpha}{\beta - \alpha} = 100.2633905864 < 104.$$
Because $\theta(0) = 4.219\times 10^{-5}\text{ rad}$ gives $1 - \cos\theta \approx 8.9\times 10^{-10} \ll (\beta-\alpha)^2 \approx 4.92\times 10^{-5}$, the exact numerical Eq. (12)–(13) ratio sits tightly below this ceiling at **`-100.2614`** (literal Eq. 12) and **`-100.2633`** (phase-aligned Eq. 4). No value of $(G, \hbar, M, m, T, W, x_a)$, no finite-width correction, no real probe profile, and no positive-weight quadrature rule can ever exceed `100.2634` in magnitude.

---

## 4. Oracle B: Independent Numerical Quadrature, Density Matrix & Split-Step FFT

| Independent Oracle B Method | Domain / Resolution | $\delta_a / \Delta p$ | $\delta'_{ef} / \delta_a$ | Agreement vs Oracle A |
|---|---|---|---|---|
| 16-pt Composite GL (`[-5, 2.5]`) | 120 panels, literal Eq. (12) | `1.544246e-05` | `-100.2614` | `1.65e-5` rel |
| 16-pt Composite GL (`[-5, 2.9]`) | 120 panels, literal Eq. (12) | `1.544272e-05` | **`-100.2614`** | **`4.461e-7` rel** |
| 16-pt Composite GL (`[-5, 2.9]`, aligned) | 120 panels, $\theta(0)$ subtracted | `1.544272e-05` | **`-100.2633`** | exact weak-value match |
| True $|x - x_A|$ potential (`|u-3| >= 0.1`) | Symmetric pole exclusion | `1.544272e-05` | `-100.2614` | `3.4e-7` rel |
| **Bipartite Density Matrix (`384 x 384`)** | $N=192$ on `[-2.8, 2.8]`, $P = -i D_4$ | `1.544268e-05` | **`-100.2614`** (lit.) / `-100.2633` (aligned) | **`1.884e-7` rel vs GL** |
| **Split-Step Schrödinger FFT (`H = p^2/2m + V`)** | $N=512$, 40 Strang steps, $\epsilon=0.05W$, $T/\tau=0.0844$ | **`1.543841e-05`** | **`-100.2619`** (aligned) / `-100.2414` (raw) | `-0.0279%` (softening+disp.) |
| Optional NumPy/SciPy Cross-Check | `dawsn`, `quad`, `numpy.fft` | `1.544272e-05` | `-100.2614` | `hfp=3.51e-15`, `quad=4.56e-11`, `fft=5.55e-13` |

**Bipartite Density-Matrix Invariants (`384 x 384` explicit Hermitian $\rho_{SP}(T)$):**
- Hermiticity error `< 1e-14`, unit trace error `< 1e-13`, gravitationally induced source entanglement linear entropy $S_L(\rho_S) = 1 - \mathrm{Tr}(\rho_S^2) = 3.211085\times 10^{-11} > 0$.
- **Exact Two-Port Ensemble Conservation (§IV L151):** $P_{ps}^- \langle\hat{p}\rangle_{ps}^- + P_{ps}^+ \langle\hat{p}\rangle_{ps}^+ = 7.644714\times 10^{-6}\,\Delta p = \mathrm{Tr}(\hat{p}\,\rho_P(T)) = +0.495038\,\delta_a > 0$ (residual `< 1e-15`, exact algebraic residual `2e-70` in Oracle A).

---

## 5. Law-2 Steelmanning Matrix (Testing Every Plausible Source of `1.6e-5` & `-104`)

### 5.1 Physical Constant Conventions for $\delta_a / \Delta p$

| Convention | $G$ ($\text{m}^3\text{kg}^{-1}\text{s}^{-2}$) | $\hbar$ ($\text{J s}$) | $\delta_a/\Delta p$ | 2-Sig-Fig | Matches `1.6e-5`? |
|---|---|---|---|---|---|
| `CODATA_2018_2022` | `6.67430e-11` | `1.054571817e-34` | `1.544272e-05` | `1.5e-05` | No |
| `CODATA_2014` | `6.67408e-11` | `1.054571800e-34` | `1.544221e-05` | `1.5e-05` | No |
| `CODATA_2010` | `6.67384e-11` | `1.054571726e-34` | `1.544165e-05` | `1.5e-05` | No |
| `3sf_G_3sf_hbar` | `6.67e-11` | `1.05e-34` | `1.549996e-05` | `1.5e-05` | No |
| `2sf_G_2sf_hbar` | `6.7e-11` | `1.1e-34` | `1.486197e-05` | `1.5e-05` | No |
| `2sf_G_3sf_hbar` | `6.7e-11` | `1.05e-34` | `1.556968e-05` | `1.6e-05` | Yes (asymmetric rounding) |
| `3sf_G_1sf_hbar` | `6.67e-11` | `1.0e-34` | `1.627496e-05` | `1.6e-05` | Yes (1-sig-fig $\hbar$) |

### 5.2 Wavefunction Width, 3D Geometry, $\beta/\alpha$ Truncation, and Normalization Asymmetry

- **Gaussian Width Conventions:** $\phi(x) \propto e^{-x^2/(2W^2)}$ gives $\delta_a/(\hbar/W) = 1.774922\times 10^{-5}$ (misses `1.6e-5`), and $e^{-x^2/(4W^2)}$ gives `3.098230e-05`; in **all** cases $\delta'_{ef}/\delta_a$ stays at `-100.26` (never `-104`).
- **3D Spherical Gaussian (Newton Shell Theorem):** Integrating the 3D radial force reproduces the exact point limit to $1.18\times 10^{-7}$ relative (`1.406426e-05` vs `1.406427e-05`), lower than 1D `1.544272e-05`.
- **$\beta/\alpha$ Rounding Sweep:** Exact `1/sqrt(2)+0.0035` gives `-100.2634`; 4-dp `beta=0.7106` gives `-100.4595`; 3-dp `beta=0.707+0.0035=0.7105` gives `-103.4423` (still `< 103.5` and would also alter Eq. (5) away from `-100`).
- **Normalization Asymmetry Artifact:** If analytic $\phi(x)$ (normalized on $\mathbb{R}$) is subtracted from numerically renormalized $\phi_a(x)$ on a tight box $[-L, L]$, dropping just `0.072%` of probability mass at $L = 1.69W$ boosts $\alpha$ by `+0.03626%`, amplifying `100x` through $\beta - \alpha = 0.0070174$ to a spurious ratio of **`-104.084`**.

---

## 6. §IV BMV Classical-Mixture No-Go, Visibility Threshold & `R5` Negative Controls (`6/6`)

For any classical gravitational mediator (separable joint state $\rho_{SP}(T) = \sum_k p_k \sigma_S^{(k)} \otimes \tau_P^{(k)}$ with attractive branches $\mathrm{Tr}(\hat{p}\tau_P^{(k)}) \ge 0$), any source POVM $E_f$ yields a convex combination of non-negative expectations $\langle\hat{p}\rangle_{P|f} \ge 0$. Under source-path dephasing with visibility $V \in [0, 1]$, the exact conditional ratio is:
$$\frac{\langle\hat{p}\rangle_{ps}(V)}{\delta_a} = \frac{\alpha(\alpha - V\beta)}{1 - 2V\alpha\beta}, \qquad V_{\text{crit}} = \frac{\alpha}{\beta} = 0.990125 \quad (99.012476\%).$$
Thus even **`0.9875%` dephasing** completely eliminates repulsion at the Appendix A operating point (`beta = 1/sqrt(2) + 0.0035`).

| R5 Control ID | Perturbation / Classical Limit | Measured Result | Verdict |
|---|---|---|---|
| `R5_CLASSICAL_MIXTURE_BMV` | Classical incoherent mixture ($V=0$, same $\Pi_f^-$) | `+0.495038 * delta_a` (strictly attractive) | **PASS** |
| `R5_DEPHASING_BELOW_VCRIT` | `1.0%` source dephasing ($V = 0.990 < V_{\text{crit}} = 0.990125$) | `+0.006208 * delta_a` (repulsion destroyed) | **PASS** |
| `R5_PHASE_PERTURBATION_COLLAPSE` | Post-selection phase error $\gamma = 0.02\text{ rad}$ and $\pi/2$ | `-19.4793` (`0.02 rad`), `+0.495036` (`pi/2`) | **PASS** |
| `R5_POSTSELECTION_ANGLE_FLIP` | Constructive port $|\Psi_f^+\rangle = (|A\rangle+|B\rangle)/\sqrt{2}$ | `+0.497519 * delta_a` (strictly attractive) | **PASS** |
| `R5_EQUAL_PATH_DEGENERACY` | Equal gravitational paths $x_B = x_A$ ($U_B = U_A$) | `+1.000000 * delta_a` (Newtonian attraction) | **PASS** |
| `R5_UPPER_BOUND_FORBIDS_NEG104` | All physical sweeps checked against exact ceiling `100.263391` | `all_sweeps_obey_ceiling=True < 104` | **PASS** |

---

## 7. Full Main-Text Numerical & Typographical Cross-Audit

Verified directly against `Quantum-force-gravity-ressub.tex`:

1. **Line 106 (below Eq. 5) Sign Typo:** Prints $\delta_{ef} = \delta_B - (\delta_A - \delta_B)\langle\hat{\Pi}_A\rangle_W$ with Eq. (6) $\langle\hat{\Pi}_A\rangle_W = -\alpha/(\beta - \alpha)$; the minus sign should be $+$ to match Eq. (5) and Eq. (10).
2. **Line 110 (§II Example $\beta = 1/\sqrt{2} + 0.007, \delta_A = 10\delta_B$):** Exact $-\alpha/(\beta - \alpha) = -49.7539 \approx -50$, whereas full Eq. (5) including $\delta_B = 0.1\,\delta_A$ gives **`-44.6785`** $\delta_A$ (and exact $P_{ps} = 9.8982\times 10^{-5} \approx 10^{-4}$).
3. **Line 115 (Eq. 7) Kinetic Exponent Typo:** Prints $\hat{P}/(2M)$ instead of $\hat{P}^2/(2M)$.
4. **Fig. 2 Caption (L98, $\beta=0.9, \delta_B=0.1\Delta p, \delta_A=0.7\Delta p$):** Exact momentum-space Gaussian gives $\langle\hat{p}\rangle_{ps}/\Delta p = \mathbf{-0.344230}$ (weak-value approximation Eq. (5) gives `-0.463517`), confirming qualitative repulsion in the large-kick regime.
5. **§III Experimental Estimates (L141–143):** Cs BEC gives $\tau = 0.1090\text{ s}$ (`~0.1 s`), $\Delta x(2\text{ s}) = 91.84\,\mu\text{m}$ (`~100 um`), $M = 1.575\times 10^{-7}\text{ kg}$ at $T=\tau$ (`1.717e-7 kg` at $T=0.1\text{ s}$, paper `~2e-7 kg`). Heavy probe ($M=10^{-14}\text{ kg}, m=10^{-20}\text{ kg}, W=0.5\,\mu\text{m}, x_A=2\,\mu\text{m}, T=1.2\text{ s}, g=100$) gives $|\delta_{ef}|/\Delta p = 9.493\times 10^{-4}$ (`~1e-3`) and $\tau = 11.853\text{ s}$ (`~12 s`).

---

## 8. Reproducibility & Staged `SOP-23` Author Note (Not Sent)

- **Gates Passed:** `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) strictly bit-identical `stdout` across both Python 3.14 and Python 3.12 (`canonical_sha256` = `08b7cbb4c428c0ebf7fa3ce0f9f1dbecf9fae178f32d31741c7bf2c6b46297f3`), programmatic `--check-report` parity, optional `--scipy-crosscheck` (`< 5e-11`), and `aletheia audit-check --scripts --safety-scan --include-host-hygiene` (`0` findings, `r4=1/1`).
- **Staged `SOP-23` Erratum Note (DO NOT SEND WITHOUT HUMAN APPROVAL):**
  > Polite note for P. L. Saldanha, C. Marletto, & V. Vedral regarding *Phys. Rev. A* 114, 062201 (`arXiv:2602.12266v3`): Independent high-precision symbolic and numerical reproduction confirms your main physical finding and Appendix A qualitative conclusion (weak-value gravitational repulsion persists at $x_A = 3W$ with $\delta'_{ef}/\delta_a = -100.2614$, and classical mixtures remain strictly attractive). We respectfully flag two minor Appendix A numeric discrepancies and two small LaTeX typos: (1) Under CODATA $G,\hbar$, Eq. (12)–(13) yields $\delta_a/\Delta p = 1.5443\times 10^{-5}$ (vs. $1.6\times 10^{-5}$) and $\delta'_{ef}/\delta_a = -100.2614$ (vs. $-104$, noting $-\delta'_{ef}/\delta_a \le \alpha/(\beta-\alpha) = 100.2634$ holds identically for all real $\phi$ and attractive potentials); (2) Line 106 below Eq. (5) has a $-$ sign that should be $+$ to match Eq. (5)–(6), and Eq. (7) omits the exponent $2$ on $\hat{P}^2/(2M)$.
