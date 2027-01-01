# Strike 6 Tomography: `tristanbuckmaster/fluid_lean` (3,806 Files) vs `tristanbuckmaster/navier-stokes` (2,468 Files) & Forensic Audit of Live Issues `#26–#29` / `#2–#4`

> **Provenance & Read-Only Discipline (SOP-23):** Ground-truth T0 inspection of local clones at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos/{fluid_lean,navier-stokes}` plus read-only `gh issue view` / `gh api` snapshots. Zero upstream writes, issues, comments, or PRs were created.

---

## 1. Full T0 Anatomy: `fluid_lean` vs `navier-stokes`

### 1.1 Exact Repository Census

| Repository & T0 Commit | Total Files (incl. `.git`) | Non-`.git` Files | `.lean` Files | Lean LoC | Lean Toolchain / Mathlib | Comparator Configs & `enable_nanoda` | `sorry` Locations | Custom `axiom` / `native_decide` |
|---|---:|---:|---:|---:|---|---|---|---|
| `fluid_lean` (`d012468`, 2026-09-08) | **3,806** | 3,777 | 3,748 | 1,811,649 | `v4.32.2` / Mathlib `v4.32.0` (`81a5d257`) | 3 (`comparator.json` per subproject), all `enable_nanoda: true` | **3 files ONLY**: the 3 `Challenge.lean` files | **0** / **0** |
| — `boussinesq-blowup/` | — | 1,462 | 1,452 | 484,717 | `v4.32.2` | `comparator.json` (1 thm), `Challenge`/`Solution` in `defaultTargets` | `Challenge.lean` only | 0 / 0 |
| — `affinecore/` | — | 1,192 | 1,183 | 352,104 | `v4.32.2` | `comparator.json` (1 thm), **NOT in `defaultTargets`** (`#2`) | `Challenge.lean` only | 0 / 0 |
| — `euler-blowup/` | — | 1,123 | 1,113 | 974,828 | `v4.32.2` | `comparator.json` (1 thm), `Challenge`/`Solution` in `defaultTargets` | `Challenge.lean` only | 0 / 0 |
| `navier-stokes` (`04d6f97`, 2026-12-31) | **2,468** | 2,439 | 2,271 | 616,060 | `v4.33.1` / Mathlib `0df444a3` | 6 `comparator*.json` (19/27 thms), all `enable_nanoda: false` | **10 files ONLY**: the 10 `*Challenge.lean` / `CellLayerTheorems.lean` files | **0** / **0** |

*Note:* `navier-stokes` additionally ships `certificate/nsorbit/` (154 files: 145 `.py`, 4 `.cu`, 4 `.cuh`, 1 `README.md`) and `paper/finite-time-blow-up-navier-stokes.pdf` (89 pages, 31 Dec 2026 revision). The 1.4 TB numerical certificate data is hosted externally on Hugging Face and verified on 8× NVIDIA H200 GPUs.

---

### 1.2 Exact PDE Theorems Formalized in `fluid_lean`

A decisive finding of the T0 excavation is that **none** of the three subprojects of `fluid_lean` formalize continuous self-similar blow-up (à la Elgindi or Chen–Hou). Instead, all three formalize **finite-time blow-up for inviscid fluids driven by smooth, compactly supported, uniformly space-time bounded forcing** (`SmoothForce`), built via a **discrete superexponential multi-scale `Staircase` / stratified-layer cascade** ($t_n \uparrow T$, $A_{n+1} \ge q^n A_n$), together with uniqueness in the finite-energy Lipschitz weak-solution class (`InLipschitzClass` / `InLipschitzClass3`):

1. **`boussinesq-blowup` (`boussinesq_smooth_force_blowup`, `Challenge.lean:66–80`):**
   - **PDE:** Forced 2D inviscid Boussinesq on $[0, T) \times \mathbb{R}^2$, for **every** buoyancy constant $\kappa > 0$:
     $$\partial_t \theta + (u \cdot \nabla)\theta = f_\theta, \qquad \partial_t u + (u \cdot \nabla)u + \nabla p = \kappa \theta e_2 + f_u, \qquad \nabla \cdot u = 0.$$
   - **Certified properties:** Classical $C^\infty$ finite-energy solution on $[0,T)\times\mathbb{R}^2$; odd parity `InClassP` ($\theta(-x)=-\theta(x)$, $u(-x)=-u(x)$) for solution and forcing; compactly supported $(\theta_0, u_0)$; `SmoothForce` $(f_\theta, f_u)$ vanishing outside a fixed ball with every iterated space-time derivative bounded up to $T$; uniform temperature bound $|\theta(t,x)| \le M$; gradient blow-up $\exists g(t) \to +\infty$ with $\|\nabla\theta(t,x)\| \ge g(t)$ (`g τ = S.A (S.stage τ) / 2`); vorticity limsup blow-up $\limsup_{t\uparrow T}\|\mathrm{curl}_2\,u(t)\|_\infty = +\infty$; membership and uniqueness in `InLipschitzClass` on every $[0, T']$, $0 < T' < T$.
   - **Proof machinery:** `BoussinesqBlowup/S0..S7` + `vendor/cm24-r2/` (36 modules: Calderón–Zygmund/kernel, transport, Lipschitz uniqueness) + **1,291 files under `BoussinesqBlowup/Num/`** (~1,200 machine-generated interval-arithmetic certificates `SB0..SB7` / `DAll` proving `LandingWindowsODE` **inside the Lean kernel** via `decide +kernel`, zero `native_decide`).

2. **`euler-blowup` (`euler_smooth_force_blowup`, `Challenge.lean:56–67`):**
   - **PDE:** Forced 3D incompressible inviscid Euler on $[0, T) \times \mathbb{R}^3$:
     $$\partial_t u + (u \cdot \nabla)u + \nabla p = f, \qquad \nabla \cdot u = 0.$$
   - **Construction mechanism:** Lifts the 2D Boussinesq staircase cascade into a **3D axisymmetric vortex ring with swirl** on a solid torus $T_R$ centered at radius $r_0$ (`EulerBlowup/Ring/`, 59 modules; `EulerBlowup/Ring3D/`, 12 modules), where **angular momentum (swirl circulation)** $\Gamma = x_1 u_2 - x_2 u_1$ (`angMom`) plays the exact dynamical role of temperature $\theta$ in 2D Boussinesq!
   - **Certified properties:** Classical $C^\infty$ finite-energy 3D Euler solution; compactly supported $u(0)$; `SmoothForce` $f$; vorticity magnitude blow-up $\|\mathrm{curl}_3(u(\tau))\|_\infty \to +\infty$ as $\tau \uparrow T$; **Beale–Kato–Majda integral divergence** ($\forall M,\,\exists T' < T$ and integrable minorant $g \ge 0$ with $\int_0^{T'} g \ge M$, so $\int_0^T \|\omega(t)\|_\infty\,dt = +\infty$); membership and uniqueness in `InLipschitzClass3`.
   - **Proof machinery:** Shares the 2D Boussinesq `S0..S7` + `vendor/cm24-r2` + **878 kernel-decided interval-arithmetic files under `EulerBlowup/Num/`** (`LandingWindowsW`), plus 3D Biot–Savart / Bogovskiĭ annulus / ring lifting (`EulerBlowup/Ring3D/Final.lean`). The internal theorem `EulerBlowup.Num.Cert.theorem01prime` proves the strictly stronger 18-conjunct `EulerBlowup.Ring.Theorem01prime_Statement'`, then `Solution.lean:19–22` instantiates `r₀ = 1` and drops 10 of its fields (the subject of Issue `#4`).

3. **`affinecore` (`forced_boussinesq_affine_core_blowup`, `Challenge.lean:270–271` / `AffineCore.External.Theorem1`):**
   - **PDE:** Forced 2D inviscid Boussinesq ($\kappa = 1$) issuing from **explicit** initial data:
     $$\theta_0(x) = -\frac{A_0}{N_0}\sin(N_0 x_2)\chi_0(x), \quad N_0 = \left\lceil \frac{\sqrt{A_0}}{2}\right\rceil, \quad u_0 \equiv 0,$$
     for **every** $A_0 \ge 1$ and **every** radial smooth compactly supported cutoff $\chi_0$ with $\chi_0 \equiv 1$ on $B_2(0)$.
   - **Certified properties:** Same classical solution, odd parity, fixed single ball containing supports of $(\theta, \mathrm{curl}_2 u, f_\theta, f_u)$, explicit **2D Biot–Savart recovery** $u(t) = \nabla^\perp((2\pi)^{-1}\log|\cdot| * \mathrm{curl}_2 u(t))$, pressure normalization $p(t,0)=0$, bounded $|\theta|$, $\|\nabla\theta(t)\|_\infty \to +\infty$, $\limsup_{t\uparrow T}\|\mathrm{curl}_2 u(t)\|_\infty = +\infty$, and `InLipschitzClass` uniqueness.
   - **Major proof-architecture evolution:** **Zero numerical or interval-arithmetic certificates!** Every constant in `AffineCore/Statement/Schedule.lean` (`beta = 1/8`, `suppExp = 3`, `thetaStarExp = 7/8`, `DesignParams`) is kept as a symbolic letter, and all finite order inequalities between letters are discharged inside Lean by exact rational arithmetic (`AffineCore/Leaves/` 21 modules, `AffineCore/Proofs/` 410 modules, `AffineCore/Framework/` 440 modules, vendored `vendor/ChainPlanar/` 66 modules).

---

### 1.3 Structural & Proof-Machinery Comparison: `fluid_lean` vs `navier-stokes`

| Axis | `fluid_lean` (`boussinesq-blowup`, `euler-blowup`, `affinecore`) | `navier-stokes` (`Breakdown` + `certificate/nsorbit`) |
|---|---|---|
| **PDE & Forcing** | **Forced** inviscid 2D Boussinesq ($\nu=0$) & **forced** inviscid 3D Euler ($\nu=0$) | **Unforced** viscous 3D Navier–Stokes ($\nu > 0$) on $\mathbb{R}^3$ & $\mathbb{T}^3$ (plus unforced fractional NS $\nu(-\Delta)^\alpha$, $1 < \alpha < 5/4$, $\alpha = 501/500$) |
| **Scaling Law** | Free 2-parameter inviscid scaling $(x, t, u) \mapsto (\lambda x, \lambda^{1+\alpha} t, \lambda^{-\alpha} u)$ for **any** $\alpha$; permits arbitrary continuous self-similar exponents *and* forced multi-scale staircases | Viscosity $\nu > 0$ **uniquely locks** $2\alpha+1 = \alpha+2 \implies \alpha = 1$ (parabolic scaling $t \sim x^2$, $u \sim (T-t)^{-1/2}$, $\|\nabla u\|_{L^2} \sim (T-t)^{-1/4}$); fractional NS locks $\alpha = 2s-1$ |
| **Blow-Up Profile Geometry** | Discrete superexponential `Staircase` cascade ($t_n \uparrow T$, $A_{n+1} \ge q^n A_n$) planted by $C^\infty$ forcing; **no blow-up rate certified** | **Backward (rotated) discretely self-similar (DSS)** profile $W(s+P, y) = R W(s, R^{-1} y)$ with $P \approx 0.36$, 19-fold azimuthal + $\pi$-flip symmetry $\Gamma$, half-period twist $m=2$, $R = R_{\pi/19}$. Steady continuous SS ($\partial_s W = 0$) is ruled out by Nečas–Růžička–Šverák / Tsai! |
| **Linearized Coercivity / Energy** | Direct Lagrangian/Eulerian transport + Biot–Savart / Calderón–Zygmund estimates along the planted staircase | Weighted $H^2$/$H^1$ energy $|u|_w^2 = \int (|\Delta u|^2 + w|\nabla u|^2)\,dy$ ($w_* = 39/50$), skew mode-multiplier $M v = -\Delta v + i\sum \mathrm{sgn}_p(\iota)\lambda_p \mathrm{curl}\,\hat{v}_\iota + \dots$, finite-rank actuator/pin bordering, Schur-complement tree elimination (`CellLayerData`, `CellSystemCondition`) |
| **Nonlinear Closure** | Iterative stage-by-stage construction (`S0..S7` / `Protocol`) | Paper: Schauder–Tychonoff fixed point (`Prop. 7.10`). Lean: Banach contraction in held norm + box fixed-point theorem (`FixedPointBox.lean`), followed by weak-to-strong regularity / finite-codimension Lyapunov–Perron stability (`BreakdownOnSpace`, `BreakdownOnTorus`) |
| **Certificate Verification Boundary** | **100% inside Lean kernel:** `boussinesq-blowup` & `euler-blowup` use kernel `decide +kernel` over exact rationals/fixed-point tables; `affinecore` uses purely symbolic rational inequalities | **Split trusted base:** Lean proves `CellSystemCondition → BreakdownOnSpace ∧ BreakdownOnTorus` (zero certificate data in Lean); external 154-file Python/CUDA/Arb program `nsorbit` verifies the 1.4 TB certificate on 8× H200 GPUs (FP64 + double-double + 200-bit Arb + CRT integer matrix products) |
| **Comparator & Kernel Replay Hygiene** | `enable_nanoda: true` in all 3 `comparator.json`; 1 theorem per subproject; `affinecore` comparator pending (`#2`); `euler-blowup` `Challenge` weakens library theorem (`#4`) | `enable_nanoda: false` in all 6 `comparator*.json`; 19/27 theorems covered (`#26`); `CellLayerChallenge.lean` never passed to comparator (`#26`); Nov 20 patch not rebuilt before repo assembly |

---

## 2. Surgical Forensic Audit of Live Upstream Issues

### 2.1 `navier-stokes` Issue `#26` — Comparator Gaps (8 Unchecked Theorems & `CellLayerChallenge.lean`)

**Verdict: BOTH GAPS CONFIRMED PROCEDURALLY — WITH ZERO ACTUAL DEFINITIONAL DRIFT IN `CellLayerChallenge.lean` AND 100% EXACT SIGNATURE MATCH FOR ALL 5 AUXILIARY FACTS.**

1. **Exact Census of All 27 Exported Theorems (`Solution.lean` & `scripts/PrintAxioms.lean`):**
   - `Solution.lean` defines **27** theorems, matching the **27** `#print axioms` commands in `lean/scripts/PrintAxioms.lean`.
   - The 6 shipped `comparator*.json` files check exactly **19** unique theorems (`comparator.json`: 3, `comparator-certificate.json`: 9, `comparator-cell-layer.json`: 3, `comparator-fractional.json`: 2, `comparator-fractional-certificate.json`: 1, `comparator-fractional-cell-system.json`: 1; all with `"enable_nanoda": false`).
   - *(Precision check on `#26`'s text: `#26` states "all 21 theorem names checked against scripts/PrintAxioms.lean" — `21` counts the theorems listed in the 3 modified/added JSONs of `#26`'s patch (`16 + 2 + 3 = 21`); adding the 6 unchanged theorems in the other 3 JSONs gives all **27** declarations in `PrintAxioms.lean`.)*
   - The **exact 8 unchecked theorems** (matching `lean/NOTICE` §7):

   | # | Fully Qualified Theorem Name | Kind | Challenge File Presence | Exact Type Signature Match vs `Solution.lean` |
   |---|---|---|---|---|
   | 1 | `Breakdown.isExtendedCertificate_withUnitWeight` | Auxiliary | `ExtendedCertificateChallenge.lean:257` | **EXACT MATCH (`True`)** |
   | 2 | `Breakdown.isExtendedCertificate_atProfile` | Auxiliary | `ExtendedCertificateChallenge.lean:261` | **EXACT MATCH (`True`)** |
   | 3 | `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm` | Auxiliary | `ExtendedCoerciveChallenge.lean` | **EXACT MATCH (`True`)** |
   | 4 | `Breakdown.CoerciveWeak.vortGradMap_secondDerivField` | Auxiliary | `ExtendedCoerciveChallenge.lean` | **EXACT MATCH (`True`)** |
   | 5 | `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak` | Auxiliary | `ExtendedCoerciveChallenge.lean` | **EXACT MATCH (`True`)** |
   | 6 | `Breakdown.certificate_breakdown_on_space` | Consequence | **None** (`Solution.lean:295` only) | 1-line composition `breakdown_on_space_of_weak (certificate_orbit h)` of two comparator-checked theorems |
   | 7 | `Breakdown.extended_certificate_breakdown_on_space` | Consequence | **None** (`Solution.lean:298` only) | 1-line composition `breakdown_on_space_of_weak (extended_certificate_orbit h)` of two comparator-checked theorems |
   | 8 | `Breakdown.fractional_certificate_breakdown` | Consequence | **None** (`Solution.lean:301` only) | 1-line pair of `fractional_breakdown_on_{space,torus}` applied to `fracCertificate_profile` (all 3 comparator-checked) |

2. **Structural Gap (`CellLayerChallenge.lean` vs `Breakdown/CertCell/StatementDefs.lean`):**
   - `comparator-cell-layer.json` specifies `"challenge_module": "CellLayerTheorems"`, which imports the library's own `Breakdown.CertCell.StatementDefs` rather than the self-contained 7,086-line `CellLayerChallenge.lean`. Thus no comparator run has machine-checked that `CellLayerChallenge.lean`'s repeated definitions are definitionally equal to the library's.
   - **Full Declaration-Level Audit Result:** We parsed and normalized all **787** non-final declarations in `CellLayerChallenge.lean` (every `def`, `abbrev`, `structure`, `inductive`, `theorem`, `lemma`, `instance` prior to the 3 `*_of_cell_system_condition` `sorry` theorems) and compared them against `Breakdown/CertCell/StatementDefs.lean` (6,263 lines) and its imported `Breakdown/FracCell/*` modules:
     - **Exact body match in library:** **`787 / 787` (100.00%)**
     - **Body differs from library:** **`0`**
     - **Missing from library:** **`0`**
     - **Line-level diff:** All **5,393 consecutive lines** from `StatementDefs.lean:851–6243` (`CellLayerChallenge.lean:1655–7047`, encompassing every cell-layer condition and all 3 Nov 20 patch modifications, including `(|order| + 1/2)^2` at `CLC:3584 / SD:2780`, nonneg cell constants, and `modelLabels` at `CLC:5753 / SD:4949`) are **byte-for-byte identical**. Every inserted line in `CLC:1–7045` appears verbatim in `Breakdown/{FracCell,FracCert,Cert}` (`0` unmatched lines).
   - **Bottom line on `#26`:** Zero actual definitional drift exists in the shipped files, and the 3 consequences are trivial compositions of already-checked theorems; nevertheless, `#26`'s procedural recommendation (add all 8 theorems + `comparator-cell-layer-challenge.json` + rebuild the Nov 20 patched tree) is strictly good formal-verification hygiene.

---

### 2.2 `navier-stokes` Issue `#27` — `small_third` Weakening & Silent $\varepsilon \le 1$ Hypothesis

**Verdict: THREE-LAYER BOMBSHELL — SILENTLY FIXED IN THE 31 DEC 2026 PAPER (`04d6f97`), REAL ABSTRACT GAP AT `ad53419` WHEN $\varepsilon > 1$, AUTOMATICALLY SATISFIED BY APPENDIX B ($\varepsilon < 0.0075$) AND THE SHIPPED CERTIFICATE ($\varepsilon = 59/250000 = 2.36 \times 10^{-4}$).**

1. **Layer 1 — Ground-Truth Resolution in `04d6f97` (31 Dec 2026 paper, p. 35):**
   - Issue `#27` audited commit `ad53419` (20 Nov 2026), where eq. `(7.27)` sat on p. 33 and reportedly wrote the actuator term linearly as $(4 S_{\max}/m)\cdot (2 b_*/\omega)\varepsilon$.
   - Direct high-resolution inspection of the current T0 HEAD paper (`04d6f97`, 31 Dec 2026, **p. 35**) shows that eq. `(7.27)` **now reads**:
     $$4\varepsilon^2\left[\frac{1}{w_*} + \frac{2 S_{\max}}{m} c_3\right] + \frac{4 S_{\max}}{m}\varepsilon\left[\delta_{\max} + 2 c_w \varepsilon M + \frac{2 b_*}{\omega}\varepsilon\right] \le M^2.$$
   - Compare term-for-term with Lean `small_third` (`ExtendedCertificateChallenge.lean:183–186`, `CellLayerChallenge.lean:6946–6949`, `CertificateChallenge.lean:207–210`) and `certificate/nsorbit/checks/clauses.py:293–295`:
     $$4\left(\frac{1}{w} + 2\frac{P_{\max}}{\text{twist}}c_{\text{form}}\right)\varepsilon^2 + 4\frac{P_{\max}}{\text{twist}}\varepsilon\left(\delta_{\max} + 2 c_w \varepsilon M + 2\frac{b_*}{\omega}\varepsilon\right) \le M^2.$$
   - **All three (`04d6f97` paper, Lean `small_third`, and `nsorbit` `clauses.py`) are 100% algebraically identical!** Moreover, the quadratic factor $\frac{2 b_*}{\omega}\varepsilon$ inside the bracket is the mathematically native term produced by Proposition 7.9 (p. 42) + Proposition 7.10 (p. 43), because $\|v\|_w \le 2\varepsilon$ AND $|\beta| \le 2\varepsilon/\omega$ yield $(2S_{\max}/m)(b_* |\beta|)\|v\|_w \le (4S_{\max}/m)\varepsilon \cdot (2b_*/\omega)\varepsilon = (8S_{\max}/m)(b_*/\omega)\varepsilon^2$. Thus the Nov 20 linear term was a paper typo silently corrected in `04d6f97` (even though Issue `#27` remains open on GitHub).

2. **Layer 2 — Abstract Logical Gap Analysis (for the `ad53419` Linear `(7.27)`):**
   - Let $\mathrm{LHS}_{\mathrm{quad}}(\varepsilon) - \mathrm{LHS}_{\mathrm{lin}}(\varepsilon) = 8\,(S_{\max}/m)\,(b_*/\omega)\,\varepsilon(\varepsilon - 1)$.
   - For $S_{\max}/m \ge 0$, $b_*/\omega \ge 0$, $\varepsilon \ge 0$:
     - If **$\varepsilon \le 1$**: $\varepsilon(\varepsilon - 1) \le 0 \implies \mathrm{LHS}_{\mathrm{quad}} \le \mathrm{LHS}_{\mathrm{lin}}$, so linear `(7.27)` implies quadratic `small_third`.
     - If **$\varepsilon > 1$** (with $S_{\max}/m > 0$, $b_*/\omega > 0$): $\mathrm{LHS}_{\mathrm{quad}} > \mathrm{LHS}_{\mathrm{lin}}$ **strictly**!
   - **Sharp Counterexample (formalized in `FluidBlowupFidelityBridge.lean`):** In abstract Section 7 (free positive parameters, not pinned to Appendix B), `(7.25)`, `(7.26)`, linear `(7.27)`, and `(7.28)` do **NOT** force $\varepsilon \le 1$! With exact rational parameters $w_* = 10000$, $S_{\max}/m = 1$, $c_3 = 0$, $b_*/\omega = 2$, $\delta_{\max} = 7$, $c_w = 29/1000$ (strict upper bound on physical $(4\pi\sqrt{10000})^{-1/2} \approx 0.02821$), $c_L = 1$, $M = 10$, **$\varepsilon = 2 > 1$**:
     - `(7.25)`: $2 c_L c_w M = 58/100 < 1$ (**PASS**),
     - `(7.26)`: $4\varepsilon^2(1/w_* + 2(0 + 2 + 1)) = 96.0016 \le 100 = M^2$ (**PASS**),
     - Linear `(7.27)`: $0.0016 + 32 + 56 + 9.28 = 97.2816 \le 100 = M^2$ (**PASS**),
     - `(7.28)`: $4\varepsilon^2/w_* = 0.0016 < 1$ (**PASS** for any $\|\nabla W^a\|^2 \ge 1$),
     - Quadratic `small_third`: $0.0016 + 64 + 56 + 9.28 = \mathbf{129.2816 > 100} = M^2$ (**FAIL by $+29.2816$**!).

3. **Layer 3 — Automatic Satisfaction Under Certified Appendix B Parameters:**
   - Appendix B (p. 71 of `04d6f97`) fixes $w_* = 39/50$, $c = 3/50$, $t = 1000$, $\tau_{\max} = 400(1+2^{-18})$, forcing $c_1 \ge 50/3$, $c_0^2 \ge (50/3)\cdot 400(1+2^{-18}) > 81.64^2$, $c_2^2 \ge 50000/3 > 129^2$, hence $c_L \ge c_1 + c_0 > 98.3$.
   - Since $c_w = (4\pi\sqrt{w_*})^{-1/2} > 3/10$ (exact rational check: $(3/10)^2 \cdot 4(355/113)(8832/10000) < 1$), `(7.25)` forces $M < 1/(2 c_L c_w) < 0.01695$, and the first nonnegative term $4\varepsilon^2/w_* \le M^2$ of `(7.27)` alone forces $\varepsilon \le (\sqrt{w_*}/2)M < \mathbf{0.0075 \ll 1}$!
   - In the H200-verified certificate (`certificate/nsorbit/checks/clauses.py:24–28`), `FIXED_INSTANCE["sizeBound"] = 59/250000 = 0.000236` (`STATED["rho"] = 2.321e-4`), over **4,200× below 1**.
   - **Conclusion:** Completely closed at `04d6f97`, and automatically vacuous for every Appendix B certificate even at `ad53419`.

---

### 2.3 `navier-stokes` Issue `#28` — Pin-Value Reparametrization (`target`/`targetGap` vs $\bar{\ell}$)

**Verdict: DOCUMENTATION GAP CONFIRMED; MATHEMATICAL & CELL-LAYER EQUIVALENCE 100% SOUND.**

- **Paper (§7 pp. 33–36, App. B pp. 54, 71):** Imposes the pin constraint on the **perturbation** $v = W - W^a_\alpha$: $\ell(v) = \bar{\ell}(\alpha)$, with $\bar{\ell} \equiv 0$ in Appendix B.
- **Lean (`ExtendedCertificateChallenge.lean:79–80`, `CellLayerChallenge.lean:6940–6941`, `Breakdown/Cert/Basic.lean:135, 189, 207`):** Stores `d.target q i` for the **total solution** $W = W^a_q + v$, defines `targetGap q i = d.target q i - pinValue (d.pin i) (∇(d.profile q))`, and uses `targetGap q` in `size`, `adjustedMultiplier`, and `heldRight`.
- **Exact Algebraic Equivalence (formalized in `FluidBlowupFidelityBridge.lean`):** By linearity of `pinValue`,
  $$\ell(W^a_q + v) = \mathrm{target}(q) \iff \ell(v) = \mathrm{target}(q) - \ell(W^a_q) = \mathrm{targetGap}(q).$$
  The affine bijection $\mathrm{target}(q) := \bar{\ell}(q) + \ell(W^a_q)$ makes `targetGap q = l_bar q` identically, matching `(7.24)` and `(7.34)` term-for-term.
- **Crucial Cell-Layer Closure (`CellLayerChallenge.lean:3854`, `InstAssembly.lean:127–133`, `InstOffsetClause.lean:321–323`):**
  In the Appendix B cell-layer specification, `ProfileShapeEntry` explicitly enforces:
  ```lean
  target_eq : ∀ q i, D.cert.target q i = pinValue (D.cert.pin i) (fun σ y => fderiv ℝ (D.cert.profile q σ) y)
  ```
  From `target_eq`, Lean **proves** `∀ l, D.cert.targetGap q l = 0` (`InstOffsetClause.lean:321`, matching Appendix B $\bar{\ell} \equiv 0$ and `clauses.py:224` `target_gap = Fraction(0)`) AND **proves** `ContinuousOn D.cert.target D.cert.params` automatically from profile smoothness and decay (`InstAssembly.lean:127–133`)!
- **Impact on paper-to-Lean fidelity:** Zero mathematical or soundness error; genuine documentation omission (neither the paper, `lean/README.md`, nor the challenge comments mention $\mathrm{target} = \bar{\ell} + \ell(W^a)$).

---

### 2.4 `navier-stokes` Issue `#29` — `modelLabels` Filter (Nov 20 Patch 3) & Unwritten Prop. B.14 Conditions

**Verdict: SPEC-COMPLETENESS / PAPER-TO-LEAN FIDELITY FINDING CONFIRMED; ZERO SOUNDNESS DEFECT.**

1. **`modelLabels` Restriction (Nov 20 Patch 3):**
   - Verified identically in `CellLayerChallenge.lean:5753–5760` and `Breakdown/CertCell/StatementDefs.lean:4949–4956`: `modelLabels K` filters the union of the four polynomial-model harmonic label sets (`velocity`, `vorticity`, `strain`, `vorticityGrad`) to harmonics $\alpha$ for which at least one of the four model fields is nonzero at some point $p \in (D.\mathrm{mesh}.\mathrm{box}\,K).\mathrm{rect}$.
   - `group_link` (`CLC:5814 / SD:5010`), `groups_cover` (`CLC:5891 / SD:5087`), `rows_groups_cover` (`CLC:6043 / SD:5239`), and `AssemblyPotentialGroupsStage.lean:191` quantify over `modelLabels D K`.
   - **Mathematical losslessness (formalized in `FluidBlowupFidelityBridge.lean`):** If $\alpha \notin \mathrm{modelLabels}\,D\,K$, all four model fields vanish identically on cell $K$, so the bilinear coupling `modelTriple` is identically $0$ and drops out of the harmonic cross-sum. Thus the filter relaxes the certificate hypothesis without any loss of soundness, and is proved sufficient in Lean. However, while `navier-stokes/README.md:64–67` notes Patch 3, Appendix B.3/B.4 of the paper (pp. 58–61) does not mention it.
2. **Unwritten Proposition B.14 Conditions:**
   - Verified verbatim in `04d6f97` paper **p. 55** (coefficients of `(B.16)` *"we do not write them out in full"*) and **p. 71** (shifted from p. 70 in `ad53419`: *"The conditions that we have not written out are of the same kinds as those above..."* listing pressure normalization, unknown-expression rules, model leftovers and coupled harmonic groups, absorbed-error bounds, plane rectangles, and $\iota \mapsto -\iota$ symmetry).
   - Consequently, `CellSystemCondition` (15 fields, `CellLayerChallenge.lean:7027–7045` / `StatementDefs.lean:6223–6241`) is the **only complete formal specification** of Proposition B.14; the prose paper alone cannot be audited end-to-end without reading the Lean statement file.

---

### 2.5 `fluid_lean` Issues `#2`, `#3`, `#4`

1. **`fluid_lean #2` (`AffineCore: Challenge/Solution not default build targets; comparator run pending`) — CONFIRMED (Process Gap, Statement Textually Intact):**
   - `affinecore/lakefile.toml:3, 26` sets `defaultTargets = ["AffineCore"]` with comment *"not default targets"*, unlike `boussinesq-blowup/lakefile.toml:3` and `euler-blowup/lakefile.toml:3` which both include `"Challenge", "Solution"`.
   - `affinecore/formalization.yaml:53–54, 77–79` explicitly records `"the comparator run is pending"` and `review.status: unreviewed`.
   - **Our T0 textual parity check:** Every declaration of `ChainPlanar` and `AffineCore.External` in `affinecore/Challenge.lean` (271 lines) matches `affinecore/vendor/ChainPlanar/ChainPlanar/Main.lean` and `affinecore/AffineCore/Statement/External.lean` **100% verbatim** after stripping comments (`Exact match: True`). The gap is purely execution of `comparator` + updating `defaultTargets` and maintainer review.

2. **`fluid_lean #3` (`Formalize the 3D vorticity equation and enstrophy balance`) — SCOPE / FEATURE PROPOSAL (Not a Defect):**
   - `euler-blowup` defines `div3`, `curl3`, `advect3` (`Challenge.lean:21–32`) and proves forced 3D Euler blow-up with vorticity & BKM integral blow-up, but does not export standalone pointwise 3D vorticity transport $\partial_t\omega + (u\cdot\nabla)\omega = (\omega\cdot\nabla)u + \nu\Delta\omega$ or periodic $\mathbb{T}^3$ enstrophy balance $\frac12\frac{d}{dt}\|\omega\|_{L^2}^2 + \nu\|\nabla\omega\|_{L^2}^2 = \int_{\mathbb{T}^3}\omega\cdot S(u)\omega$. (Its algebraic strain-isolation core $2(\omega^\top (\nabla u)\omega) = \omega^\top(\nabla u + (\nabla u)^\top)\omega$ is formalized in `FluidBlowupFidelityBridge.lean`.)

3. **`fluid_lean #4` (`euler-blowup: fidelity list omits conditions of Theorem 1.1`) — CONFIRMED (Fidelity Documentation Omission, Library Proves Stronger Statement):**
   - `euler-blowup/EulerBlowup/Ring/Statement.lean:11–32` defines the 18-conjunct library theorem `EulerBlowup.Ring.Theorem01prime_Statement'`, which **does** prove: axisymmetry of `u` (L14) and `f` (L21); nonzero initial swirl `∃ x, angMom (u 0) x ≠ 0` (L18); solid-torus $T_R$ support of `u 0` (L15–16), `(angMom, curl3)` (L17), and `f` (L20, L22); circulation-gradient blow-up (L23) and circulation/meridional velocity bounds (L28–29); and universal quantification over all $r_0 > 0$ (L12; $z_0$ does not appear).
   - `euler-blowup/Solution.lean:19–22` instantiates `EulerBlowup.Num.Cert.theorem01prime 1 one_pos` and **explicitly discards 10 fields** (`_h2, _h4, _h5, _h6, _h7, _h9, _h10, _h11, _h12, _h16`), certifying only the stripped-down 7-conjunct `euler_smooth_force_blowup` in `Challenge.lean:56–67`.
   - `euler-blowup/formalization.yaml:63–69` (`fidelity.divergences`) omits all five omissions even though `review.status` is `author-verified` (L72). Zero soundness defect — the stronger theorem is proved inside Lean (`PrintAxioms.lean` checks `EulerBlowup.Num.Cert.theorem01prime` too) — but `comparator` only certifies the weakened `Challenge.lean` statement, and `formalization.yaml` under-reports the divergence.

---

## 3. Paper-to-Lean & Comparator Fidelity Closure Matrix

| Issue | Repo | Mathematical Soundness Impact | Formal-Verification / Fidelity Status at T0 HEAD | Closure Action Needed Upstream (Read-Only Here) |
|---|---|---|---|---|
| **NS `#26`** | `navier-stokes` | **None** (`787/787` exact decl match in `CellLayerChallenge.lean`; 5/5 aux exact sig match; 3 consequences are 1-line compositions) | **Open procedural gap:** 8/27 thms outside comparators; `CellLayerChallenge` unchecked; `enable_nanoda: false`; Nov 20 patch unbuilt | Add 8 thms + `comparator-cell-layer-challenge.json`; rebuild patched tree; run comparator with nanoda |
| **NS `#27`** | `navier-stokes` | **Closed at `04d6f97`:** paper p. 35 `(7.27)`, Lean `small_third`, & `nsorbit` all match quadratically. At `ad53419`: real abstract gap for $\varepsilon > 1$, automatically vacuous for App. B ($\varepsilon < 0.0075$, actual $2.36\times 10^{-4}$) | **Silently resolved in `04d6f97` paper** (issue still open on GitHub) | Close `#27` referencing `04d6f97` p. 35 `(7.27)` |
| **NS `#28`** | `navier-stokes` | **None** (exact affine bijection $\mathrm{target} = \bar{\ell} + \ell(W^a)$; cell layer `target_eq` forces `targetGap ≡ 0` and derives `target_continuous`) | **Open documentation gap** (undocumented in paper, `lean/README.md`, and statement files) | Add 2-sentence note stating $\mathrm{target} = \bar{\ell} + \ell(W^a)$ |
| **NS `#29`** | `navier-stokes` | **None** (vanishing model harmonics contribute $0$ to coupling sum; Lean proves sufficiency) | **Open spec-completeness gap:** App. B prose omits `modelLabels` filter & explicitly omits conditions of Prop. B.14; `CellSystemCondition` is de facto spec | Document `modelLabels` in B.3; cross-reference `CellSystemCondition` in Prop. B.14 |
| **FL `#2`** | `fluid_lean` | **None** (`affinecore/Challenge.lean` matches `ChainPlanar` & `External.lean` 100% verbatim) | **Open build/comparator gap:** `Challenge`/`Solution` omitted from `defaultTargets`; comparator pending; `review: unreviewed` | Add `Challenge`/`Solution` to `defaultTargets`; run comparator; maintainer review |
| **FL `#3`** | `fluid_lean` | **N/A** (feature request) | **Feature proposal** for standalone 3D vorticity equation & periodic enstrophy balance | Optional future module |
| **FL `#4`** | `fluid_lean` | **None** (library proves stronger `Theorem01prime_Statement'`) | **Open fidelity-documentation gap:** `Challenge.lean` weakens 5 clauses of Thm. 1.1 not disclosed in `formalization.yaml` | Append missing divergences to `euler-blowup/formalization.yaml` or strengthen `Challenge.lean` |

---

## 4. Machine-Checked Formalization & Dual Exact Verification Artifacts

- **`FluidBlowupFidelityBridge.lean`** (Lean `4.37.1`, `import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms, verified via `lean -o` + `leanchecker --fresh` under `--pool lean` resource guard):
  - Formalizes: (a) the exact Euler / Boussinesq / classical & fractional Navier–Stokes scaling-exponent locking dichotomy, continuous self-similar vs rotating-DSS (`W(s+P, y) = R W(s, R^{-1} y)`) period-doubling & NRS/Tsai non-steadiness dichotomy, 3D vortex-stretching antisymmetric cancellation $2\omega^\top(\nabla u)\omega = \omega^\top(\nabla u + (\nabla u)^\top)\omega$, and forced superexponential `Staircase` blow-up; and (b) the exact `small_third` ($\varepsilon \le 1$) guard identity, sharp $\varepsilon = 2 > 1$ counterexample satisfying `(7.25)`, `(7.26)`, linear `(7.27)`, `(7.28)` while breaking `small_third`, Appendix B exact rational automatic closure ($\varepsilon < 0.0075 < 1$, shipped `59/250000`), pin-value reparametrization equivalence (`target`/`targetGap` $\leftrightarrow \bar{\ell}$, `target_eq` $\iff$ `targetGap = 0`, continuity transfer), and `modelLabels` vanishing-harmonic filter losslessness.
- **`verify_fluid_fidelity.py`** & **`verify_fluid_fidelity_independent.py`**:
  - Zero-shared-code dual exact (`int`/`Fraction`) Python verifiers with zero bare `assert`s, auditing both the live T0 repositories (`fluid_lean` & `navier-stokes`) and every exact rational theorem/bound/counterexample, achieving byte-identical output across `-I -B`, `-I -O -B`, and `-I -B -W error`.
