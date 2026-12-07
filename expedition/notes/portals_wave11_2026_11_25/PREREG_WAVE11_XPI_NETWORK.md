# Preregistration `PREREG-W11-XPI-NETWORK` — Law-1 Active Re-Entry of `Portal x/π` Over Wave-11 & `Tracks S111–S122` (`EXP-Q26a`..`EXP-Q26d`, `Portal 136`)

- **Protocol ID:** `PREREG-W11-XPI-NETWORK`
- **Locked Date (UTC):** `2026-11-26`
- **Governance:** `Law 1` (Active Portal Re-Entry Over New Epistemics — Zero Decorative Analogies, Exact Typed Operators Only), `SOP-12` (Zero-HARKing Automatic Steelmanned Preregistration), `CS-08` (Compute / Parameter / Calibration Parity), `CS-25` (Zero-Drop Value Capture), `Law 3` (`R5` Tamper-Refusal Oracles), `Law 4` (Literal Grading), `Law 5` (Explicit Non-Commutativity Obstructions `W11-OBS-10..13`).
- **Re-Entered Portal Anchor:** `notes/sphere_pi_forces_2026_11_25/SPHERE_HYPERSPHERE_DENOM_PI_FORCES_SILIQUANT.md` (`Portal 111` / `Track S106` `Portal x/π`: Denominator-$\pi$ `"Sphere = Whole = 1"`, Sphere-Unit Zador $G(B^d)=\frac{1}{d+2}$, Soap-Bubble Concentration on $S^{d-1}$, `SphereMap` $\ell=2$ Quadrupole Removal, `H3b` Radial-vs-Transverse Hodge Split, $SU(2)\cong S^3$ 600-Cell `2I`, & `H5` Data-Flow Proper-Time Metric) networked directly across Wave-11 `Portals 127–135` and `Tracks S111–S122` (`#3407/#3412/#3413`).

---

## 1. Exact `Portal x/π` Mathematical Spine Unification (`N2` Exact Operator Identity)

Let $\omega_{s-1} = \frac{2\pi^{s/2}}{\Gamma(s/2)}$ denote the surface area of the unit $(s-1)$-sphere $S^{s-1} \subset \mathbb{R}^s$. The completed Riemann / Dirichlet Mellin invariant (`⟠`) is identically the **Denominator-$\pi$ Unit-Sphere Normalization** of $\zeta(s)$:
$$\Lambda(s) = \pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s) = \frac{2}{\omega_{s-1}}\zeta(s), \qquad \frac{2}{\omega_{2k-1}} = \frac{(k-1)!}{\pi^k}\;\;(s = 2k \in 2\mathbb{Z}_{>0}), \qquad G(B^d_{\mathrm{unit}}) = \frac{1}{d+2} \in \mathbb{Q}.$$
This exact typed identity links four Wave-11 portals without metaphor:
1. **5-PDE Parabolic Heat Kernel (`Portal 130`):** $K_{\mathrm{heat}}(x,t) = (4\pi\alpha t)^{-d/2} e^{-\|x\|^2/(4\alpha t)}$ normalizes to $1$ over $\mathbb{R}^d$ precisely via $\int_0^\infty \omega_{d-1} r^{d-1} e^{-r^2}\,dr = \frac{1}{2}\omega_{d-1}\Gamma(d/2) = \pi^{d/2}$, and its Mellin transform in proper time $t$ on compact tori generates $\Lambda(s)$.
2. **4D Null-Cone Corner $S^2$ Area Quantization (`Portal 132`, `arXiv:2611.34924v1`):** At $s=3$ ($\omega_2 = 4\pi$), corner area $\mathscr{A} = \omega_2 b^2 = 4\pi b^2$ quantizes discrete area eigenvalues and Bekenstein–Hawking entropy $S_{\mathrm{BH}} = \frac{\langle\widehat{\mathscr{A}}\rangle}{4 G_N \hbar} = \frac{\pi b^2}{G_N \hbar}$.
3. **Joukowski Airfoil Kutta Circulation (`Portal 130`) vs. `BRIDGE_12` (`⧇` / `⦷`):** At $s=2$ ($\omega_1 = 2\pi$), Abelian $S^1$ Cauchy residue / Kutta circulation $\frac{1}{\omega_1}\oint \nabla\theta\cdot d\boldsymbol{\ell} = n \in \mathbb{Z}$ ($\Gamma = 4\pi U_\infty a\sin(\alpha+\beta) \ne 0$, sending the upper tracer to the trailing edge first) commutes on $S^1$, whereas non-Abelian $SU(2) \cong S^3$ (`s=4`, $\omega_3 = 2\pi^2$) requires `BRIDGE_12`'s non-scalar Krein–Holonomy $K_t$ (`n_-(UL)=1 != n_-(LU)=2`).
4. **`lsernau/grh-lean` Canonical Zeta / Dirichlet-$L$ (`Portal 134`, `#3407` `STATEMENT_CANONICAL`):** `Statements.lean` binds canonical Mathlib `riemannZeta` and `DirichletCharacter.LFunction`, whose functional symmetry $\Lambda(s,\chi) \leftrightarrow \Lambda(1-s,\bar{\chi})$ is governed by the exact $\frac{2}{\omega_{s-1}}$ (`even` $\chi$) and $\frac{2}{\omega_{s}}$ (`odd` $\chi$, shifted $s+1$) denominator-$\pi$ sphere measures.

---

## 2. Hypothesis `H18a` (`EXP-Q26a`) — `Portal x/π` Soap-Bubble Concentration & `SphereMap` Quadrupole Removal $\times$ Hazy Research *Plato's Key*

### 2.1 Typed Operator Mechanism & Obstruction (`W11-OBS-10`)
On $d$-dimensional hidden keys concentrated on a thin spherical shell of radius $R_B = \|\tilde{Z}_B\|_F / \sqrt{N}$ (`Portal x/π` soap-bubble concentration), recipient MLPs act as radial-sensitive threshold memories (`H3b`: `27.8%–54.0%` of $E_8$ error is radial). Under imperfect cross-model alignment cosine $\rho_{\mathrm{align}} = \frac{\langle \tilde{Z}_B, R\tilde{Z}_A\rangle_F}{\|\tilde{Z}_B\|_F \|\tilde{Z}_A\|_F} \in (0, 1)$, ordinary least-squares scaling yields:
$$s_{\mathrm{OLS}} = \frac{\langle \tilde{Z}_B, R\tilde{Z}_A\rangle_F}{\|\tilde{Z}_A\|_F^2} = \rho_{\mathrm{align}}\,\frac{\|\tilde{Z}_B\|_F}{\|\tilde{Z}_A\|_F} = \rho_{\mathrm{align}}\, s_{\mathrm{Frob}} < s_{\mathrm{Frob}},$$
systematically shrinking mapped keys **radially inward off the recipient's thin shell by factor $\rho_{\mathrm{align}}$** (`W11-OBS-10`, explaining *Plato's Key*'s empirical OLS failure!). Pre-applying `SphereMap` Sinkhorn dual-scaling ($Z \leftarrow D_r^{-1} Z D_c^{-1}$) removes dominant $\ell=2$ quadrupole ellipsoidal distortion before fitting $R \in O(d)$ and restoring recipient shell norms.

### 2.2 Controls & Kill Gate (`CS-08`)
- **Models & Parity:** Test on local offline `SmolLM2-360M` / `Qwen2.5-1.5B` pairs AND matched converged `Row3_HoloSphereV3` $\leftrightarrow$ `Row0_RoPE_nGPT` (`< 5,000` identical calibration prompts, `0` gradient updates).
- **Controls:** (1) OLS-scaled Procrustes ($\rho_{\mathrm{align}} s_{\mathrm{Frob}}$); (2) plain Frobenius Procrustes ($s_{\mathrm{Frob}} R$); (3) `SphereMap` quadrupole-whitened $O(d)$ Procrustes + shell-radius restoration; (4) Haar-random $O(d)$ null; plus PCA rank sweep $k \in \{16, 32, 64, 128, 256, 512\}$.
- **Kill Gate:** `CONFIRMED` iff (a) Frobenius shell-radius restoration strictly beats OLS scaling (`verifying W11-OBS-10`) AND `SphereMap + Procrustes` beats plain Frobenius Procrustes on held-out transfer accuracy or dark-memory unlocking (`> 18%` on base LLMs or significant Holm-corrected gain $p_{\mathrm{Holm}} < 0.05$), OR (b) native-$S^3$/$S^{d-1}$ `Row3_HoloSphereV3` retains $\ge 74\%$ of full-rank transfer strictly below `256` PCs ($k \le 128$); otherwise `PARTIAL` or `FALSIFIED`.

---

## 3. Hypothesis `H18b` (`EXP-Q26b`) — `Portal x/π` $S^3$/`2I` 600-Cell $\times$ `Track S119` Spinor-Barrington $\times$ `Track S121` `LoopCD` Palindromic Strang Cancellation

### 3.1 Typed Operator Chain & Obstruction (`W11-OBS-11`)
Connects `Track S106` 600-cell $2I \subset SU(2) \cong S^3$ $\to$ `Track S119` acute commutator ball $\|w\| \le \tan(\pi/5) < 4/5$ $\to$ `Track S121` (`#3407`, `373ff4d1...`):
1. **Exact Cayley Denominator Safety:** For all $\|a\|, \|b\| \le 4/5$, $1 + \|a\|^2\|b\|^2 - 2\langle a,b\rangle \ge (1 - 16/25)^2 = \frac{81}{625} > 0$.
2. **Palindromic Strang Quadratic BCH Cancellation (`W11-OBS-11` Order Asymmetry):** Right-ordered spinor-holonomy extrapolation $U_{\mathrm{right}}(\omega) = U_R (U_1^{-1} U_R)^\omega = e^Y (e^{-X} e^Y)^\omega$ cancels the quadratic Lie bracket identically ($-\frac{\omega}{2}[X,Y] + \frac{1}{2}[Y, -\omega X] \equiv 0 \;\;\forall\omega$), so zero-FLOP linear Cayley-tangent guidance $w_{\mathrm{guide}} = (1+\omega)w_R - \omega w_1$ achieves **$O(\|w\|^3)$ error ($O(\lambda^6)$ squared chordal drift)**, whereas left-ordered $U_{\mathrm{left}}(\omega) = (U_1^{-1} U_R)^\omega U_R$ retains non-zero $(-\omega + \frac{1}{2}\dots)[X,Y]$ and degrades to **$O(\|w\|^2)$ ($O(\lambda^4)$ squared chordal drift)**!

### 3.2 Controls & Kill Gate (`CS-08`)
- **Controls:** Right-ordered zero-FLOP linear Cayley guidance $w_{\mathrm{guide}}$ vs. exact $SU(2)$ matrix-power $U_R(U_1^{-1}U_R)^\omega$ vs. left-ordered $(U_1^{-1}U_R)^\omega U_R$ vs. unguided half-depth $R/2$ on converged `HoloSphere-V3` (`0` extra parameters, `0` extra LM-head passes).
- **Kill Gate:** `CONFIRMED` iff (1) pure-`Init` `Lean 4.36.0` theorem machine-checks both the $81/625 > 0$ acute-ball denominator bound and the universal quadratic BCH commutator cancellation (`0` `Classical.choice`/`sorryAx`), AND (2) on live converged `HoloSphere` looped decoding, right-ordered zero-FLOP $w_{\mathrm{guide}}$ matches exact $U_R(U_1^{-1}U_R)^\omega$ within `0.002 BPB` while significantly outperforming unguided half-depth $R/2$ ($p_{\mathrm{Holm}} < 0.05$); otherwise `PARTIAL` or `FALSIFIED`.

---

## 4. Hypothesis `H18c` (`EXP-Q26c`) — `Portal x/π` Spherical Multipoles $\ell$ $\times$ Pari–Agrawal–Kim *Simplicity Bias* via $g$-Independent Gegenbauer/Chebyshev Attention (`Track S122`)

### 4.1 Typed Operator Mechanism & Obstruction (`W11-OBS-12`)
In Pari–Agrawal–Kim (`Portal 128`), raw monomial scores $s^r = g^r (\hat{q}^\top\hat{k})^r$ couple denominator stability to inverse temperature $g = e^\gamma$: enforcing $m = \sum_{r=1}^P |b_r| g^r \le \rho$ forces $|b_r| \le \rho g^{-r}$, **exponentially crushing higher-degree rational poles whenever $g > 1$** (`W11-OBS-12`: e.g., $g^{-8} = 1/256$ at $g=2, P=8$). Expanding directly in `Portal x/π` spherical multipoles $u = \hat{q}^\top\hat{k} \in [-1, 1]$ via normalized Gegenbauer / Chebyshev harmonics $\tilde{C}_r^{(\alpha)}(u) = C_r^{(\alpha)}(u) / C_r^{(\alpha)}(1)$ ($|\tilde{C}_r^{(\alpha)}(u)| \le 1$ identically on $[-1,1]$):
$$H_{\mathrm{sph}}(u) = 1 + \sum_{r=1}^P b_r \tilde{C}_r^{(\alpha)}(u), \qquad m_{\mathrm{sph}} = \sum_{r=1}^P |b_r| \le \rho < 1 \implies 1 - \rho \le H_{\mathrm{sph}}(u) \le 1 + \rho \quad \forall g > 0,$$
decoupling denominator conditioning completely from $g$ while $\tilde{C}_1^{(\alpha)}(u) = u$ preserves exact signed linear-attention initialization ($a_1 = 1, b_{r\ge 1} = 0$)!

### 4.2 Controls & Kill Gate (`CS-08`, `Track S122` `#3413`)
- **Matched Setup:** Exact reproduction of Pari–Agrawal–Kim's 2D in-context linear regression + `8x8` shuffled grid lookup (`~27k` params, $N=6$ blocks + readout, $P=8$, $\rho=0.5$, 3 seeds `{0, 1, 2}`, identical step/LR budget).
- **Kill Gate:** `CONFIRMED` iff (1) pure-$\mathbb{Q}$ oracle (`verify_xpi_gegenbauer_attention.py`, `100%` `aletheia mutate`, `3`-mode `-I` parity) certifies $|\tilde{C}_r^{(\alpha)}(u)| \le 1$ and the Mellin–Sphere identities, AND (2) normalized Chebyshev/Gegenbauer attention achieves `0` non-finite runs and matches or beats raw-monomial polynomial attention on both regression MSE and `8x8` lookup accuracy across 3 seeds while retaining $O(1)$ high-$r$ denominator capacity for $g > 1$; otherwise `PARTIAL` or `FALSIFIED`.

---

## 5. Hypothesis `H18d` (`EXP-Q26d`) — `Portal x/π` `H5` Proper-Time Flow Metric + `H3b` Tangent Shell $\times$ Self-Play Weight Editing + `Weft` `16 B` Rollback

### 5.1 Typed Operator Mechanism & Obstruction (`W11-OBS-13`)
Unconstrained additive weight edits $W' = W + \Delta W$ (`Track S111` `H11b` `Weft-Smith` $G_\psi$) perturb row shell norms $\|W_{i,:}\|_2$ (`H3b` radial drift) and overwrite high-energy general-prose `H5` proper-time flow channels ($D_{\mathrm{flow}} = \operatorname{diag}(\sqrt{\mathbb{E}[x_j^2]})$), triggering reserve-KL or anchor rejection (`W11-OBS-13`). Define the **Open White-Box Spherical-Tangent Flow-Nullspace Edit Operator**:
$$W'(\Delta A) = \mathcal{C}\!\left(P_{\perp,\mathrm{flow}} \Delta A P_{\perp,\mathrm{flow}}\right) W, \qquad \Delta A^\top = -\Delta A, \qquad \mathcal{C}(S) = (I - S)(I + S)^{-1} \in SO(d),$$
which preserves exact row Euclidean/spherical shell radii $\|W'_{i,:}\|_2 \equiv \|W_{i,:}\|_2$ (`0` radial `H3b` distortion) while restricting rotations to low-prose-flow subspace $P_{\perp,\mathrm{flow}}$, driven by a frozen `Gen-2` specialist editor and gated by disjoint reserve gain + `KL <= 0.005 nats` + atomic `Weft` `16 B` $\Pi_{t_0}$ rollback.

### 5.2 Controls & Kill Gate (`CS-08`)
- **Controls:** Equal-rank / equal-rollout (`512` episodes) comparison of (1) `CayleyTangent + FlowNullspace` + frozen `Gen-2` editor, (2) unconstrained additive LoRA $\Delta W$ (`H11b` baseline), (3) Cayley tangent without `H5` flow projection, and (4) untrained `Gen-0` editor.
- **Kill Gate:** `CONFIRMED` iff `CayleyTangent + FlowNullspace` reduces general-prose KL drift by $\ge 2.0\times$ at matched practice-split accuracy relative to unconstrained additive $\Delta W$, passes $\ge 4/6$ cumulative reserve-commit rounds (`0` $\mathcal{B}_0$ anchor losses, `0.0` `Weft` `16 B` rollback drift), and beats both untrained `Gen-0` and unconstrained additive $\Delta W$ by $\ge +5.0\text{ pp}$ ($p_{\mathrm{Holm}} < 0.01$) on sealed tool-free holdout tasks; otherwise `PARTIAL` or `FALSIFIED`.
