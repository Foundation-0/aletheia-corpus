# `EXP-Q127` / `Track S259` Arm B — Full Kernel Closure & 6-Pair Linear-Blind Adversarial Zoo (`STAGE1_REPORT`)

- **Schema:** `exp_q127.arm_b_kernel_closure.stage1_verdict.v1`
- **Payload SHA-256:** `2d5120da510e42a9fe70436c3218148a549028b0b4eee94720f8c0cab071863a`
- **PREREG Anchor SHA-256 (verified live from disk):** `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`
- **Synthesis Anchor SHA-256 (verified live from disk):** `8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607`
- **Novelty Tag (`Law 4`):** `N0` (default pending independent full-text prior-art verification)
- **In-Script Overall Verdict:** `PASS` (`6/6` kill gates PASS in-script: `5/6` strictly `in_script` [`KG_B1, KG_B2, KG_B3, KG_B4, KG_B5`] + `1/6` `in_script_plus_external_cli` [`KG_B6`]; external `3x -I`, `audit-check`, independent blinded external confirmation, and swarm handoff verified outside script per `gate_verification_scope`)

---

## 1. Kill-Gate Summary (`KG_B1`..`KG_B6`)

| Kill Gate | Status | Scope | Verification Summary |
|---|---|---|---|
| `KG_B1` | `PASS` | `in_script` | Pairs 1-3 exact separation + joint cloak decoupling + interior-flux magnetic Y-Delta |
| `KG_B2` | `PASS` | `in_script` | Pair 4 parameterized pure-Berry family (Delta g=0, Delta Omega!=0), 4-block Mac Lane pentagon cocycle, and 3x3 EP_3 Krein/Petermann |
| `KG_B3` | `PASS` | `in_script` | Pair 5 exact-Q oblique biorthogonal Mori-Zwanzig split + AUDIT-085R Hermitian-conflation witness + Dyson residual 0 |
| `KG_B4` | `PASS` | `in_script` | Pair 6 Brunnian ladder n=3,4,5 (Artin pure braid + Fox/Magnus mu_bar=1 + exact Aut(F_{n-1}) sublink triviality + XOR RatPolymatroid) |
| `KG_B5` | `PASS` | `in_script` | Law 2 residual blind-spot hunt: Brunnian vs T_3, Z_2-balanced Wheatstone bridge vs all d_r^k Lambda_r, and finite-cutoff Brunnian horizon |
| `KG_B6` | `PASS` | `in_script_plus_external_cli` | All 4 mandatory + 2 bonus domain-valid R5 controls + live on-disk anchor verification/tamper controls + self-hygiene PASS in-script; external 3x -I parity, audit-check, independent blinded confirmation, and board handoff verified outside script |

---

## 2. Unified Transverse Defect Tomograph & 6-Pair Separation Matrix

Tomograph components: $\mathcal{T} := (\partial_r \Lambda_r|_{r=2},\; D_{\mathrm{skew}},\; \Omega_{\mathrm{loop}},\; \bar{\mu}_n)$ together with the oblique biorthogonal Mori–Zwanzig memory kernel $K_m^{\mathrm{obl}}$.

| Adversarial Pair | Classical $r=2$ / Metric / Hermitian Observer | $T_1 = \partial_r \Lambda_r|_{r=2}$ | $T_2 = D_{\mathrm{skew}}$ | $T_3 = \Omega_{\mathrm{loop}}$ | $K_m^{\mathrm{obl}}$ (MZ) | $T_4 = \bar{\mu}_n$ |
|---|---|---|---|---|---|---|
| Pair 1: Y-star vs Delta-mesh | BLIND (exact Schur match, diff=0) | SEPARATED (S3=0.26162407, err=1.397232e-42) | BLIND (0/1) | BLIND (real symmetric) | N/A (symmetric) | BLIND (2-body/tree) |
| Pair 2: Hall G_sym+beta*J vs G_sym | BLIND (P(V) exact 0 err, 90 checks) | BLIND on sym power (10 checks) | SEPARATED (beta_hat==beta, 45 exact) | BLIND (flat real bundle) | N/A (linear boundary) | BLIND (2-body) |
| Pair 3: Joint Cloak (Y/Delta + beta*J + interior flux) | BLIND (identical P_2 across all 4 + full r=2 flux match) | JOINT-1 (topo S3=0.26162407; blind to beta) | JOINT-2 (beta=3/5; r=2 blind to Y/Delta) | BLIND (real) | N/A | BLIND (2-body) |
| Pair 4: Pure-Berry Family + 4-Block Pentagon + EP_3 | BLIND (Delta g=0 globally & across all 5 pentagon trees) | BLIND (real metric invariant) | N/A (unitary bundle) | SEPARATED (Delta F!=0, Delta Omega_loop!=0, Phi_pent!=0, EP3 K~eps^-4) | EP_3 Krein sigs (+1,-1,+1) | BLIND (2-form holonomy) |
| Pair 5: Oblique Biorthogonal Mori-Zwanzig Split | BLIND (same eigs {1,2,5,7}, same S_orth, S_herm, K_m^orth) | BLIND (linear operator) | BLIND for resolved top-2 subspace probes (full-space probes distinguish U) | BLIND (real operator) | SEPARATED (K1..K5 diffs=['85608/25', '541728/5', '92506224/25']) | BLIND |
| Pair 6: Brunnian n-Observer Ladder (n=3,4,5) | BLIND (all (n-1)-sublinks trivial, proper TC/MI=0) | BLIND (pairwise) | BLIND (pairwise) | BLIND (pairwise/Abelian) | BLIND | SEPARATED (mu_bar=1, I_n=(-1)^n for n=3,4,5) |

---

## 3. Detailed Exact-Oracle Evidence (Pairs 1–6)

### 3.1 Pair 1 — Symmetric Interior Cloaking ($Y$ vs. $\Delta$)
- Exact $r=2$ Schur complement difference: `0/1` (`r2_schur_diff_zero=True`); linear $D_{\mathrm{skew}} = 0/1$ for both $Y$ and $\Delta$.
- Independent `Decimal(prec=80)` bisection Kirchhoff solver (with strict variational energy minimum verified): $S_3 = 0.261624071882273918258404$ vs analytic $\frac{1}{2}\ln(27/16) = 0.261624071882273918258404$ (`|err| = 1.397232e-42`).
- Exact $r=3$ gap $R_Y(3) - R_\Delta(3) = 0.414213562373095048801689$ vs $\sqrt{2}-1$ (`|err| = 4.656000e-76`); sign flip at $r=3/2$: `-0.08907279243665268`.
- Nonlinear $r=3$ tangent reciprocity defect: `Y=1.859034e-41`, `Delta=0` (confirming zero skew leakage on reciprocal nonlinear networks).

### 3.2 Pair 2 — Hall / Magnetic Skew-Coupled Network ($G_{\mathrm{sym}} + \beta J$ vs. $G_{\mathrm{sym}}$)
- Exact `Fraction` quadratic power blindness $P(V;\beta) \equiv V^T G_{\mathrm{sym}} V$: `90/90` exact (`0` error across symmetric and asymmetric positive $G_{\mathrm{sym}}$).
- Radial symmetric power blindness $\Phi(V;\beta) = \Phi(V;-\beta)$ on symmetric probes: `10/10` exact (scope honesty on chiral probe $V=(1,2,0)$: $\Phi(+1)=6/1 \neq 10/1 = \Phi(-1)$).
- Antisymmetric two-probe reciprocity defect $D_{\mathrm{skew}}(V_1, V_2) = 2\beta V_1^T J V_2$: `45/45` exact recoveries (`max_err=0/1`).

### 3.3 Pair 3 — Joint Adversarial Cloak (Hidden $Y$/$\Delta$ + Skew Hall $\beta J$ + Interior-Flux Cloak)
- 4-network joint cloak family $\{(\Delta, 0), (Y, 0), (\Delta, \beta), (Y, \beta)\}$ at $\beta = 3/5$: identical $r=2$ symmetric power across all 4.
- Decoupled $T_1 = \partial_r R_P|_{r=2}$: separates $Y$ vs $\Delta$ by `0.261624071882273918258404` (`|err vs S_3| = 1.397232e-42`) while identically blind to $\beta$ (`Y_err=0`, `Delta_err=0`).
- Decoupled $T_2 = D_{\mathrm{skew}}$: recovers $\hat{\beta} = 3/5$ exactly at $r=2$ (and via nonlinear tangent Jacobian at $r=3$ to `< 1e-35`) while $r=2$ is blind to $Y$ vs $\Delta$. Together $(T_1, T_2)$ uniquely identifies all 4 networks.
- Coupled interior-flux magnetic $Y$–$\Delta$ cloak ($\gamma = 1/2$ threading hidden interior triangle $(u_0, B_1, B_2)$): exact $r=2$ full non-reciprocal Schur match to $\Delta(g_{12}=5/12, g_{23}=1/3, g_{31}=1/3) + (1/6)J$; shattered at $r=2^+$ with transverse slope gap `0.018353282519377016550` while $D_{\mathrm{skew}}$ recovers $\beta_{\mathrm{eff}} = 1/6$.
- Cross-arm compounding (Arm D untied symmetric-product residual cloak $x + W_2 \phi_\varepsilon(W_1 x)$ with $W_2 W_1 = B^T B = M$ symmetric, $W_2 \neq W_1^T$): linear $D_{\mathrm{skew}}(\varepsilon=0) = 0/1$ identically for both tied and untied; mixed transverse-tangent slope $\partial_\varepsilon D_{\mathrm{skew}}^{\mathrm{tan}}|_{\varepsilon=0}$ separates untied (`3.29583686600432907418574`, exact `3 * ln(3)`, `|err|=9.716735e-40`) from tied (`1.750000e-39`).

### 3.4 Pair 4 — Pure-Berry Parameterized Family ($\Delta g = 0, \Delta\Omega \neq 0$), 4-Block Cocycle & $EP_3$
- **Quantum State / Bundle Family (`4` rational parameterizations):** $|\psi_\alpha^+(s,t)\rangle = (1, \alpha(s+it))^T$ vs $|\psi_\alpha^-(s,t)\rangle = (1, \alpha(s-it))^T$ share identical global Fubini–Study metric $g_{\mu\nu}$ and all pairwise Fubini–Study distances (`Delta g = 0` identically), separated by opposite nonzero Berry curvature $F_{st}$ and 4-vertex Bargmann loop holonomy $\Omega_{\mathrm{loop}}$.
- **Parameterized Kähler–Schur Pure-Berry Family (`4` witnesses across visible dims $m \in \{2,3,4\}$):** generalizes `S245` single $4\times 4$ witness via $B_C = z a,\; B_D = i z x b \implies \Delta g \equiv 0,\; \Delta\Omega = 2|z|^2(b a^T - a b^T) \neq 0$.
- **4-Block Mac Lane Pentagon Cocycle (`3` rational parameterizations):** all 5 elimination trees (`V1..V5`) satisfy $\Delta g \equiv 0$ identically, while the Berry 2-form yields exact non-vanishing 3-cocycle defect $\Phi_{\mathrm{pent}} = (p_1 + p_2) q \in \{2/1, 16/1, -15/4\}$.
- **$3\times 3$ Non-Normal $EP_3$ Krein/Petermann Diagnostic:** GLR sign characteristic `+1` (null self-pairing `0/1`, vanishing intermediate pairing `0/1`, top pairing `1/1`); real unfolding $H_{\mathrm{split}}(\varepsilon)$ carries alternating Krein signatures `[1, -1, 1]` with exact rational Petermann divergence $K_0(\varepsilon) = (1+\varepsilon^4/4)^2/\varepsilon^4 \sim \varepsilon^{-4}$; cubic branch $H_{\mathrm{cubic}}(\delta=\varepsilon^3)$ scales as $K_0 \sim \frac{1}{9}\delta^{-4/3}$; cleared Schur reduction preserves reduced Krein intertwining.

### 3.5 Pair 5 — Oblique Biorthogonal Mori–Zwanzig Split (`AUDIT-085R` Exactness)
- Exact-`Fraction` non-normal $4\times 4$ pair $(A_1, A_2)$ shares identical rational eigenvalues `[1, 2, 5, 7]`, identical orthogonal Schur complement, identical Hermitian-symmetrized Schur complement, AND identical orthogonal MZ memory kernels $K_m^{\mathrm{orth}}$ ($m=1..5$).
- Cleanly separated by oblique biorthogonal projector $P_{\mathrm{obl}} = R L^T$ ($L^T R = I_2, P_{\mathrm{obl}}^T \neq P_{\mathrm{obl}}$): $L_1$ kernel separations $m=1..5$ = `['85608/25', '541728/5', '92506224/25', '365290342704/3125', '57426475610352/15625']` with exact discrete Dyson residual `0/1`.
- `AUDIT-085R` Hermitian-conflation witness on $A_1$: slow-mode projector discrepancy `16/1`, true biorthogonal bath feedback $\|P_{\mathrm{spec}} A Q_{\mathrm{spec}}\|_1 = 0/1$ vs spurious Hermitian bath feedback `66/1`; observable memory kernel discrepancy $m=1..5$ = `['3188/1', '101056/1', '3203352/1', '101827704/1', '3245055288/1']`.

### 3.6 Pair 6 — Brunnian $n$-Observer Blindness Ladder ($n = 3, 4, 5$)

| $n$ | Link | Pure-Braid Crossings | All $(n-1)$-Sublinks Trivial in $\mathrm{Aut}(F_{n-1})$ | Lower Distinct $\bar{\mu}$ Nonzero | Lower Fox Derivs Zero | $\bar{\mu}(1\dots n)$ (Braid Magnus == Word Fox) | XOR `RatPolymatroid` Proper TC/MI | XOR $I_n$ |
|---|---|---|---|---|---|---|---|---|
| 3 | `Borromean_L6a4` | 12 | `True` | 0 | 2 | `1` == `1` | `0/1` / `0/1` | `-1/1` |
| 4 | `Brunnian_B_4` | 44 | `True` | 0 | 9 | `1` == `1` | `0/1` / `0/1` | `1/1` |
| 5 | `Brunnian_B_5` | 132 | `True` | 0 | 40 | `1` == `1` | `0/1` / `0/1` | `-1/1` |

---

## 4. Honest Residual Blind-Spot Hunt (`KG_B5`, `Law 2`)

1. **Brunnian Survival Against $\mathcal{T}_3$:** Brunnian B_n vs n-Unlink (n=3,4,5) survive $(\partial_r\Lambda_r|_{r=2}, D_{\mathrm{skew}}, \Omega_{\mathrm{loop}})$ and require $\bar{\mu}_n$.
2. **Exact $\mathbb{Z}_2$-Balanced Wheatstone Bridge:** Balanced Wheatstone Bridge (kappa=0, b1=1, eigs={2,2}) vs (kappa=7, b1=2, eigs={2,16}) have max boundary current difference `0` across $r \in \{3/2, 2, 3, 4\}$ (solved from asymmetric initial guesses in `Decimal(prec=80)`), surviving ALL orders $\partial_r^k \Lambda_r$, $D_{\mathrm{skew}}$, and $\Omega_{\mathrm{loop}}$; breaking $\mathbb{Z}_2$ symmetry (unbalanced arms `(2,1,1,2)`) immediately exposes $\kappa$ with separation `0.0174122026885` at $r=3$.
3. **Finite-Cutoff Brunnian Horizon:** Any fixed-order truncation T_4^(N) = (d_r Lambda_r, D_skew, Omega_loop, mu_bar_{<=N}) leaves B_{N+1} completely blind. Explicitly verified for `['N=3_blind_to_B4', 'N=4_blind_to_B5']`.

---

## 5. Domain-Valid R5 Adversarial Negative Controls (Real Verifiers)

- `R5_reciprocal_beta_zero`: `PASS` (linear sym `0/1`, linear asym `0/1`, nonlinear $r=3$ tangent `1.859034e-41`).
- `R5_flat_berry_bundle`: `PASS` ($F_{st} = 0/1$, $\Omega_{\mathrm{loop}} = 0/1$, Kähler–Schur real $\Delta\Omega = 0$).
- `R5_normal_hermitian_mz`: `PASS` (projector diff `0/1`, max kernel diff $m=1..5$ `0/1`, Dyson residual `0/1`).
- `R5_split_link_non_brunnian`: `PASS` (for $n \in \{3,4,5\}$, unlink and split-$A_{12}$ return $\bar{\mu}(1\dots n) = 0$ while truthfully reporting $\mathrm{lk}_{12} = 1$ on $A_{12}$; independent `RatPolymatroid` returns $I_n = 0/1, TC = 0/1$).
- `R5_bonus_series_d2_cloaking`: `PASS` ($d=2$ series slope $|S_2| = 0$).
- `R5_bonus_ep3_hermitian_control`: `PASS` (normal $3\times 3$ control Petermann factors = `['1/1', '1/1', '1/1']`).
- `R5_anchor_tamper_rejection`: `PASS` (read-only live-disk verifier rejected mismatched PREREG `ERR_PREREG_ANCHOR_SHA_MISMATCH`, mismatched synthesis `ERR_SYNTHESIS_ANCHOR_SHA_MISMATCH`, and missing anchor `ERR_PREREG_ANCHOR_SHA_MISMATCH_IO`).

---

## 6. Black-Box Reciprocity Probe Protocol (Handoff to Arm D)

- **Linear regime ($r=2$ / $\varepsilon=0$):** `D_skew(x1, x2) = x1^T f(x2) - x2^T f(x1) = 2 * beta * x1^T J x2 (exact at eps=0 / linear regime)`
- **Nonlinear tangent extension ($r=2+\varepsilon$):** `D_skew^tan(x0; u, w) = u^T J_f(x0) w - w^T J_f(x0) u via central finite diffs (f(x0+h*w)-f(x0-h*w))/(2h); identically 0 for any conservative/reciprocal gradient field nabla Phi(x) at all r=2+eps!`
- **Closed-loop circulation:** `Discrete 4-point parallelogram circulation W_loop = 0.5*[(f(x0)+f(x1)).dx1 + (f(x1)+f(x12)).dx2 - (f(x12)+f(x2)).dx1 - (f(x2)+f(x0)).dx2] = 0 for reciprocal/potential maps, proportional to curl(f) = 2*skew(J_f) otherwise.`
- **Null calibration threshold:** `1e-10 (FP64 black-box) / 1e-35 (Decimal prec=80); verified R5_reciprocal_beta_zero gives exact 0/1 linear and < 1e-35 nonlinear r=3 tangent defect.`
- **Critical nonlinearity warning:** For nonlinear r != 2 (or eps != 0), naive finite x1^T f(x2) - x2^T f(x1) on unequal-symmetry probes mixes nonlinearity with non-reciprocity; always use tangent D_skew^tan(x0; u, w) or closed-loop circulation for nonlinear networks!
