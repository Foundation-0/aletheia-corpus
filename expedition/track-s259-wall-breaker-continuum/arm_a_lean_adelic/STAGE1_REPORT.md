# Track S259 / EXP-Q127 — Arm A Stage-1 Verification Report

- **Schema:** `exp_q127_arm_a_verdict.v1`
- **Arm:** `arm_a_lean_adelic` | **Novelty Tag (`Law 4`):** `N0`
- **Locked Preregistration (`PREREG_Q127.md`, live on-disk verified):** `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`
- **Payload SHA-256:** `4917e66a8069ee535b33712f6e965283c1113668ee95ec8e1ff2122afc28c258`
- **Gate Verification Scope:** `in_script_plus_external_cli` (`KG_A6` combines in-script R5 controls with external CLI `3x -I` parity, `audit-check`, and cross-arm handoff)
- **In-Script Stage-1 Verdict (`KG_A1`..`KG_A5` + `KG_A6_in_script_r5`):** `PASS`

## 1. Kill-Gate Summary (`KG_A1`..`KG_A6`)

| Gate | Scope | Status | Key Verified Evidence |
| --- | --- | --- | --- |
| `KG_A1` | Pure-`Init` Lean 4.36.0 Live Build & Axioms (`in_script`) | `PASS` | `228` public decls (structures, derived instances, theorems, defs, abbrevs) live-verified (`146` zero-axiom), axioms=`['Quot.sound', 'propext']`, `0` forbidden axioms, strict TOML & exact 10-file tree, `packages=[]` |
| `KG_A2` | `W1a` $Y$–$\Delta$ Equivalence, $r=3$ Gap & Farkas (`in_script`) | `PASS` | Lean: $r=2$ ring equiv, $r=3$ `phi3Int` rows/`R_Δ=5/2`, 9-row `systemSatisfied` Farkas contradiction; Python: $r=3$ gap err `1.00e-99`, `y^T b=0.14213562373095048802`, min $L_2$ `0.0646516429639804317` |
| `KG_A3` | `W1b` Bruhat–Tits Capacity & $p$-Adic Critical Wall (`in_script`) | `PASS` | Lean: 3-regime phase transition (`<L`, `=L`, `>L` for $L\ge 2$), domain-guarded trichotomy; Python: `45/45` exact Thomas, `60/60` Newton (`err=6.25e-77`), `4` exact rescue witnesses |
| `KG_A4` | Global Injectivity of $S_d$ ($d \ge 2$) (`in_script`) | `PASS` | Lean: exact cross-multiplied `slopeLt` all $d \ge 2$; Python: real $\ln$-bridge $f'(x)=\ln(4/x)/(x-1)^2$, min gap $S_6-S_3=0.00179050653331358435$, bisection err `9.03e-75` |
| `KG_A5` | `W1c` Multi-Layer Hidden Topology & Sharpness Wall (`in_script`) | `PASS` | Lean: parametric all-flux clone-splitting & rational symbolic-moment `(-1,0,+1)` triple on `qField`; Python `Decimal(100)`: analytic $\ln 2$/$C'(2),C''(2)$ variational vs Richardson FD err `(3.49e-73, 1.43e-62)`, Newton res `3.00e-99` |
| `KG_A6` | R5 Controls + External CLI Gates (`in_script_plus_external_cli`) | `IN_SCRIPT_PASS` | In-script: `4/4` real-verifier R5 controls PASS + live on-disk `PREREG_Q127.md` SHA-256 verified; external CLI required: `R4_3x_isolated_python_parity, aletheia_audit_check_safety_hygiene_lean, cross_arm_handoff_receipt` |

## 2. Part A1 — Pure-`Init` Lean 4.36.0 Live Axiom Audit (`KG_A1`–`KG_A3`)

- **Verification Mode:** `live_lean_isolated_temp_build` (`leanprover/lean4:v4.36.0`, `packages=0`).
- **Declarations Audited:** `228` public declarations (`structure`, derived instances, `theorem`, `def`, `abbrev`) matched 1-to-1 in exact order against `Lean/VerifyAxioms.lean` (forbidden keywords/modifiers and unexpected files fail closed).
- **Observed Axioms:** `['Quot.sound', 'propext']` (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`).

| Lean Source File | SHA-256 |
| --- | --- |
| `Lean/VerifyAxioms.lean` | `e3b61da6d988768ade71ba97403276b8f90d56dbb0fa5a1b29a6b901f9563b32` |
| `Lean/WallBreakerA.lean` | `11c27435aef0a153b81fcf6ab3a2dc49bc54c60706b59a07d71595312db7cccb` |
| `Lean/WallBreakerA/QuadSqrt2.lean` | `879199270386f0e5afce0d50cb9c4fce4ca15771e31f63e6bfc959fa74b6a6c9` |
| `Lean/WallBreakerA/W1aYDeltaFarkas.lean` | `710860fa3baef174b90cd78980b4e999bfed7607bbec40e0d3cd8b49b982e7db` |
| `Lean/WallBreakerA/W1bBruhatTits.lean` | `0821b7f41b9f9c7a79cfb857b35658b5b18d3c14c69cea11e96f0b6ba9fe06d4` |
| `Lean/WallBreakerA/W1cGaugeSharpness.lean` | `500a605d29c9806ac06f36f0bb5bd45afd4ebba2e5edea3cd647428e91f03595` |
| `Lean/WallBreakerA/W1cSlopeInjective.lean` | `83993a0bfe32774a0e8d22352abe029479f9af16ca7a30f1a2e8e65f9ed82e1c` |
| `Lean/lake-manifest.json` | `7d10413bd3389bb18f2805cd5b16e290390852d19977d0eb983c9c8b3c1b7974` |
| `Lean/lakefile.toml` | `4893154fdb55c79c2b4bdf348c9bc0f3b3dd27daec385d077044a48a2f4bb630` |
| `Lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |

### `W1a` Nonlinear $Y$–$\Delta$ Sweep & Scope Honesty

| $r$ | $R_Y(r)$ (Bisection) | $R_\Delta(r)$ | $R_Y(r) - R_\Delta(r)$ |
| --- | --- | --- | --- |
| `4/3` | `1.0400419115259520573` | `1.1299605249474365824` | `-0.089918613421484525119` |
| `3/2` | `1.1180339887498948482` | `1.2071067811865475244` | `-0.089072792436652676196` |
| `2/1` | `1.5000000000000000000` | `1.5` | `0` |
| `3/1` | `2.9142135623730950488` | `2.5000000000000000000` | `0.41421356237309504880` |
| `4/1` | `5.7709831527946089593` | `4.5000000000000000000` | `1.2709831527946089593` |
| `10/1` | `364.46201863327923924` | `256.50000000000000000` | `107.96201863327923924` |

- **Lean-to-System Glue (`W1aYDeltaFarkas.lean`):** Machine-checked `w1a_r2_ydelta_boundary_equiv_ring` (all `CharZeroSqrt2Ring` voltages), `w1a_r3_y_probe3_from_constitutive` ($I_1^Y(1,-1,0)=1$), `w1a_r3_delta_design_from_constitutive` (9-row `deltaDesignRowsR3` from `phi3Int`), `w1a_r3_delta_ratio_five_halves` ($R_\Delta(3)=5/2$), and `w1a_farkas_no_delta_cloak_from_system` (deriving `False` directly from full 9-row `systemSatisfied` via general inductive `w1a_farkas_linear_combination`).
- **Law-4 Scope Honesty:** Fitting only 3 diagonal scalars admits positive asymmetric $\Delta$ weights, but fails off-port $|I_2^\Delta(1,0,0) - I_2^Y(1,0,0)| = 0.0473785412436501627$ (machine-checked in `WallBreakerA.w1a_three_scalar_fit_scope_honesty`).

### `W1b` Exact-`Fraction` Critical-Wall Rescue Witnesses

| Witness | $p$ | $\lambda$ | Blocked $r$ ($R^{(10)}$) | Rescued $r$ ($\rho$, $R^{(10)}$, $R^{(\infty)}$) |
| --- | --- | --- | --- | --- |
| `p2_lam3_r2_to_r3_2` | `2` | `3/1` | `2/1` (`58025/512`) | `3/2` (`3/4`, `989527/262144`, `4/1`) |
| `p2_lam2_crit_to_r3_2` | `2` | `2/1` | `2/1` (`10/1`) | `3/2` (`1/2`, `1023/512`, `2/1`) |
| `p2_lam5_r3_2_to_r4_3` | `2` | `5/1` | `3/2` (`8717049/262144`) | `4/3` (`5/8`, `354658733/134217728`, `8/3`) |
| `p3_lam4_r2_to_r3_2` | `3` | `4/1` | `2/1` (`989527/19683`) | `3/2` (`4/9`, `697147165/387420489`, `9/5`) |

- **Lean vs. Python Scope (`W1bBruhatTits.lean`):** Lean proves exact cleared-denominator equilibrium, positive-denominator boundary conditions (`p >= 1, L >= 1`), interior Kirchhoff balance, uniqueness (under monotone flux), domain-guarded mutually exclusive critical-wall trichotomy, and the three-regime resistance phase transition (`R^{(L)} < L` subcritical, `= L` critical, `> L` supercritical for all `L >= 2`); Python verifies the real-valued dual-flux power bridge via `45/45` exact Thomas and `60/60` nonlinear Newton solves.
- **Adelic Euler Product (`669` primes $\le 5000$):** relative tail vs $\pi^4/90$ is `2.99e-13`, vs $\pi^2/6$ is `2.11e-5`.
- **Law-5 Passive Obstruction:** `positive_real_r_in_(1,inf)_maps_bijectively_to_Re(s)>1_only`.

## 3. Part A2 — Global Injectivity of Transverse Slope $S_d$ (`KG_A4`)

- **Exact Continuum Derivative (Python `Decimal(100)` real bridge):** $f'(x) = \frac{\ln(4/x)}{(x-1)^2}$ is strictly positive on $(1, 4)$, vanishes uniquely at $x = 4$ ($S_4 = \ln(4/3)$), and is strictly negative on $(4, \infty)$.
- **Machine-Checked Discrete Proof (`W1cSlopeInjective.lean`):** `WallBreakerA.w1c_slope_global_injective` proves via exact `Nat` Bernoulli inequality (`nat_bernoulli`) on cross-multiplied `slopeLt` that $S_{d+1} < S_d$ for every integer $d \ge 4$ and joins the exact finite chain $S_2 = 0 < \dots < S_7 < S_3 < S_6 < S_5 < S_4$ (real $\ln$-monotonicity bridge is external to Lean).
- **Critical Gaps:** $S_6 - S_3 = 0.00179050653331358435$, $S_3 - S_7 = 0.0142040940657784996$; max bisection error across $d \in \{2..10\}$ is `9.03e-75`.

| $d$ | Exact $S_d$ | Bisection FD Error | $f'(d)$ |
| --- | --- | --- | --- |
| `2` | `0` | `2.50e-81` | `0.6931471805599453` |
| `3` | `0.2616240718822739182584` | `7.58e-75` | `0.07192051811294523` |
| `4` | `0.2876820724517809274392` | `9.03e-75` | `0` |
| `5` | `0.2789294391427621947079` | `6.24e-75` | `-0.01394647195713811` |
| `6` | `0.2634145784155875026073` | `2.59e-75` | `-0.01621860432432658` |
| `7` | `0.2474199778164954186714` | `7.73e-76` | `-0.01554488299820619` |
| `8` | `0.2325524184188005244917` | `3.56e-75` | `-0.01414586082775399` |
| `9` | `0.2191493126834245500333` | `5.76e-75` | `-0.01267078462838014` |
| `10` | `0.2071705969771768640257` | `7.46e-75` | `-0.01131223125770562` |

## 4. Part A3 — `W1c` Multi-Layer Hidden-Topology Frontier & Next Sharpness Wall (`KG_A5`)

- **Exact Variational DtN Laws at $r=2$:** $\langle W_B, \partial_r \Lambda_r(V_B)|_{r=2}\rangle = \sum_e c_e \Delta_e(w^{(0)})\Delta_e(u^{(0)})\ln|\Delta_e(u^{(0)})|$.
- **Cumulant Sign Law:** For matched-$\Lambda_2$ layered/series-parallel networks, $\partial_r \ln C|_{r=2} = -H(p) \in [-\ln L, 0]$ (attaining `0` at $L=1$ / direct uniform edge) and $\kappa_2 := \partial_r^2 \ln C|_{r=2}$ satisfies $\kappa_2 < 0$ for series bottleneck heterogeneity ($-\mathrm{Var}_p(\ln p_i)$), $\kappa_2 = 0$ for uniform drops, and $\kappa_2 > 0$ for parallel/skip depth heterogeneity ($+\mathrm{Var}_w(\ln k_j)$).
- **All-Flux Cloaked Gauge Invariance (Honest `Law 2` Boundary — Lean + Python Scope):** `WallBreakerA.w1c_clone_splitting_gauge_invariance` and `w1c_clone_splitting_subgraph_invariance` prove in Lean 4 for ANY `OrderedCharZeroField` (e.g., $\mathbb{R}$ or constructive `qField`) and ANY abstract nonlinear edge-flux function $\phi : F.R \to F.R$ (hence every $r > 1$ power law $\phi_r(t) = |t|^{r-2}t$ simultaneously) that splitting an interior vertex or multi-node subgraph into $m \ge 1$ parallel clones with weight $w/m$ preserves both exact Kirchhoff nodal balance (`<->`) on every clone and exact summed single-edge / multi-edge boundary currents; Python independently verifies concrete graph-level Newton DtN equality on `T1_series1 == T1_parallel2` and `K14_star == K14_parallel_twin`.
- **First-Order Sharpness Wall (Broken Strictly at $\partial_r^2 \Lambda_r|_{r=2}$ — Lean Symbolic-Moment vs. Python Analytic Scope):** In Lean 4, `w1c_variance_eq_second_minus_sq_mean`, `w1c_series_parallel_cumulant_identities`, `w1c_cumulant_sign_separation`, and `w1c_sharpness_wall_cumulant_triple` prove the general parametric variance/cumulant algebraic identities and instantiate the exact rational symbolic-moment triple (`E = 2`, `kappa_2 = (-1, 0, +1)`, `C'' = (3, 4, 5)`) on constructive `qField`; **Python `Decimal(prec=100)` variational and Richardson finite-difference solvers (`err <= 1.43e-62`) independently certify the analytic $\ln 2$ / $C'(2), C''(2)$ graph derivatives**, and verify the 4-port DtN pair `K14_subdiv2` vs `K14_sharpness_twin` (`max|d1_diff| = 1.00e-99`, `d2` law err `1.00e-99`) across all 3 verified 4-port probes (consistent with the analytic variational identity for arbitrary $V_B$).

### Family 1 — 2-Terminal Series/Parallel & `(-1, 0, +1)` Sharpness-Wall Triple (`Lambda_2 = 1`)

| Graph | Hidden Nodes | $\partial_r C|_{r=2}$ | $\partial_r^2 C|_{r=2}$ | $\kappa_2 / (\ln 2)^2$ |
| --- | --- | --- | --- | --- |
| `T1_direct` | `0` | `0` | `0` | `0` |
| `T1_series1` | `1` | `-0.693147180559945309` | `0.480453013918201425` | `0` |
| `T1_series2` | `2` | `-1.09861228866810969` | `1.20694896081258198` | `0` |
| `T1_parallel2` | `2` | `-0.693147180559945309` | `0.480453013918201425` | `0` |
| `T1_sharpness_twin_B` | `3` | `-0.693147180559945309` | `0.960906027836402849` | `1.0000000000000` |
| `T1_triple_neg_asym_series` | `4` | `-1.38629436111989062` | `1.44135904175460427` | `-1.0000000000000` |
| `T1_triple_zero_unif_series4` | `3` | `-1.38629436111989062` | `1.92181205567280570` | `2.0813689810056e-99` |
| `T1_triple_pos_par_mix28` | `8` | `-1.38629436111989062` | `2.40226506959100712` | `1.0000000000000` |

### Family 2 — 4-Terminal $D_4$ Hierarchy (`Mesh_K4_hier` vs `YY_bridge_d4` vs `Tree_L2_d4`)

| Graph | Hidden Nodes | $\partial_r I_1(V_{\mathrm{bridge}})$ | $\partial_r^2 I_1(V_{\mathrm{bridge}})$ | $\partial_r I_1(V_{\mathrm{single}})$ |
| --- | --- | --- | --- | --- |
| `Mesh_K4_hier` | `0` | `0.346573590279972655` | `0.240226506959100712` | `0` |
| `YY_bridge_d4` | `2` | `-0.173286795139986327` | `0` | `-0.473150227126377489` |
| `Tree_L2_d4` | `3` | `-0.346573590279972655` | `0.240226506959100712` | `-0.516471925911374071` |

### Family 3 — 4-Terminal $S_4$ Symmetric Shadow Class (`V = (4, 1, -2, -3)`)

| Graph | Hidden Nodes | $\partial_r I_1|_{r=2}$ | $\partial_r^2 I_1|_{r=2}$ |
| --- | --- | --- | --- |
| `K4_uniform` | `0` | `6.91694118118996305` | `12.3473057533058639` |
| `K14_star` | `1` | `5.32941589014072678` | `6.65550725943835430` |
| `K14_parallel_twin` | `2` | `5.32941589014072678` | `6.65550725943835430` |
| `K14_subdiv2` | `5` | `2.55682716790094554` | `1.18918011854632800` |
| `K14_sharpness_twin` | `14` | `2.55682716790094554` | `3.11099217421913369` |
| `SymBinaryTree3_d4` | `9` | `3.97148774413053067` | `3.34011659280358891` |

### Family 4 — Depth-$L$ Binary Trees ($L=1, 2, 3$) vs Schur-Matched $K_d$

| $L$ | $d$ | Hidden Nodes | Tree $\partial_r \ln I|_{r=2}$ (`-H(p)`) | Tree $\kappa_2$ (`-Var`) | Mesh $K_d$ $\partial_r \ln I|_{r=2}$ (`+ln 2`) |
| --- | --- | --- | --- | --- | --- |
| `1` | `2` | `1` | `0` | `0` | `0.693147180559945309` |
| `2` | `4` | `3` | `-0.636514168294812818` | `-0.106767336426266983` | `0.693147180559945309` |
| `3` | `8` | `7` | `-0.955699891112534292` | `-0.254934252283127287` | `0.693147180559945309` |

## 5. Domain-Valid R5 Adversarial Negative Controls (`KG_A6` — `in_script_plus_external_cli`)

- **In-Script Scope (`KG_A6_in_script_r5`):** `4/4` real-verifier R5 controls + live on-disk `PREREG_Q127.md` SHA-256 verification.
- **External CLI Scope Required for Full `KG_A6` Closure:** `R4_3x_isolated_python_parity, aletheia_audit_check_safety_hygiene_lean, cross_arm_handoff_receipt`.

| Control | Status | Real-Verifier Output |
| --- | --- | --- |
| `R5_series_d2_cloaked` | `PASS` | `max_ratio_gap=0.00e+00`, `S2=-2.50e-81` |
| `R5_linear_r2_blind` | `PASS` | `max_dtn_res=1.00e-100`, `FARKAS_ZERO_OBSTRUCTION_AT_MATCHED_SYSTEM`, `|y^T b|=0.00e+00` |
| `R5_unweighted_tree` | `PASS` | `R_unw=63/32 != R_BT=1365/1024` (`gap=651/1024`) |
| `R5_bad_farkas_cert` | `PASS` | `FARKAS_DUAL_NOT_IN_LEFT_NULLSPACE` (`max|y'^T A|=1`) |
