# Poincaré Spectral-Gap Research Program — Formalization, Verification & Expansion Record

**Date:** December 28–29, 2026  
**Scope & Hygiene:** Strictly dedicated to the Poincaré Spectral-Gap / Prime-Tension Laplacian research program (manuscript in `paper/`, Lean 4 formalization in `lean4_88theorems/`, directed-rounding C99/MPFR solver in `mpfr_v2_0alarms/`, and Phase IV rulebook guardrail audit in `s2_guardrail_audit/`). Preserves authentic Genesis `æ` notation.

---

## 1. Executive Overview — What Was Verified & Expanded

1. **Machine-Checked Lean 4 Formalization (`10` modules, `88 / 88` theorems, `3,657` LOC):**
   - Expanded from the initial 3 `v3.tex` foundation modules (`16` theorems) to **10 full modules (`88` theorems)** completing the unconditional algebraic, harmonic, spectral-flow, infinite-dimensional $L^2$ functional-analytic, and MPFR-certificate pillars across **Stages 1–4** and **Frontier Steps 1.1–3.2**.
   - Builds cleanly on Lean `4.33.1` + Mathlib4 (`0df444a3`) with **0 errors, 0 warnings, 0 `sorry`s**, and every theorem audited via `#print axioms` (`axiom_audit_88.txt`) to depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **Repaired & Expanded 130+ Digit Directed-Rounding MPFR Ball Solver (`405 / 405` cases, `5,005 / 5,005` balls, `0` alarms, `degeneration_free = true`):**
   - Compiled natively with Clang + OpenMP + GMP + MPFR, audited the full `--profile exhaustive --extend-L --work-digits 220` sweep, diagnosed and fixed **9 real bugs** across `arip_ball_solver.c` and `arip_130d_sweep.py` (taking the exhaustive sweep from `25` flags down to **`0` alarms**).
   - Pushed **Step 1 Markovian Slepian SPD (`CF_SPD=True`)** all the way through **`L = 1.50`** in **both parities (20 / 20 cases)** (covering all prime powers up to $e^{3.0}\approx 20.09$, $p \le 19$) and **archived 12 / 12 strictly matched (`r_s1 == r_s2, tau_s1 == tau_s2`) infinite-dimensional Step 1 + Step 2 Full-Space Optimal Lehmann positive $\mu_0$ enclosures across $L \in \{0.40, 0.50, 0.65, 0.75, 0.90, 1.00\}$** directly inside `arip_130d_cases.jsonl`.
3. **Phase IV `S2` Consequence Gate Guardrail Audit (`s2_guardrail_audit/`):**
   - Audited all Phase IV quarantine/dependency rules (`5/5` BFS impact traces confirming `L1–L4` leave intact Phase III untouched, K2 Subjective Logic rigor lift `7 → 0` flags, `4,210 / 4,210` K3 SIMD SAT checks). *Strict scope:* audits Phase IV rulebook consistency only; does not analytically prove §1.1–§2.13.
4. **Phase V / Track B Quantitative Frontier Probe (`mpfr_v2_0alarms/phase5_trackB_frontier_probe.py/.json`):**
   - Quantified across all 4 Phase IV corners ($\zeta$, $L(s,\chi_5)$, authentic $f_{\mathrm{DH}}$, Clean Beurling) the exact remaining obstruction between $\mathcal{D}_{\mathrm{PE}}^{(\le P)}[\tilde{\vartheta}]\equiv 0$ and a uniform-in-$L$ spectral lower bound on $\mathcal{W}(L; \frac{1}{2})$.

### Strict Mathematical Honesty Scope
- Formally proved inside the Lean 4 kernel: $Z_L > 1$ on **infinite-dimensional $L^2((-L, L))$** for every concrete $0 < L \le 0.085$ (`stage2_concrete_poincare_gap_0085`), plus all 88 structural, algebraic, harmonic, functional-analytic, and Rump/Lehmann–Temple certificate theorems spanning Stages 1–4 and Phases I–III.
- Certified via 130–220 digit directed-rounding MPFR balls: finite windows out to $L = 1.25\text{–}1.50$ with `0` alarms.
- **Open target:** Proving $Z_L \ge 1$ uniformly as **$L \to \infty$ at $\sigma = 0$** inside this purely spectral Poincaré / Prime-Tension Laplacian framework remains open (distinct from the Nov 20, 2026 Alpöge–Claude Lean proof of GRH via automorphic CM unitary-group theta-lift chains and global Artin–Whaples product-formula covolumes, `arXiv:2612.09198`).

---

## 2. Complete Lean 4 Architecture (`10` Modules · `88 / 88` Theorems) — Why Every Module Was Added

We began with 3 foundational modules (`16` theorems) directly formalizing `v3.tex`, then added **7 modules (+72 theorems)** across four structured waves so every unconditional pillar of Stages 1–4, Frontier Steps 1.1–3.2, infinite-dimensional $L^2$, and the MPFR certificate bridge is machine-checked:

### Initial `v3.tex` Foundations (3 Modules · 16 Theorems)
1. **`GenesisRiemann/Method2PrimeSieve.lean` (4 theorems, 176 LOC)** — *`v3.tex` §2–3*
   - Proves `method2Field_nonneg`, `method2_eq_zero_iff_prime`, `method2_divisor_sum`, and `method2_uniform_gap`.
2. **`GenesisRiemann/KalmarMobiusDuality.lean` (7 theorems, 277 LOC)** — *`v3.tex` Prop. 1–2 & `Dead Ends` §3.1*
   - Proves `kalmarF_prime`, `kalmarF_prime_pow` ($f(p^k) = 2^{k-1}$), `kalmarF_six`, `kalmarF_not_multiplicative` (formal quarantine proof of `Dead Ends` §3.1), `mobius_resolvent_identity`, `kalmar_resolvent_identity`, and `genesis_parametric_deconvolution` ($(h_\gamma^{-1} * (-\partial_\gamma h_\gamma))(n) = n^{-\gamma}\Lambda(n)$).
3. **`GenesisRiemann/PrimeTensionLaplacian.lean` (5 theorems, 197 LOC)** — *`v3.tex` §5–6 Thm. 3*
   - Proves `isometry_shift_tension_identity`, `hasDerivAt_tailF` ($F'(x) = -e^{x/2}/\sinh x$), `tailF_convexOn`, `wall_potential_ge_center`, and `horizon_anchor_strict_lift`.

### Expansion Modules 4–6 — Closing Stages 1, 2 & 4 Operator Foundations (+30 Theorems)
4. **`GenesisRiemann/Stage12AnalyticBounds.lean` (13 theorems, 230 LOC)** — *`v3.tex` Eq. 24 & Stages 1–2*
   - **Why added:** Module 3 only proved the derivative $F'(x)$; Stages 1–2 needed the **exact improper Lebesgue integral** $\int_x^\infty \frac{e^{t/2}}{\sinh t}\,dt = F(x)$ (`tendsto_tailF_atTop`, `integrableOn_springKernel_Ioi`, `integral_tailF_eq`, `tailF_strictAntiOn`, `tailF_pos`), exact a.e. disjoint-support & left/right exit-strip identities (`shift_diff_sq_disjoint_of_ne`, `shift_diff_sq_disjoint_integral`, `shift_diff_sq_left_exit_strip`, `shift_diff_sq_right_exit_strip`), pointwise zero-prime wall domination (`zero_prime_wall_pointwise_ge_c0`), **Stage 1 Thm. 1.2 nested-domain monotonicity** (`nested_domain_prime_cancellation`, `nested_domain_inf_le`), and entrywise Volterra differentiation (`volterra_entry_hasDerivAt_commutator`).
5. **`GenesisRiemann/Stage4VolterraAlgebra.lean` (5 theorems, 164 LOC)** — *Stage 4, Step 1.1 & Step 2.3*
   - **Why added:** Needed the shared operator-algebraic and concavity laws across Stage 4 and Phases I–II: exact matrix canonical commutator `volterra_matrix_canonical_commutator` ($\partial_\gamma A_N + [M_{\ln}, A_N] = 0$), invertible congruence invariance `congruence_positivity_equiv`, **Step 1.1 Thm. F1.3 & Cor. F1.3a** (`concaveOn_sInf_family`, `chord_floor_of_concaveOn`), and **Step 2.3 Thm. F2.9** exact complex `cayley_schur_defect_identity` ($I - S^* S = 2 R^*(K + K^*)R$).
6. **`GenesisRiemann/Stage4BostConnesLyapunov.lean` (12 theorems, 682 LOC)** — *`PROBLEM` §1.3, Stage 1 Thm. 1.4 & Stage 4 Thm. 4.1–4.2*
   - **Why added:** `PROBLEM` §1.3 and Stage 4 rely on finite-window Volterra/Bost–Connes identities holding with **zero truncation error** at $N = \lfloor e^{2L}\rfloor$. Proves the commuting nilpotent Bost–Connes semigroup (`bostConnes_eq_zero_of_gt`, `bostConnes_mul`, `bostConnes_comm`), the exact zero-truncation Dirichlet-convolution matrix homomorphism (`dirichletMat_mul`), full $N\times N$ Möbius & Kalmár matrix resolvents (`volterraMat_eq_dirichletMat`, `volterraMat_mul_mobiusMat`, `mobiusMat_mul_volterraMat`, `kalmarMat_resolvent_identity`), the exact finite matrix log-derivative `volterraMat_log_deriv_eq_vonMangoldt` ($-A_N^{-1}\partial_\gamma A_N = \sum_{m=1}^N m^{-\gamma}\Lambda(m)V_m^{(N)}$), Stage 4 Thm. 4.2 gauge similarity & Lyapunov congruence (`volterraMat_gauge_similarity`, `lyapunov_congruence_identity`), and Stage 1 Thm. 1.4 rank-1 Weinstein/Sherman–Morrison resolvent (`weinstein_sherman_morrison_identity`).

### Expansion Modules 7–10 (Waves A–D) — Completing Phases I–III, Infinite-Dimensional $L^2$ & the MPFR Bridge (+42 Theorems)
7. **`GenesisRiemann/WaveASpectralFlow.lean` (11 theorems, 653 LOC)** — *Wave A: `PROBLEM` §1.3(3), Steps 1.1, 1.3 & 2.3*
   - **Why added:** Completed the remaining differential, rank-1 interlacing, and spectral-flow laws of Phases I–II:
     - Chebyshev LCM cutoff (`log_lcmUpto_ratio_eq_vonMangoldt`, `kappa_eq_lcmUpto_sum`);
     - Positive rank-1 lift, **Step 1.3 Thm. F1.10** odd-sector negative rank-1 lower interlacing on $v^\perp$, and quadratic Weinstein lower bound (`pos_rank1_quadratic_ge`, `neg_rank1_perp_interlacing`, `weinstein_rank1_lower_bound`);
     - **Step 1.1 Thm. F1.2** exact **Double-Commutator PDE** (`hasDerivAt_expGauge_conj`, `hasDerivAt_double_commutator_pde`: $\partial_\sigma^2 W = [M_u, [M_u, W]]$);
     - **Step 1.1 Thm. F1.6 both directions** of the sharp tangent-intercept positivity threshold (`tangent_intercept_sharp_threshold_pos` for $|\delta|\le \sigma_*/\sqrt{2}$ via exact sum-of-squares, and `tangent_intercept_sharp_threshold_neg` with explicit negative-lobe witness $\omega = \sqrt{3\delta^2 - \sigma_*^2}$ for $|\delta| > \sigma_*/\sqrt{2}$);
     - **Step 2.3 Thm. F2.10** exact Cayley–Schur gauge similarity & **Causal Group-Delay Contraction-Slope Law** (`cayley_schur_gauge_similarity`, `group_delay_contraction_slope`).
8. **`GenesisRiemann/WaveBHarmonicPoisson.lean` (11 theorems, 329 LOC)** — *Wave B: Steps 1.2, 2.1, 2.2 & 3.2*
   - **Why added:** Completed the harmonic-analysis, Jacobi-theta, and Track B Poisson–Euler identities:
     - **Step 2.2 Thm. F2.5** Jacobi-theta Poisson functional equation, centered log-time even symmetry $\tilde{\vartheta}(-u)=\tilde{\vartheta}(u)$, and Riemann's $\psi_{\mathrm{Jac}}$ functional equation (`jacobiThetaReal_functional_eq`, `jacobiThetaLog_even_symmetry`, `jacobiThetaReal_eq_one_add_two_riemannPsi`, `riemannPsi_functional_eq`);
     - **Step 2.2 Thm. F2.6 & Step 3.2 Thm. F3.7** exact vanishing of the **Multi-Prime Reflected Poisson–Euler Commutator** $\mathcal{D}_{\mathrm{PE}}^{(S,c)}[\tilde{\vartheta}]\equiv 0$ (`reflection_intertwines_shift`, `reflected_poisson_euler_commutator_eq_zero`, `reflected_poisson_euler_jacobiTheta_zero`);
     - **Step 1.2 Lemma F1.2a** flat-cap Fourier envelope & exact improper integral $\int_0^\infty \min(1,(L\omega)^{-2})\,d\omega = 2/L$ (`sinc_sq_le_flatCap`, `integral_flatCap_Ioi`);
     - **Stage 4 Thm. 4.2(3)** right-edge zero-background positivity for $\sigma \ge 1/2$, $|\delta| < 1/2$ (`zeroPairKernel_pos_right_edge`);
     - **Step 2.1 Thm. F2.1** super-exponential exterior wake decay (`riemannPsi_superexp_decay`).
9. **`GenesisRiemann/WaveCStage1FunctionalAnalysis.lean` (12 theorems, 567 LOC)** — *Wave C: Infinite-Dimensional Stages 1–2*
   - **Why added:** Lifted Stages 1–2 from finite-dimensional matrices to **genuine infinite-dimensional $L^2((-L, L))$ Hilbert spaces** with zero Galerkin truncation:
     - Exact far-lag tail identity & unconditional coercivity (`continuum_tension_tail_exact_L2`, `continuum_tension_strict_coercivity`);
     - **Complete Lebesgue–Tonelli (`lintegral_lintegral_swap`) proof of Stage 2 Theorem 2.1** across disjoint left/right exit strips (`continuum_tension_confining_wall_L2`, `continuum_tension_center_floor_L2`, `stage2_zero_prime_poincare_gap`);
     - Exact Plancherel shift-tension symbol (`fourier_shift_diff_sq_identity`);
     - Energy-norm parallelogram law & continuous embedding (`energy_norm_parallelogram`, `energy_norm_embedding`);
     - Infinite-dimensional compact self-adjoint resolvent spectral discreteness, finite multiplicity, reciprocal eigenvalue map, and spectral-gap lower bound (`compact_resolvent_eigenspaces_dense`, `compact_resolvent_eigenspace_finDim`, `compact_resolvent_reciprocal_eigenvalue`, `compact_resolvent_eigenvalue_lower_bound`).
10. **`GenesisRiemann/WaveDRumpAndWallBridge.lean` (8 theorems, 382 LOC)** — *Wave D: MPFR Certificate Bridge & Concrete $L_{\mathrm{wall}}$*
    - **Why added:** Formally bridged the Lean 4 kernel directly to the certification theorems inside `arip_ball_solver.c` and closed the concrete numerical zero-prime wall constant inside Lean 4:
      - Exact Rump SPD perturbation & Cholesky congruence certificates (`rump_spd_perturbation_cert`, `rump_cholesky_congruence_spd`);
      - Exact Rump matrix-inversion injectivity & $\theta/(1-\theta)$ error bound (`rump_matrix_inv_injective`, `rump_matrix_inv_error_bound`);
      - Exact infinite-dimensional **Step 2 Lehmann–Temple generalized pencil lower bound** (`lehmann_temple_eigenvalue_lower_bound`: $\tau - \gamma_{\mathrm{hi}} \le \mu_0$);
      - Exact Mean-Value Theorem ball enclosure (`mvt_ball_enclosure`, proving soundness of our Markov MVT Legendre fix);
      - Concrete zero-floating-point kernel proof of $5.3722 < F(17/200)$ (`tailF_concrete_0085_gt`, `stage2_concrete_poincare_gap_0085`), unconditionally certifying $Z_L > 1$ on infinite-dimensional $L^2((-L, L))$ for all $0 < L \le 0.085$.

---

## 3. 130+ Digit MPFR Ball Solver Audit — All 9 Bugs Found & Fixed (`v1: 25 flags → 0 alarms`)

1. **Missing `int n_thr = omp_get_max_threads();` (`arip_ball_solver.c`):** Fixed compile failure.
2. **Infinite-loop >52 GB memory leak (`arip_ball_solver.c`):** Replaced point-Newton with true Interval Newton $f'([\mathrm{lo},\mathrm{hi}])$ for `L_wall_zero_prime` and Clean Beurling `mode = 6`.
3. **Extended Rump SPD `exps[]` table (`arip_ball_solver.c`):** Enabled deep-precision SPD certification.
4. **Python driver / `mpmath 1.3.0` & Windows `.dll` loader (`arip_130d_sweep.py`):** Fixed `atan2`, `exp(t)-exp(-t)`, scalar `mp.mpf(x.a/b)`, `pk_str` bracket bug, `n_pan >= N_leg + 24`, and `r_sub_s1 = max(2, ceil(1.05 * exp(2L)))`.
5. **Markov MVT Legendre Evaluator (`arip_ball_solver.c` — fixed Step 2 `xc_diff = 1e-19 → 1e-16 → inf`):** Eliminated $(1+\sqrt{2})^n$ exponential interval wrapping in `eval_legendre_all_ball`, `compute_gauss_legendre_ball`, and `compute_legendre_log_weights_ball` via boosted-precision exact-midpoint evaluation + Markov's exact $|P_k'(t)|\le k(k+1)/2$ on $[-1, 1]$. Cut `xc_diff` by **210–232 orders of magnitude** (`1e-16..inf` → **`1.45e-232 .. 5.01e-218`**) and `s_tail_ritz` from `1e-71` → **`1e-219..1e-230`**, restoring `A_spd=True, pencil_spd=True` across all 20 Step 2 cases (`L = 0.4..1.50`).
6. **Dynamic Step 2 Ritz Subspace Cap (`arip_ball_solver.c`):** Automatically trims retained Ritz modes $\ge 0.85\,\tau$ (`S1_step2_L0.65_odd` fixed from `A_spd=False → True`).
7. **Modulated Parity-Split `+80`-Digit Precision Boost (`arip_130d_sweep.py`):** Overcame $\operatorname{cond}(G_e)\sim 10^{60}$ on Clean Beurling (`S3_baseline_m6_L1.0_g6.0`, $\gamma_0=6.0$), lifting all 5 parity balls from `98.5–103.6` digits → **`245.6–251.2` digits** (`W_lam0 = 309.5` digits).
8. **Lehmann–Temple Spectral Enclosure Scanner Fix (`arip_130d_sweep.py`):** Audited Step 2 `mu0` enclosures for finite validity + SPD certification rather than falsely requiring `mu0_hi - mu0_lo < 1e-130`.
9. **Full-Space Optimal Lehmann Pencil (`mball_certify_full_lehmann_top_r` in `arip_ball_solver.c`):** Fixed the inverted `(B_M, A_M)` call where `A_M` is indefinite on the full $M$-mode space; now certifies $B_M \succ 0$ and $U_{\mathrm{top}}^\top (A_M - \eta_{\mathrm{lo}} B_M) U_{\mathrm{top}} \succ 0$ via Rump SPD on the exact $r_{\mathrm{sub}}$-dimensional optimal Lehmann subspace $\widetilde{V}_{r_{\mathrm{sub}}} \subset V_M \subset \mathcal{Q}_L$, guaranteeing `r_s1 == r_s2` and `tau_s1 == tau_s2` with zero Lehmann-index gap.

### Final Exhaustive Receipt (`405 / 405` Cases · `5,005 / 5,005` Balls · `0` Alarms)
- `alarm_count = 0`, `degeneration_free = true`, `worst_fact_err = 9.60e-239`, `worst_back_res = 4.00e-232`, `worst_rump_theta_inv = 1.01e-174`, `worst_pde_W_sub_rel = 1.35e-174`, `worst_def_id_err = 5.06e-174`, `345 / 345` `W` vs `S` sign agreement, `0` wake truncations.
- **Step 1 `CF_SPD = True`:** Certified **20 / 20 parity cases across all $L \in [0.40, 1.50]$** (including **`L = 1.50` even & odd** at `W1 = 56, D = 72, N_leg = 207, r_sub = 24, m_perp,lo = 2.170 > 0.01`, covering $p \le 19$); **chord `W_sgn = +1`** through **`L = 1.50`**.
- **Step 2 Strictly Matched (`r_s1 == r_s2, tau_s1 == tau_s2`) Infinite-Dimensional Positive `full_space_mu0` Enclosures (12 / 12 archived directly in `arip_130d_cases.jsonl`):**
  - `L = 0.40`: even `[+1.63e-04, +1.81e-04]`, odd `[+9.63e-03, +1.47e-02]`
  - `L = 0.50`: even `[+9.17e-07, +9.36e-07]`, odd `[+1.22e-04, +1.94e-04]`
  - `L = 0.65`: even `[+3.08e-11, +3.98e-11]`, odd `[+1.14e-08, +1.84e-08]`
  - `L = 0.75`: even `[+1.58e-15, +3.70e-15]`, odd `[+8.11e-13, +3.38e-12]`
  - `L = 0.90`: even `[+3.09e-23, +4.19e-23]`, odd `[+6.79e-21, +7.12e-20]`
  - **`L = 1.00`: even `[+3.45e-30, +5.90e-30]`, odd `[+2.15e-27, +1.46e-26]`**

---

## 4. Phase IV `S2` Guardrail Audit & Phase V / Track B Frontier Analysis

- **Phase IV `S2` Guardrail (`s2_guardrail_audit/`):** `5/5` BFS impact traces (`L1–L4` leave intact Phase III untouched), K2 Subjective Logic rigor lift (`7 → 0` flags), `4,210 / 4,210` K3 SIMD SAT checks.
- **Phase V / Track B Obstruction (`mpfr_v2_0alarms/phase5_trackB_frontier_probe.py/.json`):** Exact vanishing $\mathcal{D}_{\mathrm{PE}}^{(\le P)}[\tilde{\vartheta}] \equiv 0$ requires full primorial support $L \ge \theta(P)/2 \approx P/2$ (`P=5 → L=1.70`, `P=11 → L=3.87`, `P=31 → L=13.01`; $2^{\pi(P)}$ terms), while truncating $M_L Z_L$ to $n \le e^{2L}$ is exact inside $[-L, L]$ but leaks weighted $L^1$ Dirichlet spillover into the exterior wake $n \in (e^{2L}, e^{4L}]$ growing exponentially with $L$: `0.50` ($L=0.5$) → `4.56` ($L=1.0$) → `32.42` ($L=2.0$). Across the 4 Phase IV corners, authentic $f_{\mathrm{DH}}$ breaks multiplicativity ($\Delta_{\mathrm{mult}}(4)=\Delta_{\mathrm{mult}}(6)=1.0807$), while Clean Beurling breaks Poisson reflection.

---

## 5. Reproducibility

- **Lean 4 (10 modules, 88 theorems):** `cd lean4_88theorems && lake build`
- **C/MPFR Ball Solver:** `cd mpfr_v2_0alarms/patched_source && make && python arip_130d_sweep.py --profile exhaustive --extend-L --work-digits 220`
- **Phase V Track B Probe:** `python mpfr_v2_0alarms/phase5_trackB_frontier_probe.py`
