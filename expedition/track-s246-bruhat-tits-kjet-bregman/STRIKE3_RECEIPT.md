<!-- SPDX-License-Identifier: MIT -->
# Verification Receipt: `Strike3` — Twisted Tree Monopole Schur RG, Formal Jets over $\mathbb{Q}$, & Curved Bregman Cone Certificates

- **License:** MIT (`LICENSE`, `ATTRIBUTION.md`, SPDX headers across all `.lean`, `.py`, `.toml`, `.md` files)
- **Toolchain:** `leanprover/lean4:v4.36.0` (Pure-`Init`, `packages: []`, zero Mathlib)
- **Axiom Profile:** `246 / 246` public theorems live-audited via `lake env lean VerifyAxioms.lean` $\to$ strictly `⊆ [propext, Quot.sound]` (`0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide` / `Lean.ofReduceBool`, `0` custom axioms)
- **Independent Exact-$\mathbb{Q}$ Verifier (`verify_strike3.py`):** `3x -I` clean (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` floats, `0` bare `assert`s, `11 / 11` domain-valid must-fail controls (`10` distinct named error codes) caught through real computation paths
- **Unit & Mutation Suite (`test_strike3_r5.py`):** `76 / 76` tests pass across `-I -B`, `-I -O -B`, and `-I -B -W error`; `146 / 146` refusal-site mutants killed (`100.0%`, null mutant passed)

---

## 1. Mathematical Deliverables & Honest Scope Boundaries

Every result below separates machine-checked pure-`Init` Lean `4.36.0` kernel theorems from zero-shared-code exact-$\mathbb{Q}$ Python oracle checks, with zero external code copied (`ATTRIBUTION.md`).

### Part A: Twisted Monopole Schur RG on Rooted $p$-ary Trees (`Strike3/BruhatTitsRG.lean`)

- **Mathematical Context:** Gubser et al. (2017, `arXiv:1605.01061`), Kozyrev (2002), and Bendikov–Grigor'yan–Pittet–Woess (2014). Every theorem uses only a natural branching factor $p \ge 2$ (primality is not needed; when $p$ is prime, $T_{p,L}$ is the depth-$L$ ball of the Bruhat–Tits tree of $\mathbb{Q}_p$).
- **Exact Recursive Conductance Law vs. Literal Graph Laplacians:** Exact-$\mathbb{Q}$ Schur-complement checks on `64` literal twisted tree Laplacians $L_L^{\chi_e}$ (`16` power-law configurations + `48` arbitrary non-power-law positive edge-weight configurations across $p \in \{2, 3, 5\}$, $L \in \{2, 3, 4\}$, $0 \le d < L$) verify that the naive path-resistance heuristic $4 / (R_{\mathrm{root}\to e} + R_{\mathrm{sub}})$ fails while the recursive upward parallel-series complement conductance `extConductance` (`monopoleEnergy`) matches every literal twisted Laplacian Schur complement identically, collapsing at $d = 0$ to $\Phi_{B_L}(\chi_{e_0}) = \frac{4(p-1)}{p R_L(p,\rho)}$.
- **Key Proved Lean Theorems:**
  - `star_schur_elim_exact` & `star_schur_resistance_step`: Exact $p$-branching star Schur elimination $p(w - w^2/(w+g)) = p/(1/w + 1/g)$.
  - `schurRes_eq_geomSum`, `schurRes_semigroup`, `schurRes_cleared_closed_form`: Exact geometric series $R_L(p,\rho) = \sum_{k=0}^{L-1}(\rho/p)^k$, semigroup law $R_{L_1+L_2} = R_{L_1} + (\rho/p)^{L_1} R_{L_2}$, and cleared identity $(p - \rho) R_L = p(1 - (\rho/p)^L)$.
  - `schurRes_subcritical_uniform_bound`, `schurRes_subcritical_limit_gap`, `schurRes_subcritical_cauchy`, `schurRes_critical_exact`, `schurRes_critical_supercritical_diverges`, `schurRes_supercritical_exp_lower`: Uniform bound $R_L < p/(p-\rho)$ and geometric Cauchy convergence for $\rho < p$ versus unbounded divergence $R_L \ge L$ for $\rho \ge p$ (with $R_L(p,p) = L$).
  - `subtreeEffRes_peel`, `monopoleEnergy_depth_sandwich`, `monopoleEnergy_root_exact`, `bruhat_tits_monopole_continuum_dichotomy`: Peeling identity and two-sided Kirchhoff sandwich for arbitrary positive weights $w$ at valid edge depths $d < L$, exact root-edge twisted monopole law, and constructive $\rho < p$ ($\Phi_L \to \Phi_\infty = \frac{4(p-1)(p-\rho)}{p^2} > 0$ at rate $C(\rho/p)^L$) vs. $\rho \ge p$ ($\forall \varepsilon > 0, \exists L_0, \forall L \ge L_0, \Phi_L < \varepsilon$) dichotomy. Note: Lean proves all algebraic properties of `monopoleEnergy` as defined; equivalence to literal twisted graph Laplacians is established in Python across the `64` checked configurations.

### Part B: Arbitrary-$k$ Formal Jets (`Strike3/TaylorJets.lean`) & Water-Wave Algebraic Identities (`Strike3/WaterWaveJets.lean`)

- **Mathematical Context:** Zakharov (1968), Craig–Sulem (1993).
- **Key Proved Lean Theorems (`TaylorJets.lean`):**
  - `jmul_comm`, `jmul_assoc`, `jmul_jinv`, `jinv_unique`: Commutative ring laws on $\mathbb{Q}[[\varepsilon]]$ and arbitrary-order lower-triangular jet inversion $(a \cdot a^{-1})_k = \delta_{k,0}$ whenever $a_0 \neq 0$.
  - `jevalPoly_coeff0`, `jderiv_jmul`, `jderiv_jpow`, `jderiv_expJet`: Constant-term polynomial evaluation law (`evalPolyRat`), formal Leibniz rule, formal power rule, and formal exponential derivative $D(\exp(c\varepsilon)) = c\exp(c\varepsilon)$.
  - `craig_sulem_const_shift_exact`: Formal power-series ratio cancellation $(d \cdot U) \cdot U^{-1} = d$ at $U(\varepsilon) = \exp(h d \varepsilon)$ (a formal-series identity rather than a PDE Dirichlet-to-Neumann derivation).
- **Key Proved Lean Theorems (`WaterWaveJets.lean`):**
  - **Three-Wave Inequalities:** `vec_cauchy_schwarz_sq`, `threeWave_nonresonance` ($(r_1+r_2)^2 - r_3^2 \ge 2r_1r_2 > 0$), `threeWave_box_a_sharp` ($c=1$ when $r_3 \le \min(r_1,r_2)$), `threeWave_box_b_sharp_const` (cleared $(2-c)^2 \ge 2$ for $c < 1$), and `threeWave_const_one_sharpness_witness` (showing $c \cdot \min(r_1,r_2) \le r_1 + r_2 - r_3$ with $c=1$ fails outside $r_3 \le \min(r_1,r_2)$ at $r_1 = r_2 = 1, r_3^2 = 2$, bracketed by $7/5$ and $10/7$; does not claim to formalize or refute any unbundled external lemma).
  - **Four-Wave Resonance Algebra:** `fourWave_Rnt_exact` (rational parameterization $\mathcal{R}_{nt}$ satisfying $\Delta^4\xi = 0$ and $\Delta^4\omega = 0$ for all $\gamma, \delta > 0$) and `fourWave_three_coincident_obstruction` ($3r^2 \neq (3r)^2$ and $r \neq -r$ for $r > 0$).
  - **Curved-Bottom Symbol Identities:** `vb_schur_inverse_exact` (all-dimension $(d+1)\times(d+1)$ skew-bordered $(V,B)$ Schur inverse), `clearedLvsM_eq_bilinear`, `curved_LvsM_and_l_modulus` (literal symbol pairing $g\mathfrak{l} + i\xi\cdot\mathfrak{m} = 0$ via `clearedL`/`clearedMRe`/`clearedMIm` and $|\mathfrak{l}|^2 = |\xi|^2/(1+|p|^2)$), `n2_simple_null_vanishing` (at computed $K = \xi + (-\xi)$), and `n3_eta_two_form_equivalence` (`clearedN3Form1 = clearedN3Form2` under $g_K^2 = (1+|p|^2)|K|^2 - (p\cdot K)^2$).
  - **Formal Kernel Expressions $G_1, G_2$:** `g1Sym_self_adjoint`, `g1Sym_vertical_shift_zero`, `g2SymRec_eq_closed`, `g2SymClosed_self_adjoint_and_gauge` (algebraic identities on symbol expressions with free norm parameters; not a PDE operator derivation).
  - **2-Jet Polarization & Dispersion Hessian:** `double_null_2jet_polarization` ($\Delta^4 Q(\xi+a,\xi,\xi+b,\xi+a+b) = -2 a^\top H b$ over $\mathbb{Z}$) and `dispersion_hessian_signature` (radial direction $-\lvert\xi\rvert^4 < 0$, positive form $2\lvert\xi\rvert^2 \lvert v\rvert^2 > 0$ and block orthogonality for $v \perp \xi$, plus $d-1$ explicit orthogonal tangent vectors `tanBasis` in echelon form when $\xi_0 \neq 0$; linear-algebra independence of echelon form is stated in docstring rather than proved separately).
  - **Scaling Thresholds:** `scaling_deltaS_dim_independent` ($\Delta s = \frac{1}{4} - \frac{1}{p_u}$) and `scaling_thresholds_exact` ($\frac{1}{12}$ at $d=2, p_u=6$; $p_{\mathrm{crit}}(3)=4$; $p_{\mathrm{crit}}(d) \le \frac{16}{5} < 4$ and $\Delta s(d, 4) = 0$ for all $d \ge 4$).
- **Strict Scope Boundary:** Formalizes only finite-dimensional algebraic identities and formal $k$-jets over $\mathbb{Q}/\mathbb{Z}$; does **not** formalize harmonic analysis, Littlewood–Paley theory, or continuous PDE well-posedness.

### Part C: Bernstein Positivity & Curved Bregman Cone Certificates (`Strike3/BernsteinBregman.lean`)

- **Mathematical Context:** Bernstein (1912), Amari–Nagaoka (2000), Nesterov–Nemirovski (1994).
- **Key Proved Lean Theorems:**
  - `bern_partition_of_unity`, `bernEval1_nonneg`, `bernEval1_lower_bound`, `bernEval1_upper_bound`, `bernEval1_pos`: Constructive univariate Bernstein bounds on $[0, 1] \cap \mathbb{Q}$.
  - `bernEval2_product_factor`, `bernEval2_nonneg`, `bernEval2_lower_bound`, `bernEval2_pos`, `kronecker_bernstein_lower_bound`, `kronecker_bernstein_nonneg`, `kronecker_bernstein_pos`: Bivariate and arbitrary-$m$-variate tensor-product Bernstein positivity with constructive finite minimum (`minNatSeq`, zero `Classical.choice`).
  - `bregman_three_point_general`, `bregDivF4_scalar_factor`, `bregDivF4_nonneg`, `conePt_on_E_cone`, `bregman_F3_cone_eflat_pythagoras`: Three-point identity, quartic divergence nonnegativity, cone parameterization, and $e$-flat cubic $F_3$ zero-defect control ($\Delta_{\mathrm{Pyth}}^{(F_3)} \equiv 0$ on $\mathcal{E}_{\mathrm{cone}}$).
  - `bregman_F4_cone_global_bernstein_pos`, `bregman_F4_cone_exterior_sign_reversal`, `bregman_F4_width_one_eighth_patch_cert`: Global quartic defect factorization on $\mathcal{E}_{\mathrm{cone}}$ via degree-4 integer Bernstein coefficients `[8, 16, 24, 30, 24]` for fixed reference points $q^* = (3,4,5)$ and $p_{\mathrm{int}} = (2, 13/4, 28/5)$ (strictly $> 0$ for $u \neq 2v$ and $\ge \frac{2}{5}(u-2v)^2 u^4$), exact sign reversal under linear reflection $p_{\mathrm{ext}} = 2q^* - p_{\mathrm{int}}$, and width-$1/8$ patch $[47/16, 49/16] \times [31/16, 33/16]$ around $(3,2) \mapsto (5,12,13)$ (corroborated in `verify_strike3.py` via exact 49-coefficient degree-(6,6) bivariate Bernstein conversion with $\min b_{i,j} = 3036929493 / 2097152 > 0$).
  - `dikin_ratio_bernstein_exact`, `self_concordant_dikin_bernstein_envelope`, `bivariate_dikin_product_bernstein_cert`: Univariate `[1/2, 5/6, 11/6]` bounds in $[1/2, 11/6]$ and $3\times 3$ bivariate factorization `bernEval2 = bernEval1 * bernEval1` bounded in $[1/4, 121/36]$ on $[0, 1]^2$.

### Non-Vacuity Witnesses & Formal Refutations (`Strike3/NonVacuity.lean`)

- `nonvacuity_partA_and_pinch_refutation`: $R_3(2,3/2) = 37/16$, $\Phi_3(2,3/2) = 32/37$, and $\neg\exists M, \forall L, R_L(2,2) \le M$.
- `nonvacuity_partB_jets_and_counterexample`: Concrete order-3 jet inverse, 2D dispersion Hessian witnesses (`-625`, `1250`), rational witness $r_3 = 7/5$ failing $1 \le 2 - r_3$, and general $\forall r_3 > 0, r_3^2 \ge 2 \implies \neg(1 \le 2 - r_3)$.
- `nonvacuity_partC_bregman_and_eflat_refutation`: Cone evaluation $\Delta_{\mathrm{Pyth}}^{(F_4)} = \pm 514/5$ at $(5,12,13)$ and formal refutation $\neg(0 < \Delta_{\mathrm{Pyth}}^{(F_3)})$ on the $e$-flat slice.

---

## 2. Live Verification Commands & Results

1. **Lean Build (`lake build`):** `PASS` (`16 / 16` jobs, `0` errors, `0` warnings).
2. **Live Axiom Sweep (`lake env lean VerifyAxioms.lean`):** `PASS` — `246 / 246` public theorems audited (`100%` of public theorems across all `6` `Strike3` modules); all depend solely on subsets of `[propext, Quot.sound]` (`0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`).
3. **Exact-$\mathbb{Q}$ Oracle (`3x -I`):**
   - `python3 -I -B verify_strike3.py` $\to$ `RC=0` (`VERIFY PASS`)
   - `python3 -I -O -B verify_strike3.py` $\to$ `RC=0` (`VERIFY PASS`)
   - `python3 -I -B -W error verify_strike3.py` $\to$ `RC=0` (`VERIFY PASS`)
   - Static-only mode (`--skip-live-lean`) $\to$ `RC=2` (`STATIC_ONLY_UNVERIFIED`, never `PASS`).
   - Checks: `64` literal twisted tree Laplacians (`16` power-law + `48` non-power-law weights); order-`10` jets; `25` $\mathcal{R}_{nt}$ points; `3` curved-symbol dimensions (`2D`–`4D`); literal `d x d` integer `H_disp` matrix multiplication; `54` global cone points + `49`-coefficient degree-(6,6) bivariate Bernstein patch (`min = 3036929493/2097152`) + `25` patch grid points + `64` trivariate non-uniform Bernstein grid points; `11 / 11` must-fail controls (`10` distinct named semantic error codes) caught through real computation paths.
4. **Unit & Mutation Suite (`test_strike3_r5.py`):**
   - `python3 -I -B test_strike3_r5.py`, `-I -O -B`, `-I -B -W error` $\to$ `76 / 76` `OK` (`RC=0`).
   - Mutation suite (`aletheia mutate verify_strike3.py --max-mutants 0`) $\to$ `146 / 146` killed (`100.0%`, `0` survived, `null_mutant: passed`).

---

## 3. File Manifest & SHA-256 Checksums

| Relative Path | Lines | SHA-256 |
| :--- | ---: | :--- |
| `LICENSE` | 21 | `09528ef90de42682cc272d816782e371fbf38683a14a8e905e7a8745c5e13c82` |
| `ATTRIBUTION.md` | 44 | `de96de30df6d40acb332a04375398d945023a5f18a6ff7e0a749983f6a0e0842` |
| `lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | 8 | `52c4560db27f1042dcea182cdcfbab375c79bdf5c875cb3a12444950ed3c2bbf` |
| `lake-manifest.json` | 6 | `a944ebbbbf511674f551d203ee433199275e26931892f0edcfdfe80f195ce305` |
| `Strike3.lean` | 7 | `97240d036d151afff7a1721a28868b29208f1f9eb61dd848aedc5f0cdd60a09d` |
| `VerifyAxioms.lean` | 266 | `bb77db020787cbbc8e9ba86979618185ab2c9749ea6842a8e65cb54e05e4ac89` |
| `Strike3/RatQ.lean` | 1199 | `35cb4e472d1302a4329cbca532ce4d5d0c2cbdbfd976bcef1bfddff4e8b07d2b` |
| `Strike3/BruhatTitsRG.lean` | 581 | `04eb5d085980b2394085ff58da8c080f5eb371e12c63dbeed208ea2d9b87a292` |
| `Strike3/TaylorJets.lean` | 414 | `fc4d464a9717ce1dc37c29077686e46b0e9428b31bb81799e7adfab97903ad34` |
| `Strike3/WaterWaveJets.lean` | 1154 | `6ad09213341a6100f25a2de12ffde0406be00e0a08488860e7ea1e3d63870a7e` |
| `Strike3/BernsteinBregman.lean` | 1055 | `ae1449a65718bcbd4ef95893f3d283d109e7a24547090c1654c0a1800ead1d70` |
| `Strike3/NonVacuity.lean` | 92 | `5eea0e7e428948c06c7148efaf5448508ecf77f26ec7f44b661cad71c034478a` |
| `verify_strike3.py` | 1403 | `4dc8f286007c4759e0a16615023d7ddb00166a84bf609bfd1b52118b140f7e3c` |
| `test_strike3_r5.py` | 695 | `799f916f05eaf6a99c3aa0ce1425f9dd5c32cdae4f4f65c5f2b1424d6c8fac9e` |
