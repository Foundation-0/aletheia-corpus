# Claims & Verification Ledger

**Project:** `erdos-142-bose-fermi-tensor-frontiers`  
**Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)  
**Status:** Unrefereed research preprint. Erdős Problem #142 remains open.

| Claim ID | Mathematical Statement | Epistemic Class | Lean 4.35.0 Target | Python Verifier |
|---|---|---|---|---|
| **C1** | Universal Gentile geometric-sieve, Fermi factorization, rational Fermi–Bose sieve, and occupancy law | **Unconditional (Kernel-Checked)** | `BoseFermiATG.Palomar.target_bose_fermi_gentile_duality_and_capsets` | `verify.py` + `verify_independent.py` |
| **C2** | Padé-$[2/2]$ Taylor positivity $c(n)=(n-3)(n-4) \ge 2$ ($n \ge 5$) & rational $\Gamma_p^3$ ceilings ($p \le 31$) | **Unconditional (Kernel-Checked for $p \le 13$; Zero-Float Python for $p \le 31$)** | `BoseFermiATG.BoseFermiGentile.pade22_pos_for_ge_5`, `capset_all_prime_rational_certificates` | `verify.py` + `verify_independent.py` |
| **C3** | Real-analytic Bose window $\Phi_1^{(p)}(z) = \int_z^{pz}\frac{du}{e^u-1}$ & strict decay $\Gamma_p/p \downarrow \alpha_{\mathrm{BCC}}$ | **Prose Proof + 50-digit `mpmath` Check** | Algebraic/Taylor core in `BoseFermiGentile.lean` | 50-digit `mpmath` audit (`scripts/generate_figures.py`) |
| **C4** | Unified $D=1$ linear & $D=2$ quadratic abelian code cut-rank / SNF formulas & universal 2-point kernel criterion | **Unconditional (Kernel-Checked)** | `BoseFermiATG.Palomar.target_composite_torsion_width_and_quad_snf` | `verify.py` (1,804 $D=1$, 694 $D=2$) + `verify_independent.py` |
| **C5** | Planar ATG second-order width $(\Delta_1+\Delta_2)\log_2 m$, $k=3$ detour defect, $k=4$ parity drop | **Conditional on OpenAI `[AT]` Thm A.1** (algebraic identities unconditional in Lean) | `k3_midpoint_detour_gain_identity`, `k4_parity_defect_and_regular_kgon_algebraic_ladder` | `verify.py` |
| **C6** | [Corrected progression-tensor estimate](errata/doubling/README.md) | Original universal claim refuted. Graph repair proved in writing. Earlier Lean target covers scalar inequalities only. | [Three Lean counterexamples](errata/doubling/Torsion.lean) | [Exact enumeration](errata/doubling/finite-check.py) |
| **C7** | Scored exterior power Vandermonde–Behrend extremal tension & `[AT]` Problem 12.4 rank-1 witness | **Unconditional (Kernel-Checked)** | `scored_exterior_vandermonde_behrend_tension`, `problem_12_4_exponent_tensor_identities` | `verify.py` |
| **C8** | Constructive dual-number Fontaine jet ring $\mathbb{Z}[\xi]/(\xi^2)$ & exact $p$-adic order-separation | **Unconditional (Kernel-Checked)** | `BoseFermiATG.Palomar.target_fontaine_jets_and_rfull_primorial` | `verify.py` + `verify_independent.py` |
| **C9** | Universal Primorial Step-Divisibility ($p \mid d$ for $r$-full $k$-AP, $r \ge 2, k \ge 2p$) + sharp primitive witness $(1, 6084, 12167)$ | **Unconditional (Kernel-Checked)** | `rfull_kap_prime_dvd_step`, `sharp_primitive_odd_d_powerful_3ap_and_emw_bracket` | `verify.py` + `verify_independent.py` |
| **C10** | Powerful $k$-AP gap $d > n^{0.0513167}/52$ with $P(\lfloor k/2 \rfloor) \mid d$ | **Conditional on OpenAI `[EMW]` Thm 1.1** (rational bracket & primorial unconditional) | `sharp_primitive_odd_d_powerful_3ap_and_emw_bracket` | `verify.py` |
| **C11** | Universal Palindromic Even-Degree Barrier $r_{D+2, D}(H) = 1$ for all even $D \ge 2$ & $(D+3)$-term collapse | **Unconditional (Kernel-Checked)** | `BoseFermiATG.Palomar.target_palindromic_even_degree_barrier` | `verify.py` + `verify_independent.py` |
