import Ising.PaperII.MagneticField.Transforms.PhiArrays
import Ising.PaperII.MagneticField.Transforms.PhiRooted
import Ising.PaperII.MagneticField.Matchings.GadgetDefs

/-!
# Stage ExAI, first part: `P_L(v, q)`, `Φ(v, q)` and the arrays `h_{i,k}`, `a_{m,k}` (entry points)

`cubic_ising_onsager.tex`, subsection "Thermal and magnetic coefficients" (tex l.765-794) and
appendix "Locality and the high-temperature domain" (tex l.4000-4005). One entry point per
inventory entry of this part of the stage:

* `exAI_normalization` (J63): `P_L(v, q)` is a polynomial with exact exponents (handshaking),
  `Z_{T_L}(K, h) = 2^N (cosh K)^{3N} (cosh h)^N P_L(tanh K, tanh² h)`, and `P_L(v, 0)` is the
  even-subgraph polynomial of the torus;
* `exAI_stab` (J64, J116): `Φ` is a coefficientwise limit, the normalised coefficients are
  exactly stable for `L > 2m + 2`, the coefficient of `v^m` has degree at most `m` in `q`,
  `Φ(v, 0) = F₃(v)` and `Φ(0, q) = 0`; `exAI_stab_sharp`: the same for `L ≥ 3`, `L > m`;
* `exAI_locality_graph`, `exAI_locality_torus` (J116): the locality argument (factorisation
  over disconnected supports, connected support of logarithmic monomials, at most `m` edges and
  `q`-degree at most `m`, unique lifting to the infinite lattice);
* `exAI_arrays_q0` (J65): the arrays of `field:ht-coefficients`, their values at `q = 0` and the
  range of their indices;
* `exAI_integral` (J66, clause (a)): the arrays have integer entries;
* `exAI_log_derivative_integral` (J117): the rooted edge ratios, the integral Euler derivatives
  of `log P_L` and the coprime volumes;
* `exAI_odd_eq_exAL_odd`, `exAI_Ptilde_eq`: bridges to the local gadget of stage ExAL.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

noncomputable section

/-- **J63 — equations `field:source-poly` and `field:normalization` (tex l.765-772).** Let
`L ≥ 3` and `N = L³`. (1) Handshaking: for every set `A` of edges of the torus `T_L` the odd
boundary `∂A` has an even number of sites, so that `P_L(v, q) = ∑_A v^{|A|} q^{|∂A|/2}`
(`exAI_P L`) is a polynomial with exact exponents. (2) For all real `K`, `h`,
`Z_{T_L}(K, h) = 2^N (cosh K)^{3N} (cosh h)^N P_L(tanh K, tanh² h)`, where
`Z_{T_L}(K, h) = ∑_σ exp(K ∑_{{x,y} ∈ E} σ_x σ_y + h ∑_x σ_x)` is the library's partition
function `quickSb_Z` of the torus graph. (3) The specialisation `P_L(v, 0)` is the
even-subgraph polynomial `torusHtPoly L` of the torus (the paper's `P_{T_L}`,
`cubAC_torusIso_three`). -/
theorem exAI_normalization (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∀ A ∈ (infraEdges L).powerset, Even (exAI_odd L A).card) ∧
    (∀ K h : ℝ,
      quickSb_Z (Finset.univ : Finset (InfraSite L)) (infraEdges L) id (fun _ ↦ K)
          (fun _ ↦ h) =
        2 ^ (L ^ 3) * Real.cosh K ^ (3 * L ^ 3) * Real.cosh h ^ (L ^ 3) *
          MvPolynomial.aeval ![Real.tanh K, Real.tanh h ^ 2] (exAI_P L)) ∧
    MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 0] (exAI_P L) = torusHtPoly L :=
  ⟨fun _ hA ↦ exAI_nm_even_card_odd (by omega) (Finset.mem_powerset.1 hA),
    fun K h ↦ exAI_nm_partition hL K h, exAI_nm_q0 (by omega)⟩

/-- **J64, J116 — equation `field:local-phi` (tex l.774-777) and stabilisation (tex l.4000).**
(1) `Φ(v, q)` is the coefficientwise limit of `L^{-3} log P_L(v, q)`: every coefficient
converges (the sequence is eventually constant), so `exAI_Phi` is a genuine limit. (2) Exact
stabilisation: for `L > 2m + 2`, `L^{-3} [v^m q^k] log P_L = [v^m q^k] Φ`. (3) The coefficient
of `v^m` in `Φ` is a polynomial of degree at most `m` in `q`: `[v^m q^k] Φ = 0` for `k > m`.
(4) `Φ(v, 0) = F₃(v)`: `[v^m q^0] Φ = [z^m] F₃` for every `m`, with `F₃ = cubAB_F3` the
zero-field series of stage AB. (5) `Φ(0, q) = 0`: `[v^0 q^k] Φ = 0` for every `k`. -/
theorem exAI_stab :
    (∀ e : Fin 2 →₀ ℕ, Tendsto (fun L : ℕ ↦
        MvPowerSeries.coeff e (exAI_logP (L + 3)) / ((L + 3 : ℕ) : ℚ) ^ 3) atTop
      (𝓝 (MvPowerSeries.coeff e exAI_Phi))) ∧
    (∀ (m k L : ℕ) [NeZero L], 2 * m + 2 < L →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) /
          (L : ℚ) ^ 3 =
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi) ∧
    (∀ m k : ℕ, m < k →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi = 0) ∧
    (∀ m : ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 m) exAI_Phi = PowerSeries.coeff m cubAB_F3) ∧
    (∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single 1 k) exAI_Phi = 0) := by
  refine ⟨fun e ↦ ?_, fun m k L _ hL ↦ exAI_coeff_logP_div (by omega) (by omega) k,
    fun m k h ↦ exAI_coeff_Phi_qdeg h, exAI_coeff_Phi_q0, exAI_coeff_Phi_v0⟩
  rw [exAI_fin2_eq e, exAI_coeff_Phi]
  exact exAI_tendsto_Phi (e 0) (e 1)

/-- **Sharp form of the stabilisation.** For `L ≥ 3` and `m < L` (in particular for
`L > 2m + 2`), `[v^m q^k] log P_L = L³ [v^m q^k] Φ`. -/
theorem exAI_stab_sharp (m k L : ℕ) [NeZero L] (hL : 3 ≤ L) (hm : m < L) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
      (L : ℚ) ^ 3 * MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi :=
  exAI_coeff_logP_stable hL hm k

/-- **J116, finite graphs (tex l.4000).** Give the edges of a finite graph `E` independent
activities `x_e` (`exAI_edgeP E = ∑_{A ⊆ E} (∏_{e ∈ A} x_e) q^{|∂A|/2}`). (1) Restriction: setting
the activities outside `F` to zero gives the polynomial of `E ∩ F`. (2) Factorisation: for
loop-free edge sets without a common vertex, `P_{F₁ ∪ F₂} = P_{F₁} P_{F₂}` (the odd-boundary sizes
add) and the logarithm is additive. (3) The coefficient of `x^μ q^k` in `log P_E` depends only on
the support graph of `μ`. (4) Logarithmic monomials have connected support: if this coefficient is
nonzero and the support has no loop, then `μ ≠ 0` and the support graph is connected. -/
theorem exAI_locality_graph {V : Type*} [DecidableEq V] :
    (∀ F E : Finset (Sym2 V), cubAA_trunc (Finset.insertNone F)
        ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) :
          MvPolynomial (Option (Sym2 V)) ℚ) : MvPowerSeries (Option (Sym2 V)) ℚ) =
      ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP (E.filter (· ∈ F))) :
        MvPolynomial (Option (Sym2 V)) ℚ) : MvPowerSeries (Option (Sym2 V)) ℚ)) ∧
    (∀ F₁ F₂ : Finset (Sym2 V), Disjoint (cubAA_verts F₁) (cubAA_verts F₂) →
      (∀ e ∈ F₁, ¬ e.IsDiag) → (∀ e ∈ F₂, ¬ e.IsDiag) →
      exAI_edgeP (F₁ ∪ F₂) = exAI_edgeP F₁ * exAI_edgeP F₂ ∧
        exAI_edgeLog (F₁ ∪ F₂) = exAI_edgeLog F₁ + exAI_edgeLog F₂) ∧
    (∀ (E : Finset (Sym2 V)) (μ : Sym2 V →₀ ℕ) (k : ℕ), μ.support ⊆ E →
      MvPowerSeries.coeff (exAI_mon μ k) (exAI_edgeLog E) = exAI_edgeLam μ k) ∧
    (∀ (μ : Sym2 V →₀ ℕ) (k : ℕ), (∀ e ∈ μ.support, ¬ e.IsDiag) → exAI_edgeLam μ k ≠ 0 →
      μ ≠ 0 ∧ cubAA_IsConn μ.support) :=
  ⟨exAI_trunc_edgeP,
    fun _ _ h h₁ h₂ ↦ ⟨exAI_edgeP_union h h₁ h₂, exAI_edgeLog_union h h₁ h₂⟩,
    fun _ _ k hμ ↦ exAI_coeff_edgeLog hμ k,
    fun _ k hloop h ↦ ⟨fun h0 ↦ h (by rw [h0, exAI_edgeLam_zero]),
      exAI_isConn_of_edgeLam_ne_zero hloop h⟩⟩

/-- **J116, tori (tex l.4000).** (1) `[v^m q^k] log P_L` is the sum of the connected
coefficients of `x^μ q^k` over the edge multiplicities `μ` of total degree `m` on the torus, and
each of them uses at most `m` distinct edges. (2) It vanishes for `k > m` (degree at most `m` in
`q`). (3) Lifting: for `L ≥ 3` and `m < L` (in particular for `L > 2m + 2`) it equals `L³` times
the class sum `exAI_phiCoeff m k` over the translation classes of connected edge multiplicities
of the infinite cubic lattice, which does not depend on `L`. (4) `[v^m q^k] Φ` is this class
sum. -/
theorem exAI_locality_torus :
    (∀ (L : ℕ) [NeZero L] (m k : ℕ),
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
          ∑ μ ∈ (infraEdges L).finsuppAntidiag m, exAI_edgeLam μ k ∧
        ∀ μ ∈ (infraEdges L).finsuppAntidiag m, μ.support.card ≤ m) ∧
    (∀ (L : ℕ) [NeZero L] (m k : ℕ), m < k →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) = 0) ∧
    (∀ (L : ℕ) [NeZero L] (m k : ℕ), 3 ≤ L → m < L →
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L) =
        (L : ℚ) ^ 3 * exAI_phiCoeff m k) ∧
    (∀ m k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi =
      exAI_phiCoeff m k) := by
  refine ⟨fun L _ m k ↦ ⟨exAI_coeff_logP_eq_sum L m k, fun μ hμ ↦ ?_⟩,
    fun L _ m k h ↦ exAI_coeff_logP_qdeg L h,
    fun L _ m k hL hm ↦ exAI_coeff_logP_eq_phiCoeff hL hm k, exAI_coeff_Phi⟩
  obtain ⟨h1, h2⟩ := Finset.mem_finsuppAntidiag.1 hμ
  refine (cubAA_card_support_le_degree μ).trans (le_of_eq ?_)
  rw [← h1, Finsupp.degree_apply]
  exact Finset.sum_subset h2 fun e _ he ↦ Finsupp.notMem_support_iff.1 he

/-- **J65 — equation `field:ht-coefficients` (tex l.779-786).** (1), (2) The arrays are the
coefficients of the two logarithmic derivatives: `h_{i,k} = [v^i q^k] ∂_v Φ` and
`a_{m,k} = [v^m q^k] q ∂_q Φ` (the paper writes `h_{m-1,k}`). (3) `h_{i,0} = h_i`, the energy
coefficient `cubAB_h i = [z^i] H₃` of the zero-field model, and (4) the thermal derivative at
`q = 0` is `H₃(v)`. (5) `a_{m,0} = 0`: the magnetic derivative vanishes at `q = 0`. (6), (7), (8)
The double sums of `field:ht-coefficients` run over `m ≥ 1`, `0 ≤ k ≤ m`: `h_{i,k} = 0` for
`k > i + 1`, `a_{m,k} = 0` for `k > m`, and `a_{0,k} = 0`. -/
theorem exAI_arrays_q0 :
    (∀ i k : ℕ, exAI_hQ i k = MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 k)
      (MvPowerSeries.pderiv 0 exAI_Phi)) ∧
    (∀ m k : ℕ, exAI_aQ m k = MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
      (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 exAI_Phi)) ∧
    (∀ i : ℕ, ((exAI_h i 0 : ℤ) : ℚ) = cubAB_h i) ∧
    (∀ i : ℕ, MvPowerSeries.coeff (Finsupp.single 0 i) (MvPowerSeries.pderiv 0 exAI_Phi) =
      PowerSeries.coeff i cubAB_H3) ∧
    (∀ m : ℕ, exAI_a m 0 = 0) ∧
    (∀ i k : ℕ, i + 1 < k → exAI_h i k = 0) ∧
    (∀ m k : ℕ, m < k → exAI_a m k = 0) ∧
    (∀ k : ℕ, exAI_a 0 k = 0) := by
  refine ⟨exAI_hQ_eq_coeff_pderiv, exAI_aQ_eq_coeff_pderiv,
    fun i ↦ by rw [exAI_h_cast, exAI_hQ_zero_right], fun i ↦ ?_,
    fun m ↦ by rw [exAI_a, exAI_aQ_zero_right, Int.floor_zero],
    fun i k h ↦ by rw [exAI_h, exAI_hQ_eq_zero h, Int.floor_zero],
    fun m k h ↦ by rw [exAI_a, exAI_aQ_eq_zero h, Int.floor_zero],
    fun k ↦ by rw [exAI_a, exAI_aQ_zero_left, Int.floor_zero]⟩
  have h := exAI_hQ_eq_coeff_pderiv i 0
  rw [Finsupp.single_zero, add_zero] at h
  rw [← h, exAI_hQ_zero_right]
  rfl

/-- **J66, clause (a) — Theorem `field:local-auto`, first assertion (tex l.788-789).** The arrays
`h_{i,k}` and `a_{m,k}` of `field:ht-coefficients` have integer entries. The integer arrays
`exAI_h`, `exAI_a` are their integer parts, hence equal to them (`exAI_h_cast`,
`exAI_a_cast`). -/
theorem exAI_integral :
    (∀ i k : ℕ, ∃ z : ℤ, exAI_hQ i k = z) ∧ (∀ m k : ℕ, ∃ z : ℤ, exAI_aQ m k = z) :=
  ⟨exAI_hQ_int, exAI_aQ_int⟩

/-- **J117 — derivative integrality (tex l.4001-4005).** (1) For `L ≥ 3`,
`N^{-1} ∂_v log P_L(v, q) = ∑_{i=1}^{3} (∂_{v_{{0, e_i}}} P_L / P_L)|_{v_e = v}`, `N = L³`, and
each rooted ratio has integer coefficients (`exAI_rootedRatio L i` is an integer series).
(2) Both logarithmic derivatives of `P_L` are images of integer series, `∂_i log P_L = P_L⁻¹ ∂_i
P_L`, and (3) the unnormalised Euler derivatives `v ∂_v log P_L`, `q ∂_q log P_L` have integer
coefficients. (4) Coprime volumes: a rational number `x` with `L³ x ∈ ℤ` and `(L + 1)³ x ∈ ℤ` is
an integer; with the stabilisation on the two consecutive tori of sides `m + 3` and `m + 4`
this gives (5) `e_i [v^m q^k] Φ ∈ ℤ` for `e = (m, k)`, the integer assertions of Theorem
`field:local-auto`. -/
theorem exAI_log_derivative_integral :
    (∀ (L : ℕ) [NeZero L], 3 ≤ L → MvPowerSeries.pderiv 0 (exAI_logP L) =
      ((L : ℚ) ^ 3) • ∑ i : Fin 3,
        MvPowerSeries.map (Int.castRingHom ℚ) (exAI_rootedRatio L i)) ∧
    (∀ (L : ℕ) [NeZero L] (i : Fin 2), MvPowerSeries.pderiv i (exAI_logP L) =
      MvPowerSeries.map (Int.castRingHom ℚ)
        (MvPowerSeries.invOfUnit ((exAI_P L : MvPolynomial (Fin 2) ℤ) :
            MvPowerSeries (Fin 2) ℤ) 1 *
          MvPowerSeries.pderiv i ((exAI_P L : MvPolynomial (Fin 2) ℤ) :
            MvPowerSeries (Fin 2) ℤ))) ∧
    (∀ (L : ℕ) [NeZero L] (i : Fin 2) (e : Fin 2 →₀ ℕ),
      ∃ z : ℤ, (e i : ℚ) * MvPowerSeries.coeff e (exAI_logP L) = z) ∧
    (∀ (x : ℚ) (L : ℕ), (∃ z : ℤ, (L : ℚ) ^ 3 * x = z) →
      (∃ z : ℤ, ((L + 1 : ℕ) : ℚ) ^ 3 * x = z) → ∃ z : ℤ, x = z) ∧
    (∀ (i : Fin 2) (m k : ℕ),
      ∃ z : ℤ, ((Finsupp.single 0 m + Finsupp.single 1 k : Fin 2 →₀ ℕ) i : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi = z) :=
  ⟨fun _ _ hL ↦ exAI_rooted_ratio hL,
    fun L _ i ↦ exAI_fm_pderiv_log (exAI_P L) (exAI_constantCoeff_P L) i,
    fun L _ i e ↦ exAI_euler_logP_int L i e, exAI_fm_int_of_coprime_volumes,
    exAI_euler_Phi_int⟩

/-! ### Bridges to the local gadget of stage ExAL -/

/-- The odd boundary of stage ExAL (`exAL_odd`, the local gadget) is `exAI_odd`. -/
theorem exAI_odd_eq_exAL_odd (L : ℕ) [NeZero L] (A : Finset (Sym2 (InfraSite L))) :
    exAL_odd L A = exAI_odd L A := rfl

/-- The unsigned matching polynomial `P̃_L` of stage ExAL in terms of `exAI_odd`: it differs from
`P_L(v, q) = exAI_P L` exactly by the factor `d_{|∂A|/2}` in the term of each edge set `A`. -/
theorem exAI_Ptilde_eq (L : ℕ) [NeZero L] :
    exAL_Ptilde L = ∑ A ∈ (infraEdges L).powerset,
      MvPolynomial.C ((exAL_dfact ((exAI_odd L A).card / 2) : ℕ) : ℤ) *
        MvPolynomial.X 0 ^ A.card * MvPolynomial.X 1 ^ ((exAI_odd L A).card / 2) := rfl

end

end Ising3D
