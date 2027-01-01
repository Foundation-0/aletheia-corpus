import Ising.PaperII.Results.Definitions.CriticalPoint
import Ising.PaperII.Results.CriticalPhenomena.TemperatureAndHeatBounds
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.Shared.Analyticity.Pressure.FieldZeroFree
import Ising.Shared.Lattice.GibbsStates.GibbsBetaMono
import Ising.Shared.Pressure.LeeYang.LeeYangMeasure
import Ising.PaperII.Moments.Thermodynamics.Measure
import Ising.PaperII.Pressure.TreeExpansion.Height
import Ising.PaperII.MagneticField.Correlations.Definitions
import Ising.Shared.HighField.LatticeGas.LatticeGasIdentity

/-!
# Paper II, revision 6a8987da: section 8, part B

Theorems: uniform_hot_moments.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.

## The proof

The paper cites the joint analyticity in `(K, h)` near zero field below `T_c` [Ott, cor. 1.4].
The library has its finite-volume core, `ottField_zeroFree`: below `K_c` the partition function
of the cubes `[0, N s)³` has no zero in a polydisc of complex coupling and complex field, uniformly
in `N`. Here:

* `hotGap_partitionFn_eq`: `Z_Λ(K, w) = e^{K |bonds| + w |Λ|} Ξ_Λ(e^{-2w})` for complex `w`;
* `hotGap_re_le`: a zero-free field disc of radius `ε ≤ 1` puts every zero `ζ = e^{iθ}` of `Ξ_Λ`
  at `|θ| ≥ 2ε`, so `Re ζ ≤ cos 2ε`;
* `hotGap_M_le`: the gap passes to the weak limit `ν_K` of the folded zero-counting measures, so
  `M_n(K) = ∫ λ^n dν_K ≤ ((1 + cos 2ε)/2)^n`;
* `hotGap_local`, `hotGap_uniform`: the gap is locally uniform in `K`, hence uniform on compact
  subintervals of `(0, K_c)`;
* `hotGap_small`: near `K = 0` the bound `|B_n(y)| ≤ 227ⁿ` gives `M_n(K) ≤ 2 (1/2)^n`;
* `hotGap_moments`: `M_n(K) ≤ 2 q^n`, `q < 1`, for `0 ≤ K ≤ K₂ < K_c`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial PowerSeries

set_option autoImplicit false

namespace Ising3D

/-- The bond sum of `S` is the number of bonds minus twice the number of bonds cut by `S`. -/
theorem hotGap_bondSum_eq (Λ S : Finset Site) :
    ottLimitBondSum Λ S = (bonds Λ).card -
      2 * (((bonds Λ).filter fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)).card : ℝ) := by
  have h1 : ∀ b ∈ bonds Λ, spin S b.1 * spin S (b.1 + unitVec b.2) =
      1 - 2 * (if ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S) then 1 else 0) := by
    intro b _
    simp only [spin]
    split_ifs <;> simp_all <;> norm_num
  rw [ottLimitBondSum, Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

/-- For `S ⊆ Λ` the magnetisation is `|Λ| - 2 |S|`. -/
theorem hotGap_totalMag_eq (Λ S : Finset Site) (hS : S ⊆ Λ) :
    ottField_totalMag Λ S = Λ.card - 2 * (S.card : ℝ) := by
  have h2 : ∀ x ∈ Λ, spin S x = 1 - 2 * (if x ∈ S then 1 else 0) := by
    intro x _
    simp only [spin]
    split_ifs <;> norm_num
  rw [ottField_totalMag, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  simp

/-- `Z_Λ(K, w) = e^{K |bonds| + w |Λ|} Ξ_Λ(e^{-2w})` at real `K` and complex field `w`. -/
theorem hotGap_partitionFn_eq (Λ : Finset Site) (K : ℝ) (w : ℂ) :
    ottLimitPartitionFn Λ (fun _ ↦ (K : ℂ)) w =
      Complex.exp (K * (bonds Λ).card + w * Λ.card) *
        Polynomial.aeval (Complex.exp (-2 * w)) (latticeGasPoly Λ K) := by
  rw [ottField_partitionFn_iso, latticeGasPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [Polynomial.aeval_monomial, hotGap_bondSum_eq, hotGap_totalMag_eq Λ S hS,
    Complex.coe_algebraMap, Complex.ofReal_exp, ← Complex.exp_natCast_mul, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- The zeros of `Ξ_Λ` as a multiset of points of the unit circle (as in
`exists_multiset_circle_gasLogCoeff`), closed under inversion, whose power sums give the
coefficients of `log Ξ_Λ`, and each of which is a zero of `Ξ_Λ`. -/
theorem hotGap_multiset (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) :
    ∃ s : Multiset Circle, Multiset.card s = Λ.card ∧ (s.map fun c ↦ c⁻¹) = s ∧
      (∀ n : ℕ, 1 ≤ n →
        gasLogCoeff Λ K n = -(s.map fun c : Circle ↦ ((c : ℂ) ^ n).re).sum / n) ∧
      ∀ c ∈ s, Polynomial.aeval (c : ℂ) (latticeGasPoly Λ K) = 0 := by
  set Q : ℂ[X] := (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) with hQ
  have hpal := reflect_latticeGasPoly Λ K
  have hdeg : (latticeGasPoly Λ K).natDegree = Λ.card := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_latticeGasPoly_le Λ K) ?_
    rw [← hpal, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
      latticeGasPoly_coeff_zero]
    exact one_ne_zero
  have hcard : Multiset.card Q.roots = Λ.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ, Polynomial.natDegree_map, hdeg]
  have hQ0 : Q.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.coeff_map,
      latticeGasPoly_coeff_zero, map_one]
  have hroot : ∀ ζ ∈ Q.roots, Polynomial.aeval ζ (latticeGasPoly Λ K) = 0 := fun ζ hζ ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rwa [Polynomial.IsRoot, hQ, Polynomial.eval_map_algebraMap] at h1
  have hne : ∀ ζ ∈ Q.roots, ζ ≠ 0 := fun ζ hζ h ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rw [Polynomial.IsRoot, h, hQ0] at h1
    exact one_ne_zero h1
  have hnorm : ∀ ζ ∈ Q.roots, ‖ζ‖ = 1 := by
    intro ζ hζ
    have h1 : 1 ≤ ‖ζ‖ :=
      not_lt.mp fun h ↦ latticeGasPoly_aeval_ne_zero Λ K hK ζ h (hroot ζ hζ)
    have h2 : Polynomial.aeval ζ⁻¹ (latticeGasPoly Λ K) = 0 := by
      let _ : Invertible ζ := invertibleOfNonzero (hne ζ hζ)
      have h3 := (Polynomial.eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) ζ Λ.card
        (latticeGasPoly Λ K) hdeg.le).mpr (by rw [← Polynomial.aeval_def]; exact hroot ζ hζ)
      rwa [hpal, invOf_eq_inv, ← Polynomial.aeval_def] at h3
    have h3 : 1 ≤ ‖ζ⁻¹‖ :=
      not_lt.mp fun h ↦ latticeGasPoly_aeval_ne_zero Λ K hK ζ⁻¹ h h2
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr (hne ζ hζ))] at h3
    exact le_antisymm h3 h1
  have hconj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
    have h : Q.map (starRingEnd ℂ) = Q := by
      rw [hQ, Polynomial.map_map,
        show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ from
          RingHom.ext fun x ↦ Complex.conj_ofReal x]
    calc Q.roots.map (starRingEnd ℂ) = (Q.map (starRingEnd ℂ)).roots :=
          ((IsAlgClosed.splits Q).roots_map _).symm
      _ = Q.roots := by rw [h]
  have hinv : (Q.roots.map fun ζ ↦ ζ⁻¹) = Q.roots := by
    conv_rhs => rw [← hconj]
    refine Multiset.map_congr rfl fun ζ hζ ↦ ?_
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm ζ hζ]
    simp
  have hP1 : PowerSeries.HasSubst (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, latticeGasPoly_coeff_zero, sub_self]
  have hc : PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) =
      (Q : ℂ⟦X⟧) - 1 := by
    ext m
    simp [hQ, Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_one]
  have hmap : ∀ n : ℕ, 1 ≤ n →
      ((gasLogCoeff Λ K n : ℝ) : ℂ) = -(Q.roots.map fun c ↦ c ^ n).sum / n := by
    intro n hn
    have h1 : PowerSeries.map (algebraMap ℝ ℂ) ((PowerSeries.log ℝ).subst
        (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) = (PowerSeries.log ℂ).subst
          (PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) := by
      rw [← PowerSeries.map_log (algebraMap ℝ ℂ)]
      exact PowerSeries.map_subst hP1 _
    have h2 := congrArg (PowerSeries.coeff n) h1
    rw [PowerSeries.coeff_map, hc] at h2
    rw [← coeff_logOf_multiset_prod Q.roots n hn, ← hinv, ← coe_eq_prod_one_sub_inv_roots Q hQ0,
      PowerSeries.logOf_eq, ← h2]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : Multiset Circle, s.map (fun c : Circle ↦ (c : ℂ)) = Q.roots :=
    ⟨Q.roots.pmap (fun z hz ↦ (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)) hnorm,
      (Multiset.map_pmap _ _ _ _).trans
        ((Multiset.pmap_eq_map _ _ _ _).trans (Multiset.map_id _))⟩
  refine ⟨s, ?_, ?_, fun n hn ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← hcard, ← hs, Multiset.card_map]
  · refine Multiset.map_injective Circle.coe_injective ?_
    show (s.map fun c ↦ c⁻¹).map (fun c : Circle ↦ (c : ℂ)) = s.map fun c : Circle ↦ (c : ℂ)
    rw [Multiset.map_map, hs]
    conv_rhs => rw [← hinv, ← hs, Multiset.map_map]
    rfl
  · have h1 : (s.map fun c : Circle ↦ ((c : ℂ) ^ n).re) =
        (Q.roots.map fun c ↦ c ^ n).map Complex.reAddGroupHom := by
      rw [← hs, Multiset.map_map, Multiset.map_map]
      rfl
    rw [h1, ← map_multiset_sum, Complex.coe_reAddGroupHom, ← Complex.neg_re,
      ← Complex.div_natCast_re, ← hmap n hn, Complex.ofReal_re]
  · refine hroot _ ?_
    rw [← hs]
    exact Multiset.mem_map_of_mem _ hc

/-- A zero-free field disc of radius `ε ≤ 1` about `w = 0` keeps the zeros of `Ξ_Λ` on the unit
circle away from `1`: `Re ζ ≤ cos 2ε`. -/
theorem hotGap_re_le (Λ : Finset Site) (K ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfree : ∀ w : ℂ, ‖w‖ < ε → ottLimitPartitionFn Λ (fun _ ↦ (K : ℂ)) w ≠ 0)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hroot : Polynomial.aeval ζ (latticeGasPoly Λ K) = 0) :
    ζ.re ≤ Real.cos (2 * ε) := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  set θ := Complex.arg ζ with hθ
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ
    exact zero_ne_one hζ
  have hcos : Real.cos θ = ζ.re := by
    rw [hθ, Complex.cos_arg hζ0, hζ, div_one]
  have hπ : 2 * ε ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hθlt : |θ| < 2 * ε := by
    by_contra hge
    replace hge := not_lt.1 hge
    have h1 : Real.cos |θ| ≤ Real.cos (2 * ε) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (abs_le.2 ⟨by linarith [Complex.neg_pi_lt_arg ζ], Complex.arg_le_pi ζ⟩) hge
    rw [Real.cos_abs, hcos] at h1
    linarith
  have hexp : Complex.exp (-2 * (-((θ / 2 : ℝ) : ℂ) * Complex.I)) = ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ, Complex.ofReal_one, one_mul] at h
    rw [← hθ] at h
    conv_rhs => rw [← h]
    congr 1
    push_cast
    ring
  refine hfree (-((θ / 2 : ℝ) : ℂ) * Complex.I) ?_ ?_
  · rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_two]
    linarith
  · rw [hotGap_partitionFn_eq, hexp, hroot, mul_zero]

/-- The cubes `[0, N s)³` exhaust `ℤ³_{≥ 0}`: `N ↦ (N s, N s, N s)` tends to infinity. -/
theorem hotGap_tendsto_cube (s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ (![N * s, N * s, N * s] : Fin 3 → ℕ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b 0 + b 1 + b 2, fun N hN i ↦ ?_⟩
  have : N ≤ N * s := Nat.le_mul_of_pos_right N hs
  fin_cases i <;> simp <;> omega


/-- **The gap passes to the thermodynamic measure.** If, for some `s ≥ 1`, every zero `ζ` of the
lattice-gas polynomial on the unit circle of every cube `[0, N s)³` satisfies `Re ζ ≤ c`, then the
moments of `ν_K` obey `M_n(K) ≤ ((1 + c)/2)^n`: `ν_K` is carried by `[0, (1 + c)/2]`. -/
theorem hotGap_M_le (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (s : ℕ) (hs : 1 ≤ s)
    (hroot : ∀ N : ℕ, 1 ≤ N → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      Polynomial.aeval ζ (latticeGasPoly (box ![N * s, N * s, N * s]) K) = 0 → ζ.re ≤ c)
    (n : ℕ) : exAE_M n K ≤ ((1 + c) / 2) ^ n := by
  choose t hcard hinv hcoef hrt using
    fun N : ℕ ↦ hotGap_multiset (box ![N * s, N * s, N * s]) K hK
  set ν : ℕ → ProbabilityMeasure Circle := fun N ↦ circleEmpirical (t N) with hν
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ν) (by simp)
  have hT : ∀ f : BoundedContinuousFunction Circle ℝ,
      Tendsto (fun N ↦ ∫ z, f z ∂(ν N : Measure Circle)) U
        (𝓝 (∫ z, f z ∂(μ : Measure Circle))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
  have hev : ∀ᶠ N in (U : Filter ℕ), 1 ≤ N ∧ t N ≠ 0 := by
    refine hU ((eventually_ge_atTop 1).mono fun N hN ↦ ⟨hN, ?_⟩)
    rw [← Multiset.card_pos, hcard, card_box]
    have : 0 < N * s := Nat.mul_pos hN hs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact Nat.mul_pos (Nat.mul_pos this this) this
  have hspec : IsProbabilityMeasure (μ : Measure Circle) ∧
      (μ : Measure Circle).map (fun z ↦ z⁻¹) = μ ∧ ∀ m : ℕ, 1 ≤ m →
        ∫ z : Circle, ((z : ℂ) ^ m).re ∂(μ : Measure Circle) = -(m : ℝ) * mayerCoeff m K := by
    refine ⟨inferInstance, ?_, ?_⟩
    · have hmeas : Measurable fun z : Circle ↦ z⁻¹ := continuous_inv.measurable
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
      let g : BoundedContinuousFunction Circle ℝ :=
        f.compContinuous ⟨fun z ↦ z⁻¹, continuous_inv⟩
      refine tendsto_nhds_unique (hT g) ((hT f).congr' ?_)
      filter_upwards [hev] with N hN
      simp only [hν, g, integral_circleEmpirical _ hN.2]
      congr 2
      conv_lhs => rw [← hinv N, Multiset.map_map]
      rfl
    · intro m hm
      let f : BoundedContinuousFunction Circle ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ ((z : ℂ) ^ m).re, by fun_prop⟩
      refine tendsto_nhds_unique (hT f) ?_
      refine ((((tendsto_mayerCoeff K hK m).comp (hotGap_tendsto_cube s hs)).mono_left
        hU).const_mul (-(m : ℝ))).congr' ?_
      filter_upwards [hev] with N hN
      simp only [hν, f, integral_circleEmpirical _ hN.2,
        BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, Function.comp]
      rw [hcoef N m hm, hcard, card_box]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
  have hμeq : (μ : Measure Circle) = exAG_mu K := exAG_mu_unique K hK μ hspec
  let f : BoundedContinuousFunction Circle ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ ((1 + (z : ℂ).re) / 2) ^ n, by fun_prop⟩
  have h1 : exAE_M n K = ∫ z, f z ∂(μ : Measure Circle) := by
    rw [← exAG_nu_moment K hK n, exAG_integral_nu K _ (continuous_pow n).aestronglyMeasurable,
      ← hμeq]
    rfl
  rw [h1]
  refine le_of_tendsto (hT f) ?_
  filter_upwards [hev] with N hN
  simp only [hν, integral_circleEmpirical _ hN.2]
  have hpos : (0 : ℝ) < Multiset.card (t N) := by
    exact_mod_cast Multiset.card_pos.2 hN.2
  rw [div_le_iff₀ hpos]
  have hle := Multiset.sum_le_card_nsmul ((t N).map f) (((1 + c) / 2) ^ n) ?_
  · rw [Multiset.card_map, nsmul_eq_mul] at hle
    linarith
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    have hre := hroot N hN.1 z (Circle.norm_coe z) (hrt N z hz)
    have h0 := (exAG_fold_mem z).1
    simp only [f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    exact pow_le_pow_left₀ h0 (by linarith) n


/-- **Local uniform gap below `K_c`.** For `0 < β₀ < K_c` (Ott's zero-free polydisc in coupling
and field, `ottField_zeroFree`) there are `η > 0` and `0 ≤ q < 1` with `M_n(K) ≤ q^n` for every
`n` and every `K ≥ 0` with `|K - β₀| < η`. -/
theorem hotGap_local (β₀ : ℝ) (hβ : 0 < β₀) (hc : β₀ < criticalCoupling) :
    ∃ η q : ℝ, 0 < η ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ K : ℝ, 0 ≤ K → |K - β₀| < η → ∀ n : ℕ, exAE_M n K ≤ q ^ n := by
  obtain ⟨ε, s, hε, hs, hfree⟩ :=
    ottField_zeroFree hβ (summable_twoPoint_of_lt_criticalCoupling hβ.le hc)
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hsin : 0 < Real.sin ε' :=
    Real.sin_pos_of_pos_of_lt_pi hε'0 (by linarith [Real.pi_gt_three])
  refine ⟨ε, (1 + Real.cos (2 * ε')) / 2, hε, ?_, ?_, fun K hK hKβ n ↦ ?_⟩
  · linarith [Real.neg_one_le_cos (2 * ε')]
  · have h1 := Real.cos_sq ε'
    have h2 := Real.sin_sq_add_cos_sq ε'
    nlinarith [pow_pos hsin 2]
  · refine hotGap_M_le K hK _ s hs (fun N hN ζ hζ hroot ↦ ?_) n
    refine hotGap_re_le _ K ε' hε'0 hε'1 (fun w hw ↦ ?_) ζ hζ hroot
    have h := hfree N hN ((K - β₀ : ℝ) : ℂ) w
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hKβ) (lt_of_lt_of_le hw hε'ε)
    have he : (fun _ : Fin 3 ↦ (β₀ : ℂ) + ((K - β₀ : ℝ) : ℂ)) = fun _ ↦ (K : ℂ) := by
      funext
      push_cast
      ring
    rwa [he] at h

/-- **Uniform gap on a compact interval below `K_c`** (compactness of `[K₁, K₂]`): for
`0 < K₁` and `K₂ < K_c` there is `0 ≤ q < 1` with `M_n(K) ≤ q^n` for all `n` and
`K ∈ [K₁, K₂]`. -/
theorem hotGap_uniform (K₁ K₂ : ℝ) (h1 : 0 < K₁) (h2 : K₂ < criticalCoupling) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ K ∈ Set.Icc K₁ K₂, ∀ n : ℕ, exAE_M n K ≤ q ^ n := by
  refine (isCompact_Icc (a := K₁) (b := K₂)).induction_on
    (p := fun U ↦ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ K ∈ U, ∀ n : ℕ, exAE_M n K ≤ q ^ n)
    ⟨0, le_rfl, one_pos, fun K hK ↦ hK.elim⟩ ?_ ?_ ?_
  · intro U V hUV ⟨q, hq0, hq1, hq⟩
    exact ⟨q, hq0, hq1, fun K hK ↦ hq K (hUV hK)⟩
  · intro U V ⟨q, hq0, hq1, hq⟩ ⟨r, hr0, hr1, hr⟩
    refine ⟨max q r, le_max_of_le_left hq0, max_lt hq1 hr1, fun K hK n ↦ ?_⟩
    rcases hK with hK | hK
    · exact (hq K hK n).trans (pow_le_pow_left₀ hq0 (le_max_left q r) n)
    · exact (hr K hK n).trans (pow_le_pow_left₀ hr0 (le_max_right q r) n)
  · intro β hβ
    obtain ⟨η, q, hη, hq0, hq1, hq⟩ :=
      hotGap_local β (by linarith [hβ.1]) (by linarith [hβ.2])
    refine ⟨Set.Ioo (β - η) (β + η) ∩ Set.Ioi 0, mem_nhdsWithin_of_mem_nhds
      (inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
        (Ioi_mem_nhds (by linarith [hβ.1]))), q, hq0, hq1, fun K hK ↦ hq K hK.2.le ?_⟩
    rw [abs_lt]
    constructor <;> linarith [hK.1.1, hK.1.2]

/-- **High temperature** (the bound `|B_n(y)| ≤ 227ⁿ`, `p2K_B_norm_disk`): for `0 ≤ K ≤ 1/454`
and `n ≥ 1`, `M_n(K) ≤ 2 (1/2)^n`. -/
theorem hotGap_small (K : ℝ) (hK : 0 ≤ K) (hK1 : K ≤ 1 / 454) (n : ℕ) (hn : 1 ≤ n) :
    exAE_M n K ≤ 2 * (1 / 2) ^ n := by
  have hy0 : 0 < exAE_y K := Real.exp_pos _
  have hd0 : 0 ≤ exAE_d K := by
    rw [exAE_d, exAE_y]
    linarith [Real.exp_le_one_iff.2 (by linarith : -4 * K ≤ 0)]
  have hd : 227 * exAE_d K ≤ 1 / 2 := by
    have := Real.add_one_le_exp (-4 * K)
    rw [exAE_d, exAE_y]
    linarith
  have hB : |Polynomial.aeval (exAE_y K) (exAE_B n)| ≤ 227 ^ n := by
    have hy1 : exAE_y K ≤ 1 := by
      rw [exAE_y, Real.exp_le_one_iff]
      linarith
    have h1 := p2K_B_norm_disk n (exAE_y K : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; linarith)
    have h2 : Polynomial.aeval (exAE_y K : ℂ) (exAE_B n) =
        ((Polynomial.aeval (exAE_y K) (exAE_B n) : ℝ) : ℂ) :=
      Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B n)
    rwa [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [exAG_M_eq K n hn]
  calc 2 * exAE_d K ^ n * Polynomial.aeval (exAE_y K) (exAE_B n)
      ≤ 2 * exAE_d K ^ n * 227 ^ n := by
        gcongr
        exact (le_abs_self _).trans hB
    _ = 2 * (227 * exAE_d K) ^ n := by rw [mul_pow]; ring
    _ ≤ 2 * (1 / 2) ^ n := by gcongr

/-- **Uniform hot moments, library form.** For `K₂ < K_c` there is `0 < q < 1` with
`M_n(K) ≤ 2 q^n` for every `n ≥ 1` and every `0 ≤ K ≤ K₂`. -/
theorem hotGap_moments (K₂ : ℝ) (h2 : K₂ < criticalCoupling) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ K : ℝ, 0 ≤ K → K ≤ K₂ → ∀ n : ℕ, 1 ≤ n →
      exAE_M n K ≤ 2 * q ^ n := by
  obtain ⟨r, hr0, hr1, hr⟩ := hotGap_uniform (1 / 454) K₂ (by norm_num) h2
  refine ⟨max (1 / 2) r, lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hr1,
    fun K hK hK2 n hn ↦ ?_⟩
  rcases le_or_gt K (1 / 454) with hs | hs
  · exact (hotGap_small K hK hs n hn).trans (by gcongr; exact le_max_left _ _)
  · have h3 : 0 ≤ (max (1 / 2) r) ^ n := pow_nonneg (le_max_of_le_right hr0) n
    calc exAE_M n K ≤ r ^ n := hr K ⟨hs.le, hK2⟩ n
      _ ≤ (max (1 / 2) r) ^ n := pow_le_pow_left₀ hr0 (le_max_right _ _) n
      _ ≤ 2 * (max (1 / 2) r) ^ n := by linarith

end Ising3D

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- `m_0(y) = 1`. -/
theorem chR6B_aux_moment_zero (y : ℝ) : moment 0 y = 1 := by
  simp [moment, Bval, Bpoly, Cpoly]

/-- **C103 (eq:uniform-hot-moments, 08:86-100).** Fix `0 < ε < 1 - y_c`. For all sufficiently small
`δ > 0` there is `C_ε` with `Σ_{r ≥ 0} m_r(y)(1 + δ)^r ≤ C_ε` for `y_c + ε ≤ y ≤ 1` (`m_0 = 1`);
in particular (08:99-100) `X_N(y) ≤ C_ε` for all `N` on this interval. The paper derives it from
the joint analyticity in `(K, h)` near zero field below `T_c` [Ott, corollary 1.4]. -/
theorem uniform_hot_moments (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 - Real.exp (-4 * critCoupling)) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ y ∈ Set.Icc (Real.exp (-4 * critCoupling) + ε) 1,
        Summable (fun r : ℕ ↦ moment r y * (1 + δ) ^ r) ∧
        ∑' r : ℕ, moment r y * (1 + δ) ^ r ≤ C ∧ ∀ N : ℕ, critX N y ≤ C := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  set K₂ := -(1 / 4) * Real.log (yc + ε) with hK₂def
  have hyc0 : 0 < yc := Real.exp_pos _
  have hK₂ : K₂ < Ising3D.criticalCoupling := by
    rw [← chCr_aux_critCoupling_eq]
    have h := Real.log_lt_log hyc0 (by linarith : yc < yc + ε)
    rw [hyc, Real.log_exp] at h
    rw [hK₂def]
    linarith
  obtain ⟨q, hq0, hq1, hq⟩ := Ising3D.hotGap_moments K₂ hK₂
  set ρ := (1 + q) / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hqρ : q < ρ := by linarith
  refine ⟨ρ / q - 1, 2 / (1 - ρ), ?_, fun δ hδ hδ₀ y hy ↦ ?_⟩
  · rw [sub_pos, one_lt_div hq0]
    exact hqρ
  have hy0 : 0 < y := by linarith [hy.1]
  have hK0 : 0 ≤ couplingOf y := chCr_aux_couplingOf_nonneg y hy0 hy.2
  have hKle : couplingOf y ≤ K₂ := by
    have h := Real.log_le_log (by linarith) hy.1
    rw [couplingOf, hK₂def]
    linarith
  have hqδ : q * (1 + δ) ≤ ρ := by
    have h : 1 + δ ≤ ρ / q := by linarith
    calc q * (1 + δ) ≤ q * (ρ / q) := by gcongr
      _ = ρ := by field_simp
  have hmom : ∀ r : ℕ, 0 ≤ moment r y ∧ moment r y * (1 + δ) ^ r ≤ 2 * ρ ^ r := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [chR6B_aux_moment_zero]
      norm_num
    · rw [chP_aux_moment_eq r hr y hy0, ← ch_couplingOf_eq]
      have hM0 := Ising3D.exAP_M_nonneg _ hK0 r
      have hM := hq _ hK0 hKle r hr
      refine ⟨hM0, ?_⟩
      calc Ising3D.exAE_M r (couplingOf y) * (1 + δ) ^ r ≤ 2 * q ^ r * (1 + δ) ^ r := by
            gcongr
        _ = 2 * (q * (1 + δ)) ^ r := by rw [mul_pow]; ring
        _ ≤ 2 * ρ ^ r := by gcongr
  have hterm0 : ∀ r : ℕ, 0 ≤ moment r y * (1 + δ) ^ r := fun r ↦
    mul_nonneg (hmom r).1 (pow_nonneg (by linarith) r)
  have hgeo : Summable (fun r : ℕ ↦ 2 * ρ ^ r) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left 2
  have hsum : Summable (fun r : ℕ ↦ moment r y * (1 + δ) ^ r) :=
    Summable.of_nonneg_of_le hterm0 (fun r ↦ (hmom r).2) hgeo
  have htsum : ∑' r : ℕ, moment r y * (1 + δ) ^ r ≤ 2 / (1 - ρ) := by
    calc ∑' r : ℕ, moment r y * (1 + δ) ^ r ≤ ∑' r : ℕ, 2 * ρ ^ r :=
          hsum.tsum_le_tsum (fun r ↦ (hmom r).2) hgeo
      _ = 2 / (1 - ρ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1, div_eq_mul_inv]
  refine ⟨hsum, htsum, fun N ↦ ?_⟩
  have hX : critX N y = ∑ r ∈ Finset.range (N + 1), moment r y := by
    rw [critX, chP_aux_sum_Icc_eq, Finset.sum_range_succ', chR6B_aux_moment_zero, add_comm]
  calc critX N y = ∑ r ∈ Finset.range (N + 1), moment r y := hX
    _ ≤ ∑ r ∈ Finset.range (N + 1), moment r y * (1 + δ) ^ r :=
        Finset.sum_le_sum fun r _ ↦ le_mul_of_one_le_right (hmom r).1 (one_le_pow₀ (by linarith))
    _ ≤ ∑' r : ℕ, moment r y * (1 + δ) ^ r := hsum.sum_le_tsum _ fun r _ ↦ hterm0 r
    _ ≤ 2 / (1 - ρ) := htsum

end IsingGalois
