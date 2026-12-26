/- Reading edition
Shows every finite-dimensional complex normed space has a basis and dual functionals of
norm at most one, and uses this to bound the rank of a subspace closely approximated by a
rank N subspace.
-/

import Mathlib
import P.PureShimura.M.ModularFunctionBoundStatements

set_option autoImplicit false

namespace PureShimura2.ModularFunctionBounds

theorem exists_unit_bounded_basis (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    ∃ (e : Fin (Module.finrank ℂ V) → V) (f : Fin (Module.finrank ℂ V) → V →L[ℂ] ℂ),
      (∀ i, ‖e i‖ ≤ 1) ∧ (∀ i, ‖f i‖ ≤ 1) ∧ ∀ v : V, v = ∑ i, f i v • e i := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let D := b.det
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hc0 : Continuous fun v : Fin (Module.finrank ℂ V) → V => D v := by
    simp_rw [D, Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Module.Basis.toMatrix_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have hcont : Continuous fun v : Fin (Module.finrank ℂ V) → V => ‖D v‖ := hc0.norm
  obtain ⟨e, he, hmax⟩ := (isCompact_univ_pi fun _ => isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨fun _ => 0, fun i _ => by simp⟩ hcont.continuousOn
  have he1 : ∀ i, ‖e i‖ ≤ 1 := fun i => by simpa using he i (Set.mem_univ i)
  have hDMaxOnUnitBall : ∀ v : Fin (Module.finrank ℂ V) → V, (∀ i, ‖v i‖ ≤ 1) → ‖D v‖ ≤ ‖D e‖ := fun v hWitness =>
    hmax (fun i _ => by simpa using hWitness i)
  have hDeNeZero : D e ≠ 0 := by
    intro h0
    let c : Fin (Module.finrank ℂ V) → ℂ := fun i => ((‖b i‖ : ℂ))⁻¹
    have hc : ∀ i, c i ≠ 0 := fun i => by
      simp only [c, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero, norm_eq_zero]; exact b.ne_zero i
    have hWitness : ∀ i, ‖c i • b i‖ ≤ 1 := fun i => by
      have h5 : ‖c i • b i‖ = 1 := by
        simp only [c, norm_smul, norm_inv, Complex.norm_real, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (b.ne_zero i))
      exact h5.le
    have h1 := hDMaxOnUnitBall (fun i => c i • b i) hWitness
    rw [h0, norm_zero] at h1
    have h2 : D (fun i => c i • b i) = (∏ i, c i) • D b := D.toMultilinearMap.map_smul_univ c b
    rw [show D b = 1 from b.det_self, smul_eq_mul, mul_one] at h2
    have h3 : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hc i
    rw [h2] at h1
    exact h3 (norm_le_zero_iff.1 h1)
  let fl : Fin (Module.finrank ℂ V) → V →ₗ[ℂ] ℂ := fun i => (D e)⁻¹ • D.toMultilinearMap.toLinearMap e i
  have hfl : ∀ i x, fl i x = (D e)⁻¹ * D (Function.update e i x) := fun i x => by
    simp [fl, MultilinearMap.toLinearMap_apply]
  have hfb : ∀ i (x : V), ‖x‖ ≤ 1 → ‖fl i x‖ ≤ 1 := fun i x hx => by
    rw [hfl, norm_mul, norm_inv]
    have h3 := hDMaxOnUnitBall (Function.update e i x) (fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hx
      · rw [Function.update_of_ne hj]; exact he1 j)
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hDeNeZero)]
    simpa using h3
  have hFlNormLe : ∀ i (x : V), ‖fl i x‖ ≤ ‖x‖ := fun i x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have hNormalizedNormOne : ‖((‖x‖ : ℂ))⁻¹ • x‖ = 1 := by
        simp only [norm_smul, norm_inv, Complex.norm_real, norm_norm]
        exact inv_mul_cancel₀ hn
      have h4 := hfb i (((‖x‖ : ℂ))⁻¹ • x) hNormalizedNormOne.le
      rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, norm_norm] at h4
      rwa [inv_mul_le_iff₀ (norm_pos_iff.2 hx), mul_one] at h4
  have hFlOnBasis : ∀ i j, fl i (e j) = if j = i then 1 else 0 := fun i j => by
    rw [hfl]
    split_ifs with h
    · subst h
      rw [Function.update_eq_self, inv_mul_cancel₀ hDeNeZero]
    · rw [D.map_eq_zero_of_eq (Function.update e i (e j)) (i := i) (j := j)
        (by simp [Function.update_of_ne h]) (Ne.symm h), mul_zero]
  have hExpand19 : ∀ v : V, v = ∑ i, fl i v • e i := fun v => by
    obtain ⟨-, hSpanEqTop⟩ := (Module.Basis.is_basis_iff_det (e := b)).2 (isUnit_iff_ne_zero.2 hDeNeZero)
    have hWitness : v ∈ Submodule.span ℂ (Set.range e) := by rw [hSpanEqTop]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hWitness
    have hci : ∀ i, fl i v = c i := fun i => by
      rw [← hc, map_sum]
      simp [hFlOnBasis]
    conv_lhs => rw [← hc]
    simp only [hci]
  refine ⟨e, fun i => LinearMap.toContinuousLinearMap (fl i), he1, fun i => ?_, fun v => ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using hFlNormLe i x
  · simpa using hExpand19 v

theorem rank_le_of_approximating : ZilberPink3 := by
  intro E _ _ U V N hV hUV
  classical
  have hfin : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hV (Cardinal.natCast_lt_aleph0))
  obtain ⟨e, f, he1, hf1, hExpand19⟩ := exists_unit_bounded_basis V
  have hk : Module.finrank ℂ V ≤ N := by
    rw [← Module.finrank_eq_rank] at hV
    exact_mod_cast hV
  choose g hg hgn using fun i => exists_extension_norm_eq V (f i)
  let L : U →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i => (g i).toLinearMap.comp U.subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hgu : ∀ i, g i (u : E) = 0 := fun i => by
      have h7 := congrFun hu i
      simpa [L] using h7
    obtain ⟨v, hVMem, hWitness⟩ := hUV u u.2
    obtain ⟨c, hc⟩ : ∃ c : Fin (Module.finrank ℂ V) → ℂ, ∀ i, c i = f i ⟨v, hVMem⟩ := ⟨_, fun _ => rfl⟩
    have hVExpansion : v = ∑ i, c i • ((e i : V) : E) := by
      have hExpansionVal := congrArg Subtype.val (hExpand19 ⟨v, hVMem⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hExpansionVal
      simpa [hc] using hExpansionVal
    have hCoeffNormBound : ∀ i, ‖c i‖ ≤ ‖(u : E) - v‖ := fun i => by
      have hCoeffEqNegG : c i = -g i ((u : E) - v) := by
        rw [hc, ← hg i ⟨v, hVMem⟩, map_sub, hgu i, zero_sub, neg_neg]
      rw [hCoeffEqNegG, norm_neg]
      calc ‖g i ((u : E) - v)‖ ≤ ‖g i‖ * ‖(u : E) - v‖ := (g i).le_opNorm _
        _ ≤ 1 * ‖(u : E) - v‖ := by
          gcongr
          rw [hgn i]; exact hf1 i
        _ = ‖(u : E) - v‖ := one_mul _
    have hNormVBound : ‖v‖ ≤ (Module.finrank ℂ V : ℝ) * ‖(u : E) - v‖ := by
      calc ‖v‖ = ‖∑ i, c i • ((e i : V) : E)‖ := congrArg _ hVExpansion
        _ ≤ ∑ i, ‖c i • ((e i : V) : E)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (Module.finrank ℂ V), ‖(u : E) - v‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          have hBasisNormLeOne : ‖((e i : V) : E)‖ ≤ 1 := he1 i
          calc ‖c i‖ * ‖((e i : V) : E)‖ ≤ ‖(u : E) - v‖ * 1 := by
                gcongr
                · exact hCoeffNormBound i
            _ = ‖(u : E) - v‖ := mul_one _
        _ = (Module.finrank ℂ V : ℝ) * ‖(u : E) - v‖ := by simp
    have hFinrankLeN : (Module.finrank ℂ V : ℝ) ≤ N := by exact_mod_cast hk
    have hu1 : ‖(u : E)‖ ≤ ‖(u : E) - v‖ + ‖v‖ := by
      calc ‖(u : E)‖ = ‖((u : E) - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖(u : E) - v‖ + ‖v‖ := norm_add_le _ _
    have hw0 : ‖(u : E) - v‖ ≤ 0 := by nlinarith [norm_nonneg ((u : E) - v)]
    have hw : ‖(u : E) - v‖ = 0 := le_antisymm hw0 (norm_nonneg _)
    have hu0 : ‖(u : E)‖ ≤ 0 := by
      have hBoundAtW := hNormVBound
      rw [hw, mul_zero] at hBoundAtW
      linarith [hu1, hw]
    have : (u : E) = 0 := norm_le_zero_iff.1 hu0
    exact Subtype.ext this
  calc Module.rank ℂ U ≤ Module.rank ℂ (Fin (Module.finrank ℂ V) → ℂ) := LinearMap.rank_le_of_injective L hL
    _ = Module.finrank ℂ V := rank_fin_fun _
    _ ≤ N := by exact_mod_cast hk

end PureShimura2.ModularFunctionBounds
