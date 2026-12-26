/- Reading edition
Parametrizes matrices annihilating a holomorphic vector map by solving for one column,
identifies non-transverse matrices as critical values, and proves density of transverse
linear maps.
-/

import Mathlib
import P.PureShimura.M.ModelValuationInterfaceStatements

set_option autoImplicit false

namespace PureShimura2.ModelValuationsAndHeights

open Matrix

section
variable {e r : ℕ}

def extractCol (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def solveColMap (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m) k') / z (extractCol j m) j
    else m i k

theorem of_mulVec_apply (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem sum_skip_index_mul (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem extractCol_updateCol (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    extractCol j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [extractCol]

theorem solveColMap_updateCol_eq (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (hPivotNe : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    solveColMap z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [solveColMap, extractCol_updateCol]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [of_mulVec_apply, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, sum_skip_index_mul (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self hPivotNe, mul_one]
  · simp [hk]

theorem solveColMap_add_col_smul (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    solveColMap z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m + t • ξ) k') /
        z (extractCol j m + t • ξ) j else m i k := by
  have hcol : extractCol j (m + t • fun i k => if k = j then ξ i else 0) = extractCol j m + t • ξ := by
    funext i; simp [extractCol]
  funext i k
  simp only [solveColMap, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem differentiableAt_solveColMap (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (hOpen19 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (hWitness : extractCol j m ∈ Ω)
    (hPivotNe : z (extractCol j m) j ≠ 0) : DifferentiableAt ℂ (solveColMap z j) m := by
  have hcol : DifferentiableAt ℂ (extractCol (e := e) j) m := by
    unfold extractCol; fun_prop
  have hCompDiff : DifferentiableAt ℂ (fun m => z (extractCol j m)) m :=
    (hz.differentiableAt (hOpen19.mem_nhds hWitness)).comp m hcol
  have hCoordDiff : ∀ k', DifferentiableAt ℂ (fun m => z (extractCol j m) k') m :=
    fun k' => differentiableAt_pi.mp hCompDiff k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [solveColMap, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (hCoordDiff k')
    exact hs.neg.mul ((hCoordDiff j).inv hPivotNe)
  · simp only [solveColMap, hk, if_false]
    fun_prop

theorem hasDerivAt_solveColMap_zero (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (hOpen19 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (hWitness : extractCol j m ∈ Ω) (hPivotNe : z (extractCol j m) j ≠ 0)
    (hKerZero2 : Matrix.of (solveColMap z j m) *ᵥ fderiv ℂ z (extractCol j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => solveColMap z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have hFDeriv : HasFDerivAt z (fderiv ℂ z (extractCol j m)) (extractCol j m) :=
    (hz.differentiableAt (hOpen19.mem_nhds hWitness)).hasFDerivAt
  have hLineDeriv : HasDerivAt (fun t : ℂ => extractCol j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (extractCol j m)
  have hCompDeriv : HasDerivAt (fun t : ℂ => z (extractCol j m + t • ξ)) (fderiv ℂ z (extractCol j m) ξ) 0 :=
    hFDeriv.comp_hasDerivAt_of_eq 0 hLineDeriv (by simp)
  have hCoordDeriv : ∀ k', HasDerivAt (fun t : ℂ => z (extractCol j m + t • ξ) k') (fderiv ℂ z (extractCol j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp hCompDeriv k'
  rw [funext (solveColMap_add_col_smul z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (extractCol j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (hCoordDeriv k').const_mul _)
    have hCoordNeZero : z (extractCol j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using hPivotNe
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m + t • ξ) k')
      (d := fun t : ℂ => z (extractCol j m + t • ξ) j) hN.neg (hCoordDeriv j) hCoordNeZero
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun hKerZero2 i
    rw [of_mulVec_apply, Pi.zero_apply] at h1
    have h2 : ∀ k', solveColMap z j m i k' * fderiv ℂ z (extractCol j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (extractCol j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m) k') /
          z (extractCol j m) j * fderiv ℂ z (extractCol j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [solveColMap]
      · simp [solveColMap, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m) k') / z (extractCol j m) j *
        fderiv ℂ z (extractCol j m) ξ j * z (extractCol j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extractCol j m) k') * fderiv ℂ z (extractCol j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hPivotNe]
    linear_combination (-z (extractCol j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem fderiv_solveColMap_col_eq_zero (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (hOpen19 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (hWitness : extractCol j m ∈ Ω) (hPivotNe : z (extractCol j m) j ≠ 0)
    (hKerZero2 : Matrix.of (solveColMap z j m) *ᵥ fderiv ℂ z (extractCol j m) ξ = 0) :
    fderiv ℂ (solveColMap z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => solveColMap z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (solveColMap z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (differentiableAt_solveColMap z Ω hOpen19 hz j m hWitness hPivotNe).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (hasDerivAt_solveColMap_zero z Ω hOpen19 hz j m ξ hWitness hPivotNe hKerZero2)

end

theorem dense_transverse_linear_maps : DenseTransverseLinearMaps := by
  intro e r Ω z hOpen19 hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | extractCol j m ∈ Ω ∧ z (extractCol j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (solveColMap z j m) *ᵥ fderiv ℂ z (extractCol j m) ξ = 0}
  have hMeasureEq : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (solveColMap z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (solveColMap z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((differentiableAt_solveColMap z Ω hOpen19 hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨hWitness, hPivotNe, ξ, hξ, hKerZero2⟩ := hm
      show LinearMap.det ((fderiv ℂ (solveColMap z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact fderiv_solveColMap_col_eq_zero z Ω hOpen19 hz j m ξ hWitness hPivotNe hKerZero2
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, solveColMap z j '' S j) = 0 := MeasureTheory.measure_iUnion_null hMeasureEq
  have hD : Dense (⋃ j, solveColMap z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v hWitness hcCond hcz ξ hξ
  by_contra hNonzero
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact hcCond (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, hNonzero, ?_⟩,
    solveColMap_updateCol_eq z j c v hj hcz⟩)
  · rw [extractCol_updateCol]; exact hWitness
  · rw [extractCol_updateCol]; exact hj
  · rw [solveColMap_updateCol_eq z j c v hj hcz, extractCol_updateCol]; exact hξ

end PureShimura2.ModelValuationsAndHeights
