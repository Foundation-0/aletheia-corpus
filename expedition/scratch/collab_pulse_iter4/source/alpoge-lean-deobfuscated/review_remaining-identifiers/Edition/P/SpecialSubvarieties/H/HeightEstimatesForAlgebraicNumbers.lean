/- Reading edition
Bounds the logarithmic height of a vector with a leading one by the sum of coordinate
heights, and uses an embedding into ℂ to verify the collected height estimates for
algebraic numbers.
-/

import Mathlib
import P.AdditionalResults.U.UnitEquationBoundsAndPrimeDefect
import P.AdditionalResults.T.TorusRelationRankReductionChain
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds
import P.AdditionalResults.A.AffineHeightToolkit
import P.SpecialSubvarieties.L.LehmerTypeHeightLowerBound
import P.SpecialSubvarieties.R.RootOfUnityOrderBound
import P.SpecialSubvarieties.S.SmallMultiplicativeRelations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TorusUnlikelyIntersections.AlgebraicNumberHeights

noncomputable section

theorem logHeight_prependOne_le_sum {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (CyclicIsogenyBounds.G.prependOne ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have hLogHeightProd := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : CyclicIsogenyBounds.G.prependOne ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [CyclicIsogenyBounds.G.prependOne, f]
    | some i => simp [CyclicIsogenyBounds.G.prependOne, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := hLogHeightProd
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem height_estimates_hold : TorusUnlikelyIntersections.HeightProperties2 := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, CyclicIsogenyBounds.affineHeight2 (φ x) = CyclicIsogenyBounds.affineHeight2 x := fun x => CyclicIsogenyBounds.G.affine_height_embedding_invariance F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨affine_height_mul_le, affine_height_add_le, affine_height_zpow, -, -, -⟩ := ModularFiniteness.ZilberPinkReductionInterfaces.height_toolkit_holds
  have hHeightOne : CyclicIsogenyBounds.affineHeight2 (1 : ℂ) = 0 := by
    have h := affine_height_zpow 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have hHeightNegOne : CyclicIsogenyBounds.affineHeight2 (-1 : ℂ) = 0 := by
    have h := affine_height_zpow (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, hHeightOne] at h
    norm_num at h
    linarith
  have hHeightOne2 : CyclicIsogenyBounds.affineHeight2 (1 : F) = 0 := by rw [← hφ, map_one, hHeightOne]
  have hmul : ∀ u v : F, CyclicIsogenyBounds.affineHeight2 (u * v) ≤ CyclicIsogenyBounds.affineHeight2 u + CyclicIsogenyBounds.affineHeight2 v := by
    intro u v
    have h := affine_height_mul_le (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have hHeightPow : ∀ (u : F) (r : ℤ), CyclicIsogenyBounds.affineHeight2 (u ^ r) = |(r : ℝ)| * CyclicIsogenyBounds.affineHeight2 u := by
    intro u r
    have h := affine_height_zpow (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ CyclicIsogenyBounds.affineHeight2 x := fun x => ModularFiniteness.ZilberPinkReductionInterfaces.TorusRelationReduction.affine_height_nonneg x
  have hHeightProdLe : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      CyclicIsogenyBounds.affineHeight2 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, CyclicIsogenyBounds.affineHeight2 (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [hHeightOne2]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, hHeightPow u⟩
    · have e2 : CyclicIsogenyBounds.affineHeight2 ((φ v)⁻¹) = CyclicIsogenyBounds.affineHeight2 v := by
        have h := affine_height_zpow (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := affine_height_mul_le (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := affine_height_add_le (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, hHeightNegOne] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hyEq : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have hHeightEval : CyclicIsogenyBounds.affineHeight2 (MvPolynomial.aeval y G) = CyclicIsogenyBounds.affineHeight2 (MvPolynomial.aeval ξ G) := by
      rw [hyEq, MvPolynomial.aeval_algebraMap_apply]
      exact CyclicIsogenyBounds.G.affine_height_embedding_invariance K F (algebraMap K F) _
    have hξ : ∀ i, CyclicIsogenyBounds.affineHeight2 (ξ i) = CyclicIsogenyBounds.affineHeight2 (y i) := fun i =>
      (CyclicIsogenyBounds.G.affine_height_embedding_invariance K F (algebraMap K F) (ξ i)).symm
    have hHeightBound := CyclicIsogenyBounds.G.polynomial_evaluation_height_bound2 K ι G ξ
    rw [CyclicIsogenyBounds.G.affine_height_normalization K] at hHeightBound
    have hpj := logHeight_prependOne_le_sum ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * TorusUnlikelyIntersections.totalAffineHeight y := by
      unfold TorusUnlikelyIntersections.totalAffineHeight
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [CyclicIsogenyBounds.G.affine_height_normalization K, hξ]
    have hLogLe : Real.log (CyclicIsogenyBounds.G.mvPolynomialCoeffNorm G : ℝ) ≤ (CyclicIsogenyBounds.G.mvPolynomialCoeffNorm G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have hDegNonneg : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [hHeightEval]
    have h1 : (Module.finrank ℚ K : ℝ) * CyclicIsogenyBounds.affineHeight2 (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * TorusUnlikelyIntersections.totalAffineHeight y + (CyclicIsogenyBounds.G.mvPolynomialCoeffNorm G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (CyclicIsogenyBounds.G.prependOne ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * TorusUnlikelyIntersections.totalAffineHeight y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj hDegNonneg
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (CyclicIsogenyBounds.G.mvPolynomialCoeffNorm G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (CyclicIsogenyBounds.G.mvPolynomialCoeffNorm G : ℝ) :=
        mul_le_mul_of_nonneg_left hLogLe hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold TorusUnlikelyIntersections.minorDet3 TorusUnlikelyIntersections.totalAffineHeight
    calc CyclicIsogenyBounds.affineHeight2 (∏ i, y i ^ a i) ≤ ∑ i, CyclicIsogenyBounds.affineHeight2 (y i ^ a i) := hHeightProdLe _ _
      _ = ∑ i, |(a i : ℝ)| * CyclicIsogenyBounds.affineHeight2 (y i) := Finset.sum_congr rfl fun i _ => hHeightPow _ _
      _ ≤ ∑ i, T * CyclicIsogenyBounds.affineHeight2 (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, CyclicIsogenyBounds.affineHeight2 (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy hyHeightLe ha0 hAuxHyp hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have hPInr : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have hEvalComb : ∀ b : Fin n → ℤ, ModularFiniteness.torusCharacter b P = φ (TorusUnlikelyIntersections.minorDet3 b y) := by
      intro b
      unfold ModularFiniteness.torusCharacter TorusUnlikelyIntersections.minorDet3
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [hPInr, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [hPInr]; exact (map_ne_zero φ).mpr (hy j)
    have hPAlg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [hPInr]; exact halg _
    have hPHeight : ∀ j, CyclicIsogenyBounds.affineHeight2 (P (Sum.inr j)) ≤ H := fun j => by rw [hPInr, hφ]; exact hyHeightLe j
    have hPa : ModularFiniteness.torusCharacter a P = 1 := by rw [hEvalComb, hAuxHyp, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hBaseCoordNeZero, hbBound, hbz, -, hbConclusion⟩ :=
        ModularFiniteness.ZilberPinkReductionInterfaces.TorusRelationReduction.no_full_tower_without_characters_holds 0 n P a H Q hP0 hPAlg hPHeight ha0 hPa hQ
      refine ⟨b, hBaseCoordNeZero, hbBound, hbz, ?_⟩
      rw [hEvalComb, hφ] at hbConclusion
      exact hbConclusion
    · intro hPrem
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = TorusUnlikelyIntersections.degree4 y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have hPMemK : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [hPInr]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        ModularFiniteness.ZilberPinkReductionInterfaces.TorusRelationReduction.bounded_multiplicative_relation_of_bounds ModularFiniteness.ZilberPinkReductionInterfaces.algebraic_height_lower_bound ModularFiniteness.ZilberPinkReductionInterfaces.gram_bounds_holds 0 n P a H Q (TorusUnlikelyIntersections.degree4 y) K'
          inferInstance hr.le hPMemK hP0 hPHeight ha0 hPa hQ hPrem
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [hEvalComb] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end TorusUnlikelyIntersections.AlgebraicNumberHeights
