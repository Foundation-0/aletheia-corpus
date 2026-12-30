module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ModularTransformation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

private lemma intCast_mulVec {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma ofReal_mulVec {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def unimodularEquiv {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem thetaCharUnimodular_holds : ThetaCharUnimodular := by
  intro g τ _ U hU α β
  set UR := U.map (Int.cast : ℤ → ℝ) with hUR
  set UC := U.map (Int.cast : ℤ → ℂ) with hUC
  have hRC : UR.map (Complex.ofReal : ℝ → ℂ) = UC := by
    simp [hUR, hUC, Matrix.map_map, Function.comp_def]
  have hdet : IsUnit UR.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : UR *ᵥ (UR⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv UR hdet, one_mulVec]
  unfold thetaChar
  conv_rhs => rw [← (unimodularEquiv U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((unimodularEquiv U hU) n) j : ℤ) : ℂ) +
      (((URᵀ *ᵥ α) j : ℝ) : ℂ)) = UCᵀ *ᵥ u := by
    have h1 := intCast_mulVec Uᵀ n
    have h2 := ofReal_mulVec URᵀ α
    rw [transpose_map] at h1 h2
    rw [← hUC] at h1
    rw [hRC] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((URᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have hlin : UC *ᵥ (fun j => (((UR⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := ofReal_mulVec UR (UR⁻¹ *ᵥ β)
    rw [hRC, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (UC * τ * UCᵀ) *ᵥ u = (UCᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (UCᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (UCᵀ *ᵥ u) ⬝ᵥ (fun j => (((UR⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hlin]
  rw [hshift, hq, hl]

end AbcNumberFields.ThetaHeights
