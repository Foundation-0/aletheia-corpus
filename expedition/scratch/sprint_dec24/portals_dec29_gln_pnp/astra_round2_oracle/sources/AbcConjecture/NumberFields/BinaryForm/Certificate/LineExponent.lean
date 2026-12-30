module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.AuxiliaryPolynomialStatement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace LineExponent

theorem lineMatrix_mul_inv {A : Type} [CommRing A] (θ : A) : lineMatrix θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineMatrix]

end LineExponent

theorem lineExponent (hF : FramePointMap) : LineExponent := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (AuxiliaryOrder.Par K m) :=
    Infinite.of_injective _ (algebraMap K (AuxiliaryOrder.Par K m)).injective
  refine AuxiliaryOrder.le_of_X_pow_dvd_toParamFieldPoly ?_ ha
  have hne : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : Var (constDepth 3 (m + 1))) ≠ u0 m :=
    fun l hl h => hl (congrArg (fun w : Var (constDepth 3 (m + 1)) => w.1.1) h)
  rw [map_ev, hF p K m _ (AuxiliaryOrder.toParamFieldPoly K m) (θ v) e]
  refine AuxiliaryOrder.X_pow_dvd_D hP v (LineExponent.lineMatrix_mul_inv (θ v)) he ?_ ?_ ?_ I
  · rw [AuxiliaryOrder.coeff_zero_map_uni]; exact AuxiliaryOrder.toParamFieldPoly_X_eq_X
  · rw [AuxiliaryOrder.coeff_zero_map_uni]; exact AuxiliaryOrder.eval_toParamFieldPoly_X_ne_zero (hne 2 (by decide))
  · rw [AuxiliaryOrder.coeff_zero_map_uni]; exact AuxiliaryOrder.eval_toParamFieldPoly_X_ne_zero (hne 0 (by decide))

end AbcNumberFields.BinaryForm.Cert
