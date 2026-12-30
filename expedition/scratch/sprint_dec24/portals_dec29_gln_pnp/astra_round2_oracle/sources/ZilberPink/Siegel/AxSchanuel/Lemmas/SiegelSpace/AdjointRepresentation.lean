import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

open scoped Kronecker

variable {g : ℕ}

private def formMat (T : Mat g ℝ) : Mat g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def coformMat (T : Mat g ℝ) : Mat g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def formPoly (i k : NN g) : MvPolynomial (NN g × NN g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def coformPoly (l j : NN g) : MvPolynomial (NN g × NN g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def adjPoly (a b : NN g × NN g) : MvPolynomial (NN g × NN g) ℝ :=
  formPoly a.1 b.1 * coformPoly b.2 a.2

private theorem polM_adjPoly (T : Mat g ℝ) :
    polM adjPoly T = formMat T ⊗ₖ (coformMat T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [polM, adjPoly, formPoly, coformPoly, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, formMat,
    coformMat, Matrix.neg_apply, Matrix.mul_apply]

private def conjHom (g : ℕ) : Sp g →* Matrix (NN g × NN g) (NN g × NN g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def adLin (g : ℕ) : Mat g ℝ →ₗ[ℝ] Matrix (NN g × NN g) (NN g × NN g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem conjHom_mulVec (γ : Sp g) (b : Mat g ℤ) :
    conjHom g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [conjHom, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem adLin_mulVec (a b : Mat g ℝ) :
    adLin g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [adLin, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem posDef_of_goodJ (T : Mat g ℝ) (hT : IsCompatibleComplexStructure T) :
    (formMat T ⊗ₖ (coformMat T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have hpos' : (formMat T).PosDef := hpos
  have hmul : formMat T * coformMat T = 1 := by
    simp only [formMat, coformMat, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact hpos'.kronecker hpos'.inv.transpose

private theorem conjHom_map (γ : Sp g) :
    (conjHom g γ).map (Int.cast : ℤ → ℝ) = spR ℝ γ ⊗ₖ (spR ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [conjHom, spR]

private theorem spR_mem (γ : Sp g) : spR ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [spR, Matrix.map_mul_intCast, transpose_map, hJ] using h

private theorem spR_inv_mul (γ : Sp g) : spR ℝ γ⁻¹ * spR ℝ γ = 1 := by
  simp only [spR]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem kron_congr_metric (A C T : Mat g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (formMat (A * T * C) ⊗ₖ (coformMat (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      formMat T ⊗ₖ (coformMat T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [formMat, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (coformMat (A * T * C))ᵀ * Cᵀ = (C * coformMat (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [coformMat, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem metric_invariant (γ : Sp g) (T : Mat g ℝ) :
    ((conjHom g γ).map (Int.cast : ℤ → ℝ))ᵀ * polM adjPoly (AdR ℝ γ T) *
      (conjHom g γ).map (Int.cast : ℤ → ℝ) = polM adjPoly T := by
  rw [conjHom_map, polM_adjPoly, polM_adjPoly]
  exact kron_congr_metric _ _ T (spR_inv_mul γ) (SymplecticGroup.mem_iff'.mp (spR_mem γ))
    (SymplecticGroup.mem_iff.mp (spR_mem γ⁻¹))

private theorem matrixDeriv_hodgeMetric (F : SymmetricCoordinateSpace g → Mat g ℝ) (v w : SymmetricCoordinateSpace g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    entrywiseDirectionalDeriv ℝ (fun y => formMat (F y) ⊗ₖ (coformMat (F y))ᵀ) v w =
      formMat (entrywiseDirectionalDeriv ℝ F v w) ⊗ₖ (coformMat (F v))ᵀ + formMat (F v) ⊗ₖ (coformMat (entrywiseDirectionalDeriv ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [entrywiseDirectionalDeriv, of_apply, kroneckerMap_apply, transpose_apply, formMat, coformMat,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem metric_mul_adLin (T D : Mat g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    formMat D ⊗ₖ (coformMat T)ᵀ + formMat T ⊗ₖ (coformMat D)ᵀ =
      formMat T ⊗ₖ (coformMat T)ᵀ * adLin g (-(T * D)) := by
  have hHD : formMat T * -(T * D) = formMat D := by
    simp only [formMat, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have hDK : -(T * D) * coformMat T = -coformMat D := by
    have hDT : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [coformMat, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, hDT, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [adLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [hHD, ← transpose_mul, hDK]
  ext a b
  simp [kroneckerMap_apply]

theorem adjointHodgeRepImplication_holds : AdjointHodgeRepImplication := by
  intro _ hJ1 _ hJ3 hJ4 g
  refine ⟨{ ρ := conjHom g, dρ := adLin g, Hp := adjPoly, pos := ?_, inv := ?_, der := ?_ },
    conjHom_mulVec, adLin_mulVec⟩
  · intro v hv
    rw [polM_adjPoly]
    exact posDef_of_goodJ _ (hJ1 g (sym v) hv).2.1
  · intro γ v hv
    rw [((hJ3 g).2.2 γ).2 v hv]
    exact metric_invariant γ (SiegelComplexStructureOfCoords v)
  · intro v hv w
    obtain ⟨hI, hpp⟩ := hJ4 g v hv w
    have hsq : SiegelComplexStructureOfCoords v * SiegelComplexStructureOfCoords v = -1 := (hJ1 g (sym v) hv).2.1.1
    have hD : entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w * SiegelComplexStructureOfCoords v + SiegelComplexStructureOfCoords v * entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => SiegelComplexStructureOfCoords y a b) v := fun a b =>
      ((hJ3 g).2.1 a b v hv).differentiableAt
    simp_rw [polM_adjPoly]
    rw [matrixDeriv_hodgeMetric SiegelComplexStructureOfCoords v w hdiff, hI]
    exact metric_mul_adLin _ _ hsq hD

end SiegelZilberPink.AxSchanuelOnArc
