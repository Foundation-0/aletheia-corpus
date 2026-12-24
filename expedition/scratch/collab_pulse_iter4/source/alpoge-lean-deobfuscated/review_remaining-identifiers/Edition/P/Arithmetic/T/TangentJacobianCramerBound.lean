/- Reading edition
Builds the Jacobian matrix of a polynomial system with a unit right-hand side, shows its
evaluation is invertible under an approximation hypothesis, and applies Cramer's rule to
bound tangent vector entries.
-/

import P.Arithmetic.T.TangentBasesAndStageConstruction
import P.Vojta.I.IntegerPolynomialBoundProperties

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

namespace TangentCramerBound

variable {F : Type} [Field F]

theorem evalSplit_eq_aeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  rw [evaluationHom2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = evaluationHom2 c x (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst, aeval_subst, evalSplit_eq_aeval]

theorem map_det_mul_eq_updateCol_det {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem bounded_ite_one_zero {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r)

def jacobianMatrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def unitRhs (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem jacobianMatrix_bounded {g : ℕ} (hS : 𝓛.Size2 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (jacobianMatrix 𝓛 a l) := by
  rcases a with j | i
  · exact bounded_ite_one_zero _ _
  · exact PolynomialBoundProperties.bounded_pderiv (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem unitRhs_bounded (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (unitRhs 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero _ _
  · simpa [unitRhs] using bounded_ite_one_zero (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem jacobian_kernel_trivial (hHeightBound53 : IsTangentFrameAt 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((evaluationHom2 c x).mapMatrix (jacobianMatrix 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [jacobianMatrix, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => evaluationHom2 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hIndexJ
  have hDetJNeZero : J.det ≠ 0 := by
    have h := hHeightBound53.isGood2
    rw [jacobian5, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hIndexJ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst]
  have hMulVecInrZero : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, jacobianMatrix,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [hIndexJ, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hDetJNeZero hMulVecInrZero
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem jacobian_det_ne_zero (hHeightBound53 : IsTangentFrameAt 𝓛 c x V A) : evaluationHom2 c x (jacobianMatrix 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (jacobian_kernel_trivial hHeightBound53 u hu)

theorem jacobian_mulVec_tangent (hHeightBound53 : IsTangentFrameAt 𝓛 c x V A) (i : σ) :
    ((evaluationHom2 c x).mapMatrix (jacobianMatrix 𝓛)).mulVec (V i) = evaluationHom2 c x ∘ unitRhs 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, jacobianMatrix, unitRhs, apply_ite, hHeightBound53.dual i j]
  · simpa [Matrix.mulVec, dotProduct, jacobianMatrix, unitRhs] using hHeightBound53.tangent i i'

end TangentCramerBound

open TangentCramerBound in
theorem tangent_cramer_bound_holds : TangentCramerBound := by
  intro F _ _ s r g 𝓛 c x V A hS hg hHeightBound53 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((jacobianMatrix 𝓛).updateCol l (unitRhs 𝓛 a)).det, (jacobianMatrix 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine PolynomialBoundProperties.polynomial_bound_mono hsize (PolynomialBoundProperties.bounded_det _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact unitRhs_bounded 𝓛 g a i
    · exact jacobianMatrix_bounded 𝓛 hS i j
  · exact PolynomialBoundProperties.polynomial_bound_mono hsize
      (PolynomialBoundProperties.bounded_det _ fun i j => jacobianMatrix_bounded 𝓛 hS i j)
  · rw [← evalSplit_eq_aeval]
    exact jacobian_det_ne_zero hHeightBound53
  · rw [← evalSplit_eq_aeval, ← evalSplit_eq_aeval]
    exact map_det_mul_eq_updateCol_det _ _ _ _ (jacobian_mulVec_tangent hHeightBound53 a) l

end ArithmeticCore.FixedDegree2
