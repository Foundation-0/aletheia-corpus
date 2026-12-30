import AbcConjecture.NumberFields.RelativeDiscriminant.Descent

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst)

section StateMatrix
variable {k : Type} [Field k] {d : ℕ} (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def stateMatrix : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else evalAt c a (pderiv (.inr l) (𝓛.R i))

theorem aeval_subst (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = evalAt c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, evalAt]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [evalAt]

theorem pderiv_subst (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem aeval_pderiv_subst (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = evalAt c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderiv_subst, aeval_subst]

theorem stateMatrix_mulVecLin_injective (h : IsState 𝓛 c a) :
    Function.Injective (stateMatrix 𝓛 c a).mulVecLin := by
  unfold IsState EtaleAt at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stateMatrix, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stateMatrix, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_pderiv_subst, mul_comm]

end StateMatrix

theorem tangentBasis : TangentBasis := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (stateMatrix_mulVecLin_injective 𝓛 c a h)
  choose v hv using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (hv i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stateMatrix, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have hne : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (hv b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stateMatrix, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, hne]

end AbcNumberFields.Relative
