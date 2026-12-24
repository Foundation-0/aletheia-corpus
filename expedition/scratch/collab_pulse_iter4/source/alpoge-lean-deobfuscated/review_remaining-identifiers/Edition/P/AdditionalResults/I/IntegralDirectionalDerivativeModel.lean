/- Reading edition
Constructs integer polynomial derivations compatible with complex specialization and
represents iterated directional derivatives at half periods using substitutions by zero or
individual root data variables.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.PeriodMethod.DirectionalDerivativeArithmetic

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A MvPolynomial

noncomputable section

abbrev IsRootOfBoundedPoly : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def xVar (i : Fin 4) : IsRootOfBoundedPoly := X (Sum.inl (Fin.castAdd 4 i))

def yVar (i : Fin 4) : IsRootOfBoundedPoly := X (Sum.inl (Fin.natAdd 4 i))

def rootDataVar (j : Fin 9) : IsRootOfBoundedPoly := X (Sum.inr j)

def coordIndex5 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def linearCoeffIndex (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def hFixedPair (i : Fin 4) : IsRootOfBoundedPoly := C 3 * xVar i ^ 2 + C 2 * rootDataVar (coordIndex5 i) * xVar i + rootDataVar (linearCoeffIndex i)

def hZDepends (i : Fin 4) : Derivation ℤ IsRootOfBoundedPoly IsRootOfBoundedPoly :=
  (C 2 * yVar i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + hFixedPair i • pderiv (Sum.inl (Fin.natAdd 4 i))

def integralDirectionalDerivation (v : Fin 4 → ℤ) : Derivation ℤ IsRootOfBoundedPoly IsRootOfBoundedPoly := ∑ i, v i • hZDepends i

def ratIndicator {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : IsRootOfBoundedPoly →ₐ[ℤ] ArithmeticCompatibleForms :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (coefficientVector4 l1 r j))))

lemma castAdd_ne_natAdd2 (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma nat_add_ne_cast_add (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => castAdd_ne_natAdd2 j i h.symm


section Gen

variable {l : ℂ} {Λ : PeriodData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma fourth_cubic_eq_third : Λ.toPoint2 3 = Λ.toPoint2 2 := by simp [PeriodData.toPoint2, PeriodData.matrixBlock]

lemma aeval_cubic_derivative_eq (H : Assumptions Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (periodVariable i) (Polynomial.derivative (Λ.toPoint2 i)) =
      C 3 * periodVariable i ^ 2 + C 2 * C (ι (coefficientVector4 l1 r (coordIndex5 i))) * periodVariable i + C (ι (coefficientVector4 l1 r (linearCoeffIndex i))) := by
  have hLowerEq : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.toPoint2 j = CyclicIsogenyBounds.f l := by
    intro j hj
    have : Λ.matrixBlock j = Λ.L1 := by simp [PeriodData.matrixBlock, hj]
    simp only [PeriodData.toPoint2, this, Λ.eval_L1]
  have hf : ∀ j, Polynomial.aeval (periodVariable j) (Polynomial.derivative (CyclicIsogenyBounds.f l)) =
      C 3 * periodVariable j ^ 2 + C 2 * C (-(1 + l)) * periodVariable j + C l := by
    intro j
    simp only [CyclicIsogenyBounds.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (periodVariable j) (Polynomial.derivative (Λ.toPoint2 2)) =
      C 3 * periodVariable j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * periodVariable j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, hLowerEq 0 (by decide), hf]
    simp [coordIndex5, linearCoeffIndex, coefficientVector4, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, hLowerEq 1 (by decide), hf]
    simp [coordIndex5, linearCoeffIndex, coefficientVector4, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [coordIndex5, linearCoeffIndex, coefficientVector4]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, fourth_cubic_eq_third, hg]
    simp [coordIndex5, linearCoeffIndex, coefficientVector4]

end Gen

lemma sum_derivations_apply {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section AnalyticCharts

variable {l : ℂ} {Λ : PeriodData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma integral_derivation_x_var (v : Fin 4 → ℤ) (i : Fin 4) : integralDirectionalDerivation v (xVar i) = C (v i) * (C 2 * yVar i) := by
  fin_cases i <;> simp [integralDirectionalDerivation, hZDepends, xVar, sum_derivations_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma integral_derivation_y_var (v : Fin 4 → ℤ) (i : Fin 4) : integralDirectionalDerivation v (yVar i) = C (v i) * hFixedPair i := by
  fin_cases i <;> simp [integralDirectionalDerivation, hZDepends, yVar, sum_derivations_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma integral_derivation_root_data_var (v : Fin 4 → ℤ) (j : Fin 9) : integralDirectionalDerivation v (rootDataVar j) = 0 := by
  simp [integralDirectionalDerivation, hZDepends, rootDataVar, sum_derivations_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma complex_derivation_x_var (w : Fin 4 → ℂ) (i : Fin 4) : Λ.coordWeight w (periodVariable i) = w i • (2 * conicParam i) := by
  fin_cases i <;> simp [PeriodData.coordWeight, PeriodData.hWittSpec, periodVariable, sum_derivations_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma complex_derivation_y_var (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.coordWeight w (conicParam i) = w i • Polynomial.aeval (periodVariable i) (Polynomial.derivative (Λ.toPoint2 i)) := by
  fin_cases i <;> simp [PeriodData.coordWeight, PeriodData.hWittSpec, conicParam, sum_derivations_apply, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma derivation_C2 (w : Fin 4 → ℂ) (c : ℂ) : Λ.coordWeight w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end AnalyticCharts

section Helpers8

variable {l : ℂ} {Λ : PeriodData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma int_cast_eq_complex_const (a : ℤ) : ((a : ArithmeticCompatibleForms)) = C (a : ℂ) := (map_intCast (C : ℂ →+* ArithmeticCompatibleForms) a).symm

omit [NumberField K1] in
lemma specialize_coordinate_var (k : Fin 8) : ratIndicator ι l1 r (X (Sum.inl k)) = X k := by simp [ratIndicator]

omit [NumberField K1] in
lemma specialize_root_data_var (j : Fin 9) : ratIndicator ι l1 r (X (Sum.inr j)) = C (ι (coefficientVector4 l1 r j)) := by simp [ratIndicator]

lemma castAdd_or_natAdd (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma specialize_int_const (a : ℤ) : ratIndicator ι l1 r (C a) = C (a : ℂ) := by
  rw [ratIndicator, aeval_C, eq_intCast, int_cast_eq_complex_const]

lemma specialize_derivation_var (H : Assumptions Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    ratIndicator ι l1 r (integralDirectionalDerivation v (X s)) = Λ.coordWeight (fun i => (v i : ℂ)) (ratIndicator ι l1 r (X s)) := by
  rcases s with k | j
  · rcases castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change ratIndicator ι l1 r (integralDirectionalDerivation v (xVar i)) = Λ.coordWeight _ (ratIndicator ι l1 r (xVar i))
      have hx : ratIndicator ι l1 r (xVar i) = periodVariable i := by simp [ratIndicator, xVar, periodVariable]
      rw [integral_derivation_x_var, hx, complex_derivation_x_var]
      simp [ratIndicator, yVar, conicParam, smul_eq_C_mul, specialize_int_const]
    · change ratIndicator ι l1 r (integralDirectionalDerivation v (yVar i)) = Λ.coordWeight _ (ratIndicator ι l1 r (yVar i))
      have hy : ratIndicator ι l1 r (yVar i) = conicParam i := by simp [ratIndicator, yVar, conicParam]
      rw [integral_derivation_y_var, hy, complex_derivation_y_var, aeval_cubic_derivative_eq H]
      simp [ratIndicator, hFixedPair, xVar, rootDataVar, periodVariable, smul_eq_C_mul, specialize_int_const, map_ofNat]
      ring
  · change ratIndicator ι l1 r (integralDirectionalDerivation v (rootDataVar j)) = Λ.coordWeight _ (ratIndicator ι l1 r (rootDataVar j))
    have hz : ratIndicator ι l1 r (rootDataVar j) = C (ι (coefficientVector4 l1 r j)) := by simp [ratIndicator, rootDataVar]
    rw [integral_derivation_root_data_var, map_zero, hz, derivation_C2]

lemma specialize_derivation (H : Assumptions Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : IsRootOfBoundedPoly) :
    ratIndicator ι l1 r (integralDirectionalDerivation v P) = Λ.coordWeight (fun i => (v i : ℂ)) (ratIndicator ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : IsRootOfBoundedPoly) = algebraMap ℤ IsRootOfBoundedPoly a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, specialize_int_const, derivation_C2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, specialize_derivation_var H v s]

lemma specialize_iterate_derivation (H : Assumptions Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : IsRootOfBoundedPoly) :
    ratIndicator ι l1 r ((⇑(integralDirectionalDerivation v))^[k] P) = (⇑(Λ.coordWeight (fun i => (v i : ℂ))))^[k] (ratIndicator ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', specialize_derivation H, ih]

def firstEmbed : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma specialize_rename_x_vars (F : MvPolynomial (Fin 4) ℤ) :
    ratIndicator ι l1 r (rename firstEmbed F) = embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [specialize_int_const, embedXVariables]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, firstEmbed, specialize_coordinate_var]
    simp [embedXVariables]

lemma aeval_half_period_specialization (P : IsRootOfBoundedPoly) :
    aeval Λ.halfPeriodWeierstrassValues (ratIndicator ι l1 r P) = aeval (Sum.elim Λ.halfPeriodWeierstrassValues (fun j => ι (coefficientVector4 l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize_int_const]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [specialize_coordinate_var, aeval_X, aeval_X]; rfl
    · rw [specialize_root_data_var, aeval_C, aeval_X]; rfl

end Helpers8

section Lemmas5

variable {l : ℂ} {Λ : PeriodData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma deriv_weierstrass_p_half_period_zero (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma eval_halfPeriod (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (ad_cube_zero_real_cast L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [deriv_weierstrass_p_half_period_zero L w hw] at h
  simp only [ad_cube_zero_real_cast, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma period_mem_and_half_not_mem (i : Fin 4) : Λ.periodVector i ∈ (Λ.matrixBlock i).lattice ∧ Λ.periodVector i / 2 ∉ (Λ.matrixBlock i).lattice := by
  fin_cases i <;>
    simp [PeriodData.periodVector, PeriodData.matrixBlock, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma half_period_y_eq_zero (i : Fin 4) : Λ.halfPeriodWeierstrassValues (Fin.natAdd 4 i) = 0 := by
  simp only [PeriodData.halfPeriodWeierstrassValues, PeriodData.energy, Fin.addCases_right, PeriodData.weierstrassY3]
  rw [deriv_weierstrass_p_half_period_zero _ _ (period_mem_and_half_not_mem i).1, zero_div]

lemma half_period_x_is_cubic_root (i : Fin 4) : (Λ.toPoint2 i).eval (Λ.halfPeriodWeierstrassValues (Fin.castAdd 4 i)) = 0 := by
  simp only [PeriodData.halfPeriodWeierstrassValues, PeriodData.energy, Fin.addCases_left, PeriodData.shiftedWeierstrassX3, PeriodData.toPoint2]
  exact eval_halfPeriod _ _ _ (period_mem_and_half_not_mem i).1 (period_mem_and_half_not_mem i).2

def IsVariableOrZero (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma half_period_x_eq_root_data_eval (H : Assumptions Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, IsVariableOrZero s ∧ Λ.halfPeriodWeierstrassValues (Fin.castAdd 4 i) = ι (aeval (coefficientVector4 l1 r) s) := by
  have hr := half_period_x_is_cubic_root (Λ := Λ) i
  set x := Λ.halfPeriodWeierstrassValues (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.toPoint2 i = CyclicIsogenyBounds.f l := by
      have : Λ.matrixBlock i = Λ.L1 := by simp [PeriodData.matrixBlock, hi]
      simp only [PeriodData.toPoint2, this, Λ.eval_L1]
    rw [hf] at hr
    simp only [CyclicIsogenyBounds.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, coefficientVector4]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, coefficientVector4, H.hl]⟩
  · have hf : Λ.toPoint2 i = Λ.toPoint2 2 := by
      have h1 : Λ.matrixBlock i = Λ.L2 := by simp [PeriodData.matrixBlock, hi]
      have h2 : Λ.matrixBlock 2 = Λ.L2 := by simp [PeriodData.matrixBlock]
      simp only [PeriodData.toPoint2, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, coefficientVector4]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, coefficientVector4]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, coefficientVector4]⟩

end Lemmas5

section LocalInversion

variable {l : ℂ} {Λ : PeriodData l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def directionVector2 (Λ : PeriodData l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma modular_image_inter_equations (a : ℕ) : Λ.hWidthBound + (a : ℂ) • Λ.periodVector3 = fun i => ((directionVector2 Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [PeriodData.hWidthBound, PeriodData.periodVector3, PeriodData.periodGraphMatrix, directionVector2]

lemma embedding_aeval_int_polynomial {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem exists_integral_representation (H : Assumptions Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, IsVariableOrZero (lam s)) ∧
      indicatorWeight Λ F a k = ι (aeval (coefficientVector4 l1 r) (bind₁ lam ((⇑(integralDirectionalDerivation (directionVector2 Λ a)))^[k] (rename firstEmbed F)))) := by
  choose selectionMatrix hRep hVal2 using half_period_x_eq_root_data_eval H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases selectionMatrix (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.halfPeriodWeierstrassValues (fun j => ι (coefficientVector4 l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (coefficientVector4 l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [hVal2 i, embedding_aeval_int_polynomial]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact half_period_y_eq_zero i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact hRep i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold indicatorWeight
    rw [modular_image_inter_equations, ← specialize_rename_x_vars (ι := ι) (l1 := l1) (r := r), ← specialize_iterate_derivation H, aeval_half_period_specialization, embedding_aeval_int_polynomial,
      aeval_bind₁]
    have e : Sum.elim Λ.halfPeriodWeierstrassValues (fun j => ι (coefficientVector4 l1 r j)) =
        fun s => aeval (fun j => ι (coefficientVector4 l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end LocalInversion

end

end CyclicIsogenyBounds.PeriodMethod.DirectionalDerivativeArithmetic
