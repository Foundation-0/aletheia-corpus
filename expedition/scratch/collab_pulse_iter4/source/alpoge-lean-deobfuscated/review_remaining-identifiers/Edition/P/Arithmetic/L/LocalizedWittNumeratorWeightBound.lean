/- Reading edition
Shows that multiplying a filtration element of level b by the designated denominator power
raised to nb yields a polynomial of weight at most (nN + 1)b.
-/

import P.Arithmetic.F.FractionFieldWeightFiltration
import P.Arithmetic.F.ForwardChainFieldEvaluation
import P.Arithmetic.W.WittPolynomialEvaluationWeightBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private def universalDenominator : WittVector p (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) := evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p)) D.den

private theorem mem_weightAtMost_of_le7 {Q : UniformCoordPolynomial (PrimeFieldClosure p) D.n α} {γ γ' : ℝ} (h : Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hle

private theorem prime_pow_eq_pred_pow_mul : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.bitsBound]

private theorem succ_pow_div_pow_eq_div_pred_pow (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.prime_pow_eq_pred_pow_mul, pow_succ, mul_div_mul_right _ _ hp]

private theorem den_coeff_mem_weight_at_most {j : ℕ} (hj : j < D.n) :
    D.universalDenominator.coeff j ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := ArithmeticCore.UniformSelection.IsSplitGadget.scaled_weight_filtration_mono p (PrimeFieldClosure p) D.n (ι := α) 1 hu
  have hK := ArithmeticCore.UniformSelection.IsSplitGadget.algebra_map_mem_scaled_weight_zero p (PrimeFieldClosure p) D.n (ι := α) 1 (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, WittAuxiliary.HasWittDegreeBound (ArithmeticCore.UniformSelection.IsSplitGadget.scaledWeightFiltration2 p (PrimeFieldClosure p) D.n 1 (1 * p / (p : ℝ) ^ D.n)) 1 j
      (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a) :=
    fun a => ArithmeticCore.UniformSelection.IsSplitGadget.witt_variable_scaled_degree_bound p (PrimeFieldClosure p) D.n (fun _ => le_rfl) a hj
  have hD := ArithmeticCore.UniformSelection.IsSplitGadget.eval_witt_polynomial_degree_bound p (PrimeFieldClosure p) hm hK zero_le_one huni D.denLe
  have h : D.universalDenominator.coeff j ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) := hD j le_rfl
  refine D.mem_weightAtMost_of_le7 h (le_of_eq ?_)
  push_cast
  ring

private theorem den_coeff_zero_mem_weight_at_most :
    D.universalDenominator.coeff 0 ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.mem_weightAtMost_of_le7 (D.den_coeff_mem_weight_at_most D.bitsBound) (le_of_eq ?_)
  rw [mul_div_assoc, D.succ_pow_div_pow_eq_div_pred_pow 0, pow_zero, mul_one_div]

private theorem localized_den_eq_map_universal :
    evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal D.den = WittVector.map (algebraMap _ D.Field) D.universalDenominator := by
  have hMapComp : (WittVector.map (algebraMap (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) D.Field)).comp
      (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p))) = evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal := by
    rw [evalWittPolynomial, comp_eval₂Hom, evalWittPolynomial]
    congr 1
  rw [← hMapComp]
  rfl

private theorem universal_den_coeff_zero_ne_zero : D.universalDenominator.coeff 0 ≠ 0 := by
  intro h
  apply D.graph_den_coeff_zero_ne_zero
  have hInlEq : (D.trivialAbelianVariety ∘ Sum.inl : α → WittVector p D.Field) = D.localizedUniversal := rfl
  rw [hInlEq, D.localized_den_eq_map_universal, WittVector.map_coeff, h, map_zero]

private theorem exists_cleared_inverse_coeff {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.universalDenominator.coeff 0 ^ (D.n * p ^ j)) * D.inverseDenominator.coeff j = algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.universalDenominator * D.inverseDenominator = 1 := by
    rw [← D.localized_den_eq_map_universal]
    exact D.den_mul_inverse_den_eq_one
  exact hasClearedWittInverseWeightBound p (PrimeFieldClosure p) D.n D.N D.universalDenominator D.bitsBound D.universal_den_coeff_zero_ne_zero (fun j hj => D.den_coeff_mem_weight_at_most hj)
    D.inverseDenominator hE j hj

private def denominatorSpan (e : ℕ) : Submodule (PrimeFieldClosure p) D.Field where
  carrier := {y | ∃ Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.universalDenominator.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem mem_cleared_space_iff {e : ℕ} {y : D.Field} : y ∈ D.denominatorSpan e ↔
    ∃ Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.universalDenominator.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem cleared_space_mono {e e' : ℕ} (h : e ≤ e') : D.denominatorSpan e ≤ D.denominatorSpan e' := by
  intro y hy
  obtain ⟨Q, hQ, hQy⟩ := D.mem_cleared_space_iff.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.mem_cleared_space_iff.2 ⟨Q * D.universalDenominator.coeff 0 ^ (D.n * k),
    D.mem_weightAtMost_of_le7 (mul_mem_weightAtMost hQ (pow_mem_weight_le D.den_coeff_zero_mem_weight_at_most _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) * (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, hQy, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem mul_mem_cleared_space {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.denominatorSpan e) (hz : z ∈ D.denominatorSpan e') : y * z ∈ D.denominatorSpan (e + e') := by
  obtain ⟨Q, hQ, hQy⟩ := D.mem_cleared_space_iff.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.mem_cleared_space_iff.1 hz
  refine D.mem_cleared_space_iff.2 ⟨Q * Q', D.mem_weightAtMost_of_le7 (mul_mem_weightAtMost hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, hQy, hQz, mul_add, pow_add]
    ring

private theorem one_mem_cleared_space_zero : (1 : D.Field) ∈ D.denominatorSpan 0 := by
  have h := ArithmeticCore.UniformSelection.IsSplitGadget.constant_mem_weight_at_most_zero p (PrimeFieldClosure p) (dep := fun _ : α => D.n) 1 (1 : PrimeFieldClosure p)
  rw [C_1] at h
  exact D.mem_cleared_space_iff.2 ⟨1, D.mem_weightAtMost_of_le7 h (le_of_eq (by simp)), by simp⟩

private theorem pow_mem_cleared_space {e : ℕ} {y : D.Field} (hy : y ∈ D.denominatorSpan e) (k : ℕ) : y ^ k ∈ D.denominatorSpan (k * e) := by
  induction k with
  | zero => simpa using D.one_mem_cleared_space_zero
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.mul_mem_cleared_space ih hy

private theorem localized_coeff_mem_cleared_space (a : α) {j : ℕ} (hj : j < D.n) : (D.localizedUniversal a).coeff j ∈ D.denominatorSpan (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a).coeff j ∈
      weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
    ArithmeticCore.UniformSelection.IsSplitGadget.witt_variable_scaled_degree_bound p (PrimeFieldClosure p) D.n (τ := 1) (t₀ := 1) (fun _ => le_rfl) a hj j le_rfl
  refine D.mem_cleared_space_iff.2 ⟨(wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a).coeff j * D.universalDenominator.coeff 0 ^ (D.n * p ^ j),
    D.mem_weightAtMost_of_le7 (mul_mem_weightAtMost hX (pow_mem_weight_le D.den_coeff_zero_mem_weight_at_most _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.succ_pow_div_pow_eq_div_pred_pow j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem inverse_coeff_mem_cleared_space {j : ℕ} (hj : j < D.n) : D.inverseDenominator.coeff j ∈ D.denominatorSpan (p ^ j) := by
  obtain ⟨B, hB, hBBound⟩ := D.exists_cleared_inverse_coeff hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.mem_cleared_space_iff.2 ⟨B, D.mem_weightAtMost_of_le7 hB ?_, by rw [← hBBound, map_pow]⟩
  rw [mul_div_assoc, D.succ_pow_div_pow_eq_div_pred_pow j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem generator_coeff_mem_cleared_space (v : CoordIndex fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) v.1.1).coeff v.1.2 ∈ D.denominatorSpan (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.inverse_coeff_mem_cleared_space hj
  | some a => exact D.localized_coeff_mem_cleared_space a hj

private theorem eval_monomial_mem_cleared_space (m : WittMultiIndex fun _ : Option α => D.n) :
    ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) (monomial m (1 : PrimeFieldClosure p)) ∈
      D.denominatorSpan (Finsupp.weight (fun v : CoordIndex (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.one_mem_cleared_space_zero
  · intro f g hf hg
    rw [← mul_one (1 : PrimeFieldClosure p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.mul_mem_cleared_space hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) (X v) =
        ((fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.pow_mem_cleared_space (D.generator_coeff_mem_cleared_space v) k

private theorem indexWeight_one_eq3 (m : WittMultiIndex fun _ : Option α => D.n) :
    indexWeight p 1 m = (Finsupp.weight (fun v : CoordIndex (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) / (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [indexWeight]
  · intro f g hf hg
    rw [indexWeight, map_add, ← indexWeight, ← indexWeight, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [indexWeight, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight,
      Nat.cast_mul, Nat.cast_pow, D.succ_pow_div_pow_eq_div_pred_pow v.1.2]
    ring

theorem exists_bounded_numerator {b : ℕ} {y : D.Field} (hy : y ∈ D.localizedEvalSpace b) :
    ∃ Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ (D.n * b) * y := by
  obtain ⟨F, hF, hFEq⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at hFEq
  subst hFEq
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) F ∈ D.denominatorSpan (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m (1 : PrimeFieldClosure p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.cleared_space_mono ?_ (D.eval_monomial_mem_cleared_space m))
    have h1 := mem_weightAtMost_iff.1 hF m hm
    rw [D.indexWeight_one_eq3 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, hQy⟩ := D.mem_cleared_space_iff.1 hmem
  refine ⟨Q, D.mem_weightAtMost_of_le7 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [hQy, show D.denominatorFrobeniusPower2 = D.universalDenominator.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
