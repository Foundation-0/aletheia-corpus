/- Reading edition
Bounds Witt denominator and inverse coefficients, clears denominators of filtered elements
with controlled weight, and establishes filtration bounds for graph evaluations and
relations.
-/

import P.Arithmetic.C.ClearedWittInverseWeightBound
import P.Arithmetic.F.ForwardChainWittGraphTransfer
import P.Arithmetic.W.WittInverseAndRelationWeightEstimates
import P.Vojta.P.ProductBoundForGrowthIterates

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private def universalDenominator : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) :=
  evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p)) D.den

private theorem mem_weightAtMost_of_le7 {Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α} {γ γ' : ℝ}
    (h : Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hle

private theorem prime_pow_eq_pred_pow_mul : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.nPos]

private theorem succ_pow_div_pow_eq_div_pred_pow (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n =
    (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.prime_pow_eq_pred_pow_mul, pow_succ, mul_div_mul_right _ _ hp]

private theorem den_coeff_mem_weight_at_most {j : ℕ} (hj : j < D.n) :
    D.universalDenominator.coeff j ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1
        (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := ArithmeticCore.UniformSelection.IsSplitGadget.scaled_weight_filtration_mono p (PrimeFieldClosure p) D.n (ι := α) 1 hu
  have hK := ArithmeticCore.UniformSelection.IsSplitGadget.algebra_map_mem_scaled_weight_zero p (PrimeFieldClosure p) D.n (ι := α) 1
      (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, WittAuxiliary.HasWittDegreeBound (ArithmeticCore.UniformSelection.IsSplitGadget.scaledWeightFiltration2 p (PrimeFieldClosure p) D.n 1
      (1 * p / (p : ℝ) ^ D.n)) 1 j
      (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a) :=
    fun a => ArithmeticCore.UniformSelection.IsSplitGadget.witt_variable_scaled_degree_bound p (PrimeFieldClosure p) D.n (fun _ => le_rfl) a hj
  have hD := ArithmeticCore.UniformSelection.IsSplitGadget.eval_witt_polynomial_degree_bound p (PrimeFieldClosure p) hm hK zero_le_one huni D.denLe
  have h : D.universalDenominator.coeff j ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
              hD j le_rfl
  refine D.mem_weightAtMost_of_le7 h (le_of_eq ?_)
  push_cast
  ring

private theorem den_coeff_zero_mem_weight_at_most :
    D.universalDenominator.coeff 0 ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.mem_weightAtMost_of_le7 (D.den_coeff_mem_weight_at_most D.nPos) (le_of_eq ?_)
  rw [mul_div_assoc, D.succ_pow_div_pow_eq_div_pred_pow 0, pow_zero, mul_one_div]

private theorem localized_den_eq_map_universal :
    evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal D.den = WittVector.map (algebraMap _ D.Field) D.universalDenominator := by
  have hMapComp : (WittVector.map (algebraMap (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field)).comp
      (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p))) = evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal := by
    rw [evalWittPolynomial, comp_eval₂Hom, evalWittPolynomial]
    congr 1
  rw [← hMapComp]
  rfl

private theorem universal_den_coeff_zero_ne_zero : D.universalDenominator.coeff 0 ≠ 0 := by
  intro h
  apply D.graph_den_coeff_zero_ne_zero
  have hCoeffBound15 : (D.trivialAbelianVariety ∘ Sum.inl : α → WittVector p D.Field) = D.localizedUniversal := rfl
  rw [hCoeffBound15, D.localized_den_eq_map_universal, WittVector.map_coeff, h, map_zero]

private theorem exists_cleared_inverse_coeff {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.universalDenominator.coeff 0 ^ (D.n * p ^ j)) * D.inverseDenominator.coeff j =
          algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.universalDenominator * D.inverseDenominator = 1 := by
    rw [← D.localized_den_eq_map_universal]
    exact D.den_mul_inverse_den_eq_one
  exact hasClearedWittInverseWeightBound p (PrimeFieldClosure p) D.n D.N D.universalDenominator D.nPos D.universal_den_coeff_zero_ne_zero
      (fun j hj => D.den_coeff_mem_weight_at_most hj)
    D.inverseDenominator hE j hj

private def denominatorSpan (e : ℕ) : Submodule (PrimeFieldClosure p) D.Field where
  carrier := {y | ∃ Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1
      ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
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
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) *
        (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, hQy, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem mul_mem_cleared_space {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.denominatorSpan e) (hz : z ∈ D.denominatorSpan e') :
    y * z ∈ D.denominatorSpan (e + e') := by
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

private theorem pow_mem_cleared_space {e : ℕ} {y : D.Field} (hy : y ∈ D.denominatorSpan e) (k : ℕ) :
    y ^ k ∈ D.denominatorSpan (k * e) := by
  induction k with
  | zero => simpa using D.one_mem_cleared_space_zero
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.mul_mem_cleared_space ih hy

private theorem localized_coeff_mem_cleared_space (a : α) {j : ℕ} (hj : j < D.n) :
    (D.localizedUniversal a).coeff j ∈ D.denominatorSpan (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a).coeff j ∈
      weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) *
              (1 * p / (p : ℝ) ^ D.n)) :=
    ArithmeticCore.UniformSelection.IsSplitGadget.witt_variable_scaled_degree_bound p (PrimeFieldClosure p) D.n (τ := 1) (t₀ := 1)
        (fun _ => le_rfl) a hj j le_rfl
  refine D.mem_cleared_space_iff.2 ⟨(wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a).coeff j * D.universalDenominator.coeff 0 ^ (D.n * p ^ j),
    D.mem_weightAtMost_of_le7 (mul_mem_weightAtMost hX (pow_mem_weight_le D.den_coeff_zero_mem_weight_at_most _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) =
        (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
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
    ((fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) v.1.1).coeff v.1.2 ∈ D.denominatorSpan
        (p ^ v.1.2) := by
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
    indexWeight p 1 m = (Finsupp.weight (fun v : CoordIndex (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) /
            (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [indexWeight]
  · intro f g hf hg
    rw [indexWeight, map_add, ← indexWeight, ← indexWeight, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [indexWeight, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, coordWeight,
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
  have hmem : ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) F ∈ D.denominatorSpan
      (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m
        (1 : PrimeFieldClosure p) by rw [smul_monomial, smul_eq_mul, mul_one],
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

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private abbrev optionCoords : Option α → WittVector p D.Field := fun o => o.elim D.inverseDenominator D.localizedUniversal

private theorem filtration_eq_evaluated_filtration (b : ℝ) : D.localizedEvalSpace b = evalSpace p (PrimeFieldClosure p) D.n (optionCoords D) b := rfl

theorem shift_span_mono {a b : ℝ} (h : a ≤ b) : D.localizedEvalSpace a ≤ D.localizedEvalSpace b :=
  (D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)).1 h

theorem one_mem_filtration_zero2 : (1 : D.Field) ∈ D.localizedEvalSpace 0 :=
  (D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)).2.1

theorem filtration_mul_le_add (a b : ℝ) : D.localizedEvalSpace a * D.localizedEvalSpace b ≤ D.localizedEvalSpace (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)).2.2.1 a
      b y z hy hz

section WittWeightBound
open ArithmeticCore.V.PeriodRepresentation (WittWeightBound)
variable {η S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] {x : η → WittVector p S}

private theorem weighted_span_bound_mono12 {c c' : ℝ} {a : WittVector p S} (h : WittWeightBound p (PrimeFieldClosure p) D.n x c a)
    (hc : c ≤ c') :
    WittWeightBound p (PrimeFieldClosure p) D.n x c' a := fun j hj =>
  (D.localData18 p (PrimeFieldClosure p) D.n η S x).1 (by gcongr) (h j hj)

private theorem weightedSpanBound_map_algebraMap2 (w : WittVector p (PrimeFieldClosure p)) :
    WittWeightBound p (PrimeFieldClosure p) D.n x 0 (WittVector.map (algebraMap (PrimeFieldClosure p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.localData18 p (PrimeFieldClosure p) D.n η S x).2.1

private theorem weightedSpanBound_prod_pow {σ : Type} (y : σ → WittVector p S)
    (hy : ∀ a, WittWeightBound p (PrimeFieldClosure p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : WittWeightBound p (PrimeFieldClosure p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.localData18 p (PrimeFieldClosure p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem weightedSpanBound_evalWittPolynomial {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, WittWeightBound p (PrimeFieldClosure p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (ResidueClosureWittVectors p))
    (hP : P.totalDegree ≤ M) :
    WittWeightBound p (PrimeFieldClosure p) D.n x M (evalWittPolynomial p (PrimeFieldClosure p) y P) := by
  have L := D.localData18 p (PrimeFieldClosure p) D.n η S x
  rw [evalWittPolynomial, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (WittWeightBound p (PrimeFieldClosure p) D.n x M)
      (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (weighted_span_bound_mono12 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have hSumLe : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast weightedSpanBound_map_algebraMap2 D (P.coeff d))
      (weightedSpanBound_prod_pow D y hy d Finset.univ)
  exact weighted_span_bound_mono12 D this (by exact_mod_cast (zero_add _).le.trans hSumLe)

end WittWeightBound

open ArithmeticCore.V.PeriodRepresentation (WittWeightBound) in
theorem graph_eval_mem_filtration {b : ℕ} {A : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)} (hA : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b) :
    D.graphEval2 A ∈ D.localizedEvalSpace ((D.N + 1) * b : ℕ) := by
  have L := D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)
  have hSomeProp : ∀ a, WittWeightBound p (PrimeFieldClosure p) D.n (optionCoords D) 1 (D.localizedUniversal a) := fun a => L.2.2.2.1 (some a)
  have hCoeffBound15 : ∀ l, WittWeightBound p (PrimeFieldClosure p) D.n (optionCoords D) (D.N + 1 : ℕ) (D.trivialAbelianVariety l) := by
    rintro (a | l)
    · exact weighted_span_bound_mono12 D (hSomeProp a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (weightedSpanBound_evalWittPolynomial D D.localizedUniversal hSomeProp (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.trivialAbelianVariety (D.N + 1) b hCoeffBound15 (Submodule.mem_map_of_mem hA)
  rw [filtration_eq_evaluated_filtration, Nat.cast_mul]
  exact h

open ArithmeticCore.V.PeriodRepresentation (WittWeightBound) in
theorem relation_space_le_filtration : D.differenceChartEquations ≤ D.localizedEvalSpace (D.N * D.k : ℕ) := by
  have L := D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)
  have hr : ∀ i, WittWeightBound p (PrimeFieldClosure p) D.n (optionCoords D) D.N (evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.ρ i)) :=
      fun i =>
    weightedSpanBound_evalWittPolynomial D D.localizedUniversal (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.deg_le i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [filtration_eq_evaluated_filtration]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem map_ev3 {ι S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S']
    [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : CoordinateFamily p ι S) (Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n ι) :
    f (ev (PrimeFieldClosure p) _ z Q) = ev (PrimeFieldClosure p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem map_evalWittPolynomial {σ S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S']
    [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (ResidueClosureWittVectors p)) :
    WittVector.map f.toRingHom (evalWittPolynomial p (PrimeFieldClosure p) z P) =
      evalWittPolynomial p (PrimeFieldClosure p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold evalWittPolynomial
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open ArithmeticCore.V.PeriodRepresentation (WittWeightBound) in
theorem exists_lift_of_mem_differenceChart {y : D.Field} (hy : y ∈ D.differenceChartEquations) (hk : D.k ≤ D.k') :
    ∃ Z : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α, Z ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.pullLeft Z ∈ D.relationSubmodule3 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : CoordinateFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) := fun i => evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p _ (PrimeFieldClosure p)) (D.ρ i) with hr
  refine ⟨ev (PrimeFieldClosure p) _ r G, ?_, ?_, ?_⟩
  · have L := D.localData18 p (PrimeFieldClosure p) D.n α (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) (wittVariables p _ (PrimeFieldClosure p))
    have hRowsGood : ∀ i, WittWeightBound p (PrimeFieldClosure p) D.n (wittVariables p _ (PrimeFieldClosure p)) D.N (r i) := fun i =>
      weightedSpanBound_evalWittPolynomial D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.deg_le i)
    obtain ⟨Z, hZSpec, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k hRowsGood (Submodule.mem_map_of_mem hG.2)
    have hEvalEq : ev (PrimeFieldClosure p) _ r G = Z := by simpa [ev_witt_variables] using he.symm
    rw [hEvalEq, Nat.cast_mul]
    exact hZSpec
  · have h := map_ev3 D (IsScalarTower.toAlgHom (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (PrimeFieldClosure p) _ _ G = ev (PrimeFieldClosure p) _ (fun i => evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.ρ i)) G
    congr 2
    funext i
    exact map_evalWittPolynomial _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) :=
        fun a b h => by
      simpa using h
    have hInjectiveInr : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) :=
        fun a b h => by
      simpa using h
    have hCoreWittMap : ∀ i, ArithmeticCore.UniformSelection.Core.WittCoeffAgreement2 D.n (WittVector.map
        (pull p (PrimeFieldClosure p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.auxiliaryPolys (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, auxiliaryPolys, augmentedGraphEquations, evalWittPolynomial, coe_eval₂Hom, eval₂_rename,
          MvPolynomial.algebraMap_eq]
      exact ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.map_pull_eval_wittVariables D.n _ id (D.ρ i)
    have h := (D.split_gadget_property_all_levels _ hinj).2.2.2.2 _ r D.auxiliaryPolys D.k hInjectiveInr hCoreWittMap
    exact ArithmeticCore.UniformSelection.IntegralCoefficientBound.relationSpace_mono9 hk _
        (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end
