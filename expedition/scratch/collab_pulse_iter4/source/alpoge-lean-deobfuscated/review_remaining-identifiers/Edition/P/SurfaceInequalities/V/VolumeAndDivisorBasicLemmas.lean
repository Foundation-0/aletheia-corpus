/- Reading edition
Collects basic facts on admissible norm families and their volumes, including monotonicity
and subadditivity along linear maps, plus multiplicativity of principal divisors and
degree computations for sums of points.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : NormMeanDegreeAxioms) (ht : FunctionFieldBase L t)

include hA ht

theorem first_moment_zero : mean2 (fun _ : NormalizedPlace L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).linear2.map_zero10

theorem degree_bot3 (ν : NormalizedPlace L t → Y → ℝ≥0) : avgLogCovolume ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [avgLogCovolume, determinantNorm, neg_log_one, first_moment_zero hA ht]

theorem admissible_mono7 {ν : NormalizedPlace L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : HasGaloisOrthonormalBasis ν U) (h' : U' ≤ U) : HasGaloisOrthonormalBasis ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem volume_le_kernel_add_image {ν : NormalizedPlace L t → Y → ℝ≥0} {ν' : NormalizedPlace L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : HasGaloisOrthonormalBasis ν U) (h' : HasGaloisOrthonormalBasis ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    avgLogCovolume ν U ≤ avgLogCovolume ν (U ⊓ LinearMap.ker f) + avgLogCovolume ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [neg_log_one]; exact hasFiniteDegreeSteps_zero) (by simpa using hf)
  simp only [neg_log_one, first_moment_zero hA ht] at this
  linarith

theorem volume_le_image_of_injective {ν : NormalizedPlace L t → Y → ℝ≥0} {ν' : NormalizedPlace L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : HasGaloisOrthonormalBasis ν U) (h' : HasGaloisOrthonormalBasis ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : avgLogCovolume ν U ≤ avgLogCovolume ν' (U.map f) := by
  have := volume_le_kernel_add_image hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v hv => hi v hv.1 hv.2, degree_bot3 hA ht, zero_add] at this

omit hA ht in
theorem IsRealizedWeight.apply_pos {l : NormalizedPlace L t → ℝ≥0} (h : IsRealizedWeight l) (b : NormalizedPlace L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem weighted_sup_le_iff {J : Type} [Fintype J] {l : J → NormalizedPlace L t → ℝ≥0} (h : ∀ j, IsRealizedWeight (l j)) {b : NormalizedPlace L t} {z : J → Ω}
    {r : ℝ≥0} : weightedSupNorm2 l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [weightedSupNorm2, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).apply_pos b), mul_comm]

end Degree

section PlaneCurveData

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs)

theorem degree_single3 (P : Place5 Ω F) (n : ℤ) : Divisor2.indexWeight (Finsupp.single P n) = n := by simp [Divisor2.indexWeight]

theorem indexWeight_sum_single_eq_card (Z : Finset (Place5 Ω F)) : Divisor2.indexWeight (∑ P ∈ Z, Finsupp.single P 1 : Divisor2 Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [Divisor2.indexWeight]
  | insert P Z h ih => rw [Finset.sum_insert h, Divisor2.degree_add3, ih, degree_single3, Finset.card_insert_of_notMem h]; omega

theorem indexWeight_nsmul (n : ℕ) (D : Divisor2 Ω F) : (n • D).indexWeight = n * D.indexWeight := by
  rw [← Divisor2.degree_zsmul, natCast_zsmul]

include hC

theorem divisor_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : principalDivisor Ω (a * b) = principalDivisor Ω a + principalDivisor Ω b := by
  ext P
  rw [Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 (mul_ne_zero ha hb), principal_divisor_apply2 hC.finiteSupport2 ha,
    principal_divisor_apply2 hC.finiteSupport2 hb, hC.existence3 Ω F P a b ha hb]

theorem divisor_prod {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    principalDivisor Ω (∏ i ∈ s, a i) = ∑ i ∈ s, principalDivisor Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [principal_divisor_apply2 hC.finiteSupport2, P.order_one13 hC.existence3]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, divisor_mul hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem order_nonneg_of_mem {E : Divisor2 Ω F} {a : F} (ha : a ∈ riemannRochSpace2 Ω E) (P : Place5 Ω F) : P.OrderAtLeast3 0 (a * P.uniformizer5 ^ E P) := by
  have h := P.bounded_mul67 hC.existence3 ((hC.spaceMono Ω F E a).mp ha P) (m := E P) (b := P.uniformizer5 ^ E P) (Or.inr (by
    rw [P.order_zpow2 hC.existence3 (P.uniformizer_ne_zero4 hC.valNeZero), P.order_uniformizer hC.valNeZero, mul_one]))
  rwa [neg_add_cancel] at h

theorem val_mul_shifted {E E' : Divisor2 Ω F} {a a' : F} (ha : a ∈ riemannRochSpace2 Ω E) (ha' : a' ∈ riemannRochSpace2 Ω E') (P : Place5 Ω F) :
    P.val (a * a' * P.uniformizer5 ^ (E + E') P) = P.val (a * P.uniformizer5 ^ E P) * P.val (a' * P.uniformizer5 ^ E' P) := by
  rw [← P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (order_nonneg_of_mem hC ha P) (order_nonneg_of_mem hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.uniformizer_ne_zero4 hC.valNeZero), mul_mul_mul_comm]

theorem ReductionChart.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (Place5 Ω F)} (h : ReductionChart L S a Z) :
    (Z.card : ℤ) = (divisorOfFinset Ω S).indexWeight := by
  rw [← indexWeight_sum_single_eq_card, ← h.2.2, Divisor2.degree_add3, hC.gluingBound Ω F a h.1, zero_add]

end PlaneCurveData

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem LinearlyEquivalent.scaledIntersection (hB : IsIntersectionPairing L t x B) {D D' E E' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (h' : LinearlyEquivalent L Ω E E') :
    scaledIntersection Ω y B D E = scaledIntersection Ω y B D' E' := by rw [budget7.scaledIntersection, budget7.scaledIntersection, h.both hB h']

theorem LinearlyEquivalent.fiberEulerCharacteristic (hB : IsIntersectionPairing L t x B) {D D' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') : fiberEulerCharacteristic t y B D = fiberEulerCharacteristic t y B D' := by
  rw [budget7.fiberEulerCharacteristic, budget7.fiberEulerCharacteristic, LinearlyEquivalent.rfl.scaledIntersection hB h]

omit [IsAlgClosed K] in
theorem NormBallContained.of_mutually_comparable {N N' : RationalDivisor K} {ν : NormalizedPlace L t → F → ℝ≥0} {U : Submodule Ω F} (h : NormBallContained (boundedElements F N) ν U)
    (e : MutuallyComparable L Ω N N') : NormBallContained (boundedElements F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [boundedElements, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem IsHighDegreeRepresentable.of_mutually_comparable (hB : IsIntersectionPairing L t x B) {N N' : RationalDivisor K} (h : IsHighDegreeRepresentable L t y B N) (e : MutuallyComparable L Ω N' N) : IsHighDegreeRepresentable L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (LinearlyEquivalent.rfl.scaledIntersection hB e.toMvPolynomial3).symm⟩

theorem Loc.nat_cast_smul {E : RationalDivisor K → Divisor2 Ω F} {l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0} (h : Loc y B E l) {N A : RationalDivisor K}
    (hN : IsPrincipalDifference L Ω F N) (hA : IsPrincipalDifference L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.nat_cast_smul j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
