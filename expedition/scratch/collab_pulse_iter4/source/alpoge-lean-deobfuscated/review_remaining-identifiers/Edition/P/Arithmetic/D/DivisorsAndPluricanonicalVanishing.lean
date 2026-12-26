/- Reading edition
Computes degrees of reduced divisors, characterizes vanishing of pluricanonical sections
and relates their zeros to effective divisors and local evaluations.
-/

import P.Arithmetic.W.WronskianHeightAndDescentStatements
import P.Arithmetic.V.VectorFieldLiftArithmetic
import P.Arithmetic.C.CoefficientFunctionalsAtPlaces
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.IsometryClass

open ValuedFunctionFields Conjugation
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem reduced_divisor_apply (T : Finset (Place5 k F)) (y : Place5 k F) : placeDivisor T y = if y ∈ T then 1 else 0 :=
  sum_single_apply2 T 1 y

theorem index_weight_single5 (y : Place5 k F) (n : ℤ) : Divisor2.indexWeight (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem place_divisor_insert {T : Finset (Place5 k F)} {y : Place5 k F} (h : y ∉ T) :
    placeDivisor (insert y T) = Finsupp.single y 1 + placeDivisor T := Finset.sum_insert h

variable [IsCurveFunctionField k F]

theorem degree_reduced_divisor (T : Finset (Place5 k F)) : (placeDivisor T).indexWeight = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [placeDivisor, Divisor2.indexWeight]
  | insert y T h ih =>
    rw [place_divisor_insert h, Divisor2.degree_add3, ih, index_weight_single5, Finset.card_insert_of_notMem h]; push_cast; ring

theorem index_weight_mono {E E' : Divisor2 k F} (h : E ≤ E') : E.indexWeight ≤ E'.indexWeight := by
  have : 0 ≤ (E' - E).indexWeight := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [Divisor2.degree_sub] at this
  omega

theorem mem_forms_iff_order_bounds (cl : FunctionFieldInputs) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : Place5 k F, y.OrderAtLeast3 (-(n * X.K y)) q := by
  simp [mem_graded_piece_iff_order_bounds cl]

theorem mem_neg_place_divisor_iff (cl : FunctionFieldInputs) {n : ℤ} {q : F} {T : Finset (Place5 k F)} :
    q ∈ X.R n (-placeDivisor T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, Vanishes X n y q := by
  rw [mem_graded_piece_iff_order_bounds cl, mem_forms_iff_order_bounds cl]
  simp only [Finsupp.neg_apply, neg_neg, reduced_divisor_apply]
  refine ⟨fun h => ⟨fun y => y.bounded_mono232 ?_ (h y), fun y hy => by simpa [hy, Vanishes] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem tricanonical_generator_mem_forms (cl : FunctionFieldInputs) {S : Set (Place5 k F)} {q : F} (h : q ∈ tricanonicalSectionGenerators X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((mem_neg_place_divisor_iff cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem order_eq_of_not_vanishing (cl : FunctionFieldInputs) {n : ℤ} {q : F} {y : Place5 k F} (hq : q ∈ X.R n 0) (h : ¬Vanishes X n y q) :
    q ≠ 0 ∧ y.order3 q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.upperTail_iff_of_ne_zero h0).1 ((mem_forms_iff_order_bounds cl).1 hq y)
  rw [Vanishes, y.upperTail_iff_of_ne_zero h0] at h
  exact ⟨h0, by omega⟩

theorem quotient_regular_of_nonvanishing (cl : FunctionFieldInputs) {n : ℤ} {q q' : F} {y : Place5 k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬Vanishes X n y q') : y.OrderAtLeast3 0 (q / q') := by
  obtain ⟨h0, h1⟩ := order_eq_of_not_vanishing cl hq' h
  rcases (mem_forms_iff_order_bounds cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.order_div9 cl.existence3 h3 h0]; omega)

theorem vanishes_to_order_smul_iff (cl : FunctionFieldInputs) {n : ℤ} {q : F} {y : Place5 k F} {c : k} (hc : c ≠ 0) :
    Vanishes X n y (c • q) ↔ Vanishes X n y q :=
  ⟨fun h => by simpa [hc, Vanishes] using upper_tail_smul cl c⁻¹ h, upper_tail_smul cl c⟩

theorem val_smul2 (cl : FunctionFieldInputs) {y : Place5 k F} (c : k) {f : F} (hf : y.OrderAtLeast3 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.val_mul50 cl.existence3 cl.dualSpan cl.valZero cl.valMul (y.ordGe_zero_algebraMap cl.valZero c) hf,
    y.valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul]

theorem val_eq_zero_iff_order_ge_one (cl : FunctionFieldInputs) {y : Place5 k F} {f : F} (hf : y.OrderAtLeast3 0 f) : y.val f = 0 ↔ y.OrderAtLeast3 1 f :=
  ⟨fun h => by simpa [h] using y.sub_val_upperTail cl.valMul hf,
    fun h => y.val_eq_measure cl.existence3 cl.dualSpan cl.valZero cl.valMul (by simpa using h)⟩

theorem vanishes_to_order_iff_constant_term_eq_zero (H : AuxiliaryResults13) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : Place5 k F) :
    Vanishes X n y q ↔ differentialCoeff X n y.uniformizer5 y 0 q = 0 := by
  have hz := y.order_uniformizer H.saturated_of_lift_base.valNeZero
  have h0 := (orderGe_iff_coeffs_vanish X H.trace.traceBound3 hz n 0 q).1 (by simpa using (mem_forms_iff_order_bounds H.saturated_of_lift_base).1 hq y)
  rw [Vanishes, orderGe_iff_coeffs_vanish X H.trace.traceBound3 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem exists_effective_divisor_of_section (cl : FunctionFieldInputs) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : Divisor2 k F,
    E = principalDivisor k q + n • X.K ∧ 0 ≤ E ∧ E.indexWeight = n * (2 * genus2 k F - 2) ∧ (∀ y, E y = y.order3 q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ Vanishes X n y q := by
  have h1 : ∀ y, (principalDivisor k q + n • X.K) y = y.order3 q + n * X.K y := fun y => by simp [principal_divisor_apply2 cl.finiteSupport2 h0]
  have h2 := fun y : Place5 k F => (y.upperTail_iff_of_ne_zero h0).1 ((mem_forms_iff_order_bounds cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [Divisor2.degree_add3, Divisor2.degree_zsmul, cl.gluingBound k F q h0, cl.degreeAdd k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, Vanishes, y.upperTail_iff_of_ne_zero h0]; omega

theorem support_card_le_index_weight {E : Divisor2 k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.indexWeight := by
  rw [← degree_reduced_divisor]
  refine index_weight_mono fun y => ?_
  have := h y
  rw [reduced_divisor_apply]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem exists_finite_basis_of_forms (cl : FunctionFieldInputs) (n : ℤ) (E : Divisor2 k F) : ∃ (r : ℕ) (e : Fin r → F), IsBasisOf k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.finiteDim k F _
  ⟨_, _, linearIndependent_and_span_base _⟩

end

theorem HasOrthogonalBasis.ne_zero_of_mem_of_ne_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) {v : V} (hWitness : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, hEq⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hWitness
  rw [hEq a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem forms_degree_nonneg (H : AuxiliaryResults13) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    {t : Ω} (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (C : WeightedCopyFamily L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ avgLogCovolume (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.valueBound L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold WeightedCopyFamily.twelveLambdaSubMeanDelta at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end ArithmeticCore.CurveModuli.IsometryClass
