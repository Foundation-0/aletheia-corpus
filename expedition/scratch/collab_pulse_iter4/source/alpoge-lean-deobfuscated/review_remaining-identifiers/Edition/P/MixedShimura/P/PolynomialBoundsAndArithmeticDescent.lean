/- Reading edition
Develops polynomial growth and divisibility bounds, automorphism actions on generated
fields and coordinate ratios, and estimates for heights and exceptional valuations.
-/

import P.MixedShimura.E.EffectiveSymplecticProductReduction
import P.Siegel.J.JacobianTransferValuationLemmas
import P.AdditionalResults.C.ComplexEmbeddingsAndFiniteOrbitBounds
import P.AdditionalResults.G.GaloisEnclosuresWithComplexExtensions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def pairConsistencyIndicator (f : ℝ → ℝ) : Prop := ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace pairConsistencyIndicator
variable {f f' : ℝ → ℝ}
theorem const (a : ℕ) : pairConsistencyIndicator fun _ => a := ⟨a, fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩⟩
theorem one2 : pairConsistencyIndicator fun _ => 1 := by simpa using const 1
theorem eq_zero_of_zsmul_eq_zero : pairConsistencyIndicator fun _ => 2 := by simpa using const 2
theorem id2 : pairConsistencyIndicator fun A => A := ⟨1, fun A h => ⟨by linarith, by simp⟩⟩
theorem mul (h : pairConsistencyIndicator f) (h' : pairConsistencyIndicator f') : pairConsistencyIndicator fun A => f A * f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun A hA => ⟨mul_nonneg (h A hA).1 (h' A hA).1, by
    rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩⟩
theorem add (h : pairConsistencyIndicator f) (h' : pairConsistencyIndicator f') : pairConsistencyIndicator fun A => f A + f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun A hA => ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : pairConsistencyIndicator f) (n : ℕ) : pairConsistencyIndicator fun A => f A ^ n := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * n, fun A hA => ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩⟩
end pairConsistencyIndicator

theorem eventually_divisible_and {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (h' : EventuallyOnPositiveMultiples Q) : EventuallyOnPositiveMultiples fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem frobenius_data_mono {P Q : ℕ → Prop} (h : EventuallyOnPositiveMultiples P) (h' : ∀ M, 0 < M → P M → Q M) : EventuallyOnPositiveMultiples Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem eventually_divisible_forall_lt (P : ℕ → ℕ → Prop) (n : ℕ) (h : ∀ a < n, EventuallyOnPositiveMultiples (P a)) : EventuallyOnPositiveMultiples fun M => ∀ a < n, P a M := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n ih =>
    exact frobenius_data_mono (eventually_divisible_and (ih fun a ha => h a (Nat.lt_succ_of_lt ha)) (h n n.lt_succ_self)) fun M _ x a ha =>
      (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (x.1 a) fun e => e ▸ x.2
theorem exists_uniform_bound_le (f : ℕ → ℕ) (n : ℕ) : ∃ c, ∀ a ≤ n, f a ≤ c := ⟨∑ a ∈ Finset.range (n + 1), f a, fun _ ha =>
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))⟩

theorem paired_row_product_of_base_input : ThetaMatrixArithmetic.pairedRowProduct := ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts
theorem binaryEquiv (k : ComplexSubfield) [FiniteDimensional ℚ k] : NumberField k := NumberField.of_module_finite ℚ k
theorem finiteDimensional_of_subfield_le {k k' : ComplexSubfield} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
theorem curve_valuation_ratio_cases (k : ComplexSubfield) [FiniteDimensional ℚ k] {x : ℂ} (h : x ∈ k) : IsAlgebraic ℚ x :=
  IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨x, h⟩ : k))
theorem maps_adjoin_into_of_maps_generators (σ : ℂ ≃+* ℂ) {s : Set ℂ} {k : ComplexSubfield} (h : ∀ a ∈ s, σ a ∈ k) :
    ∀ a ∈ IntermediateField.adjoin ℚ s, σ a ∈ k := fun _ ha =>
  IntermediateField.adjoin_le_iff (T := k.comap (σ : ℂ →+* ℂ).toRatAlgHom).2 h ha
theorem agree_on_adjoin_of_agree_on_set (σ σ' : ℂ ≃+* ℂ) {s : Set ℂ} (h : ∀ a ∈ s, σ a = σ' a) : ∀ a ∈ IntermediateField.adjoin ℚ s, σ a = σ' a :=
  fun _ ha => IntermediateField.adjoin_le_iff (T := ((σ : ℂ →+* ℂ).eqLocusField (σ' : ℂ →+* ℂ)).toIntermediateField
    fun q => by simp [RingHom.mem_eqLocusField]).2 h ha

theorem left_independent_input_proof {k k' : ComplexSubfield} (h : k ≤ k') [FiniteDimensional ℚ k'] {κ : Type} (x : κ → k') {E : ℝ}
    (hE : (Module.finrank ℚ k' : ℝ) ≤ E * Module.finrank ℚ k) : ∃ S : Finset (κ → ℂ), (S.card : ℝ) ≤ E ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S := by
  classical
  have := finiteDimensional_of_subfield_le h
  have a : FiniteDimensional ℚ (IntermediateField.extendScalars h) := ‹FiniteDimensional ℚ k'›
  have b : FiniteDimensional k (IntermediateField.extendScalars h) := Module.Finite.of_restrictScalars_finite ℚ _ _
  have c : Module.finrank ℚ k * Module.finrank k (IntermediateField.extendScalars h) = Module.finrank ℚ k' :=
    Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  refine ⟨Finset.univ.image fun (φ : IntermediateField.extendScalars h →ₐ[k] ℂ) i => φ ⟨x i, (x i).2⟩, ?_,
    fun σ hσ => Finset.mem_image.2 ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap _ ℂ), fun a => hσ a a.2⟩, Finset.mem_univ _, rfl⟩⟩
  refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (AlgHom.card k _ ℂ).le)) ?_
  rw [← c, Nat.cast_mul, mul_comm] at hE
  exact le_of_mul_le_mul_right hE (Nat.cast_pos.2 Module.finrank_pos)

theorem inertia_symm {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) : IsInertiaOnAlgebraic O σ.symm := by
  intro a ha hO
  obtain ⟨b, rfl⟩ := σ.surjective a
  have hb : IsAlgebraic ℚ b := by simpa using ha.algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine h b hb (by_contra fun n => ?_)
  have hbNeZero : b ≠ 0 := by rintro rfl; exact n (zero_mem O)
  have l : O.valuation b⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr n
  have := O.valuation.map_add_lt (h _ hb.inv ((O.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_inv₀, inv_inv] at this
  exact this.elim (inv_ne_zero ((map_ne_zero σ).2 hbNeZero)) fun x => x hO

theorem inertia_fixes_level_root {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {M : ℕ} (M0 : 0 < M) (hTwoLeCube : 8 ∣ M)
    (v : O.valuation (M : ℂ) = 1) : σ (Special2.seq2 M) = Special2.seq2 M := by
  obtain ⟨a, ha⟩ := hTwoLeCube
  refine uniformHeightOrSubspace.AnalyticRigidity.galois_fixes_unit_roots (n := M ^ 3) h (by rw [Nat.cast_pow, map_pow, v, one_pow]) ?_
  rw [show M ^ 3 = 8 * M ^ 2 * a by rw [pow_succ]; nth_rewrite 2 [ha]; ring, pow_mul]
  exact (congrArg (· ^ a) (uniformHeightOrSubspace.AnalyticRigidity.root_of_unity_pow M0).1).trans (one_pow a)
theorem fixes_root_of_fixes_level_root {σ : ℂ ≃+* ℂ} {M : ℕ} (M0 : 0 < M) (h : σ (Special2.seq2 M) = Special2.seq2 M) : σ (Siegel2.seq2 M) = Siegel2.seq2 M := by
  rw [← (uniformHeightOrSubspace.AnalyticRigidity.root_of_unity_pow M0).2, map_pow]; exact congrArg (· ^ 4) h

section
variable {κ : Type}
theorem ratios_eq_of_proportional {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : coordinateRatio y = coordinateRatio x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [coordinateRatio, mul_div_mul_left _ _ s0]
theorem coordinate_ratios_map_aut (σ : ℂ ≃+* ℂ) (x : κ → ℂ) : coordinateRatio (fun i => σ (x i)) = fun i => σ (coordinateRatio x i) := by ext i; simp [coordinateRatio]
theorem proportional_of_coordinate_ratios_eq {x y : κ → ℂ} (h : coordinateRatio y = coordinateRatio x) : NonzeroScalarProportional x y := by
  have z : ∀ j, y j = 0 ↔ x j = 0 := fun j => by
    have : y j / y j = x j / x j := congrFun h (j, j)
    by_cases a : x j = 0 <;> by_cases b : y j = 0 <;> simp_all
  by_cases hx : ∀ j, x j = 0
  · exact ⟨1, one_ne_zero, funext fun j => by simp [hx j, (z j).2 (hx j)]⟩
  obtain ⟨j, hj⟩ := not_forall.1 hx
  have hy : y j ≠ 0 := fun e => hj ((z j).1 e)
  refine ⟨y j / x j, div_ne_zero hy hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at this ⊢
  linear_combination this
variable [Fintype κ]
theorem ht_nonneg {k : ComplexSubfield} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem conjugate_ratio_height_le (h0 : GlobalSections2) {v : κ → ℂ} (σ : ℂ ≃+* ℂ) {k k' : ComplexSubfield} [NumberField k] [NumberField k'] {y : κ × κ → k}
    {y' : κ × κ → k'} (hy : ∀ i, (y i : ℂ) = coordinateRatio v i) (hy' : ∀ i, (y' i : ℂ) = σ (coordinateRatio v i)) {q : ℕ}
    (hq : Fintype.card κ ^ 2 ≤ q) : ht y' ≤ q * ht y := by
  rcases eq_or_ne v 0 with rfl | v0
  · have : y' = 0 := funext fun i => Subtype.ext (by simp [hy', coordinateRatio])
    rw [this]
    exact le_trans (by simp [ht]) (mul_nonneg (Nat.cast_nonneg q) (ht_nonneg y))
  have a := ((h0.1 κ fun i => σ (v i)).2.2.2 k' y' (fun e => v0 (funext fun i => by simpa using congrFun e i))
    (by rw [coordinate_ratios_map_aut]; exact hy')).2
  rw [(h0.1 κ v).2.2.1] at a
  exact a.trans ((mul_le_mul_of_nonneg_left ((h0.1 κ v).2.2.2 k y v0 hy).1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (ht_nonneg y)))
end

section
variable {k : ComplexSubfield} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {t t' : ℝ}
theorem laurent_poly_mono (h : LaurentPoly k P t) (hQ : ∀ O, Q O → P O) (ht : t ≤ t') : LaurentPoly k Q t' := fun S hS =>
  (h S fun v hWitness => (hS v hWitness).imp fun O a => ⟨hQ O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem valuation_bound_of_nonempty_case (ht : 0 ≤ t) (h : ∀ O, P O → LaurentPoly k P t) : LaurentPoly k P t := fun S hS => by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hWitness⟩
  · simpa using mul_nonneg ht (Nat.cast_nonneg _)
  · obtain ⟨O, a, -⟩ := hS v hWitness
    exact h O a S hS
theorem laurent_poly_add_of_imp_or (wt : WeightedTensor) (h : LaurentPoly k P t) (h' : LaurentPoly k P' t')
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → P O ∨ P' O) : LaurentPoly k Q (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b t t') Q (by rintro (_ | _) - <;> assumption)
    fun O a b => (hQ O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  simpa using this
theorem valuation_bound_finite_union (wt : WeightedTensor) {ι : Type} (s : Finset ι) (R : ι → ValuationSubring ℂ → Prop) (h : ∀ i ∈ s, LaurentPoly k (R i) t)
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, R i O) : LaurentPoly k Q (s.card * t) := by
  simpa using (wt k).1 ι s R (fun _ => t) Q h hQ
theorem valuation_bound_add_level (wt : WeightedTensor) {M : ℕ} (M0 : 0 < M) (h : LaurentPoly k (fun O => Q O ∧ O.valuation (M : ℂ) = 1) t) : LaurentPoly k Q (t + M) :=
  laurent_poly_mono (laurent_poly_add_of_imp_or wt h ((wt k).2.1 M M0) fun O _ b =>
    ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt.imp (fun x => ⟨b, x⟩) _root_.id) (fun _ => _root_.id)
    (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) M)])
end

theorem generator_bound_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : SpannedByBounded U N) (hN : N ≤ N') : SpannedByBounded U N' :=
  le_trans h (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 hN), c⟩)
theorem budget_mono2 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : SizeAtMost2 𝔩 N) (hN : N ≤ N') : SizeAtMost2 𝔩 N' := h.imp fun _ x => ⟨x.1,
  le_trans x.2 (Submodule.span_mono fun _ y => ⟨y.1, y.2.imp fun _ z => ⟨fun i j => (z.1 i j).trans (Int.ofNat_le.2 hN), z.2⟩⟩)⟩
theorem bound_mono2 {𝔲 : Sub r} {X X' : ℝ} {T T' : CoordinateFamily (g + r)} (h : smallAdmissibleCorrespondence 𝔲 X T T') (hX : X ≤ X') : smallAdmissibleCorrespondence 𝔲 X' T T' :=
  let ⟨q, N, a, b⟩ := h
  ⟨q, N, a.trans hX, b⟩
theorem pair_bound_nonneg {𝔲 : Sub r} {X : ℝ} {T T' : CoordinateFamily (g + r)} (h : smallAdmissibleCorrespondence 𝔲 X T T') : 0 ≤ X :=
  let ⟨_, N, a, _⟩ := h
  (Nat.cast_nonneg N).trans a
theorem subspace_point_bound_mono {𝔲 : Sub r} {B B' : ℕ} {T : CoordinateFamily (g + r)} (h : hasSmallSubSpecial 𝔲 B T) (hB : B ≤ B') : hasSmallSubSpecial 𝔲 B' T :=
  let ⟨n, a, b, c, d⟩ := h
  ⟨n, a, b, c, budget_mono2 d hB⟩
theorem decomposition_input_bound_mono {X X' : ℝ} {T : CoordinateFamily (g + r)} (h : isSpecialUpTo X T) (hX : X ≤ X') : isSpecialUpTo X' T :=
  let ⟨γ, N, a, b, c⟩ := h
  ⟨γ, N, a, b.trans hX, c⟩
theorem symmetric_subspace_sup {𝔲 𝔳 : Sub r} (h : depth4 𝔲) (h' : depth4 𝔳) : depth4 (𝔲 ⊔ 𝔳) := fun S hS => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
  exact (h a ha).add (h' b hb)
end MixedShimura2.PointedDifferentialAlgebra
