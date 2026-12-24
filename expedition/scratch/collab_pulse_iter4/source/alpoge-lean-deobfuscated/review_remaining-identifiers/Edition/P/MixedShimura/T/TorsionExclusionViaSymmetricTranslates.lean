/- Reading edition
Uses valuations of theta cross-ratios at a place, uniformizers in number fields, and
integer symmetric matrices built from exponent patterns to exclude diagonal torsion and
bound weighted places through bounded translates.
-/

import P.MixedShimura.H.HeightsPolarizationAndTranslates
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def IsValuationMaximizer (M : ℕ) (T : CoordinateFamily (g + r)) (O : ValuationSubring ℂ) (c : UpperIndex r → LayeredIndex g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def coordinateRatioIndex {M : ℕ} (c : UpperIndex r → LayeredIndex g M) (m : weights5 r) : PreservesUpper g r M × PreservesUpper g r M := ((some m, c (some m)), (none, c none))
def HasValuationExponentVector (M : ℕ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) (c : UpperIndex r → LayeredIndex g M) (a : weights5 r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ maximalThetaAtPlace M T O ∧ IsValuationMaximizer M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (coordinateRatio (co M T) (coordinateRatioIndex c m)) = O.valuation (π : ℂ) ^ a m
def rationalMatrixOfIntCoordinates (a : weights5 r → ℤ) : ReducedFourVertexData r ℚ := (polarizationMatrix a).map Int.cast

theorem eq_one_of_zpow_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem prod_zpow_eq_zpow_sum2 {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem not_torsion_of_valuation_pattern {M : ℕ} {T : CoordinateFamily (g + r)} {O : ValuationSubring ℂ} {c : UpperIndex r → LayeredIndex g M} (b : IsValuationMaximizer M T O c) {a : weights5 r → ℤ}
    {γ : O.ValueGroup} (hGammaNe : γ ≠ 0) (h : ∀ m, O.valuation (coordinateRatio (co M T) (coordinateRatioIndex c m)) = γ ^ a m) {𝔲 : Sub r} {κ : ReducedFourVertexData r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, pairIndicatorQuadraticValue κ m = a m) : ¬ DiagonalTorsion M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← prod_zpow_eq_zpow_sum2 hGammaNe]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem exists_uniformizer_of_valuation_lt_one (k : ComplexSubfield) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := uniformHeightOrSubspace.AnalyticRigidity.exists_uniformizer8 (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((uniformHeightOrSubspace.AnalyticRigidity.valuation_comap_lt_one_iff _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((uniformHeightOrSubspace.AnalyticRigidity.comap_valuation_le_iff14 _ O _ _).1 e.le) ((uniformHeightOrSubspace.AnalyticRigidity.comap_valuation_le_iff14 _ O _ _).1 e.ge)
  refine ⟨π, (uniformHeightOrSubspace.AnalyticRigidity.valuation_comap_lt_one_iff _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem pattern_half_symmMatrix_eq (a : weights5 r → ℤ) (m : weights5 r) : pairIndicatorQuadraticValue ((2 : ℚ)⁻¹ • rationalMatrixOfIntCoordinates a) m = a m := by
  have : rationalMatrixOfIntCoordinates a = polarizationMatrix fun m => (a m : ℚ) := by ext i j; simp [rationalMatrixOfIntCoordinates, polarizationMatrix, apply_ite (Int.cast : ℤ → ℚ)]
  rw [pairIndicatorQuadraticValue, smul_mulVec, dotProduct_smul, this, polarizationMatrix_quadForm, smul_eq_mul]
  ring
theorem isSymmetric_span_symmMatrix (a : weights5 r → ℤ) : depth4 (Submodule.span ℚ {rationalMatrixOfIntCoordinates a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((polarizationMatrix_isSymm a).map _).smul c
theorem span_symmMatrix_bounded_gens {a : weights5 r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : SpannedByBounded (Submodule.span ℚ {rationalMatrixOfIntCoordinates a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, polarizationMatrix a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [polarizationMatrix, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem assemble_auxiliary_height_bound {𝔩 : Lie (g + r)} {N : ℕ} (h : SpannedByBounded 𝔩.toSubmodule N) : SizeAtMost2 𝔩 N := ⟨1, Special2.G.fixes_low_vectors_one, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [intToRat])⟩⟩)⟩
theorem exists_translate_scaling_coords (E : Ext) (M : ℕ) (a : weights5 r → ℤ) {X : CoordinateFamily (g + r)} (hX : X ∈ siegelBlockMatrices g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, coordinateRatio (co M X₁) i = coordinateRatio (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := exists_ex_eq h
  have e : cast2 ℂ (rationalMatrixOfIntCoordinates a) = polarizationMatrix fun m => (a m : ℂ) := by ext i j; simp [rationalMatrixOfIntCoordinates, polarizationMatrix, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + idempotent_combination_mul g (w • cast2 ℂ (rationalMatrixOfIntCoordinates a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, coords_translate_eq_mul_ex E M hX ((polarizationMatrix_isSymm _).smul w), quadraticFactor_smul, ← ex_int_mul2]
    congr 2
    cases o
    · simp [quadraticFactor_none]
    · rw [quadraticFactor_polarization]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [coordinateRatio, coordinateRatio, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (isSymmetric_span_symmMatrix a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (rat_cast_mem_base_change (Submodule.mem_span_singleton_self _)), rfl⟩

theorem place_bound_of_translate_heights (E : Ext) (h0 : GlobalSections2) (wt : WeightedTensor) {M n q : ℕ} {A W : ℝ} (hAPos8 : 0 < A) (hPowNonneg15 : 0 ≤ W)
    (hq : Fintype.card (PreservesUpper g r M) ^ 2 ≤ q) {T T' : CoordinateFamily (g + r)} {k : ComplexSubfield} [NumberField k] {y y'} (hT : specializationData4 M T k y)
    (hT' : specializationData4 M T' k y') (c : UpperIndex r → LayeredIndex g M) {a : weights5 r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) T, ∀ T₁' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) T',
      ∀ (K : ComplexSubfield) [NumberField K] z z', specializationData4 M T₁ K z → specializationData4 M T₁' K z' →
      LaurentPoly K (fun O => isInertConjugate (coordinateRatio (co M T₁)) (coordinateRatio (co M T₁')) O ∧ maximalThetaAtPlace M T₁' O ∧ ¬ DiagonalTorsion M ⊥ T₁' O) (ht z / A + W)) :
    LaurentPoly k (fun O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ HasValuationExponentVector M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have hyPos := ht_nonneg y
  refine valuation_bound_of_nonempty_case (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, hPiNe9, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have hNatAbsLe : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : coordinateRatio (co M T') (coordinateRatioIndex c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => hPiNe9 (Subtype.ext x)) this.symm
  obtain ⟨η, hEtaNe, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (coordinateRatio (co M T') (coordinateRatioIndex c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := exists_ex_eq (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), ex_ne_zero _, by rw [← ex_int_mul2, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := exists_translate_scaling_coords E M a hT'.1 hEtaNe
  obtain ⟨S, cS, hS⟩ := exists_finset_zpow_roots_card_le a1 (coordinateRatio (co M T) (coordinateRatioIndex c m₁))⁻¹
  have bounded_dependence_transitive : ∀ (σ : ℂ ≃+* ℂ) x, (coordinateRatio (co M T') = fun i => σ (coordinateRatio (co M T) i)) → σ x = η →
      x ^ a m₁ = (coordinateRatio (co M T) (coordinateRatioIndex c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine laurent_poly_mono (valuation_bound_finite_union wt S (fun x O => HasValuationExponentVector M T' k c a O ∧ ∃ σ, IsInertiaOnAlgebraic O σ ∧
    (coordinateRatio (co M T') = fun i => σ (coordinateRatio (co M T) i)) ∧ σ x = η) (fun x _ => valuation_bound_of_nonempty_case (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, hS _ (bounded_dependence_transitive σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (hNatAbsLe m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := bounded_dependence_transitive σ₂ x e₂ x₂
  have mk : ∀ i, coordinateRatio (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, coordinateRatio (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := exists_field_containing_root k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := exists_field_containing_root K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := binaryEquiv K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := exists_translate_scaling_coords E M a hT.1 (η := x) fun e => hEtaNe (by rw [← x₂, e, map_zero])
  have hWidthBound := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine laurent_poly_mono (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (hNatAbsLe m₁))) (hNatAbsLe m₁)).trans_eq (by ring))) hWidthBound) ?_ ?_
  · rintro O ⟨⟨-, hRelation3, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := eq_one_of_zpow_eq_one a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using hRelation3 s,
      not_torsion_of_valuation_pattern (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [pairIndicatorQuadraticValue]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [coordinateRatioIndex, ← mul_zpow, one]
  · have hx' : gradingPoly x ≤ ht y := (height_le_height_zpow h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, height_zpow2 h0 k (mk _), ← hT.2.2]; simpa using height_le_total h0 y _)
    have hElimNatAbsLe : ∀ o : UpperIndex r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, hNatAbsLe m]
    have s : ∑ i : PreservesUpper g r M × PreservesUpper g r M, gradingPoly (coordinateRatio (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (gradingPoly (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (height_mul_le6 h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [height_zpow2 h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (height_nonneg28 h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (hElimNatAbsLe _) (hElimNatAbsLe _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← ht_eq h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [ht_eq h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) hAPos8.le)
      (le_mul_of_one_le_left hPowNonneg15 (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem height_combination_inequality {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (hAPos8 : 0 < A) (TraceOrthogonalAndProjectionBounds : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 hAPos8.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem maximal_theta_place_assembly_proof (E : Ext) (h0 : GlobalSections2) : Special2.MaximalThetaPlaceAssembly := by
  intro lw wt hWtAux _ hAux _ _ _ hBound _ rc g
  refine frobenius_data_mono (eventually_divisible_and (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, hRelation3, -⟩ := l.2.1 g (.inl rfl)
  replace hAux := hAux g r M _ _ hRelation3
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have hIndicator := (((pairConsistencyIndicator.const 3).mul ((pairConsistencyIndicator.const q).pow 2)).mul pairConsistencyIndicator.id2).add pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero
  have hIndicatorCard := (((pairConsistencyIndicator.const (Fintype.card (UpperIndex r → LayeredIndex g M))).mul (((pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.mul hIndicator).add pairConsistencyIndicator.one2).pow (Fintype.card (weights5 r)))).mul
    (hIndicator.mul ((hIndicator.mul hIndicator).mul (pairConsistencyIndicator.one2.add ((pairConsistencyIndicator.const q).mul (pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.mul hIndicator)))))).add pairConsistencyIndicator.one2
  have hIndicatorPow := (((pairConsistencyIndicator.const 3).mul pairConsistencyIndicator.id2).mul hIndicatorCard).pow cc
  obtain ⟨c, hc⟩ := ((hIndicatorPow.add (hIndicatorCard.mul hIndicatorPow)).add (pairConsistencyIndicator.const M)).add ((pairConsistencyIndicator.const 3).mul hIndicator)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, hnUpper⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc hnUpper
  have hFNonneg : 0 ≤ F := (Nat.cast_nonneg n).trans hnUpper
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Fintype.card (UpperIndex r → LayeredIndex g M) * (2 * F + 1) ^ Fintype.card (weights5 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [hZDef] at hc
  have TraceOrthogonalAndProjectionBounds : 1 ≤ Z := hZDef ▸ le_add_of_nonneg_left (by positivity)
  have hTwoLe : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ hTwoLe
  have hPowNonneg15 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc hPowNonneg15
  have hZWNonneg : 0 ≤ Z * W := by positivity
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have hyPos := ht_nonneg y
  have key : ∀ Q : ValuationSubring ℂ → Prop, LaurentPoly k (fun O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧
      (maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : weights5 r → ℤ) O, (∀ m, |a m| ≤ n) → HasValuationExponentVector M T' k c a O → Q O → modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a}) ≤ specialHull 𝔲 T' →
        ∀ T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) T, ∀ T₁' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) T',
        ∀ (K : ComplexSubfield) [NumberField K] z z', specializationData4 M T₁ K z → specializationData4 M T₁' K z' → LaurentPoly K (fun O => isInertConjugate (coordinateRatio (co M T₁))
          (coordinateRatio (co M T₁')) O ∧ maximalThetaAtPlace M T₁' O ∧ ¬ DiagonalTorsion M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      LaurentPoly k (fun O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ maximalThetaAtPlace M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q hWidthBound H
    refine valuation_bound_of_nonempty_case (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := conjugate_ratio_height_le h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have hValuation := valuation_bound_finite_union (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => laurent_poly_mono ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (height_eq_logHeight_div_degree h0 k (y' i) ▸ height_le_total h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have hBoundedCoeffs := valuation_bound_finite_union (Q := fun O => ∃ c, ∃ a : weights5 r → ℤ, (∀ m, |a m| ≤ n) ∧ isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ HasValuationExponentVector M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : weights5 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ HasValuationExponentVector M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => valuation_bound_of_nonempty_case (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine laurent_poly_mono (place_bound_of_translate_heights E h0 wt (by linarith) hPowNonneg15 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨hScaledLe, hTagCapacity, first_index_card_le_two_pow_T, -, π, hPi, hNeZero48, hEvalNe30⟩ := b
        obtain ⟨_, s, rfl⟩ := (mem_central_lie_iff E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (MixedShimura2.partner T').smul_mem (t * 2) (hWtAux g M l r T' k y' O π p.1 _ p.2 hT' hScaledLe hTagCapacity hPi hNeZero48
          (((polarizationMatrix_isSymm p.2).map _).smul _) first_index_card_le_two_pow_T fun o => ⟨pattern_half_symmMatrix_eq p.2 o, hEvalNe30 o⟩)
        rw [smul_to_submodule _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1, smul_smul] at this
        exact le_sup_left (b := modular_uniform_below_budget g 𝔲) (by simpa [rationalMatrixOfIntCoordinates] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine laurent_poly_mono (valuation_bound_add_level wt M0 (laurent_poly_add_of_imp_or wt hWidthBound (laurent_poly_add_of_imp_or wt (laurent_poly_mono hValuation (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (ht_nonneg y') (Nat.cast_nonneg n)))) hBoundedCoeffs fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (height_combination_inequality hyPos (by linarith) TraceOrthogonalAndProjectionBounds q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, hmv, hQ⟩, hRest⟩
      refine or_iff_not_imp_left.2 fun hNotFirst => or_iff_not_imp_left.2 fun hNotSecond => ?_
      obtain ⟨π, hPiInt, hPiNe9, hPiSpec⟩ := exists_uniformizer_of_valuation_lt_one k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => hPiNe9 (Subtype.ext x)
      have hMaxVal : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (hAux.off T' hT'.1).2 o
          have : Nonempty (LayeredIndex g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using hMaxVal
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => hPiSpec (y' (coordinateRatioIndex s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => hNotSecond ⟨_, ne none (some m), π, hPiInt, ?_⟩,
        le_of_not_gt fun x => hNotSecond ⟨_, ne (some m) none, π, hPiInt, ?_⟩⟩, mv, ⟨hRest, hmv, hs, fun z => hNotFirst ⟨mv, ⟨hmv,
          not_torsion_of_valuation_pattern hs v0 ha' (zero_mem _) fun m => by simp [pairIndicatorQuadraticValue, z]⟩, hQ⟩, π, hPiInt, hPiNe9, ha'⟩, hQ⟩
      · rw [hT'.2.2, coordinateRatio, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) hPiInt.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) hPiInt.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← hZDef]
      push_cast
      calc _ ≤ Fintype.card (UpperIndex r → LayeredIndex g M) * (2 * F + 1) ^ Fintype.card (weights5 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => laurent_poly_mono (key (fun _ => True) (laurent_poly_mono (r1.resolve_right fun x => nb
      (bound_mono2 x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun hNotRight => key _ (r2.resolve_right fun x => hNotRight
      (subspace_point_bound_mono x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (symmetric_subspace_sup hu (isSymmetric_span_symmMatrix a)) p p').1.resolve_right fun x => nb (bound_mono2
      (correspondence_of_translates E hBound hu (isSymmetric_span_symmMatrix a) (span_symmMatrix_bounded_gens ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : rationalMatrixOfIntCoordinates a ∈ 𝔲 := by_contra fun hNotMem => hNotRight ⟨_, (((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (isSymmetric_span_symmMatrix a)).2.1,
    fun X x => ⟨x.1, mem_complexification_of_le le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := exists_complex_structure_add_central_block E hT'.1 (S := cast2 ℂ (rationalMatrixOfIntCoordinates a)) (((polarizationMatrix_isSymm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (mem_complexification_central_lie_iff E).1 (sub ⟨x, (mem_complexification_central_lie_iff E).2 ⟨_, rat_cast_mem_base_change (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, lie_block_eq_iff2 _ _ _ _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1] at e'
      exact hNotMem (mem_of_cast_mem_span (e'.2.2.2 ▸ s)),
    assemble_auxiliary_height_bound ((nilpotent_family_of_symmetric E (isSymmetric_span_symmMatrix a)).2 _ (generator_bound_mono (span_symmMatrix_bounded_gens ha) (Nat.le_add_right _ _)))⟩
  have hSpanLe := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, first_index_card_le_two_pow_T, -, π, -, hNeZero48, hEvalNe30⟩ := b
  have no := hQ.resolve_right (not_torsion_of_valuation_pattern first_index_card_le_two_pow_T ((map_ne_zero _).2 fun x => hNeZero48 (Subtype.ext x)) hEvalNe30 (𝔲.smul_mem _ hk) (pattern_half_symmMatrix_eq a))
  exact laurent_poly_mono ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => hNotRight (smallSubSpecial_of_translate E hu hSpanLe (span_symmMatrix_bounded_gens ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (mem_orbit_of_translates E (fun γ h => ((hAux.mem γ).1 h).1) hT'.1
      ⟨w.1, mem_complexification_of_le (lie_span_mono E hSpanLe) w.2⟩ ⟨w'.1, mem_complexification_of_le (lie_span_mono E hSpanLe) w'.2⟩ o)⟩) le_rfl
end MixedShimura2.PointedDifferentialAlgebra
