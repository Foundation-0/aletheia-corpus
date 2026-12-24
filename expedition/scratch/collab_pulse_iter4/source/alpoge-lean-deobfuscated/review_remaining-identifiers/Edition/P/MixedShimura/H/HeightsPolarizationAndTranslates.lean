/- Reading edition
Relates projective heights to logarithmic Weil heights, bounds field degrees of roots,
defines polarization matrices from pair-indexed integers with their quadratic forms, and
transfers correspondences and orbit memberships along symmetric translates.
-/

import P.MixedShimura.S.SymplecticRestrictionAndBlockSubalgebras
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def gradingPoly (x : ℂ) : ℝ := projectiveHeight ![1, x]
section
variable (h0 : GlobalSections2) (k : ComplexSubfield) [NumberField k] {x y : ℂ}
include h0
theorem height_eq_logHeight_div_degree (x : k) : gradingPoly x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem height_nonneg28 (hx : x ∈ k) : 0 ≤ gradingPoly x :=
  (height_eq_logHeight_div_degree h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem height_mul_le6 (hx : x ∈ k) (hy : y ∈ k) : gradingPoly (x * y) ≤ gradingPoly x + gradingPoly y := by
  rw [height_eq_logHeight_div_degree h0 k ⟨x, hx⟩, height_eq_logHeight_div_degree h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, height_eq_logHeight_div_degree h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem height_zpow2 (hx : x ∈ k) (n : ℤ) : gradingPoly (x ^ n) = n.natAbs * gradingPoly x := by
  rw [height_eq_logHeight_div_degree h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← height_eq_logHeight_div_degree h0 k]
  exact congrArg gradingPoly (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem height_le_height_zpow (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : gradingPoly x ≤ gradingPoly (x ^ n) := by
  rw [height_zpow2 h0 k hx]
  exact le_mul_of_one_le_left (height_nonneg28 h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem ht_eq (y : κ → k) : ht y = ∑ i, gradingPoly (y i) := by simp only [ht, height_eq_logHeight_div_degree h0 k, Finset.sum_div]
theorem height_le_total (y : κ → k) (i : κ) : gradingPoly (y i) ≤ ht y :=
  ht_eq h0 y ▸ Finset.single_le_sum (f := fun i => gradingPoly (y i)) (fun j _ => height_nonneg28 h0 k (y j).2) (Finset.mem_univ i)
end

theorem exists_finset_zpow_roots_card_le {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem exists_field_containing_root (k : ComplexSubfield) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : ComplexSubfield,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := exists_finset_zpow_roots_card_le a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := paired_row_product_of_base_input k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem ex_int_mul2 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem ex_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem exists_ex_eq {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def polarizationMatrix {R : Type} [CommRing R] (f : weights5 r → R) : ReducedFourVertexData r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem polarizationMatrix_isSymm {R : Type} [CommRing R] (f : weights5 r → R) : (polarizationMatrix f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [polarizationMatrix, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem polarizationMatrix_quadForm {R : Type} [CommRing R] (f : weights5 r → R) (m : weights5 r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ polarizationMatrix f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | ij
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [polarizationMatrix]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [ij]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [polarizationMatrix, ij, ij.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def indexedQuadraticForm (S : CoordinateFamily r) (o : UpperIndex r) : ℂ := (fun j => (pairIndicator o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (pairIndicator o j : ℂ)
theorem quadraticFactor_smul (c : ℂ) (S : CoordinateFamily r) (o : UpperIndex r) : indexedQuadraticForm (c • S) o = c * indexedQuadraticForm S o := by simp [indexedQuadraticForm, smul_mulVec]
theorem quadraticFactor_none (S : CoordinateFamily r) : indexedQuadraticForm S none = 0 := by simp [indexedQuadraticForm, pairIndicator, dotProduct]
theorem quadraticFactor_polarization (f : weights5 r → ℂ) (m : weights5 r) : indexedQuadraticForm (polarizationMatrix f) (some m) = 2 * f m := by
  rw [← polarizationMatrix_quadForm]; simp only [indexedQuadraticForm, pairIndicator, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem coords_translate_eq_mul_ex (M : ℕ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) (k : PreservesUpper g r M) :
    co M (T + idempotent_combination_mul g S) k = co M T k * ex (indexedQuadraticForm S k.1 / 2) := by
  obtain ⟨m, e1, e2, hShift, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, hShift, mul_assoc, ← ex_add,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem lie_span_mono {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : modular_uniform_below_budget g 𝔲 ≤ modular_uniform_below_budget g 𝔳 := fun _ x =>
  ((mem_central_lie_iff E).1 x).elim fun S s => (mem_central_lie_iff E).2 ⟨S, h s.1, s.2⟩
theorem nilpotent_family_of_symmetric {𝔳 : Sub r} (h : depth4 𝔳) : IsComplementaryLieSubalgebra id (modular_uniform_below_budget g 𝔳) ∧ ∀ N, SpannedByBounded 𝔳 N → SpannedByBounded (modular_uniform_below_budget g 𝔳).toSubmodule N := by
  have t : IsSplitGadget (⊥ : Lie 0) (⊥ : Submodule ℚ (MixedShimura2.IsPowerProductForm 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, scaledBoxBudget, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : modular_uniform_below_budget g 𝔳 = liftLie (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [mem_central_lie_iff E, mem_liftLie_iff (ih_injective i), mem_mk_false_iff E t, up_ih_parabolicElement, up_zero]
  rw [e]
  exact ⟨disjoint_property_liftLie E t i fun _ b => b.elim0, fun N s => bounded_gens_liftLie (ih_injective i) (finite_index_of_mk E ⟨t, bot_le, bot_le, s⟩)⟩
theorem lie_sup_le_of_mem_orbit {𝔲 𝔳 : Sub r} (hu : depth4 𝔲) {T T₁ : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (le : modular_uniform_below_budget g 𝔳 ≤ specialHull 𝔲 T)
    (h : T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔳) T) : specialHull (𝔲 ⊔ 𝔳) T₁ ≤ specialHull 𝔲 T := by
  refine sup_le (((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (mem_complexification_of_le le h.2) (((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (mem_central_lie_iff E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [specialHull, to_submodule_add_to_submodule _ _ _ _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1] using add_mem ((le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 T) ((mem_central_lie_iff E).2 ⟨S, s, rfl⟩) :
      _ ∈ specialHull 𝔲 T) (le ((mem_central_lie_iff E).2 ⟨S', s', rfl⟩))
theorem exists_point_of_complexSpan_diff {𝔳 : Sub r} (h : depth4 𝔳) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {A : MatrixFamily (g + r) ℂ}
    (x : inducedMap T - A ∈ MixedShimura2.degreeBlock (modular_uniform_below_budget g 𝔳)) : ∃ X ∈ siegelBlockMatrices g r, inducedMap X = A := by
  obtain ⟨S, s, e⟩ := (mem_complexification_central_lie_iff E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := exists_complex_structure_add_central_block E hT (is_symm_of_mem_scalar_extension h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem correspondence_of_translates (hRegular18 : ProductCompatibilityStatement) {𝔲 𝔳 : Sub r} (hu : depth4 𝔲) (hWitness : depth4 𝔳) {N : ℕ} (s : SpannedByBounded 𝔳 N) {T T' T₁ T₁' : CoordinateFamily (g + r)}
    (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) (le : modular_uniform_below_budget g 𝔳 ≤ specialHull 𝔲 T') (h : T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔳) T)
    (h' : T₁' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔳) T') {Y : ℝ} (nb : smallAdmissibleCorrespondence (𝔲 ⊔ 𝔳) Y T₁ T₁') : smallAdmissibleCorrespondence 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := nilpotent_family_of_symmetric E (g := g) hWitness
  have gb : ∀ {X X' : CoordinateFamily (g + r)}, X ∈ siegelBlockMatrices g r → X' ∈ siegelBlockMatrices g r →
      reindexedBlockDiagonal X X' ∈ siegelBlockMatrices _ _ ∧ inducedMap (reindexedBlockDiagonal X X') = left_auxiliary_condition_proof (inducedMap X) (inducedMap X') := fun x y =>
    ⟨((hRegular18 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((hRegular18 _ r _ r).1 _ _).2.2 (((hRegular18 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, countable_algebraicClosure_rat⟩ := exists_paired_lie_extension Function.injective_id nil nil ad.2.1 (budget_mono2 sz (Nat.le_add_left N₀ N))
    (sp _ (generator_bound_mono s (Nat.le_add_right N N₀))) (sp _ (generator_bound_mono s (Nat.le_add_right N N₀)))
  simp only [ih_id, up_id] at countable_algebraicClosure_rat
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (countable_algebraicClosure_rat _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W hW hWSpec => ⟨hW, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (countable_algebraicClosure_rat _ _).1 ((gb mU hW).2 ▸ hWSpec.2.2)
  obtain ⟨X', x', rfl⟩ := exists_point_of_complexSpan_diff E hWitness mU n'
  obtain ⟨X, x, rfl⟩ := exists_point_of_complexSpan_diff E hWitness hW n
  have := (fib X' ⟨x', by
    convert sub_mem (mem_complexification_of_le (lie_span_mono E le_sup_left) hU) (mem_complexification_of_le (lie_span_mono E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (mem_complexification_of_le (lie_sup_le_of_mem_orbit E hu hT' le h') this) (mem_complexification_of_le le (add_mem n h'.2)) using 1
  abel
theorem smallSubSpecial_of_translate {𝔲 𝔳 : Sub r} (hu : depth4 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : SpannedByBounded 𝔳 N) {T T₁ : CoordinateFamily (g + r)}
    (hT : T ∈ siegelBlockMatrices g r) (h : T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔳) T) (i : hasSmallSubSpecial 𝔲 B T₁) : hasSmallSubSpecial 𝔲 (N + B) T := by
  obtain ⟨𝔫, hN2, sub, hSub, sz⟩ := i
  have hWitness : depth4 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := nilpotent_family_of_symmetric E (g := g) hWitness
  obtain ⟨𝔮, par, z, countable_algebraicClosure_rat⟩ := exists_bounded_lie_extension Function.injective_id nil hN2.2.1 (budget_mono2 sz (Nat.le_add_left B N))
    (sp _ (generator_bound_mono s (Nat.le_add_right N B)))
  simp only [ih_id, up_id] at countable_algebraicClosure_rat
  have hLe : modular_uniform_below_budget g 𝔳 ≤ specialHull 𝔲 T := (lie_span_mono E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, MixedShimura2.TorsionMatrixCompatibility 𝔩 X → ∀ a ∈ MixedShimura2.degreeBlock 𝔩, inducedMap X * a - a * inducedMap X ∈ MixedShimura2.degreeBlock 𝔩 := fun x a y =>
    map_mem_of_complexSpan2 (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => hSub fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (countable_algebraicClosure_rat _).1 (toC_mem_complexSpan2 x)
    refine (countable_algebraicClosure_rat _).2 ⟨_, ad hN2 a y, ?_⟩
    have b := commutator_mem_span (bracket_mem_of_nilpotent_family Function.injective_id nil hN2.2.1) a ((mem_complexSpan_liftLie_iff (ih_injective Function.injective_id)).2
      ⟨a, y, by rw [ih_id, up_id]⟩) _ h.2
    convert add_mem (ad (((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 hWitness).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (countable_algebraicClosure_rat _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := exists_point_of_complexSpan_diff E hWitness x.1 (A := inducedMap T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (mem_complexification_of_le (lie_sup_le_of_mem_orbit E hu hT hLe h) this) (mem_complexification_of_le hLe n)
  · have := (x ⟨y.1, (countable_algebraicClosure_rat _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (mem_complexification_of_le (lie_span_mono E le) h.2)
theorem mem_orbit_of_translates {𝔲 : Sub r} {Γ : Subgroup (SubFamily (g + r))} (hΓ : ∀ γ ∈ Γ, FixesLowVectors γ) {T T' T₁ T₁' : CoordinateFamily (g + r)}
    (hT' : T' ∈ siegelBlockMatrices g r) (h : T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) (h' : T₁' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T')
    (o : T₁' ∈ orbitSet Γ (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T₁)) : T' ∈ orbitSet Γ (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1 g r _ ((E.zero_add_shift_eq_mixed_add_zero.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) (act2 γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end MixedShimura2.PointedDifferentialAlgebra
