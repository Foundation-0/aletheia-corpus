/- Reading edition
Shows bracket closure passes to complexified spans, restricts Lie algebras along injective
index maps, and proves vanishing of block entries, then combines these into the product
pair bound reduction.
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

theorem sup_locus_subset_of_le_normalizer (extInput : WeaklySpecialLatticeStatement) {𝔫 𝔪 : Lie (g + r)} {T : CoordinateFamily (g + r)} (a : MixedShimura2.TorsionMatrixCompatibility 𝔫 T) (b : MixedShimura2.TorsionMatrixCompatibility 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus 𝔪 T) : MixedShimura2.lieLocus (𝔫 ⊔ 𝔪) T ⊆ MixedShimura2.lieLocus 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (extInput g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((extInput g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem complexSpan_bracket_mem {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : MatrixFamily g ℂ} (y : Y ∈ MixedShimura2.degreeBlock 𝔞)
    (z : Z ∈ MixedShimura2.degreeBlock 𝔟) : Y * Z - Z * Y ∈ MixedShimura2.degreeBlock 𝔟 :=
  commutator_mem_span (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem exists_restricted_lie {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ MixedShimura2.degreeBlock 𝔠 ↔ up f x ∈ MixedShimura2.degreeBlock 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨lieOfPredicate (fun x => up f x ∈ 𝔩) (by rw [up_zero]; exact zero_mem _) (fun x y a b => by rw [up_add]; exact add_mem a b)
      (fun c x a => by rw [up_smul]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [up_sub, ← up_mul_up2 hf, ← up_mul_up2 hf]; exact commutator_mem a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [mem_complexification_iff_forall_map, hc, map_up3]⟩
theorem nilpotent_entries_vanish {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : IsComplementaryLieSubalgebra f 𝔫) {n : MatrixFamily (g + r) ℂ} (h : n ∈ MixedShimura2.degreeBlock 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [inclT_mul_eq_submatrix] at b
    rw [mul_incl_eq_submatrix] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem up_entries_vanish_of_disjoint {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : MatrixFamily g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (coordinateInclusionMatrix R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, inclT_mul_incl_disjoint d]
  have b : up f A * coordinateInclusionMatrix R h = 0 := by simp [up, Matrix.mul_assoc, inclT_mul_incl_disjoint fun x y => (d y x).symm]
  rw [inclT_mul_eq_submatrix] at a
  rw [mul_incl_eq_submatrix] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem up_one_mul_mul_up_one_eq_zero {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : MatrixFamily g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (coordinateInclusionMatrix R f)ᵀ * (X * coordinateInclusionMatrix R h) = 0 := by rw [mul_incl_eq_submatrix, inclT_mul_eq_submatrix]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (coordinateInclusionMatrix R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem commute_projection_of_difference_mem (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : IsComplementaryLieSubalgebra (Fin.castAdd g₁) 𝔫) {W : CoordinateFamily ((g₀ + g₁) + r)}
    (hWMem9 : W ∈ siegelBlockMatrices (g₀ + g₁) r) {A : MatrixFamily (g₀ + r) ℂ} (n : inducedMap W - up (ih r (Fin.castAdd g₁)) A ∈ MixedShimura2.degreeBlock 𝔫) :
    hcLe2 (tau2 W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * hcLe2 (tau2 W) := by
  obtain ⟨v, S, -, e, -⟩ := exists_complex_structure_lie_block E hWMem9
  have pu : ∀ x y, inducedMap W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      hcLe2 (tau2 W) x y := fun x y => congrFun (congrFun
    ((congrArg castBlock e).trans ((E.zero_add_shift_eq_mixed_add_zero.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := up_entries_vanish_of_disjoint (castAdd_comp_ne_ih (r := r) fun (x : Fin g₁) (y : Fin g₀) => (cast_add_ne_nat_add y x).symm) A
  have z : ∀ x y, hcLe2 (tau2 W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      hcLe2 (tau2 W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := nilpotent_entries_vanish nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have hFst := up_one_mul_mul_up_one_eq_zero fun x y => (z x y).1
  have y2 := up_one_mul_mul_up_one_eq_zero fun x y => (z y x).2
  have o := eq_sub_of_add_eq (up_castAdd_add_up_natAdd (R := ℝ) g₀ g₁)
  rw [o] at hFst y2
  linear_combination (norm := noncomm_ring) hFst - y2

theorem product_pair_bound_reduction_holds : ProductPairBoundReduction := by
  intro E extInput hCore _ hD g₀ g₁ r T₀ evalSet T₁ T₁' N Y 𝔨 B hB B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := ih_injective (r := r) hf
  have hEProp := E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1
  have hCorePair := ((hCore g₀ r g₀ r).1 evalSet T₀).1.1 ad.1
  have nil := disjoint_property_liftLie E t.1 hh cast_add_ne_nat_add
  have base : ∀ X₀ ∈ siegelBlockMatrices g₀ r, ∀ X₁ ∈ siegelBlockMatrices g₁ r, inducedMap (diagonalPullProduct X₀ X₁) - up (ih r (Fin.castAdd g₁)) (inducedMap X₀) =
      up (ih r (Fin.natAdd g₀)) (inducedMap X₁ - I • MixedShimura2.toC (lowerRightBlock2 g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, up_sub, up_smul, ← toC_up, lowerRightBlock2, lowerRightBlock2, up_ih_parabolicElement, up_zero, Matrix.mul_zero]
    abel
  have hFromBase := (mem_complexSpan_liftLie_iff (ih_injective hh)).2 ⟨_, period_sub_mem_span E t.1 a, base _ hCorePair.2 _ a.1⟩
  have na' := (mem_complexSpan_liftLie_iff (ih_injective hh)).2 ⟨_, period_sub_mem_span E t'.1 a', base _ hCorePair.1 _ a'.1⟩
  have hMemA := ((hD g₀ g₁ r).1 _ hCorePair.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ hCorePair.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : CoordinateFamily (G + r)}, X ∈ siegelBlockMatrices G r → X' ∈ siegelBlockMatrices G r →
      reindexedBlockDiagonal X X' ∈ siegelBlockMatrices _ _ ∧ inducedMap (reindexedBlockDiagonal X X') = left_auxiliary_condition_proof (inducedMap X) (inducedMap X') := fun x y =>
    ⟨((hCore _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((hCore _ r _ r).1 _ _).2.2 (((hCore _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, hzProp⟩ := exists_paired_lie_extension hf nil (disjoint_property_liftLie E t'.1 hh cast_add_ne_nat_add) ad.2.1 (budget_mono2 sz (Nat.le_add_left N₀ N))
    (generator_bound_mono (bounded_gens_liftLie (ih_injective hh) (finite_index_of_mk E t)) (Nat.le_add_right N N₀))
    (generator_bound_mono (bounded_gens_liftLie (ih_injective hh) (finite_index_of_mk E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' hMemA).1, par, (gb ma' hMemA).2 ▸ (hzProp _ _).2
    ⟨_, _, (gb hCorePair.1 hCorePair.2).2 ▸ ad.2.2, na', hFromBase⟩⟩, z, fun U ⟨mU, hU⟩ W hWMem9 hW => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (hzProp _ _).1 ((gb mU hWMem9).2 ▸ hW.2.2)
  have hFromHu := symmetric_subspace_sup hu t.1.2.1
  have hLeSup : modular_uniform_below_budget g₀ L ≤ modular_uniform_below_budget g₀ (𝔲 ⊔ L) := fun _ x =>
    ((mem_central_lie_iff E).1 x).elim fun S s => (mem_central_lie_iff E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, hDiffMem⟩ : ∃ X' ∈ siegelBlockMatrices g₀ r, inducedMap X' = A' ∧ inducedMap X' - inducedMap evalSet ∈ MixedShimura2.degreeBlock (modular_uniform_below_budget g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (mem_complexification_central_lie_iff E).1 hU
    have x : A' - inducedMap evalSet ∈ MixedShimura2.degreeBlock (modular_uniform_below_budget g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((mem_complexification_central_lie_iff E (g := g₀)).2 ⟨S, scalar_extension_mono le_sup_left s, rfl⟩)
        (mem_complexification_of_le hLeSup (restrict_mem_span_of_disjoint E t'.1 hh cast_add_ne_nat_add (sub_mem na' n')))
      have e' := congrArg (restrictPairedIndices (ih r (Fin.castAdd g₁))) e
      rw [restrict_blockForm, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, restrict_extend3 hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (mem_complexification_central_lie_iff E).1 x
    obtain ⟨X', y, w⟩ := exists_complex_structure_add_central_block E hCorePair.1 (is_symm_of_mem_scalar_extension hFromHu s')
    have : inducedMap X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, hXMem, rfl⟩ : ∃ X ∈ siegelBlockMatrices g₀ r, inducedMap X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W hWMem9 (commute_projection_of_difference_mem E nil hWMem9 n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := exists_complex_structure_lie_block E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (mem_complexification_central_lie_iff E).1 (restrict_mem_span_of_disjoint E t.1 hh cast_add_ne_nat_add n)
    obtain ⟨X, x, w⟩ := exists_complex_structure_add_central_block E x₀ (s₁.sub (is_symm_of_mem_scalar_extension t.1.2.1 s₂))
    have hMapBaseEq := congrArg (restrictPairedIndices (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, restrict_extend_disjoint cast_add_ne_nat_add] at hMapBaseEq
    rw [map_sub, restrict_extend3 hi] at e₂ hMapBaseEq
    refine ⟨X, x, w.trans ?_⟩
    have := to_submodule_sub_to_submodule (0 : ℂ) 0 0 0 (0 : MixedShimura2.IsPowerProductForm g₀ r ℂ) 0 S₁ S₂ E.zero_add_shift_eq_mixed_add_zero.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← hMapBaseEq]
    abel
  have hFibSnd := (fib X' ⟨mX', hDiffMem⟩ X hXMem ⟨(gb mX' hXMem).1, ad.2.1, (gb mX' hXMem).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, hStepLast⟩ := (hEProp g₀ r).2.2 T₀ hCorePair.2
  obtain ⟨hStepFirst, -, hStepThird, hStepFourth, -, hStepLast2⟩ := (hEProp _ r).2.2 _ hMemA
  have hLiftProp : ∀ x ∈ liftLie (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), IsParabolicInfinitesimal x := fun x y => Special2.G.block_condition_iff_decomposition.2 ⟨0, (nil x y).1⟩
  have hLiftRel : MixedShimura2.TorsionMatrixCompatibility (liftLie (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (diagonalPullProduct T₀ T₁) := ⟨hMemA, hLiftProp, fun x y => by
    have := add_mem (complexSpan_bracket_mem (bracket_mem_of_nilpotent_family hf nil p1.2.1) ((mem_complexSpan_liftLie_iff hi).2 ⟨_, p1.2.2, rfl⟩) (toC_mem_complexSpan2 y))
      (complexSpan_bracket_mem (fun _ a _ b => commutator_mem a b) hFromBase (toC_mem_complexSpan2 y))
    convert this using 1
    noncomm_ring⟩
  have hUpFixesZero : ∀ S : ReducedFourVertexData r ℚ, up (ih r (Fin.castAdd g₁)) (toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g₀ r ℚ) S) = toSubmodule2 0 0 0 S := fun S => by
    rw [up_ih_parabolicElement, up_zero, Matrix.mul_zero]
  refine sup_locus_subset_of_le_normalizer extInput hLiftRel (hStepThird _ (hStepLast2 𝔲 hu).1).1 (sup_le ((hStepFourth _ hLiftProp).1 hLiftRel) fun x y => mem_normalizer_iff3.2 ?_)
    (fun x y => ⟨y.1, mem_complexification_of_le le_sup_left (ins y).2⟩) ⟨hWMem9, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (mem_central_lie_iff E).1 y
    exact bracket_mem_of_nilpotent_family hf nil (hStepLast 𝔲 hu).2.1.2.1 _ ((mem_liftLie_iff hi).2 ⟨_, (mem_central_lie_iff E).2 ⟨S, s, rfl⟩, (hUpFixesZero S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := exists_restricted_lie hi (liftLie (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ specialHull 𝔲 (diagonalPullProduct T₀ T₁))
  have l1 : liftLie (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ specialHull 𝔲 (diagonalPullProduct T₀ T₁) := le_sup_left
  have hLeSupRight : specialHull 𝔲 (diagonalPullProduct T₀ T₁) ≤ liftLie (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have hLeSupRight2 : modular_uniform_below_budget (g₀ + g₁) 𝔲 ≤ specialHull 𝔲 (diagonalPullProduct T₀ T₁) := le_sup_right
  have le : specialHull (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (mem_complexification_of_le hLeSupRight (hStepLast2 𝔲 hu).1.2.2) (mem_complexification_of_le l1 hFromBase)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (mem_central_lie_iff E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := to_submodule_add_to_submodule (0 : ℚ) 0 0 0 (0 : MixedShimura2.IsPowerProductForm (g₀ + g₁) r ℚ) 0 S S' E.zero_add_shift_eq_mixed_add_zero.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [hUpFixesZero, ← this]
    exact add_mem (hLeSupRight (hLeSupRight2 ((mem_central_lie_iff E).2 ⟨S, s, rfl⟩))) (l1
      ((mem_liftLie_iff (ih_injective hh)).2 ⟨_, (mem_mk_false_iff E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [up_ih_parabolicElement, up_zero, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (mem_complexification_of_le le hFibSnd)) (mem_complexification_of_le l1 (sub_mem n hFromBase))
  convert this using 1
  rw [up_sub]
  abel
end MixedShimura2.PointedDifferentialAlgebra
