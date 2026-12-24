/- Reading edition
Restricts symplectic matrices to coordinate subsets, computes restrictions of block form
matrices, and shows period matrices of special points lie in spans of the associated block
subalgebras.
-/

import P.MixedShimura.L.LiftedLieSubalgebrasAndExtensions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def restrictPairedIndices {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : MatrixFamily g R →ₗ[R] MatrixFamily g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem kernelPoly_eq {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : MatrixFamily g R) : restrictPairedIndices f A = (coordinateInclusionMatrix R f)ᵀ * A * coordinateInclusionMatrix R f := by
  rw [mul_incl_eq_submatrix, inclT_mul_eq_submatrix]; rfl
theorem restrict_extend3 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : MatrixFamily g₀ R) :
    restrictPairedIndices f (up f A) = A := (kernelPoly_eq _ _).trans (inclT_up_incl hf A)
theorem restrict_blockForm {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : MatrixFamily g R) (v : MixedShimura2.IsPowerProductForm g r R) (S : ReducedFourVertexData r R) :
    restrictPairedIndices (ih r f) (toSubmodule2 c a v S) = toSubmodule2 c (restrictPairedIndices f a) ((coordinateInclusionMatrix R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (e3 g₀ r x) = e3 g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [e3, ih]
  have w : ((coordinateInclusionMatrix R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← mul_incl_eq_submatrix, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, J_mul_incl]
  ext x y
  obtain ⟨x, rfl⟩ := (e3 g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (e3 g₀ r).surjective y
  change toSubmodule2 c a v S _ _ = _
  rw [e, e, toSubmodule2, toSubmodule2, blocks_reindex_apply, blocks_reindex_apply, w, inclT_mul_eq_submatrix]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem restrict_extend_disjoint {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : MatrixFamily g₁ R) (v : MixedShimura2.IsPowerProductForm g₁ r R) (S : ReducedFourVertexData r R) : restrictPairedIndices (ih r f) (up (ih r h) (toSubmodule2 c a v S)) = toSubmodule2 c 0 0 S := by
  rw [up_ih_parabolicElement, restrict_blockForm, kernelPoly_eq, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inclT_mul_incl_disjoint d]
  simp
theorem restrict_toC (f : Fin g₀ → Fin g) (A : MatrixFamily g ℚ) : restrictPairedIndices f (MixedShimura2.toC A) = MixedShimura2.toC (restrictPairedIndices f A) := rfl
theorem blockForm_map_linear (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : MatrixFamily g ℂ) (v : MixedShimura2.IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ) :
    (toSubmodule2 c a v S).map l = toSubmodule2 (l c) (a.map l) (v.map l) (S.map l) := map_to_submodule c a v S l.toAddMonoidHom
theorem to_complex_lie_block (c : ℚ) (a : MatrixFamily g ℚ) (v : MixedShimura2.IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) :
    MixedShimura2.toC (toSubmodule2 c a v S) = toSubmodule2 (c : ℂ) (cast2 ℂ a) (cast2 ℂ v) (cast2 ℂ S) := map_to_submodule c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem is_symm_of_mem_scalar_extension {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : depth4 𝔲) {S : ReducedFourVertexData r K} (x : S ∈ baseChangeSubmodule K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem scalar_extension_mono {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : baseChangeSubmodule K U ≤ baseChangeSubmodule K V :=
  Submodule.span_mono (Set.image_mono h)
theorem cast_add_ne_nat_add (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem castAdd_comp_ne_ih {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using cast_add_ne_nat_add _ _

section
variable (E : Ext)
include E
theorem mem_central_lie_iff {𝔲 : Sub r} {A : MatrixFamily (g + r) ℚ} : A ∈ modular_uniform_below_budget g 𝔲 ↔ ∃ S ∈ 𝔲, A = toSubmodule2 0 0 0 S := (E.zero_add_shift_eq_mixed_add_zero.1 g r).2.2.1 𝔲 A
theorem mem_complexification_central_lie_iff {𝔲 : Sub r} {Y : MatrixFamily (g + r) ℂ} : Y ∈ MixedShimura2.degreeBlock (modular_uniform_below_budget g 𝔲) ↔ ∃ S ∈ baseChangeSubmodule ℂ 𝔲, Y = toSubmodule2 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => mem_complexification_iff_forall_map.2 fun l => (mem_central_lie_iff E).2 ⟨_, mem_base_change_iff_forall_linear_map.1 x l, by rw [e, blockForm_map_linear]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (mem_central_lie_iff E).1 a
    exact ⟨_, rat_cast_mem_base_change s, by rw [to_complex_lie_block]; simp⟩
  | zero => exact ⟨0, zero_mem _, (lie_block_zero4 E.zero_add_shift_eq_mixed_add_zero.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [to_submodule_add_to_submodule _ _ _ _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [smul_to_submodule _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1]⟩
theorem shift {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) : T + idempotent_combination_mul g S ∈ siegelBlockMatrices g r ∧
    tau2 (T + idempotent_combination_mul g S) = tau2 T ∧ lowerUnit (T + idempotent_combination_mul g S) = lowerUnit T ∧ hSignSq (T + idempotent_combination_mul g S) = hSignSq T + S ∧
    inducedMap (T + idempotent_combination_mul g S) = inducedMap T + toSubmodule2 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, base_ad_cube_mul_vec, hPullData, -⟩ := E.zero_add_shift_eq_mixed_add_zero
  obtain ⟨-, a, -, b⟩ := (base_ad_cube_mul_vec g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(hPullData g r _ c).2.2.1, (hPullData g r T hT).2.2.1, to_submodule_add_to_submodule _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem exists_complex_structure_add_central_block {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) :
    ∃ X ∈ siegelBlockMatrices g r, inducedMap X = inducedMap T + toSubmodule2 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem exists_complex_structure_lie_block {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : ∃ v S, S.IsSymm ∧ inducedMap T = toSubmodule2 I (local_rules (hcLe2 (tau2 T))) v S ∧
    inducedMap T - I • MixedShimura2.toC (lowerRightBlock2 g r) = toSubmodule2 0 (local_rules (hcLe2 (tau2 T))) v S := by
  obtain ⟨m1, -, base_ad_cube_mul_vec, hPullData, -⟩ := E.zero_add_shift_eq_mixed_add_zero
  refine ⟨_, _, ?_, (hPullData g r T hT).2.2.1, ?_⟩
  · exact (((base_ad_cube_mul_vec g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(hPullData g r T hT).2.2.1, lowerRightBlock2, to_complex_lie_block, smul_to_submodule _ _ _ _ _ m1, to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {L : Sub r} (t : IsSplitGadget 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : MatrixFamily (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 c a v S := ((E.zero_add_shift_eq_mixed_add_zero.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem mem_mk_false_iff {A : MatrixFamily (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem period_sub_mem_span {T : CoordinateFamily (g + r)} (h : MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) T) :
    inducedMap T - I • MixedShimura2.toC (lowerRightBlock2 g r) ∈ MixedShimura2.degreeBlock (mk false 𝔨 B L) := mem_complexification_iff_forall_map.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := exists_complex_structure_lie_block E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (mem_complexification_iff_forall_map.1 h.2.2 l)
  rw [a, blockForm_map_linear, lie_block_eq_iff2 _ _ _ _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1] at e
  rw [b, blockForm_map_linear, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (mem_mk_false_iff E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem disjoint_property_liftLie {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    IsComplementaryLieSubalgebra f (liftLie (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, hNMem, rfl⟩ := (mem_liftLie_iff (ih_injective hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (mem_mk_false_iff E t).1 hNMem
  have k : IsSymplecticLieWithLowScalar 0 (toSubmodule2 0 a v S) := by simpa using eigenCondition_parabolicElement 0 a v S E.zero_add_shift_eq_mixed_add_zero.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.zero_add_shift_eq_mixed_add_zero.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) Special2.G.infinitesimal_symplectic_zero
  rw [lie_block_one_eq_projection_sub, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨eigenCondition_up_ih hh k, (mem_liftLie_iff (ih_injective hh)).2 ⟨_, (mem_mk_false_iff E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, inclT_mul_incl_disjoint (castAdd_comp_ne_ih d)],
    by simp [up, Matrix.mul_assoc, inclT_mul_incl_disjoint fun x y => (castAdd_comp_ne_ih d y x).symm]⟩
  rw [firstProjector_mul_up (controlAssignment_ih hh), up_mul_secondProjector (controlAssignment_ih hh), ← up_add, add_comm (lowProjection g r ℚ * _)]
  simpa [scaledBoxBudget] using congrArg (up (ih r h)) b
theorem restrict_mem_span_of_disjoint {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : MatrixFamily (G + r) ℂ} (y : n ∈ MixedShimura2.degreeBlock (liftLie (ih r h) (mk false 𝔨 B L))) : restrictPairedIndices (ih r f) n ∈ MixedShimura2.degreeBlock (modular_uniform_below_budget g₀ L) :=
  map_mem_of_complexSpan2 (restrictPairedIndices (ih r f)) (MixedShimura2.degreeBlock (modular_uniform_below_budget g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (mem_liftLie_iff (ih_injective hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (mem_mk_false_iff E t).1 y
    rw [restrict_toC, restrict_extend_disjoint d]
    exact toC_mem_complexSpan2 ((mem_central_lie_iff E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem finite_index_of_mk {N : ℕ} (t : isBoundedSplitData N 𝔨 B L) : SpannedByBounded (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (mem_mk_false_iff E t.1).1 x0
  let φ : (MatrixFamily g ℚ × MixedShimura2.IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ) →ₗ[ℚ] MatrixFamily (g + r) ℚ := ⟨⟨fun p => toSubmodule2 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [to_submodule_add_to_submodule _ _ _ _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1]⟩, fun c p => by simp [smul_to_submodule _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1]⟩
  have key : ∀ (a : MatrixFamily g ℤ) (v : MixedShimura2.IsPowerProductForm g r ℤ) (S : ReducedFourVertexData r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : MatrixFamily (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        toSubmodule2 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha hV hS => by
    refine ⟨reindex (e3 g r) (e3 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (e3 g r).surjective x
      obtain ⟨y, rfl⟩ := (e3 g r).surjective y
      simp only [toSubmodule2, blocks_reindex_apply, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, hV, hS]
  have e : toSubmodule2 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (map_mem_of_mem_span2 (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (map_mem_of_mem_span2 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (map_mem_of_mem_span2 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mem_mk_false_iff E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mem_mk_false_iff E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mem_mk_false_iff E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end MixedShimura2.PointedDifferentialAlgebra
