/- Reading edition
Studies complex spans of rational Lie subalgebras under index embeddings, padding of
matrices by identity, projector compatibilities and nilpotent families, constructing
bounded extended Lie algebras whose complex spans decompose as lifts plus nilpotent parts.
-/

import P.MixedShimura.I.IndexInclusionMatricesAndEmbeddings
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem mem_complexification_iff_forall_map {𝔩 : Lie g} {Y : MatrixFamily g ℂ} : Y ∈ MixedShimura2.degreeBlock 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := mem_base_change_iff_forall_linear_map (U := 𝔩.toSubmodule)
theorem mem_complexification_of_le {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : MatrixFamily g ℂ} (y : Y ∈ MixedShimura2.degreeBlock 𝔩) : Y ∈ MixedShimura2.degreeBlock 𝔨 := mem_complexification_iff_forall_map.2 fun l => h (mem_complexification_iff_forall_map.1 y l)
theorem toC_mem_complexSpan2 {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : MixedShimura2.toC A ∈ MixedShimura2.degreeBlock 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem map_mem_of_complexSpan2 {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : MatrixFamily g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (MixedShimura2.toC A) ∈ V) {Y : MatrixFamily g ℂ} (y : Y ∈ MixedShimura2.degreeBlock 𝔩) : φ Y ∈ V := span_induction_cast (U := 𝔩.toSubmodule) φ V h Y y
theorem map_mem_of_mem_span2 {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem toC_up (A : MatrixFamily g₀ ℚ) : MixedShimura2.toC (up f A) = up f (MixedShimura2.toC A) := map_up (Rat.castHom ℂ) A
theorem map_up3 (l : ℂ →ₗ[ℚ] ℚ) (Y : MatrixFamily g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← incl_map (Rat.castHom ℂ), ← transpose_map]
  exact (Special2.G.map_mul_rat_cast2 l _ _).trans (congrArg (· * _) (Special2.G.map_rat_cast_matrix_mul l _ _))
theorem mem_liftLie_iff (hf : Function.Injective f) {𝔩 : Lie g₀} {A : MatrixFamily g ℚ} : A ∈ liftLie f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := lieOfPredicate (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, up_zero.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (up_add a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (up_smul c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, commutator_mem x y, by rw [up_mul_up2 hf, up_mul_up2 hf, up_sub]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem mem_complexSpan_liftLie_iff (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : MatrixFamily g ℂ} :
    Y ∈ MixedShimura2.degreeBlock (liftLie f 𝔩) ↔ ∃ Y₀ ∈ MixedShimura2.degreeBlock 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => mem_complexification_iff_forall_map.2 fun l => (mem_liftLie_iff hf).2 ⟨_, mem_complexification_iff_forall_map.1 x l, by rw [e, map_up3]⟩⟩
  obtain ⟨a, x, e⟩ := map_mem_of_complexSpan2 .id ((MixedShimura2.degreeBlock 𝔩).map (upLinear ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (mem_liftLie_iff hf).1 hA
    exact ⟨_, toC_mem_complexSpan2 x, (toC_up a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem coordinate_embedding_properties : DimensionUltraproduct := fun g₀ g r f hf => ⟨ih_injective hf, fun R _ => ⟨inclT_mul_incl hf, J_mul_incl f, fun j => by
    ext a; simp [low, coordinateInclusionMatrix, ih, one_apply, Pi.single_apply]⟩, fun R _ => up_ih_parabolicElement f,
  fun _ => ⟨fun _ => mem_liftLie_iff hf, fun _ => mem_complexSpan_liftLie_iff hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem mem_sup_iff_exists_sub_mem {A : MatrixFamily g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := lieOfPredicate (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, commutator_mem x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (commutator_mem y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem mem_complexSpan_sup_iff {Y : MatrixFamily g ℂ} : Y ∈ MixedShimura2.degreeBlock (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ MixedShimura2.degreeBlock 𝔞, Y - a ∈ MixedShimura2.degreeBlock 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (mem_complexification_of_le le_sup_left x) (mem_complexification_of_le le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (map_mem_of_complexSpan2 .id (MixedShimura2.degreeBlock 𝔞 ⊔ MixedShimura2.degreeBlock 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (mem_sup_iff_exists_sub_mem h).1 hA
    exact Submodule.mem_sup.2 ⟨_, toC_mem_complexSpan2 x, _, toC_mem_complexSpan2 y, (Special2.G.cast_add6 _ _).symm.trans (by simp [MixedShimura2.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def extendByIdentity (f : Fin g₀ → Fin g) (A : MatrixFamily g₀ R) : MatrixFamily g R := up f A + (1 - up f 1)
theorem padIdentity_one : extendByIdentity f (1 : MatrixFamily g₀ R) = 1 := by simp [extendByIdentity]
theorem padIdentity_map {S : Type} [CommRing S] (φ : R →+* S) (A : MatrixFamily g₀ R) : (extendByIdentity f A).map φ = extendByIdentity f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [extendByIdentity, map_add, map_sub, map_one]
  exact congrArg₂ _ (map_up φ A) (congrArg _ ((map_up φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem padIdentity_mul_up (A B : MatrixFamily g₀ R) : extendByIdentity f A * up f B = up f (A * B) := by simp [extendByIdentity, add_mul, sub_mul, up_mul_up2 hf]
theorem up_mul_padIdentity (A B : MatrixFamily g₀ R) : up f A * extendByIdentity f B = up f (A * B) := by simp [extendByIdentity, mul_add, mul_sub, up_mul_up2 hf]
theorem padIdentity_mul (A B : MatrixFamily g₀ R) : extendByIdentity f A * extendByIdentity f B = extendByIdentity f (A * B) := by
  rw [extendByIdentity, add_mul, sub_mul, up_mul_padIdentity hf, up_mul_padIdentity hf]; simp [extendByIdentity]
theorem extend_by_identity_mem_symplectic_group {A : MatrixFamily g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : extendByIdentity f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (extendByIdentity f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [extendByIdentity, transpose_up, add_mul, sub_mul, up_mul_eq_up_mul (inclT_mul_J f)]
  rw [e, add_mul, sub_mul, up_mul_padIdentity hf, up_mul_padIdentity hf, h, extendByIdentity, mul_add, mul_sub, mul_up_of_intertwines (J_mul_incl f), mul_up_of_intertwines (J_mul_incl f)]
  simp
theorem up_secondProjector_eq : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (lowProjection g₀ r R + pp g₀ r R) = lowProjection g r R + pp g r R := by rw [projectors_sum_eq_up_one, projectors_sum_eq_up_one, up_up, ih_comp_natAdd]
  rwa [up_add, up_ih_firstProjector hf, add_right_inj] at a
variable {n : MatrixFamily (g + r) R} {A : MatrixFamily (g₀ + r) R} {c : R} (k : IsSymplecticLieWithLowScalar 0 n)
include k
theorem up_mul_of_scaled_projector (o : (coordinateInclusionMatrix R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * lowProjection g₀ r R = c • lowProjection g₀ r R) :
    up (ih r f) A * n = c • (lowProjection g r R * n) := by
  have e : up (ih r f) 1 * n = lowProjection g r R * n := by
    rw [up_extended_inclusion_one, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← up_mul_up2 (ih_injective hf), mul_assoc, e, ← mul_assoc, up_mul_firstProjector (controlAssignment_ih hf), hA, up_smul, up_ih_firstProjector hf, smul_mul_assoc]
theorem mul_up_of_scaled_projector (o : n * coordinateInclusionMatrix R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [up_extended_inclusion_one, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← up_mul_up2 (ih_injective hf), ← mul_assoc, e, mul_assoc, secondProjector_mul_up (controlAssignment_ih hf), hA, up_smul, up_secondProjector_eq hf, mul_smul_comm]
end

def IsComplementaryLieSubalgebra (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, IsSymplecticLieWithLowScalar 0 n ∧ lowProjection g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (coordinateInclusionMatrix ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * coordinateInclusionMatrix ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 nPrime : Lie (g + r)}
include hf
theorem bracket_mem_of_nilpotent_family (h : IsComplementaryLieSubalgebra f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, IsParabolicInfinitesimal A) :
    ∀ a ∈ liftLie (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (mem_liftLie_iff (ih_injective hf)).1 x
  obtain ⟨c, k⟩ := Special2.G.block_condition_iff_decomposition.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [up_mul_of_scaled_projector hf h1 h3 k.2, mul_up_of_scaled_projector hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem bounded_gens_liftLie {𝔩 : Lie g₀} {N : ℕ} (h : SpannedByBounded 𝔩.toSubmodule N) : SpannedByBounded (liftLie f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (mem_liftLie_iff hf).1 hA
  change upLinear ℚ f a ∈ _
  refine map_mem_of_mem_span2 _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(mem_liftLie_iff hf).2 ⟨_, y, rfl⟩, up f B, abs_up_le hf b, map_up (Int.castRingHom ℚ) B⟩
theorem exists_bounded_lie_extension (h : IsComplementaryLieSubalgebra f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, IsParabolicInfinitesimal A) {N : ℕ} (s : SizeAtMost2 𝔞 N) (s' : SpannedByBounded 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, IsParabolicInfinitesimal A) ∧ SizeAtMost2 𝔮 N ∧ ∀ Y, Y ∈ MixedShimura2.degreeBlock 𝔮 ↔ ∃ A ∈ MixedShimura2.degreeBlock 𝔞, Y - up (ih r f) A ∈ MixedShimura2.degreeBlock 𝔫 := by
  have b := bracket_mem_of_nilpotent_family hf h ha
  have hi := ih_injective (r := r) hf
  refine ⟨liftLie (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (mem_complexSpan_sup_iff b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (mem_complexSpan_liftLie_iff hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (mem_sup_iff_exists_sub_mem b).1 hA
    obtain ⟨a, x, rfl⟩ := (mem_liftLie_iff hi).1 x'
    obtain ⟨c, k⟩ := Special2.G.block_condition_iff_decomposition.1 (ha a x)
    exact Special2.G.block_condition_iff_decomposition.2 ⟨_, by simpa using (eigenCondition_up_ih hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨extendByIdentity (ih r f) δ.1, extend_by_identity_mem_symplectic_group hi δ.2⟩ : SubFamily (g + r))⁻¹ = ⟨extendByIdentity (ih r f) δ⁻¹.1, extend_by_identity_mem_symplectic_group hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((padIdentity_mul hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans padIdentity_one)))
    have hMapComm : ∀ A : MatrixFamily (g₀ + r) ℤ, intToRat (extendByIdentity (ih r f) A) = extendByIdentity (ih r f) (intToRat A) := padIdentity_map (Int.castRingHom ℚ)
    refine ⟨⟨extendByIdentity (ih r f) δ.1, extend_by_identity_mem_symplectic_group hi δ.2⟩, Special2.G.fixesLow_iff.2 ?_, fun A hA => ?_⟩
    · rw [← up_ih_firstProjector hf]; exact (padIdentity_mul_up hi _ _).trans (congrArg _ (Special2.G.fixesLow_iff.1 hδ))
    simp only [inv, hMapComm]
    obtain ⟨_, x', y⟩ := (mem_sup_iff_exists_sub_mem b).1 hA
    obtain ⟨a, x, rfl⟩ := (mem_liftLie_iff hi).1 x'
    rw [← add_sub_cancel (upLinear ℚ (ih r f) a) A]
    refine add_mem (map_mem_of_mem_span2 _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((mem_liftLie_iff hi).2 ⟨_, x, rfl⟩), up _ B, abs_up_le hi b, ?_⟩
      exact (map_up (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← up_mul_padIdentity hi, ← padIdentity_mul_up hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := liftLie (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : extendByIdentity (ih r f) (intToRat δ.1) * n = n := by
        rw [extendByIdentity, add_mul, sub_mul, up_mul_of_scaled_projector (A := intToRat δ.1) hf h1 h3 ((Special2.G.cast_mul_lowProjection hδ).trans (one_smul _ _).symm),
          up_mul_of_scaled_projector hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, extendByIdentity, mul_add, mul_sub, mul_up_of_scaled_projector (A := intToRat δ⁻¹.1) hf h1 h4 ((Special2.G.highProjection_mul_cast (Special2.G.fixes_low_inv hδ)).trans (one_smul _ _).symm),
        mul_up_of_scaled_projector hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (mem_complexSpan_liftLie_iff hi).1 x
    exact ⟨a', x', y⟩
end

def doubleIndexMap (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem pairIndex_injective {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (doubleIndexMap f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [doubleIndexMap, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem lift_comp_indexTag (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (doubleIndexMap f) ∘ Special2.finiteIndex (g := g₀) (r := r) b = Special2.finiteIndex b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, doubleIndexMap, Special2.finiteIndex, blockIndexEquiv, -Fin.natAdd_eq_addNat]
theorem up_blockSum {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : MatrixFamily (g₀ + r) R) :
    up (ih (r + r) (doubleIndexMap f)) (left_auxiliary_condition_proof A B) = left_auxiliary_condition_proof (up (ih r f) A) (up (ih r f) B) := by
  simp only [block_sum_eq_up_add_up, up_add, up_up, lift_comp_indexTag]
theorem eq_of_blockSum_eq {R : Type} [CommRing R] {A B A' B' : MatrixFamily (g + r) R} (e : left_auxiliary_condition_proof A B = left_auxiliary_condition_proof A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem mul_embed_eq_zero_of_halves {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : MatrixFamily G ℚ} (a : X * coordinateInclusionMatrix ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * coordinateInclusionMatrix ℚ (F ∘ Fin.natAdd g₀) = 0) : X * coordinateInclusionMatrix ℚ F = 0 := by
  rw [← incl_mul_incl, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← up_castAdd_add_up_natAdd g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem nilpotentFamily_liftLie_tag {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : IsComplementaryLieSubalgebra f 𝔫) (b : Bool) :
    IsComplementaryLieSubalgebra (r := r + r) (doubleIndexMap f) (liftLie (Special2.finiteIndex b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (mem_liftLie_iff (finite_index_injective b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : MatrixFamily (g + r) ℚ, n * coordinateInclusionMatrix ℚ (Fin.castAdd r ∘ f) = 0 →
      up (Special2.finiteIndex b) n * coordinateInclusionMatrix ℚ (Fin.castAdd (r + r) ∘ doubleIndexMap f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ doubleIndexMap f) ∘ Fin.castAdd g₀ = Special2.finiteIndex false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [doubleIndexMap, Special2.finiteIndex, blockIndexEquiv, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ doubleIndexMap f) ∘ Fin.natAdd g₀ = Special2.finiteIndex true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [doubleIndexMap, Special2.finiteIndex, blockIndexEquiv, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (Special2.finiteIndex b) n * coordinateInclusionMatrix ℚ (Special2.finiteIndex b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← incl_mul_incl, up, Matrix.mul_assoc, ← Matrix.mul_assoc (coordinateInclusionMatrix ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [inclT_mul_incl (finite_index_injective _), inclT_mul_incl_disjoint tag_false_ne_tag_true, inclT_mul_incl_disjoint fun x y => (tag_false_ne_tag_true y x).symm, Matrix.mul_assoc, e]
    exact mul_embed_eq_zero_of_halves (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨is_symplectic_lie_up h1.1, by rw [up_mul_firstProjector (controlAssignment_tag b), h1.2, zero_smul, zero_smul, up_zero]⟩, (mem_liftLie_iff (finite_index_injective b)).2 ⟨_, h2, by
    rw [firstProjector_mul_up (controlAssignment_tag b), up_mul_secondProjector (controlAssignment_tag b), up_add]⟩, ?_, key n h4⟩
  simpa [transpose_up] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem exists_paired_lie_extension {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 nPrime : Lie (g + r)} (h : IsComplementaryLieSubalgebra f 𝔫) (h' : IsComplementaryLieSubalgebra f nPrime)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, IsParabolicInfinitesimal A) {N : ℕ} (s : SizeAtMost2 𝔞 N) (t : SpannedByBounded 𝔫.toSubmodule N)
    (t' : SpannedByBounded nPrime.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, IsParabolicInfinitesimal A) ∧ SizeAtMost2 𝔮 N ∧
      ∀ Y' Y : MatrixFamily (g + r) ℂ, left_auxiliary_condition_proof Y' Y ∈ MixedShimura2.degreeBlock 𝔮 ↔ ∃ A' A : MatrixFamily (g₀ + r) ℂ, left_auxiliary_condition_proof A' A ∈ MixedShimura2.degreeBlock 𝔞 ∧
        Y' - up (ih r f) A' ∈ MixedShimura2.degreeBlock nPrime ∧ Y - up (ih r f) A ∈ MixedShimura2.degreeBlock 𝔫 := by
  have b : ∀ a ∈ liftLie (Special2.finiteIndex false) nPrime, ∀ n ∈ liftLie (Special2.finiteIndex true) 𝔫, a * n - n * a ∈ liftLie (Special2.finiteIndex true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (mem_liftLie_iff (finite_index_injective _)).1 x
    obtain ⟨n, -, rfl⟩ := (mem_liftLie_iff (finite_index_injective _)).1 y
    rw [up_mul_up_disjoint tag_false_ne_tag_true, up_mul_up_disjoint fun x y => (tag_false_ne_tag_true y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := exists_bounded_lie_extension (r := r + r) (𝔫 := liftLie (Special2.finiteIndex false) nPrime ⊔ liftLie (Special2.finiteIndex true) 𝔫) (pairIndex_injective hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (mem_sup_iff_exists_sub_mem b).1 y
    obtain ⟨a1, a2, a3, hFalseCost⟩ := nilpotentFamily_liftLie_tag h' false a x
    obtain ⟨hScaledLe, hTagCap, hFirstCard, hCostLe⟩ := nilpotentFamily_liftLie_tag h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add hScaledLe, (mem_sup_iff_exists_sub_mem b).2 ⟨_, a2, by convert hTagCap using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, hFirstCard, add_zero], by rw [Matrix.add_mul, hFalseCost, hCostLe, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (mem_sup_iff_exists_sub_mem b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (bounded_gens_liftLie (finite_index_injective _) t' x)) (Submodule.span_mono ?_ (bounded_gens_liftLie (finite_index_injective _) t y))
    · exact fun _ w => ⟨le_sup_left (b := liftLie (Special2.finiteIndex true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := liftLie (Special2.finiteIndex false) nPrime) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (mem_complexSpan_sup_iff b).2
    ⟨_, (mem_complexSpan_liftLie_iff (finite_index_injective _)).2 ⟨_, y', rfl⟩, (mem_complexSpan_liftLie_iff (finite_index_injective _)).2 ⟨_, y, by
      simp only [up_blockSum]; simp only [block_sum_eq_up_add_up, up_sub]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, hA1, y2⟩ := (mem_complexSpan_sup_iff b).1 y
  obtain ⟨n', y', rfl⟩ := (mem_complexSpan_liftLie_iff (finite_index_injective _)).1 hA1
  obtain ⟨n, y, w⟩ := (mem_complexSpan_liftLie_iff (finite_index_injective _)).1 y2
  have hi := ih_injective (r := r + r) (pairIndex_injective hf)
  have hUpEq : up (ih (r + r) (doubleIndexMap f)) A = left_auxiliary_condition_proof (Y' - n') (Y - n) := by
    simp only [block_sum_eq_up_add_up, up_sub] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (doubleIndexMap f)) (1 : MatrixFamily _ ℂ) = left_auxiliary_condition_proof (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← up_blockSum, left_auxiliary_condition_proof, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have hUpEqAlt : up (ih (r + r) (doubleIndexMap f)) A = left_auxiliary_condition_proof (up (ih r f) ((coordinateInclusionMatrix ℂ (ih r f))ᵀ * (Y' - n') * coordinateInclusionMatrix ℂ (ih r f)))
      (up (ih r f) ((coordinateInclusionMatrix ℂ (ih r f))ᵀ * (Y - n) * coordinateInclusionMatrix ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← up_mul_up2 hi, ← up_mul_up2 hi, hUpEq, o]
    simp only [block_sum_eq_up_add_up, add_mul, mul_add, up_mul_up2 (finite_index_injective _), up_mul_up_disjoint tag_false_ne_tag_true, up_mul_up_disjoint fun x y => (tag_false_ne_tag_true y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := eq_of_blockSum_eq (hUpEq.symm.trans hUpEqAlt)
  rw [← up_blockSum] at hUpEqAlt
  exact ⟨_, _, eq_of_up_eq_up hi hUpEqAlt ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end MixedShimura2.PointedDifferentialAlgebra
