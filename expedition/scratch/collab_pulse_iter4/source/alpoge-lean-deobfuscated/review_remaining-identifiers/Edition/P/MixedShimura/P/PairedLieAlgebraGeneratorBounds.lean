/- Reading edition
Constructs a paired Lie algebra with prescribed block membership and derives its size
bound from bounded integral generators after conjugation.
-/

import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.MixedShimura.B.BlockLieActionsAndProductLoci
import P.MixedShimura.E.ExponentialAlgebraicSetAndCountability

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.BlockLieProducts
open Matrix Complex Siegel2 MixedShimura2.LT.BlockSum
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem exists_paired_lie_with_membership (h4 : ComplexStructureEquivariance) (𝔮 𝔟 ambientLie : Lie (g + r)) (hP : ∀ A ∈ 𝔮, IsParabolicInfinitesimal A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : ambientLie ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ ambientLie, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = left_auxiliary_condition_proof A A') ∧
      ∀ X, IsAdmissibleExtension 𝔥 X ↔ ∃ T T', X = reindexedBlockDiagonal T T' ∧ IsAdmissibleExtension 𝔮 T ∧ IsAdmissibleExtension ambientLie T' ∧ T' ∈ lieLocus 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ ambientLie, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = left_auxiliary_condition_proof A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, blockSum_zero_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, hKSqNeg, rfl⟩ ⟨B, b1, B', b2, hDiffMem10, hBMulVec, rfl⟩
        exact ⟨_, add_mem a1 b1, _, add_mem a2 b2, add_sub_add_comm A' B' A B ▸ add_mem a3 hDiffMem10,
          fun j => by rw [add_mulVec, add_mulVec, hKSqNeg, hBMulVec], blockSum_add_blockSum ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, hKSqNeg, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, ambientLie.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, hKSqNeg], smul_blockSum ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, hKSqNeg, rfl⟩ ⟨B, b1, B', b2, hDiffMem10, hBMulVec, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 b1, _, ambientLie.lie_mem a2 b2, ?_,
          fun j => (z _ (hq a2) _ (hq b2) j).trans (z _ a1 _ b1 j).symm, by
            rw [Ring.lie_def, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ hDiffMem10) ((𝔟.mem_normalizer_iff _).1 (hn (hq b2)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, hKSqNeg⟩ : ∃ Y ∈ degreeBlock 𝔮, ∃ Y' ∈ degreeBlock ambientLie, Y' - Y ∈ degreeBlock 𝔟 ∧ inducedMap X = left_auxiliary_condition_proof Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ degreeBlock 𝔮, ∃ Y' ∈ degreeBlock ambientLie, Y' - Y ∈ degreeBlock 𝔟 ∧ M = left_auxiliary_condition_proof Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, blockSum_zero_zero.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, toC_blockSum A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, b1, B', b2, hDiffMem10, rfl⟩
        exact ⟨_, add_mem a1 b1, _, add_mem a2 b2, add_sub_add_comm A' B' A B ▸ add_mem a3 hDiffMem10, blockSum_add_blockSum ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (degreeBlock 𝔮).smul_mem c a1, _, (degreeBlock ambientLie).smul_mem c a2, smul_sub c A' A ▸ (degreeBlock 𝔟).smul_mem c a3, smul_blockSum ..⟩
    obtain ⟨T, T', rfl⟩ := matrixBlock h4 h.1 hKSqNeg
    obtain ⟨rfl, rfl⟩ := blockSum_injective ((complexStructure_siegelBlockSum h4 T T' h.1).symm.trans hKSqNeg)
    obtain ⟨b1, b2⟩ := (siegelBlockSum_mem_mixed_iff T T').1 h.1
    exact ⟨T, T', rfl, ⟨b1, hP, a1⟩, ⟨b2, fun A hA => hP A (hq hA), a2⟩, b2, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (siegelBlockSum_mem_mixed_iff T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, mem_rationalSpan_iff_forall_functional.2 fun f => ⟨_, mem_rationalSpan_iff_forall_functional.1 a1.2.2 f, _, mem_rationalSpan_iff_forall_functional.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (inducedMap T') (inducedMap T) ▸ mem_rationalSpan_iff_forall_functional.1 a3.2 f, fun j => ?_, by
        rw [complexStructure_siegelBlockSum h4 T T' hm, symplecticBlockSum_map _ f.map_zero]⟩⟩
    · rintro _ ⟨A, b1, A', b2, -, hBMulVec, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A b1
      exact ⟨blockSum_form_condition_iff.2 ⟨c1, (hP A' (hq b2)).1⟩, c, (blockSum_low_action_iff c).2 ⟨c2, fun j => (hBMulVec j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ siegelBlockMatrices g r, (inducedMap T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (mulVec_low_eq_smul_iff _ _ j).2 fun y => by
          rw [Matrix.map_apply, (mulVec_low_eq_smul_iff _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem mem_of_span_and_functional_zero {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def HasBoundedIntegralConjugate (γ : SubFamily G) (N : ℕ) (A : MatrixFamily G ℚ) : Prop :=
  ∃ B : MatrixFamily G ℤ, (∀ i j, |B i j| ≤ N) ∧ intToRat B = intToRat γ.1 * A * intToRat γ⁻¹.1
theorem cast_inv_mul_cast (γ : SubFamily G) : intToRat γ⁻¹.1 * intToRat γ.1 = 1 := by
  rw [← MixedShimura2.rat_matrix_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_mul_cast_inv (γ : SubFamily G) : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := by
  rw [← MixedShimura2.rat_matrix_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mem_span_bounded_conjugates {γ : SubFamily G} {𝔩 liePrime : Lie G} {N : ℕ} (c : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) (h : SpannedByBounded liePrime.toSubmodule N) (A : MatrixFamily G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | HasBoundedIntegralConjugate γ N A} := by
  have e : ∀ X, intToRat γ.1 * (intToRat γ⁻¹.1 * X * intToRat γ.1) * intToRat γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, cast_mul_cast_inv, mul_one, ← mul_assoc, cast_mul_cast_inv, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ liePrime.toSubmodule | ∃ B : MatrixFamily G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      intToRat γ⁻¹.1 * X * intToRat γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | HasBoundedIntegralConjugate γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, b1, b2⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← MixedShimura2.rat_matrix_inv, e]; exact x), B, b1, b2.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← MixedShimura2.rat_matrix_inv, mul_assoc, mul_assoc, cast_inv_mul_cast, mul_one, ← mul_assoc, cast_inv_mul_cast, one_mul] at this

theorem paired_lie_size_le (l : auxiliaryForms) {𝔮 𝔟 ambientLie : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ)
    (hP : ∀ A ∈ 𝔮, IsParabolicInfinitesimal A) (hb : 𝔟 ≤ 𝔮) (hq : ambientLie ≤ 𝔮)
    (hMemIff17 : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ ambientLie, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = left_auxiliary_condition_proof A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (hSpan27 : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | HasBoundedIntegralConjugate γ R A})
    (sq : ∀ A ∈ ambientLie, A ∈ Submodule.span ℚ {A ∈ ambientLie | HasBoundedIntegralConjugate γ R A}) : SizeAtMost2 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.orbitEquiv g r g r).2.1 γ γ hγ hγ
  have hα := ((l.hOptimalInput g r).2.2.1 γ hγ).1.2
  have hβ := ((l.hOptimalInput g r).2.2.1 _ (MixedShimura2.fixes_low_inv l hγ)).1.2
  have e2 : intToRat δ.1 = left_auxiliary_condition_proof (intToRat γ.1) (intToRat γ.1) := by rw [e1]; exact symplecticBlockSum_map _ Int.cast_zero _ _
  have e3 : intToRat δ⁻¹.1 = left_auxiliary_condition_proof (intToRat γ⁻¹.1) (intToRat γ⁻¹.1) := by
    rw [MixedShimura2.rat_matrix_inv δ, e2]; exact Matrix.inv_eq_left_inv (by rw [symplecticBlockSum_mul, cast_inv_mul_cast, blockSum_one_one])
  have gen : ∀ A A', HasBoundedIntegralConjugate γ N A → HasBoundedIntegralConjugate γ N A' → HasBoundedIntegralConjugate δ N (left_auxiliary_condition_proof A A') := by
    rintro A A' ⟨B, b1, b2⟩ ⟨B', hDiffMem10, hBMulVec⟩
    refine ⟨left_auxiliary_condition_proof B B', fun x y => ?_, by
      rw [e2, e3, symplecticBlockSum_mul, symplecticBlockSum_mul, ← b2, ← hBMulVec]; exact symplecticBlockSum_map _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (symplecticSumEquiv g r g r).surjective x
    obtain ⟨v, rfl⟩ := (symplecticSumEquiv g r g r).surjective y
    rw [symplecticBlockSum_apply_equiv]
    rcases u with u | u <;> rcases v with v | v
    exacts [b1 u v, by simp, by simp, hDiffMem10 u v]
  have up : ∀ A, HasBoundedIntegralConjugate γ R A → HasBoundedIntegralConjugate γ N A := fun A ⟨B, b1, b2⟩ => ⟨B, fun i j => (b1 i j).trans (by exact_mod_cast h1), b2⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | HasBoundedIntegralConjugate δ N X}
  let d1 : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => left_auxiliary_condition_proof A A, fun _ _ => (blockSum_add_blockSum ..).symm⟩, fun _ _ => (smul_blockSum ..).symm⟩
  let d2 : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => left_auxiliary_condition_proof A 0, fun _ _ => by rw [blockSum_add_blockSum, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, smul_blockSum, smul_zero]⟩
  have hLieComap : ∀ A ∈ ambientLie, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show left_auxiliary_condition_proof B B ∈ U from Submodule.subset_span ⟨(hMemIff17 _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have hComapAux : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → HasBoundedIntegralConjugate γ N A → A ∈ U.comap d2 := fun A a z s =>
    show left_auxiliary_condition_proof A 0 ∈ U from Submodule.subset_span ⟨(hMemIff17 _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [intToRat]⟩⟩
  have hComapD : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, HasBoundedIntegralConjugate γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => hComapAux B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (hSpan27 A a)
    obtain ⟨B₀, hBMem, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : SymplecticIndex (g + r) := .inl (Fin.natAdd g j)
    let φ : MatrixFamily (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (intToRat γ.1 * A * intToRat γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((mulVec_low_eq_smul_iff (intToRat γ.1 * A * intToRat γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine mem_of_span_and_functional_zero φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ hBMem, e, zero_smul])) ?_ (hSpan27 A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, hCMem, hBEq⟩
    refine hComapAux _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ hBMem))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ hBMem, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (hCMem _ _)) (t _ _ (hCMem _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ hBEq k k).symm, ← c2, ← hBEq]
    ext x y
    simp [intToRat]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (hMemIff17 X).1 x
  rw [show left_auxiliary_condition_proof A A' = left_auxiliary_condition_proof A' A' - left_auxiliary_condition_proof (A' - A) 0 by rw [blockSum_sub_blockSum, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (hLieComap A' a') (hComapD _ b fun j => by rw [sub_mulVec, z, sub_self])

end MixedShimura2.BlockLieProducts

namespace ZilberPink3.S
open Siegel2 MixedShimura2 Matrix MvPolynomial
open MixedShimura2.C (projectively_equivalent_symm)
open GrowthBounds (ScaleAtLeast65536 E Le)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

theorem weightedHomogeneous_rename {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem paired_lie_bounds_of_inputs (l : auxiliaryForms) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) (hgZero2 : UniformThetaBoundsAndRelations) (htSpec : BoundedLieOrbitEquations) : BoundedLieCorrespondenceEquations := by
  intro g M lv r R hFiniteType 𝔮 𝔟 ambientLie hAmbientSpec γ a sl ha hγ hs
  have hR : ScaleAtLeast65536 R := (lv.large_level.E 95).mono hFiniteType.1
  have b := blockSumEmbedding g r M _ _ (hgZero2 g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := blockSumEmbedding (g + g) (r + r) M _ _ (hgZero2 (g + g) M (lv.approximable_level_step_sub_inv.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, hHSub, hMemIff17⟩ := MixedShimura2.BlockLieProducts.exists_paired_lie_with_membership l.hMFourth 𝔮 𝔟 ambientLie ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (hMemIff17 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, hPiSpec⟩ := (b1 g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs ambientLie (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.pairSub le_rfl) (.pairSub le_rfl)
  have hDimLe : g + r + (g + r) ≤ E 10 R := GrowthBounds.up (GrowthBounds.le_E_one_of_Le hR (Le.add (.pairSub hFiniteType.2) (.pairSub hFiniteType.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, hGSpec⟩ := htSpec (g + g) M lv.approximable_level_step_sub_inv (r + r) (E 10 R) ⟨GrowthBounds.le_E_of_le 10 hFiniteType.1, by omega⟩ 𝔥 _ a₂
    (MixedShimura2.BlockLieProducts.paired_lie_size_le l hγ ha.2.1 sl.le.1 sl.le.2.2.1 hHSub (GrowthBounds.le_E 10 R) (GrowthBounds.up (GrowthBounds.le_E_one_of_Le hR (n0.add n0)))
      (MixedShimura2.BlockLieProducts.mem_span_bounded_conjugates c1 s1) (MixedShimura2.BlockLieProducts.mem_span_bounded_conjugates c2 s2))
  clear n0
  rw [GrowthBounds.E_comp] at hμ p1 p2
  have hProdSpec := fun p p' => ((l.orbitEquiv g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := reindexedBlockDiagonal p p' ∈ orbitSet (degree_closure_realization (g + g) (r + r) M) (MixedShimura2.lieLocus 𝔥 (reindexedBlockDiagonal a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hBoundedPreds, k, hScalars⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, weightedHomogeneous_rename (by rw [Sum.elim_comp_map]; exact hScalars)⟩
    rw [aeval_rename]
    exact hBoundedPreds _ x h1 fun i => h2 _
  · rw [hGSpec, Set.forall_mem_image, StepFiber, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨hProdSpec p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (hMemIff17 z).1 (a₂.mem_lie_domain_iff_admissible.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → MixedShimura2.co M p k * MixedShimura2.co M p' k' = s * (MixedShimura2.co M x k * MixedShimura2.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := hPiSpec k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (projectively_equivalent_symm ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', e3⟩ := b.sep p' hp' y a2.1 (projectively_equivalent_symm ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, e3 ▸ a2, e2 ▸ e3 ▸ a3⟩
  · rintro ⟨δ, hδ, δ', hDeltaPrime, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 hDeltaPrime).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (hProdSpec _ _ ⟨a1.1, a2.1⟩) _ (hProdSpec p p' ⟨hp, hp'⟩) (projectively_equivalent_symm ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.mem_lie_domain_iff_admissible.2 ((hMemIff17 _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end ZilberPink3.S
