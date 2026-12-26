/- Reading edition
Combines local uniformization, gradient models, energy valuation bounds and block Lie
product facts to derive the dimension ultraproduct statement and a related consequence.
-/

import P.SpecialSubvarieties.B.BlockDiagonalSiegelEmbedding

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U.DimensionUltraproduct
open Siegel2 Matrix GrowthBounds.U.BlockDiagonalCompat Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

theorem up (hLocalUnif3 : LocalUniformization) (hGradient2 : TangentSymplecticCorrespondence) (hEnergy5 : SubvarietyBasicProperties) (hBlockLie3 : BlockLieProducts) : DimensionUltraproduct := by
  intro g j 𝔩 τ₀ p hn hp
  have hs : ∀ i, p i ∈ siegelProof g := fun i => (hp i).1
  have n₁ : ∀ i, TorsionMatrixCompatibility 𝔩 (p i) := fun i => ((hEnergy5 g 𝔩 τ₀ hn).2.1 _ (hp i)).1
  have ad : ∀ i, IsAdmissibleExtension (partner (p i)) (p i) := fun i => ((hLocalUnif3 g).2.2.2.2 _ (hs i)).1
  have nm : ∀ i, ∀ A ∈ partner (p i), ∀ B ∈ 𝔩, A * B - B * A ∈ 𝔩 := fun i A hA => (𝔩.mem_normalizer_iff A).1
    (((hLocalUnif3 g).2.2.2.2 _ (hs i)).2 _ (((hLocalUnif3 g).2.2.1 𝔩 _).2 (n₁ i).2.2) hA)
  let 𝔥 : Lie (j * g) :=
    { carrier := φ ℚ '' {A | (∀ i, A i ∈ partner (p i)) ∧ ∀ i k, A i - A k ∈ 𝔩}
      add_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        exact ⟨A + B, ⟨fun i => add_mem (a.1 i) (b.1 i), fun i k => by
          rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem (a.2 i k) (b.2 i k)⟩, map_add _ _ _⟩
      zero_mem' := ⟨0, ⟨fun _ => zero_mem _, fun _ _ => by simp⟩, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨A, a, rfl⟩
        exact ⟨c • A, ⟨fun i => (partner (p i)).smul_mem c (a.1 i), fun i k => by
          rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact 𝔩.smul_mem c (a.2 i k)⟩, map_smul _ _ _⟩
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨A * B - B * A, ⟨fun i => (partner (p i)).lie_mem (a.1 i) (b.1 i), fun i k => ?_⟩, by
          rw [map_sub, map_mul, map_mul]; rfl⟩
        convert sub_mem (nm k _ (a.1 k) _ (b.2 i k)) (nm i _ (b.1 i) _ (a.2 i k)) using 1
        simp only [Pi.sub_apply, Pi.mul_apply]
        noncomm_ring }
  have key : ∀ Y : Fin j → MatrixFamily g ℝ, φ ℝ Y ∈ project2 𝔥 ↔ (∀ i, Y i ∈ project2 (partner (p i))) ∧ ∀ i k, Y i - Y k ∈ project2 𝔩 := fun Y => by
    have : ∀ l : ℝ →ₗ[ℚ] ℚ, (φ ℝ Y).map l ∈ 𝔥 ↔ (∀ i, (Y i).map l ∈ partner (p i)) ∧ ∀ i k, (Y i - Y k).map l ∈ 𝔩 := fun l => by
      rw [map_blockDiagonal _ _ (map_zero l)]
      simp only [Matrix.map_sub _ (map_sub l)]
      exact (blockMatrix_injective _).mem_set_image
    simp only [mem_reduceInteger_iff, this]
    exact ⟨fun h => ⟨fun i l => (h l).1 i, fun i k l => (h l).2 i k⟩, fun h l => ⟨fun i => h.1 i l, fun i k => h.2 i k l⟩⟩
  have le : partner (shiftedVertexProduct p) ≤ 𝔥 := sInf_le (show hcLe2 (shiftedVertexProduct p) ∈ project2 𝔥 by
    rw [block_real_part_eq hs, key]
    exact ⟨fun i => (ad i).2.2, fun i k => by simpa using sub_mem (hp i).2 (hp k).2⟩)
  let T := (project2 𝔥 ⊓ anticommutingSubmodule (shiftedVertexProduct p)).comap (φ ℝ).toLinearMap
  have h₁ : finrank ℝ ↥(project2 (partner (shiftedVertexProduct p)) ⊓ anticommutingSubmodule (shiftedVertexProduct p)) ≤ finrank ℝ T := by
    refine (Submodule.finrank_mono fun X hX => ?_).trans (T.finrank_map_le (φ ℝ).toLinearMap)
    obtain ⟨Y, rfl⟩ : X ∈ LinearMap.range (φ ℝ).toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨A, -, rfl⟩, rfl⟩; exact ⟨_, (block_cast_real A).symm⟩) (reduceInteger_mono le hX.1)
    exact ⟨Y, ⟨reduceInteger_mono le hX.1, hX.2⟩, rfl⟩
  have inf : ∀ i Y, Y ∈ project2 𝔩 → Y ∈ project2 (partner (p i)) → Y ∈ project2 (𝔩 ⊓ partner (p i)) := fun i Y a b =>
    (mem_reduceInteger_iff _ _).2 fun l => ⟨(mem_reduceInteger_iff _ _).1 a l, (mem_reduceInteger_iff _ _).1 b l⟩
  have h₂ : ∀ i, finrank ℝ ↥(project2 (𝔩 ⊓ partner (p i)) ⊓ anticommutingSubmodule (p i)) ≤
      2 * finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (partner (p i)) (p i)) := fun i => by
    obtain ⟨-, -, a, b⟩ := (hGradient2 g _ (hs i)).2.2.2 (𝔩 ⊓ partner (p i)) ⟨hs i, fun A hA => hn.2.1 A hA.1, fun A hA =>
      inf i _ ((n₁ i).2.2 A hA.1) (((hBlockLie3 g _).2.1 _ (ad i)).1.2.2 A hA.2)⟩
    have m : ∀ 𝔪, 𝔩 ⊓ partner (p i) ≤ 𝔪 → slice (𝔩 ⊓ partner (p i)) (p i) ≤ slice 𝔪 (p i) := fun 𝔪 h =>
      Submodule.span_mono fun s hs => ⟨hs.1, Submodule.span_mono (Set.image_mono h) hs.2⟩
    rw [b, ← a]
    exact Nat.mul_le_mul_left 2 (Submodule.finrank_mono (le_inf (m _ inf_le_left) (m _ inf_le_right)))
  have h₃ : finrank ℝ T ≤ 4 * g ^ 2 + ∑ i, finrank ℝ ↥(project2 (𝔩 ⊓ partner (p i)) ⊓ anticommutingSubmodule (p i)) := by
    rcases j with _ | j
    · exact finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
    let π : T →ₗ[ℝ] MatrixFamily g ℝ := (LinearMap.proj 0).comp T.subtype
    rw [← π.finrank_range_add_finrank_ker, ← finrank_pi_fintype]
    refine Nat.add_le_add ((Submodule.finrank_le _).trans_eq (by simp [finrank_matrix]; ring))
      (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => LinearMap.codRestrict _
        ((LinearMap.proj i).comp (T.subtype.comp (LinearMap.ker π).subtype)) fun Y => ?_) fun Y Z h =>
          Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))))
    obtain ⟨a, b⟩ := (key _).1 Y.1.2.1
    have := b i 0
    rw [show Y.1.1 0 = 0 from Y.2, sub_zero] at this
    exact ⟨inf i _ this (a i), (block_mem_tangent_iff hs _).1 Y.1.2.2 i⟩
  have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₂ i
  rw [← Finset.mul_sum] at h₄
  unfold sd hFinMod
  omega
theorem upper_bound_of_constraints (hLocalUnif3 : LocalUniformization) (hGradient2 : TangentSymplecticCorrespondence) (hEnergy5 : SubvarietyBasicProperties) (hBlockLie3 : BlockLieProducts) : BlockDiagonalToUltraproduct := fun _ => up hLocalUnif3 hGradient2 hEnergy5 hBlockLie3

end GrowthBounds.U.DimensionUltraproduct
