/- Reading edition
Combines frame data, polynomial perturbation bounds, Lie generator bounds, small integer
solution bounds and further explicit inputs to establish one assembled explicit-bound
statement.
-/

import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.MixedShimura.E.EffectiveReductionStepStatements
import P.Siegel.D.DerivedSubalgebraLatticeIndexBound
import P.Siegel.E.EffectiveTransferStatements
import P.MixedShimura.B.BoundedLiftsOfSpecialLieAlgebras

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Siegel2
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem explicit_bounds_assembly (F : Frame2) (overflow_le_bucket_capacity : SpecialLieStructure) (minLie : MinimalLieDomainProperties) (reductionBound4 : PointedDifferentialAlgebra.UniformSiegelReductionBound) (ms : BoundedLieEquationsStatement) (dyadicTheta : ThetaAndLieBounds.LieSizeExponentBound) (defectIdeal : DerivedSubalgebraIndexBound) (projectionBound : GrowthBounds.ExplicitProjectionEntryBound) (exists_uniform_linear_system_bound : SmallIntegerSolutionStatement) :
    SegmentOutputsStatement := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := reductionBound4 g R₀ hR hg
  have hREOne := hR.E 1
  have g2 := ZilberPink3.R.add_le_E_one hR hg hg
  have r2 := ZilberPink3.R.add_le_E_one hR hr hr
  have hRBound := ZilberPink3.R.card_symplectic_index_sq_le (hREOne.E 1) (ZilberPink3.R.add_le_E_one hREOne g2 r2)
  have hRAux := ZilberPink3.R.card_symplectic_index_sq_le hREOne g2
  have hRDeg := ZilberPink3.R.card_symplectic_index_le hREOne (ZilberPink3.R.add_le_E_one hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ hREOne g2 r2 c1
  obtain ⟨e₂, b₂, dyadicTheta⟩ := dyadicTheta _ c c0 _ hREOne g2 c1
  obtain ⟨e₃, b₃, defectIdeal⟩ := defectIdeal _ _ hREOne g2
  obtain ⟨e₄, b₄, exists_uniform_linear_system_bound⟩ := exists_uniform_linear_system_bound _ _ ((hREOne.E 1).E 1) hRBound
  obtain ⟨C, hCLe, projectionBound⟩ : ∃ C : ℕ, C ≤ GrowthBounds.E 12 (GrowthBounds.E 1 R₀) ∧ GrowthBounds.projectionEntryBound (g + g) c C := ⟨_, le_rfl, projectionBound _ c _ hREOne g2 c0 c1⟩
  simp only [GrowthBounds.E_comp] at hRBound hRAux hRDeg b₁ b₂ b₃ b₄ hCLe
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => segment_outputs_of_paired_data F overflow_le_bucket_capacity minLie (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (SymplecticIndex (g + g) × SymplecticIndex (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ hTauAux hNA hTauSpec le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (size_at_most_of_row_spans s2)⟩
  · refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 14) hR ?_)
    rw [rowSchedule, hW, hX]
    generalize Fintype.card (SymplecticIndex ((g + g) + (r + r)) × SymplecticIndex ((g + g) + (r + r))) = y₁, Fintype.card (SymplecticIndex (g + g) × SymplecticIndex (g + g)) = y₂,
      Fintype.card (SymplecticIndex (g + r)) = y₃ at hRBound hRAux hRDeg ⊢
    repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow) | (apply GrowthBounds.Le.of_nat2; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (dyadicTheta 𝔥 τ hNA).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := defectIdeal 𝔥 𝔫 τ N₀ hNA hTauSpec.1 le nz ((minLie _ 𝔫 τ).2 hTauSpec).2.1 d0
    obtain ⟨v, vb, pj⟩ := projectionBound 𝔫 τ N' hTauAux hTauSpec.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((exists_uniform_linear_system_bound ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end MixedShimura2.Special2.G
