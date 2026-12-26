/- Reading edition
Given a good configuration, bounds the distance between a scaled reduced mixture and the
mixture of the lifted W variables, both joined with the top, by card κ times twice an
entropy term.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.RenamingActsOnMixture
public import P.AuxiliaryBounds.T.TransvectionMismatchProbability
public import P.AuxiliaryBounds.R.ReducedMixingDistanceBounds
public import P.AuxiliaryBounds.M.MixtureAbsorbsTop

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_mixture_dist_le_entropy {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {k : RenamingGroup} {blockX blockW : SignedDigitExpansion}
    (hk : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) (hRenameW2 : ∀ α, rename2 k (W α) = W α)
    (hBX : blockX.Is (fun o α => X (pos α) o)) (hBlockW2 : blockW.Is (fun o α => W α o))
    (hLocalW : blockW.isLocalOffBlock (fun o γ => X γ o))
    (hLocalX2 : blockX.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • reducedResidueMixture w p X pos t ⊞₂ blockX.top (w.A.res p.1.P))
      (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (W α)) t ⊞₂ blockX.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * entropyScale (sc.τ / 4) sc.T) := by
  rw [ReducedMixing.rename_smul_mixture_eq hG hk t]
  have hGBound := ReducedMixing.mixRows_add_top_eq hG hBX t ht
  have hf : 0 ≤ 2 * entropyScale (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (transvectSelectedRows w X pos W (pos α))) t ⊞₂ blockX.top (w.A.res p.1.P))
          (mixRows (w.A.res p.1.P) (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) t ⊞₂ blockX.top (w.A.res p.1.P)) := by rw [hGBound]
    _ ≤ dist (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (transvectSelectedRows w X pos W (pos α))) t)
          (mixRows (w.A.res p.1.P) (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) t) + dist (blockX.top (w.A.res p.1.P)) (blockX.top (w.A.res p.1.P)) := dist_box_eq_of_compatible _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * entropyScale (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact ReducedMixing.dist_reduced_mixRows_le hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * entropyScale (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * entropyScale (sc.τ / 4) sc.T) := by simp

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
