/- Reading edition
Equates the automorphism count of a Galois field with its basis index size. Compares Gram
pairings of two normalized lifts that rarely differ, with an entropy-controlled error, and
bounds partition norms by √T.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.G.GramPartitionStability
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GramStability

theorem norm_partition_element_comp_le_sqrt (w : Setup2 L) {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Γ : Type} [Fintype Γ]
    (f : ResidueVector w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    norm2 (partitionValue w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := entropy_le_of_measurable hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem card_aut_eq_card_index (w : Setup2 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem tau_le_one (sc : InfiniteDepthScaling) : sc.τ ≤ 1 := by
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.power_bound]
  exact sc.tLe.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end GramStability

open GramStability

theorem gram_le_of_close_lifts (w : Setup2 L) {sc : InfiniteDepthScaling} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.VanishingWeightsFamily sc M a) (J' : w.VanishingWeightsFamily sc M₀ a) (hc : w.supportedSet ≤ sc.T) (hM : M₀ ≤ M)
    {X : SampleDomain → ResidueVector w.D M} {X' : SampleDomain → ResidueVector w.D M₀} (hX : Uniform2 X) (hX' : Uniform2 X') {ρ : ℝ}
    (hρ : prob (fun o => w.galoisIntegerLift 1 X o ≠ w.galoisIntegerLift 1 X' o) ≤ ρ) (hRhoLeTau : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    pairing2 (w.sumVanishingWeights J X) (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X)) ≤
      pairing2 (w.sumVanishingWeights J' X') (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * entropyScale ρ sc.T * (norm2 (w.sumVanishingWeights J X) + norm2 (w.sumVanishingWeights J' X')) := by
  have hτ1 := tau_le_one sc
  have hMismatchLeHalfTau : ∀ τ : L ≃ₐ[ℚ] L, prob (fun o => w.galoisIntegerLift τ X o ≠ w.galoisIntegerLift τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (FiniteProbability.prob_mono fun o h => ?_) (hρ.trans (by linarith [sc.eps_pos]))
    intro h'
    exact h (by rw [Setup2.galoisIntegerLift_eq_smul w τ X o, Setup2.galoisIntegerLift_eq_smul w τ X' o, h'])
  have hdist : dist (w.sumVanishingWeights J X) (w.sumVanishingWeights J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ tau3 ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => ZeroEstimates.Field.Quantitative2.Setup2.VanishingWeights.dist_le_of_small_disagreement w (J τ) hc (J' τ) hX hX' (hMismatchLeHalfTau τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.galoisIntegerLift 1 X) := (w.loc_galoisIntegerLift 1 hX.1).comp f
  have hL' : Loc (f ∘ w.galoisIntegerLift 1 X') := (w.loc_galoisIntegerLift 1 hX'.1).comp f
  have hF : dist (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X)) (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X')) ≤ 2 * entropyScale ρ sc.T :=
    ZeroEstimates.partition_dist_le_of_disagreement w.W hL hL'
      (le_trans (FiniteProbability.prob_mono fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have hOtherPartitionNorm : norm2 (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq hL']
    exact Real.sqrt_le_sqrt ((ZeroEstimates.entropy_le_log_card hL').trans hf)
  have hA := abs_inner_sub_le_norm_mul_dist (w.sumVanishingWeights J X) (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X)) (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X'))
  have hB := abs_inner_sub_le_norm_mul_dist (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X')) (w.sumVanishingWeights J X) (w.sumVanishingWeights J' X')
  rw [inner_comm (partitionValue _ _) (w.sumVanishingWeights J X), inner_comm (partitionValue _ _) (w.sumVanishingWeights J' X')] at hB
  have he : 0 ≤ sc.e := sc.tPowInvPos.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hSqrtBoundNonneg : 0 ≤ entropyScale ρ sc.T := Real.sqrt_nonneg _
  have hNormMulPartitionDist : norm2 (w.sumVanishingWeights J X) * dist (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X)) (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X')) ≤
      norm2 (w.sumVanishingWeights J X) * (2 * entropyScale ρ sc.T) := mul_le_mul_of_nonneg_left hF (normOf_nonneg _)
  have hPartitionNormMulDist : norm2 (partitionValue w.W (f ∘ w.galoisIntegerLift 1 X')) * dist (w.sumVanishingWeights J X) (w.sumVanishingWeights J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul hOtherPartitionNorm hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ entropyScale ρ sc.T * norm2 (w.sumVanishingWeights J' X') := mul_nonneg hSqrtBoundNonneg (normOf_nonneg _)
  rw [← card_aut_eq_card_index w]
  nlinarith

end ZeroEstimates.Field.Quantitative2
