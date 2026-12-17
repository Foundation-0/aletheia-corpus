/- Reading edition
Defines an integer correction by choosing a preimage of each occupied position and bounds
the frequency of failures of the corresponding lift identity.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.S.SphereCapTransvectionRenaming
public import P.AuxiliaryBounds.S.ShiftedLiftResidueApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def integerLiftAtPosition (w : Setup2 L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → ResidueVector w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then lift2 (w.galoisConjugateBasis 1) (z h.choose) else 0

theorem exists_threshold_shift_approximation : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    (∀ γ, Uniform2 (transvectSelectedRows w X pos W γ)) ∧ (∀ γ, Uniform2 (X γ)) ∧
      (∀ γ, prob (fun t => w.galoisIntegerLift 1 (transvectSelectedRows w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 (X γ) t + integerLiftAtPosition w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      PrimeCoordinates.Invariant2 (fun o γ => X γ o) (Λ.point2 X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG => ?_⟩
  have hGData := nondegenerate_pair_iff.1 hG.nondegeneratePair
  have hXs : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 hGData.1).1
  have hWs : ∀ α, Uniform2 (W α) := (nondegenerate_family_iff.1 hGData.2.1).1
  have hPairNondegenerate : ∀ γ α, Uniform2 (pair2 (X γ) (W α)) := fun γ α =>
    nondegenerate_pair_iff.2 ⟨hXs γ, hWs α, hGData.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have hCombinedNondegenerate : ∀ γ, Uniform2 (transvectSelectedRows w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := nondegenerate_shift_mul (w.galoisConjugateBasis 1) (hPairNondegenerate γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [transvectSelectedRows, dif_pos h] using hl
    · simpa only [transvectSelectedRows, dif_neg h] using hXs γ
  have hpr : ∀ γ, prob (fun t => w.galoisIntegerLift 1 (transvectSelectedRows w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 (X γ) t + integerLiftAtPosition w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := TransvectionRenaming.prob_lift_transvection_ne_add_le w (hPairNondegenerate γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < AlgNumbers γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (AlgNumbers γ))
      refine le_trans (le_of_eq (Locality.prob_congr fun o => ?_)) (hb.trans ?_)
      · simp only [transvectSelectedRows, integerLiftAtPosition, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [Locality.prob_eq_zero]
      · linarith [sc.eps_pos]
      · intro o
        simp only [transvectSelectedRows, integerLiftAtPosition, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : PrimeCoordinates.Invariant2 (fun o γ => X γ o) (Λ.point2 X) := by
    intro g hg
    show g • coneSum Finset.univ (fun γ => Λ.part γ (X γ)) = coneSum Finset.univ (fun γ => Λ.part γ (X γ))
    rw [smul_finset_box_sum]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨hCombinedNondegenerate, hXs, hpr, hfix⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
