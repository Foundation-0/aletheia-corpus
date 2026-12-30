module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.JetTheory.BandLawByMoments
import AbcConjecture.Foundations.WittJets.ExactJets.DigitBandSums.SteinIdentity

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets
open JetTheory HCone
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense]

private theorem normal_of_law {L : Type} [RkLat L] {y : Fil L} {c : ℝ≥0} (h : y.law = gaussianReal 0 c) :
    Normal y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [Normal, Fil.nrm_sq_eq, h, var, Real.toNNReal_coe]

theorem normal_bands (D : Digits W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod p}
    (hE : Unif fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedBorelProfile p (γ α)) :
    Normal (finsetBoxSum Finset.univ fun α => D.band (γ α) (E α)) := by
  have prob : IsProbabilityMeasure (D.bandBoxSum γ E).law :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Fil.law_univ _).trans W.mass)⟩
  exact normal_of_law (y := D.bandBoxSum γ E) (eq_gaussianReal_of_stein
    (c := ⟨∑ α, nrm (D.band (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((Fil.memLp_law _).integrable one_le_two) fun _ _ _ h => stein_identity_bandSum_law D hγ hE hp h)

end AbcFoundations.WittJets
