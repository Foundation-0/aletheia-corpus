module

public import AbcConjecture.Foundations.JetTheory.PowerMap
import AbcConjecture.Foundations.JetTheory.BandMoments.EvenMoments

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense]

theorem Digits.subGaussian (D : Digits W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod p}
    (hE : Unif fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedBorelProfile p (γ α)) :
    HasSubGaussianMoments (finsetBoxSum Finset.univ fun α => D.band (γ α) (E α)) := D.subGaussian_bandSum hγ hE hp

end AbcFoundations.JetTheory
