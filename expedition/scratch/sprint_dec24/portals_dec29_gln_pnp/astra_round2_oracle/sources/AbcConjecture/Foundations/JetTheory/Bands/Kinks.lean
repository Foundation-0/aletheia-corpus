module

public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem
import AbcConjecture.Foundations.JetTheory.Bands.Kinks.MeasureUniqueness
import AbcConjecture.Foundations.JetTheory.Bands.Kinks.SecondDifference
import AbcConjecture.Foundations.JetTheory.Bands.Kinks.CircleFunctionLattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {p : ℕ} [Fact p.Prime]
theorem measure_eq_of_profileDefectIntegral {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedBorelProfile.const (p := p) l).profileDefectIntegral m = (BoundedBorelProfile.const (p := p) l).profileDefectIntegral m') : m = m' :=
  BandKinks.measure_eq_of_profileDefectIntegral h h' e
theorem countable_atoms (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬NoAtom p m l}.Countable :=
  BandKinks.countable_atoms m
theorem profileDefectIntegral_second_diff (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0}
    (hl : NoAtom p m l) (γ : BoundedBorelProfile (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((BoundedBorelProfile.const l).add (γ.smul ε)).profileDefectIntegral m + ((BoundedBorelProfile.const l).tsub (γ.smul ε)).profileDefectIntegral m -
      2 * (BoundedBorelProfile.const (p := p) l).profileDefectIntegral m) / ε) (𝓝[>] 0) (𝓝 0) :=
  BandKinks.profileDefectIntegral_second_diff m h hl γ
theorem profile_induction₂ (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : BoundedBorelProfile (p := p) → BoundedBorelProfile (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.tsub γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((BoundedBorelProfile.const l).omP.add (BoundedBorelProfile.const l).omM) (.const 0)) (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => BandKinks.Closed.exists_near ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε

end AbcFoundations.JetTheory
