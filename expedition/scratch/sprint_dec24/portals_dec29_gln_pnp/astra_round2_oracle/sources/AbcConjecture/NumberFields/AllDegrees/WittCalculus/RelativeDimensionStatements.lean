import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def MirrorRules : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → Witt p) (x x' x'' : LatticeWord (Letter ι V)),
  x.eval (mirror p dep N y) = (aWord p dep N y x).dualAnnihilator ∧
  relDim p dep N y x x' = relDimA p dep N y x x' ∧
  0 ≤ relDim p dep N y x x' ∧ relDim p dep N y x x' ≤ 1 ∧
  (aWord p dep N y x' ≤ aWord p dep N y x → relDim p dep N y x x' = 0) ∧
  relDim p dep N y x x'' ≤ relDim p dep N y x x' + relDim p dep N y x' x'' ∧
  relDim p dep N y x (x' ⊓ x'') ≤ relDim p dep N y x x' + relDim p dep N y x x'' ∧
  relDim p dep N y (x ⊔ x') x'' ≤ relDim p dep N y x x'' + relDim p dep N y x' x''

def MirrorEnd : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → Witt p) (v : V) (θ : ℝ) (x' : LatticeWord (Letter ι V)) (F : O (JetTheory.Kb p) dep),
  ev (JetTheory.Kb p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weightedDegreeLT p dep (JetTheory.Kb p) 1 (θ * N), ∃ h : F * G ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N,
      (⟨F * G, h⟩ : PolynomialsDegreeLT p dep (JetTheory.Kb p) N) ∈ aWord p dep N y x') →
  (Module.finrank (JetTheory.Kb p) (weightedDegreeLT p dep (JetTheory.Kb p) 1 (θ * N)) : ℝ) /
      Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N) ≤
    relDim p dep N y (.atom (.t v Finset.univ θ)) x'

def IndexLocal : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → Witt p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  indGt dep (JetTheory.Kb p) y (towerIndicator T) θ ≤ indGt dep (JetTheory.Kb p) y' (towerIndicator T') θ

end AbcNumberFields.DegreeFree.Calc
