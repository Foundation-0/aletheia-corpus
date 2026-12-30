import AbcConjecture.NumberFields.Calculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def wordRelativeCodimension (x x' : LatticeWord (Letter ι V)) : ℝ :=
  ((Module.finrank (JetTheory.Kb p) (WordSpace₂ p dep N y x') : ℝ) -
    Module.finrank (JetTheory.Kb p) (WordSpace₂ p dep N y x ⊓ WordSpace₂ p dep N y x' : Submodule _ _)) /
    Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N)
end

def C1 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : LatticeWord (Letter ι V)),
  x.eval (mir p dep N y) = (WordSpace₂ p dep N y x).dualAnnihilator ∧
  dr p dep N y x x' = wordRelativeCodimension p dep N y x x' ∧
  0 ≤ dr p dep N y x x' ∧ dr p dep N y x x' ≤ 1 ∧
  (WordSpace₂ p dep N y x' ≤ WordSpace₂ p dep N y x → dr p dep N y x x' = 0) ∧
  dr p dep N y x x'' ≤ dr p dep N y x x' + dr p dep N y x' x'' ∧
  dr p dep N y x (x' ⊓ x'') ≤ dr p dep N y x x' + dr p dep N y x x'' ∧
  dr p dep N y (x ⊔ x') x'' ≤ dr p dep N y x x'' + dr p dep N y x' x''

def C1e : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : LatticeWord (Letter ι V)) (F : O (JetTheory.Kb p) dep),
  ev (JetTheory.Kb p) dep (auxiliaryPoint p (JetTheory.Kb p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ weightedDegreeLT p dep (JetTheory.Kb p) 1 (θ * N), ∃ h : F * G ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N,
      (⟨F * G, h⟩ : PolynomialsDegreeLT p dep (JetTheory.Kb p) N) ∈ WordSpace₂ p dep N y x') →
  (Module.finrank (JetTheory.Kb p) (weightedDegreeLT p dep (JetTheory.Kb p) 1 (θ * N)) : ℝ) /
      Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N) ≤
    dr p dep N y (.atom (.t v Finset.univ θ)) x'

end AbcNumberFields.BlockC
