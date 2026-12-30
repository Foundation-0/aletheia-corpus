module
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Defs

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets

def pointOfZModPoint (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : Pt (ZMod (p ^ n))) : WittPolynomials.Pt p (Fin 7) K :=
  WittPolynomials.auxiliaryPoint p K fun l => ((z l).val : ℤ)

def mir (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    Letter (Pt (ZMod (p ^ n))) → Submodule K (WittPolynomials.TruncatedDistribution p (WittPolynomials.sevenTowerDepth n) K N)
  | .t z T θ => WittPolynomials.ann p (WittPolynomials.sevenTowerDepth n) K N (WittPolynomials.indGt (WittPolynomials.sevenTowerDepth n) K (pointOfZModPoint p K z) (WittPolynomials.towerIndicator T) (θ * N))
  | .c ω γ => WittPolynomials.ann p (WittPolynomials.sevenTowerDepth n) K N (WittPolynomials.weightedDegreeLT p (WittPolynomials.sevenTowerDepth n) K (fun l => (ω l : ℝ)) (γ * N))

def relativeFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def normedRelativeDim : RelativeDimensionFunction := fun p _ n N x y =>
  relativeFinrank (x.eval (mir p (JetTheory.Kb p) n N)) (y.eval (mir p (JetTheory.Kb p) n N)) /
    Module.finrank (JetTheory.Kb p) (WittPolynomials.TruncatedDistribution p (WittPolynomials.sevenTowerDepth n) (JetTheory.Kb p) N)

end AbcFoundations.WittJets
