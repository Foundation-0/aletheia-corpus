module

public import AbcConjecture.Foundations.JetTheory.InvariantMember

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

structure InvMember.Lift (O : InvMember D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (q : UniformVariablePoint W (j + 1)) : Prop where
  prof : IsBoundedBorelProfile p γ
  isNormalPoint₂ : IsNormalPoint q
  le : ShiftLe q fun E => ϱ • FZ W E
  innerGUp : ∀ L, Unif L → ip (q L) (G.up (j + 1) L) = ϱ * (j * wd η)
  gr : O.gr (q (fE (eA 0))) = ϱ • O.G' (eA 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  near : ∀ L, Unif L → Near (ResidueFiltrationSum W (j + 1) L) (q L) (dg D η l j ϱ γ L)

end AbcFoundations.JetTheory
