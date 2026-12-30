module

public import AbcConjecture.Foundations.Heights.Transfer.LimitInequality
public import AbcConjecture.Foundations.Heights.Transfer.GoodPrimes
public import AbcConjecture.Foundations.Heights.Transfer.TwistBound
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02
public import AbcConjecture.Foundations.Heights.Transfer.TilingLaws
public import AbcConjecture.Foundations.JetTheory.Lifts
public import AbcConjecture.Foundations.Heights.Variables.Shear
public import AbcConjecture.Foundations.Heights.LimitSpace.RealShear
public import AbcConjecture.Foundations.Heights.Variables.Sizes
public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Statement.RingIdentity
public import AbcConjecture.Foundations.JetTheory

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

def Setup.world {R : Regime} (S : Setup R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.Exp (cst c)) :
    LimitHeightInequalities R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toLimData := S.data
    stepF := S.height_sub_le_depth_mul_busemann hn
    good := S.good hn
    twist_gain_le := S.ss
    S := S.LimitTripleNorm
    S_lip := S.lipschitz_SS_sub_le_sum_dist
    gainF := S.finiteIncrement
    gainR := S.realIncrement a c
    gainF_eq := S.finiteIncrement_eq_depth_mul_busemann
    gainF_zero := S.finiteIncrement_eq_zero
    gainR_eq := S.realIncrement_eq_depth_mul_busemann hac hc
    gain_lip := S.gain_lip
    UpperBound₂ := S.ub h hc
    κ₁ := S.κ₁
    foreign := S.foreign hn }

end AbcFoundations.Heights
