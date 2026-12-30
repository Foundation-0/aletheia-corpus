import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.Statement

namespace AbcNumberFields.E.MachineQ
open AbcFoundations

def PlaceDepthBound : Prop := ∀ (T : AbcNumberFields.Template) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.IsWellFormedTemplate → 0 < J → AbcNumberFields.E.ValQ T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ AbcNumberFields.lp (y r.z f.ϖ) / J ∧ AbcNumberFields.lp (y r.z f.ϖ) / J ≤ 1

def ScaleParameterPos : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def NamedBoundComputable : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (AbcNumberFields.E.mqF D P)

end AbcNumberFields.E.MachineQ
