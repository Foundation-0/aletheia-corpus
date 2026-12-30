import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def RuleBase : Prop := CarrierSpec → ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ (m + 1))) a, Unif (fun ω α => E α ω) →
    ruleOf R E 1 a = S.comb (gam U) (m + 1) E a

def RuleCongr : Prop := ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (Witt p)) a, Unif (fun ω α => Z α ω) → IsFrame w →
    (∀ α l, (p : Witt p) ^ (m + 1) ∣ w α l - w' α l) → ruleOf R Z w a = ruleOf R Z w' a

def RuleEquivariant : Prop := CarrierSpec → RuleMove → ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ (m + 1))) (w : Matrix σ A (Witt p)) a
    (g : GG), Unif (fun ω α => Z α ω) → IsFrame w → g • ruleOf R Z w a = ruleOf R (fun α => variableMap₂ g (Z α)) w a

def RulePull : Prop := CarrierSpec → RuleMove → NameMapExtends → ForAllDense fun {p} _ _ {_} _ S U lam m =>
  ∀ R : RuleData S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → NameSampleSpace → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (Witt p)) a, Unif (fun ω α => Z α ω) →
    Unif (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame w →
    ruleOf R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      ruleOf R Z (w * L.map (Int.cast : ℤ → Witt p)) a

end AbcNumberFields.DegreeFree.Continued
