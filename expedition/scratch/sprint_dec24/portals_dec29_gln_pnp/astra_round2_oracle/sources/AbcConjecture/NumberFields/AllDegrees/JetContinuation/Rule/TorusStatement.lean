import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Lemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {D : Digits W}

def frameLevel {S : Sys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : RuleData S U lam m) (h : GG) (g : FinitaryGLZModPow p m) (a : ℕ) :
    Lvl W.M :=
  Lvl.map (R.hφ.comp (W.act_length h)) (Lvl.map (R.X.act.keepsLg g) (R.X.nl a))

def TorusKeeps : Prop := ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ (m + 1))) (h : GG) (g : FinitaryGLZModPow p m) (l : A),
    Unif (fun ω α => Z α ω) → g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 →
    (∀ k, variableMap₂ h (fm (Function.Embedding.refl ℕ) (g.1 (eA (nameOf A k)))) = Z k) →
    ∀ a, (frameLevel R h g (nameOf A l)).Keeps (S.comb (gam U) (m + 1) Z a)

def TorusMove : Prop := CarrierSpec → RuleMove → ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ (m + 1))) (h : GG) (g : FinitaryGLZModPow p m) (l : A),
    Unif (fun ω α => Z α ω) → g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 →
    (∀ k, variableMap₂ h (fm (Function.Embedding.refl ℕ) (g.1 (eA (nameOf A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (Witt p)) a (t : (Kb p)ˣ), IsFrame w →
      TendsNear p (fun D => ofUnit ((frameLevel R h g (nameOf A l)).tor p D (rootUnit D t)) • ruleOf R Z w a)
        (ruleOf R Z (scaleColumn l t w) a)

def RuleFresh : Prop := CarrierSpec → RuleMove → TorusKeeps → TorusMove → HypZeta → TorusLevelMove →
  ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → NameSampleSpace → ZMod (p ^ (m + 1))),
    Unif (fun ω α => Z α ω) → Unif (fun ω α => Z' α ω) → ∃ V : B → NameSampleSpace → ZMod (p ^ (m + 1)),
      Unif (fun ω α => Sum.elim Z V α ω) ∧ Unif (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsTorusLevel (S.comb (gam U) (m + 1)) (ruleOf R) (Sum.elim Z V) (.inr b) N ∧
        IsTorusLevel (S.comb (gam U) (m + 1)) (ruleOf R) (Sum.elim Z' V) (.inr b) N

def RuleSecond : Prop := CarrierSpec → RuleMove → TorusKeeps → TorusMove → HypZeta → TorusLevelMove →
  ForAllDense fun {p} _ _ {_} _ S U lam m => ∀ R : RuleData S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsTorusLevel (S.comb (gam U) (m + 1)) (ruleOf R)
        (Function.update (fun k => fm ι (eA (i k) : AA p m)) l (fm ι (∑ k, c k • eA (i k) : AA p m))) l N ∧
      N.up = S.zM (gam U) lam ι (sp (∑ k, c k • eA (i k) : AA p m)) ∧
      N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) (i l))

end AbcNumberFields.DegreeFree.Continued
