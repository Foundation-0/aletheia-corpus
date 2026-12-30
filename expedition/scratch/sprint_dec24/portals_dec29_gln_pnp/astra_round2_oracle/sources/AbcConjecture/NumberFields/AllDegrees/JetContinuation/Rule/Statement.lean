import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def RuleDataExists : Prop := (ForAllSystems fun X => Nonempty (LinePoints X)) →
  ForAllDense fun S U lam m => Nonempty (RuleData S U lam m)

def CarrierSpec : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → NameSampleSpace → ZMod (p ^ (m + 1))), Unif (fun ω α => Z α ω) →
    ∀ k, variableMap₂ (carrier m Z) (fm (Function.Embedding.refl ℕ) (eA (nameOf A k) : AA p m)) = Z k

def RuleMove : Prop := ForAllDense fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : RuleData S U lam m) (h h' : GG) (g : FinitaryGLZModPow p m) (v : WittVec p) (j : ℕ), v 0 = 0 → v.Unimodular → j ≤ m + 1 →
    g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → variableMap₂ h' (fm (Function.Embedding.refl ℕ) (eA l : AA p m)) =
      variableMap₂ h (fm (Function.Embedding.refl ℕ) (g.1 (eA l)))) →
    h' • homFiltration R.hφ (R.Λ.line v j) = h • homFiltration R.hφ (R.Λ.line (moveVec g v) j)

def RuleMoveOf : Prop := LineRenaming → RuleMove

def NameMapExtends : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → NameSampleSpace → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), Unif (fun ω α => Z α ω) →
    Unif (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : FinitaryGLZModPow p m, g.1 (eA 0) = eA 0 ∧ mv g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (eA (nameOf A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (eA (nameOf A' β) : AA p m)

def CombShear : Prop := ForAllDense fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → Unif (fun ω α => E α ω) →
    (∀ k, lev (fun j => a (α, j)) (k + i) ≤ lev (fun j => a (γ, j)) k) →
    S.comb (gam U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.comb (gam U) (m + 1) E a

end AbcNumberFields.DegreeFree.Continued
