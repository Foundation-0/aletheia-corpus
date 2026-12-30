import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.Defs
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Lemmas

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def IntegerRowsAgree : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : CombOver W (m + 1)) (ξ' : CombOver W (o + 1)), IsFullRule S U lam m ξ →
    IsFullRule S U lam o ξ' → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (Witt p)), Unif (fun ω α => Z α ω) → IsFrame w →
      (∀ k, ∃ r : ℤ, (p : Witt p) ^ (o + 1) ∣ w () k - r) →
      ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def StandardLevels : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : CombOver W (m + 1)) (ξ' : CombOver W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : NameSampleSpace → ZMod (p ^ (m + 1))), IsFullRule S U lam m ξ → IsFullRule S U lam o ξ' →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    (∃ N : Lvl W.M, IsTorusLevel (S.comb (gam U) (m + 1)) ξ (pairVars Za (fm ι (eA 1 : AA p m)) 0) true N ∧
      N.up = S.zM (gam U) lam ι (sp (eA 1 : AA p m)) ∧ N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) 1)) ∧
    ∃ N' : Lvl W.M, IsTorusLevel (S.comb (gam U) (o + 1)) ξ'
        (fun b ω => JetTheory.red p (o + 1) (pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω)) false N' ∧
      N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)) ∧ N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0)

def StandardLevelsOf : Prop := TorusLevelMove → HypZeta → StandardLevels

def LeafTori : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (Kb p)ˣ) (Za : NameSampleSpace → ZMod (p ^ (m + 1))) (N N' : Lvl W.M), c ≤ o →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    N.up = S.zM (gam U) lam ι (sp (eA 1 : AA p m)) → N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) 1) →
    N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)) → N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      Near (ofUnit (N'.tor p D (rootUnit D t⁻¹)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            fm ι (eA 1 : AA p m) ω)))
        (ofUnit (N.tor p D (rootUnit D t)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            fm ι (eA 1 : AA p m) ω)))
        (C / (p : ℝ) ^ D)

def StandardLeaves : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : CombOver W (m + 1)) (ξ' : CombOver W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : NameSampleSpace → ZMod (p ^ (m + 1))) (c : ℕ) (t : Kb p), IsFullRule S U lam m ξ → IsFullRule S U lam o ξ' →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    ξ' (fun b ω => JetTheory.red p (o + 1) (pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω))
        (pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (pairVars Za (fm ι (eA 1 : AA p m)) 0) (pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def StandardLeavesOf : Prop := NearLimit → IntegerRowsAgree → StandardLevels → LeafTori → StandardLeaves

def LeafOrdersOfStandard : Prop := StandardLeaves → ForAllDense fun S U lam m => OrdersAgree S U lam m IsLeaf

end AbcNumberFields.DegreeFree.Continued
