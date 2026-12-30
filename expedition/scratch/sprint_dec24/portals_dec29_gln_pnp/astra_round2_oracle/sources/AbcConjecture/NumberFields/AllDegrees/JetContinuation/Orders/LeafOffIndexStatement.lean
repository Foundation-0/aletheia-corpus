import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def StandardLevelsOff : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : CombOver W (m + 1)) (ξ' : CombOver W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : NameSampleSpace → ZMod (p ^ (m + 1))), IsFullRule S U lam m ξ → IsFullRule S U lam o ξ' →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    (∃ I : Finset Name, nam p m ι 1 ∉ I ∧ DependsOn Za (I : Set Name)) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    (∃ N : Lvl W.M, IsTorusLevel (S.comb (gam U) (m + 1)) ξ (pairVars Za (fm ι (eA 1 : AA p m)) 0) true N ∧
      N.up = S.zM (gam U) lam ι (sp (eA 1 : AA p m)) ∧ N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) 1)) ∧
    ∃ N' : Lvl W.M, IsTorusLevel (S.comb (gam U) (o + 1)) ξ'
        (fun b ω => JetTheory.red p (o + 1) (pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω)) false N' ∧
      N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)) ∧ N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0)

def StandardLevelsOffOf : Prop := TorusLevelMove → HypZeta → StandardLevelsOff

def StandardLeavesOff : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : CombOver W (m + 1)) (ξ' : CombOver W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : NameSampleSpace → ZMod (p ^ (m + 1))) (c : ℕ) (t : Kb p), IsFullRule S U lam m ξ → IsFullRule S U lam o ξ' →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    (∃ I : Finset Name, nam p m ι 1 ∉ I ∧ DependsOn Za (I : Set Name)) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    ξ' (fun b ω => JetTheory.red p (o + 1) (pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω))
        (pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (pairVars Za (fm ι (eA 1 : AA p m)) 0) (pairRow ((p : Witt p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def StandardLeavesOffOf : Prop := NearLimit → IntegerRowsAgree → StandardLevelsOff → LeafTori → StandardLeavesOff

def LeafOrdersOfStandardOff : Prop := StandardLeavesOff → ForAllDense fun S U lam m => OrdersAgree S U lam m IsLeaf

end AbcNumberFields.DegreeFree.Continued
