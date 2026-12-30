import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def LeafLevelsCommute : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : Lvl W.M),
    N.up = S.zM (gam U) lam ι (sp (eA 1 : AA p m)) → N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) 1) →
    N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)) → N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0) →
    Fil.Comm (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.dn else N'.dn)

def LeafSumKeeps : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : NameSampleSpace → ZMod (p ^ (m + 1))) (N N' : Lvl W.M), c ≤ o →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    N.up = S.zM (gam U) lam ι (sp (eA 1 : AA p m)) → N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) 1) →
    N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)) → N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0) →
    Fil.Keeps (N'.up ⊞₂ N.up) (N'.dn ⊞₂ N.dn)
      (S.G (gam U) (o + 1) (o + 1) (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        fm ι (eA 1 : AA p m) ω)))

def LeafFine : Prop := ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : NameSampleSpace → ZMod (p ^ (m + 1))) (N' : Lvl W.M), c ≤ o →
    (fun ω => JetTheory.red p (o + 1) (Za ω)) = fm ι (eA 0 : AA p o) →
    Unif (fun ω b => pairVars Za (fm ι (eA 1 : AA p m)) 0 b ω) →
    N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)) → N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.IsFinePeriodic p D c'
      (S.G (gam U) (o + 1) (o + 1) (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        fm ι (eA 1 : AA p m) ω)))

end AbcNumberFields.DegreeFree.Continued
