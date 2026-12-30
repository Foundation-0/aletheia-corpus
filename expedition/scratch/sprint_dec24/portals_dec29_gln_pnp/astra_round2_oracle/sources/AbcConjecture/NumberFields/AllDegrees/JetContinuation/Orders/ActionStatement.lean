import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def PairToriOfLevels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ)
    (Z X : NameSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → Lvl W.M), IsFrameRule ζ ξ κ → IsTorusRule ζ ξ →
    Unif (fun ω b => pairVars Z X 0 b ω) → (∀ z, IsTorusLevel ζ ξ (pairVars Z X z) false (L z)) →
    PairTori ξ (pairVars Z X 0) L

def PairUnipotentOfTori : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n)
    (V : Bool → NameSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → Lvl W.M), p ≠ 2 → IsTorusRule ζ ξ →
    Unif (fun ω b => V b ω) → PairTori ξ V L → PairUnipotent ξ V L

def PairProductOfUnipotent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (m : ℕ) (ζ : Comb W (m + 1)) (ξ : CombOver W (m + 1))
    (V : Bool → NameSampleSpace → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → Lvl W.M), IsTorusRule ζ ξ →
    Unif (fun ω b => V b ω) → PairUnipotent ξ V L → ∀ (z y : Witt p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : Witt p, (WittVector.frobenius)^[D + m] x = z →
        Near (ofUnit (mkU L D x) • ξ V (pairRow y) a) (ξ V (pairRow (y + z)) a) (c / (p : ℝ) ^ D)

def PlaneLevelsOfRule : Prop := ForAllDense fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : CombOver W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (X : ExactModuleSystem o Ω (profileInnerProduct p (gam U) (gam U)))
    (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ), IsFullRule S U lam o ξ →
    (∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (X.ζ N) = S.zM (gam U) lam ι N) →
    Unif (fun ω b => pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0 b ω) ∧
    ∀ z, IsTorusLevel (S.comb (gam U) (o + 1)) ξ (pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) z) false
      ((X.plane z).map hφ)

def PlaneBase : Prop := ForAllDense fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : CombOver W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (X : ExactModuleSystem o Ω (profileInnerProduct p (gam U) (gam U)))
    (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ), IsFullRule S U lam o ξ →
    (∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (X.ζ N) = S.zM (gam U) lam ι N) →
    ((X.plane 0).map hφ).up =
      ξ (pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0) (pairRow 0) (Pi.single ((), Fin.last o) 1)

def ActionOfPlanes : Prop := ForAllDense fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ ξ', IsFullRule S U lam o ξ') → (OrdersAgree S U lam m fun _ => True) → PlaneAction S U lam →
    ∀ ξ, IsFullRule S U lam m ξ → HasWittAction (S.comb (gam U) (m + 1)) ξ (profileInnerProduct p (gam U) (gam U))

end AbcNumberFields.DegreeFree.Continued
