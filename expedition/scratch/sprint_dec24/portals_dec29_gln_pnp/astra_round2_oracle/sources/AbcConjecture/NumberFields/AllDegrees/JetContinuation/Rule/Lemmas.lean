import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def HypZeta : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
    S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) l) =
        S.co (gam U) lam (m + 1) (fm ι (eA l : AA p m)) ⊞₂ lam • JetTheory.negCoordinateFiltration W {nam p m ι l} ∧
      JetTheory.LivesOn {nam p m ι l} (S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) l))

def TorusLevelMove : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n)
  (ξ : CombOver W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (l : A) (N : Lvl W.M) (h : GG),
    Unif (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => variableMap₂ h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (Witt p)) a, IsFrame w →
      h • ξ Z w a = ξ (fun α => variableMap₂ h (Z α)) w a) →
    IsTorusLevel ζ ξ Z l N → IsTorusLevel ζ ξ (fun α => variableMap₂ h (Z α)) l (Lvl.map (W.act_length h) N)

end AbcNumberFields.DegreeFree.Continued
