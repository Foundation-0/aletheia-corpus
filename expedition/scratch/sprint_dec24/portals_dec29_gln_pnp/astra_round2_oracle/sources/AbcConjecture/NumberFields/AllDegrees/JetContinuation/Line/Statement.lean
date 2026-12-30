import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

def NearZeroEq : Prop := ∀ (L : Type) [RkLat L] (x y : Fil L), Near x y 0 → x = y

def LineCancel : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | LivesOffFrameVector 1 0 N} x → X.Over {N | LivesOffFrameVector 1 0 N} y →
  Near ((x ⊞₂ X.ζ (ln (eA 0) k)) ⊞₂ X.ζ (sp (eA 0))) ((y ⊞₂ X.ζ (ln (eA 0) k)) ⊞₂ X.ζ (sp (eA 0))) c → Near x y c

def OverLimit : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (𝒩 : Set (Sm p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → TendsNear p x y → X.Over 𝒩 y

def WordsReach : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittVec p), w 0 = 0 →
  ∃ u : List (AA p m × Kb p), (∀ l ∈ u, l.1 0 = 0) ∧ (wordVec u).Congr (m + 1) w

def PtCongr : Prop := NearLimit → WordsReach → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (O : OrbitPoints X) (w w' : WittVec p),
  w 0 = 0 → w' 0 = 0 → w.Congr (m + 1) w' → O.pt w = O.pt w'

def LineBase : Prop := NearLimit → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (O : OrbitPoints X) (a : AA p m) (j : ℕ),
  a 0 = 0 → IsUnimodularVector a → j ≤ m + 1 → GoodLine O (liftVec a) j (X.ζ (ln a j))

def LineMove : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (O : OrbitPoints X) (g : FinitaryGLZModPow p m) (v : WittVec p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 → GoodLine O v j y → GoodLine O (moveVec g v) j (X.a g • y)

def LineTorus : Prop := NearLimit → LineCancel → OverLimit → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (O : OrbitPoints X) (a : ℕ) (t : (Kb p)ˣ)
  (v : WittVec p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → GoodLine O v j y →
  ∃ y', GoodLine O (v.update a (WittVector.teichmuller p (t : Kb p) * v a)) j y' ∧
    TendsNear p (fun D => ofUnit ((X.nl a).tor p D (rootUnit D t)) • y) y'

def SwapBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (g : FinitaryGLZModPow p m) (i : ℕ) (a : AA p m) (j : ℕ),
  a 0 = 0 → a i = 0 → IsSwap g i → X.a g • X.ζ (ln a j) = X.ζ (ln a j)

def SwapCommute : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : FinitaryGLZModPow p m) (i : ℕ), IsSwap s i → g.1 (eA 0) = eA 0 →
  g.1 (eA i) = eA i → mv g (hyp 1 0) = hyp 1 0 → mv g (hyp 1 i) = hyp 1 i → s * g = g * s

def SwapTorus : Prop := NearLimit → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (s : FinitaryGLZModPow p m) (i a : ℕ) (t : (Kb p)ˣ) (y y' : Ω.F),
  IsSwap s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  TendsNear p (fun D => ofUnit ((X.nl a).tor p D (rootUnit D t)) • y) y' → X.a s • y' = y'

def UnimodularReach : Prop := ElementaryWords → FrameCompletion → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (WittVec p)),
  (∀ a : AA p m, IsUnimodularVector a → (∀ f ∈ F, a f = 0) → liftVec a ∈ C) →
  (∀ v v' : WittVec p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.Congr (m + 1) v' → v' ∈ C) →
  (∀ (g : FinitaryGLZModPow p m) (v : WittVec p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (eA f) = eA f ∧ mv g (hyp 1 f) = hyp 1 f) → moveVec g v ∈ C) →
  (∀ (a : ℕ) (t : (Kb p)ˣ) (v : WittVec p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : Kb p) * v a) ∈ C) →
  ∀ v : WittVec p, v.Unimodular → (∀ f ∈ F, v f = 0) → v ∈ C

end AbcNumberFields.DegreeFree.Continued.Line
