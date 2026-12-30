import AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigitsStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Lemmas
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

def LineAtFar : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (Λ : LinePoints X) (s : FinitaryGLZModPow p m) (i : ℕ)
  (v : WittVec p) (j : ℕ), IsSwap s i → v 0 = 0 → v i = 0 → v.Unimodular → j ≤ m + 1 →
  X.Over {N | LivesOffFrameVector 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (ln (eA i) (m + 1 - j))) ⊞₂ X.ζ (sp (eA i)) =
      X.a s • Λ.pt ((p : Witt p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (sp (eA i))

def SwapExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : FinitaryGLZModPow p m, IsSwap s i

def MoveVecFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : FinitaryGLZModPow p m) (v : WittVec p) (i : ℕ), v 0 = 0 →
  g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 → v.Unimodular →
  (moveVec g v) 0 = 0 ∧ (moveVec g v).Unimodular ∧ ((∀ l, v l ≠ 0 → g.1 (eA l) i = 0) → (moveVec g v) i = 0) ∧
    ∀ c : Witt p, moveVec g (c • v) = c • moveVec g v

def FarName : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : GG) (L : Finset ℕ),
  ∃ i ∉ L, variableMap₂ h (fm ι (eA i : AA p m)) = fm ι (eA i) ∧ ∀ x : W.M.F, JetTheory.LivesOn {nam p m ι i} x → h • x = x

def ZetaOnName : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    JetTheory.LivesOn {nam p m ι i} (S.zM (gam U) lam ι (ln (eA i : AA p m) k)) ∧
      JetTheory.LivesOn {nam p m ι i} (S.zM (gam U) lam ι (sp (eA i : AA p m)))

def ModelLineMove : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : GG) (a a' : AA p m) (j : ℕ), IsUnimodularVector a → IsUnimodularVector a' → j ≤ m + 1 → variableMap₂ h (fm ι a) = fm ι a' →
    h • S.zM (gam U) lam ι (ln a j) = S.zM (gam U) lam ι (ln a' j)

def WordsReachOn : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittVec p),
  ∃ u : List (AA p m × Kb p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • eA k) ∧
    (wordVec u).Congr (m + 1) w

def WordsOnOfDigits : Prop := WittDigits → WordsReachOn

def FarWordMove : Prop := HypZeta → ModelLineMove → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ)
  (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ), (∀ N, IsAdmissibleModule N → homFiltration hφ (X.ζ N) = S.zM (gam U) lam ι N) →
  ∀ (h : GG) (g s : FinitaryGLZModPow p m) (i E : ℕ) (u : List (AA p m × Kb p)), IsSwap s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ variableMap₂ h (fm ι l.1) = fm ι (g.1 l.1)) →
    variableMap₂ h (fm ι (eA i : AA p m)) = fm ι (eA i) → (∀ x : W.M.F, JetTheory.LivesOn {nam p m ι i} x → h • x = x) →
    h • homFiltration hφ (X.a s • X.pw E u) = homFiltration hφ (X.a s • X.pw E (u.map fun l => (g.1 l.1, l.2)))

def FarOrbit : Prop := NearLimit → WordsReachOn → FarWordMove → HypZeta → ModelLineMove → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ)
  (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ), (∀ N, IsAdmissibleModule N → homFiltration hφ (X.ζ N) = S.zM (gam U) lam ι N) →
  ∀ (O : OrbitPoints X) (h : GG) (g s : FinitaryGLZModPow p m) (i : ℕ) (w : WittVec p), IsSwap s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (eA l) i = 0 ∧ variableMap₂ h (fm ι (eA l : AA p m)) = fm ι (g.1 (eA l))) →
    variableMap₂ h (fm ι (eA i : AA p m)) = fm ι (eA i) → (∀ x : W.M.F, JetTheory.LivesOn {nam p m ι i} x → h • x = x) →
    h • homFiltration hφ (X.a s • O.pt w) = homFiltration hφ (X.a s • O.pt (moveVec g w))

def ModelOffKeeps : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ)
  (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ), (∀ N, IsAdmissibleModule N → homFiltration hφ (X.ζ N) = S.zM (gam U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : Lvl W.M), X.Over {N | LivesOffFrameVector 1 i N} y → JetTheory.LivesOn {nam p m ι i} n.up →
    JetTheory.LivesOn {nam p m ι i} n.dn → n.Keeps (homFiltration hφ y)

def RenamingLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (h : GG),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : Lvl W.M) (x : W.M.F), h • n.up = n.up → h • n.dn = n.dn → n.Keeps x → n.Keeps (h • x)

def ModelCancelFar : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : Lvl W.M, JetTheory.LivesOn {nam p m ι i} n.up → JetTheory.LivesOn {nam p m ι i} n.dn →
      n.Keeps x ∧ n.Keeps y) →
    (x ⊞₂ S.zM (gam U) lam ι (ln (eA i : AA p m) k)) ⊞₂ S.zM (gam U) lam ι (sp (eA i : AA p m)) =
      (y ⊞₂ S.zM (gam U) lam ι (ln (eA i : AA p m) k)) ⊞₂ S.zM (gam U) lam ι (sp (eA i : AA p m)) → x = y

end AbcNumberFields.DegreeFree.Continued.Line
