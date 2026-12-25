import Conjectures.ErdosHajnalLifts.Descend

/-!
# Fixed pairs
-/

namespace EHLifts

variable {V0 : Type} {ι : Type}

/-- The tuple of two vertices. -/
def pr {n : ℕ} (x y : Vt V0 n) : Bool → Vt V0 n := fun b => cond b y x

/-- The pair `x, y` is *fixed*: every future choice of the two lines of descent preserves its
current adjacency bit forever. -/
def FixedPair (G : ∀ n, SimpleGraph (Vt V0 n)) {n : ℕ} (x y : Vt V0 n) : Prop :=
  ∀ U : Tup V0 Bool, Desc (⟨n, pr x y⟩ : Tup V0 Bool) U →
    ((G U.1).Adj (U.2 false) (U.2 true) ↔ (G n).Adj x y)

theorem Desc.pair {T T' : Tup V0 ι} (h : Desc T T') (i j : ι) :
    Desc (⟨T.1, pr (T.2 i) (T.2 j)⟩ : Tup V0 Bool) ⟨T'.1, pr (T'.2 i) (T'.2 j)⟩ := by
  have := Desc.comp (fun b : Bool => cond b j i) h
  convert this using 2 <;> (funext b; cases b <;> rfl)

theorem FixedPair.mono (G : ∀ n, SimpleGraph (Vt V0 n)) {T T' : Tup V0 ι} (h : Desc T T')
    {i j : ι} (hf : FixedPair G (T.2 i) (T.2 j)) : FixedPair G (T'.2 i) (T'.2 j) := by
  intro U hU
  have h1 := hf U (Relation.ReflTransGen.trans (h.pair i j) hU)
  have h2 := hf ⟨T'.1, pr (T'.2 i) (T'.2 j)⟩ (h.pair i j)
  exact h1.trans h2.symm

theorem FixedPair.symm (G : ∀ n, SimpleGraph (Vt V0 n)) {n : ℕ} {x y : Vt V0 n}
    (hf : FixedPair G x y) : FixedPair G y x := by
  intro U hU
  have hd : Desc (⟨n, pr x y⟩ : Tup V0 Bool) ⟨U.1, fun b => U.2 (!b)⟩ := by
    have e1 : pr x y = (pr y x) ∘ (fun b : Bool => !b) := by
      funext b; cases b <;> rfl
    have := Desc.comp (fun b : Bool => !b) hU
    rw [e1]; exact this
  have := hf _ hd
  rw [(G _).adj_comm] at this
  simp only [Bool.not_true, Bool.not_false] at this
  rw [this, (G n).adj_comm]

end EHLifts
