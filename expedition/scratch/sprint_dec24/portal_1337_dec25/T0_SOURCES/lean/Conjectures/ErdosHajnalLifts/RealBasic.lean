import Conjectures.ErdosHajnalLifts.Fixed

/-!
# Real play: basic facts about tracked tuples in an ordinary lift sequence
-/

namespace EHLifts

variable {V0 : Type} {ι : Type}

theorem Desc.ne {T T' : Tup V0 ι} (h : Desc T T') {i j : ι} (hij : T.2 i ≠ T.2 j) :
    T'.2 i ≠ T'.2 j := by
  induction h with
  | refl => exact hij
  | @tail b c _ hs ih =>
    obtain ⟨n, t⟩ := b
    cases hs
    intro e
    exact ih (Prod.ext_iff.mp (Option.some.inj e)).1

theorem Desc.injOn {T T' : Tup V0 ι} (h : Desc T T') {V : Set ι} (hT : Set.InjOn T.2 V) :
    Set.InjOn T'.2 V := by
  induction h with
  | refl => exact hT
  | @tail b c _ hs ih =>
    obtain ⟨n, t⟩ := b
    cases hs
    intro i hi j hj hij
    apply ih hi hj
    exact (Prod.ext_iff.mp (Option.some.inj hij)).1

variable {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- In an ordinary lift sequence, adjacency of two distinct tracked vertices can only be lost
when descending. -/
theorem adj_down (hG : ∀ n, IsLift (G n) (G (n + 1))) {T T' : Tup V0 ι} (h : Desc T T')
    {i j : ι} (hij : T.2 i ≠ T.2 j) (hadj : (G T'.1).Adj (T'.2 i) (T'.2 j)) :
    (G T.1).Adj (T.2 i) (T.2 j) := by
  induction h with
  | refl => exact hadj
  | @tail b c hd hs ih =>
    obtain ⟨n, t⟩ := b
    cases hs with
    | mk _ _ cc =>
      apply ih
      have hne : t i ≠ t j := Desc.ne hd hij
      change (G (n + 1)).Adj (some (t i, cc i)) (some (t j, cc j)) at hadj
      by_cases h1 : cc i = true
      · rw [h1] at hadj
        exact (relaxed_adj_z (hG n).1 hne (Or.inl rfl)).mp hadj
      · by_cases h2 : cc j = true
        · rw [h2] at hadj
          exact (relaxed_adj_z (hG n).1 hne (Or.inr rfl)).mp hadj
        · rw [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2] at hadj
          exact (hG n).2 _ _ hadj

/-- A non-adjacent pair of distinct vertices is fixed. -/
theorem fixed_of_not_adj (hG : ∀ n, IsLift (G n) (G (n + 1))) {n : ℕ} {x y : Vt V0 n}
    (hxy : x ≠ y) (hna : ¬ (G n).Adj x y) : FixedPair G x y := by
  intro U hU
  constructor
  · intro hadj
    exact absurd (adj_down hG hU (i := false) (j := true) hxy hadj) hna
  · intro h
    exact absurd h hna

variable (G)

/-- Adjacency of coordinates `u v` of a tuple. -/
def Ad (T : Tup V0 ℕ) (u v : ℕ) : Prop := (G T.1).Adj (T.2 u) (T.2 v)

/-- Fixedness of the pair of coordinates `u v`. -/
def Fx (T : Tup V0 ℕ) (u v : ℕ) : Prop := FixedPair G (T.2 u) (T.2 v)

/-- Pair stability: a pair that is fixed and adjacent at a descendant was already fixed. -/
def PSt (T : Tup V0 ℕ) (u v : ℕ) : Prop :=
  ∀ T' : Tup V0 ℕ, Desc T T' → Ad G T' u v → Fx G T' u v → Fx G T u v

/-- Stability of all pairs of a set of coordinates. -/
def Stbl (V : Finset ℕ) (T : Tup V0 ℕ) : Prop := ∀ u ∈ V, ∀ v ∈ V, u ≠ v → PSt G T u v

variable {G}

theorem Stbl.desc {V : Finset ℕ} {T T' : Tup V0 ℕ} (hs : Stbl G V T) (h : Desc T T') :
    Stbl G V T' := by
  intro u hu v hv huv T'' hd hadj hfix
  exact FixedPair.mono G h (hs u hu v hv huv T'' (Relation.ReflTransGen.trans h hd) hadj hfix)

theorem fixed_iff (hG : ∀ n, IsLift (G n) (G (n + 1))) {V : Finset ℕ} {T T' : Tup V0 ℕ}
    (hs : Stbl G V T) (hi : Set.InjOn T.2 V) (h : Desc T T') {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (hadj : Ad G T' u v ↔ Ad G T u v) : Fx G T' u v ↔ Fx G T u v := by
  constructor
  · intro hf
    by_cases ha : Ad G T u v
    · exact hs u hu v hv huv T' h (hadj.mpr ha) hf
    · exact fixed_of_not_adj hG (fun e => huv (hi hu hv e)) ha
  · intro hf
    exact FixedPair.mono G h hf

theorem not_red_desc (hG : ∀ n, IsLift (G n) (G (n + 1))) {V : Finset ℕ} {T T' : Tup V0 ℕ}
    (hs : Stbl G V T) (hi : Set.InjOn T.2 V) (h : Desc T T') {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (hnr : ¬ (Ad G T u v ∧ Fx G T u v)) : ¬ (Ad G T' u v ∧ Fx G T' u v) := by
  rintro ⟨h1, h2⟩
  have hne : T.2 u ≠ T.2 v := fun e => huv (hi hu hv e)
  exact hnr ⟨adj_down hG h hne h1, hs u hu v hv huv T' h h1 h2⟩

end EHLifts
