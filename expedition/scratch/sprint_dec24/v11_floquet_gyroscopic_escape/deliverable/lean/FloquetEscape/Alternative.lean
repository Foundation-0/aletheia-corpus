import FloquetEscape.Switching
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ### The exact alternative on finitely many states

A switched system on finitely many states is a list of arcs `(x, y, w)`: some mode takes state `x` to state `y`
and earns `w` above the static bound under test. -/

section Alternative
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A storage function shared by all modes: no arc earns more than the storage it uses up. -/
def Storage (arcs : List (Nat × Nat × K)) (S : Nat → K) : Prop := ∀ a ∈ arcs, a.2.2 ≤ S a.1 - S a.2.1

/-- A run from `x` to `y` that earns `w` in total. -/
inductive Run (arcs : List (Nat × Nat × K)) : Nat → Nat → K → Prop
  | one {x y : Nat} {w : K} : (x, y, w) ∈ arcs → Run arcs x y w
  | cons {x y z : Nat} {w w' : K} : (x, y, w) ∈ arcs → Run arcs y z w' → Run arcs x z (w + w')

theorem Run.trans {arcs : List (Nat × Nat × K)} {x y z : Nat} {w w' : K} (h : Run arcs x y w)
    (k : Run arcs y z w') : Run arcs x z (w + w') := by
  induction h with
  | one a => exact .cons a k
  | @cons x y m w1 w2 a _ ih =>
    have : w1 + w2 + w' = w1 + (w2 + w') := by grind
    rw [this]; exact .cons a (ih k)

theorem Run.lift {arcs arcs' : List (Nat × Nat × K)} (h : ∀ a ∈ arcs', Run arcs a.1 a.2.1 a.2.2)
    {x y : Nat} {w : K} (r : Run arcs' x y w) : Run arcs x y w := by
  induction r with
  | one a => exact h _ a
  | cons a _ ih => exact (h _ a).trans ih

theorem Storage.run {arcs : List (Nat × Nat × K)} {S : Nat → K} (h : Storage arcs S) {x y : Nat} {w : K}
    (r : Run arcs x y w) : w ≤ S x - S y := by
  induction r with
  | one a => exact h _ a
  | cons a _ ih => have := h _ a; dsimp only at this; grind

/-- A value fits between finitely many lower and upper bounds as soon as each pair is compatible. -/
theorem between (L U : List K) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ v, (∀ l ∈ L, l ≤ v) ∧ ∀ u ∈ U, v ≤ u := by
  have low : ∀ U : List K, ∃ v, ∀ u ∈ U, v ≤ u := by
    intro U
    induction U with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons a U ih =>
      obtain ⟨v, hv⟩ := ih
      rcases Std.le_total (a := a) (b := v) with c | c
      · exact ⟨a, fun u hu => by
          rcases List.mem_cons.1 hu with rfl | hu
          · exact Std.le_refl _
          · exact Std.le_trans c (hv u hu)⟩
      · exact ⟨v, fun u hu => by
          rcases List.mem_cons.1 hu with rfl | hu
          · exact c
          · exact hv u hu⟩
  induction L with
  | nil =>
    obtain ⟨v, hv⟩ := low U
    exact ⟨v, fun _ h => absurd h List.not_mem_nil, hv⟩
  | cons a L ih =>
    obtain ⟨v, h1, h2⟩ := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    rcases Std.le_total (a := a) (b := v) with c | c
    · exact ⟨v, fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact c
        · exact h1 l hl, h2⟩
    · exact ⟨a, fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact Std.le_refl _
        · exact Std.le_trans (h1 l hl) c, h a (List.mem_cons_self ..)⟩

/-- **Exact alternative.** Either one storage function shared by all modes proves the static bound, or some
periodic schedule beats it. -/
theorem storage_or_escape : ∀ (n : Nat) (arcs : List (Nat × Nat × K)),
    (∀ a ∈ arcs, a.1 < n ∧ a.2.1 < n) → (∃ S, Storage arcs S) ∨ ∃ x w, Run arcs x x w ∧ 0 < w
  | 0, arcs, h => Or.inl ⟨fun _ => 0, fun a ha => absurd (h a ha).1 (Nat.not_lt_zero _)⟩
  | n + 1, arcs, h => by
    by_cases loop : ∃ a ∈ arcs, a.1 = n ∧ a.2.1 = n ∧ 0 < a.2.2
    · obtain ⟨⟨x, y, w⟩, ha, rfl, e, p⟩ := loop
      dsimp only at e; subst e
      exact Or.inr ⟨_, w, .one ha, p⟩
    -- remove the last state by joining every arc into it with every arc out of it
    let ins := arcs.filter fun a => decide (a.1 < n ∧ a.2.1 = n)
    let outs := arcs.filter fun a => decide (a.1 = n ∧ a.2.1 < n)
    let arcs' := arcs.filter (fun a => decide (a.1 < n ∧ a.2.1 < n))
      ++ ins.flatMap fun a => outs.map fun b => (a.1, b.2.1, a.2.2 + b.2.2)
    have mem : ∀ a ∈ arcs', (a.1 < n ∧ a.2.1 < n) ∧ Run arcs a.1 a.2.1 a.2.2 := by
      intro a ha
      rcases List.mem_append.1 ha with k | k
      · obtain ⟨k1, k2⟩ := List.mem_filter.1 k
        exact ⟨_root_.of_decide_eq_true k2, .one k1⟩
      · obtain ⟨b, hb, k⟩ := List.mem_flatMap.1 k
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 k
        obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
        obtain ⟨c1, c2⟩ := List.mem_filter.1 hc
        have b2 := _root_.of_decide_eq_true b2
        have c2 := _root_.of_decide_eq_true c2
        obtain ⟨x, y, w⟩ := b
        obtain ⟨x', y', w'⟩ := c
        dsimp only at b2 c2 ⊢
        obtain ⟨b2, rfl⟩ := b2
        obtain ⟨rfl, c2⟩ := c2
        exact ⟨⟨b2, c2⟩, .cons b1 (.one c1)⟩
    rcases storage_or_escape n arcs' fun a ha => (mem a ha).1 with ⟨S, hS⟩ | ⟨x, w, r, p⟩
    · left
      obtain ⟨v, v1, v2⟩ := between (outs.map fun b => b.2.2 + S b.2.1) (ins.map fun a => S a.1 - a.2.2) (by
        intro l hl u hu
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
        have := hS (a.1, b.2.1, a.2.2 + b.2.2)
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩))
        dsimp only at this; grind)
      refine ⟨fun x => if x = n then v else S x, fun a ha => ?_⟩
      obtain ⟨h1, h2⟩ := h a ha
      by_cases e1 : a.1 = n
      · by_cases e2 : a.2.1 = n
        · have : ¬ 0 < a.2.2 := fun p => loop ⟨a, ha, e1, e2, p⟩
          simp only [e1, e2, ite_true]; grind
        · have := v1 _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, decide_eq_true ⟨e1, by omega⟩⟩, rfl⟩)
          simp only [e1, e2, ite_true, ite_false]; grind
      · by_cases e2 : a.2.1 = n
        · have := v2 _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, decide_eq_true ⟨by omega, e2⟩⟩, rfl⟩)
          simp only [e1, e2, ite_true, ite_false]; grind
        · have := hS a (List.mem_append_left _ (List.mem_filter.2 ⟨ha, decide_eq_true ⟨by omega, by omega⟩⟩))
          simp only [e1, e2, ite_false]; exact this
    · exact Or.inr ⟨x, w, r.lift fun a ha => (mem a ha).2, p⟩

/-- The two sides exclude each other, so the alternative is an equivalence. -/
theorem storage_iff_no_escape {n : Nat} {arcs : List (Nat × Nat × K)} (h : ∀ a ∈ arcs, a.1 < n ∧ a.2.1 < n) :
    (∃ S, Storage arcs S) ↔ ∀ x w, Run arcs x x w → w ≤ 0 := by
  constructor
  · rintro ⟨S, hS⟩ x w r
    have := hS.run r; grind
  · intro k
    rcases storage_or_escape n arcs h with s | ⟨x, w, r, p⟩
    · exact s
    · have := k x w r; grind
end Alternative
end FloquetEscape
