/-!
# Finite types and the number of elements of a subset

A subset of a type is a predicate `α → Prop`. A finite type is a type with a duplicate-free list of
all its elements. This file contains the counting tools used everywhere else.
-/

namespace FiniteFieldsCyclotomy

universe u v w

/-- A finite type: a list without repetition that contains every element. -/
class Fintype (α : Type u) where
  /-- All elements. -/
  elems : List α
  /-- No element is listed twice. -/
  nodup : elems.Nodup
  /-- Every element is listed. -/
  complete : ∀ x, x ∈ elems

open Classical in
/-- The number of elements of a subset of a finite type. -/
noncomputable def card {α : Type u} [Fintype α] (s : α → Prop) : Nat :=
  ((Fintype.elems (α := α)).filter fun x => decide (s x)).length

/-- The number of elements of a finite type. -/
def size (α : Type u) [Fintype α] : Nat := (Fintype.elems (α := α)).length

/-- The image of a list without repetition under a map that is injective on it. -/
theorem nodup_map_of_inj {α : Type u} {β : Type v} {f : α → β} {l : List α} (h : l.Nodup)
    (hf : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 fun x y hx hy => hf x y (.tail _ hx) (.tail _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (hf b a (.tail _ hb) (.head _) e ▸ hb)

/-- A list without repetition inside a list that is not longer contains all of it. -/
theorem subset_of_length_le {α : Type u} {l m : List α} (h : l.Nodup) (hs : ∀ x, x ∈ l → x ∈ m)
    (hl : m.length ≤ l.length) : ∀ x, x ∈ m → x ∈ l := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have h1 : (x :: l).Nodup := List.nodup_cons.2 ⟨hn, h⟩
  have h2 : (x :: l) ⊆ m := fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (hs y)
  have := h1.length_le_of_subset h2
  rw [List.length_cons] at this
  omega

/-- An injective image without repetition comes from a list without repetition. -/
theorem nodup_of_map {α : Type u} {β : Type v} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    l.Nodup :=
  (List.pairwise_map.1 h).imp fun hne e => hne (congrArg f e)

/-- A map is injective on a list whose image has no repetition. -/
theorem inj_of_nodup_map {α : Type u} {β : Type v} {f : α → β} {l : List α} (h : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases hx with
    | head => cases hy with
      | head => rfl
      | tail _ hy => exact absurd (e ▸ List.mem_map_of_mem hy) h.1
    | tail _ hx => cases hy with
      | head => exact absurd (e ▸ List.mem_map_of_mem hx) h.1
      | tail _ hy => exact ih h.2 hx hy

section Card

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- Every subset of a finite type can be listed without repetition. -/
theorem exists_list (s : α → Prop) : ∃ l : List α, l.Nodup ∧ l.length = card s ∧ ∀ x, x ∈ l ↔ s x := by
  classical
  refine ⟨(Fintype.elems (α := α)).filter fun x => decide (s x),
    List.Pairwise.filter _ Fintype.nodup, rfl, fun x => ?_⟩
  simp [List.mem_filter, Fintype.complete x]

/-- A list of distinct members of `s` is not longer than `card s`. -/
theorem length_le_card {s : α → Prop} {l : List α} (h : l.Nodup) (hs : ∀ x, x ∈ l → s x) :
    l.length ≤ card s := by
  obtain ⟨m, _, hl, hm⟩ := exists_list s
  exact hl ▸ h.length_le_of_subset fun x hx => (hm x).2 (hs x hx)

/-- A list that contains every member of `s` has at least `card s` entries. -/
theorem card_le_length {s : α → Prop} {l : List α} (hs : ∀ x, s x → x ∈ l) :
    card s ≤ l.length := by
  obtain ⟨m, hn, hl, hm⟩ := exists_list s
  exact hl ▸ hn.length_le_of_subset fun x hx => hs x ((hm x).1 hx)

/-- Counting a subset through a duplicate-free list of its members. -/
theorem card_eq_length {s : α → Prop} {l : List α} (h : l.Nodup) (hs : ∀ x, x ∈ l ↔ s x) :
    card s = l.length :=
  Nat.le_antisymm (card_le_length fun x => (hs x).2) (length_le_card h fun x => (hs x).1)

theorem card_mono {s t : α → Prop} (h : ∀ x, s x → t x) : card s ≤ card t := by
  obtain ⟨m, hn, hl, hm⟩ := exists_list s
  exact hl ▸ length_le_card hn fun x hx => h x ((hm x).1 hx)

theorem card_congr {s t : α → Prop} (h : ∀ x, s x ↔ t x) : card s = card t :=
  Nat.le_antisymm (card_mono fun x => (h x).1) (card_mono fun x => (h x).2)

/-- A map that is injective on `s` and sends `s` into `t` gives `card s ≤ card t`. -/
theorem card_le_of_inj {s : α → Prop} {t : β → Prop} (f : α → β) (hm : ∀ x, s x → t (f x))
    (hf : ∀ x y, s x → s y → f x = f y → x = y) : card s ≤ card t := by
  obtain ⟨l, hn, hl, hs⟩ := exists_list s
  rw [← hl, ← List.length_map (f := f)]
  refine length_le_card (nodup_map_of_inj hn fun x y hx hy => hf x y ((hs x).1 hx) ((hs y).1 hy)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hm x ((hs x).1 hx)

/-- An injective relation out of `s` into `t` gives `card s ≤ card t`. -/
theorem card_le_of_rel {s : α → Prop} {t : β → Prop} (R : α → β → Prop)
    (hm : ∀ x, s x → ∃ y, t y ∧ R x y)
    (hf : ∀ x x' y, s x → s x' → R x y → R x' y → x = x') : card s ≤ card t := by
  classical
  by_cases hs : ∃ x, s x
  · obtain ⟨x₀, h₀⟩ := hs
    obtain ⟨y₀, -⟩ := hm x₀ h₀
    let f : α → β := fun x => if h : ∃ y, t y ∧ R x y then h.choose else y₀
    have hfs : ∀ x, s x → t (f x) ∧ R x (f x) := by
      intro x hx
      have h := hm x hx
      simp only [f, h, ↓reduceDIte]
      exact h.choose_spec
    refine card_le_of_inj f (fun x hx => (hfs x hx).1) fun x x' hx hx' e => ?_
    exact hf x x' (f x) hx hx' (hfs x hx).2 (e ▸ (hfs x' hx').2)
  · have := card_le_length (s := s) (l := []) fun x hx => absurd ⟨x, hx⟩ hs
    exact Nat.le_trans this (Nat.zero_le _)

theorem card_empty {s : α → Prop} (h : ∀ x, ¬ s x) : card s = 0 :=
  Nat.le_zero.1 (card_le_length (l := []) fun x hx => absurd hx (h x))

theorem card_pos {s : α → Prop} : 0 < card s ↔ ∃ x, s x := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact absurd (card_empty fun x hx => hn ⟨x, hx⟩) (Nat.pos_iff_ne_zero.1 h)
  · rintro ⟨x, hx⟩
    exact length_le_card (l := [x]) (by simp) (by simpa using hx)

theorem card_univ : card (fun _ : α => True) = size α :=
  card_eq_length Fintype.nodup fun x => ⟨fun _ => trivial, fun _ => Fintype.complete x⟩

theorem card_le_size (s : α → Prop) : card s ≤ size α :=
  card_univ (α := α) ▸ card_mono fun _ _ => trivial

/-- Splitting a subset along a predicate. -/
theorem card_split (s p : α → Prop) :
    card s = card (fun x => s x ∧ p x) + card (fun x => s x ∧ ¬ p x) := by
  obtain ⟨l, hn, hl, hs⟩ := exists_list fun x => s x ∧ p x
  obtain ⟨m, hn', hl', hs'⟩ := exists_list fun x => s x ∧ ¬ p x
  rw [← hl, ← hl', ← List.length_append]
  refine card_eq_length (List.nodup_append.2 ⟨hn, hn', ?_⟩) fun x => ?_
  · rintro a ha b hb rfl
    exact ((hs' a).1 hb).2 ((hs a).1 ha).2
  · rw [List.mem_append, hs, hs']
    exact ⟨fun h => h.elim And.left And.left, fun h => (Classical.em (p x)).elim
      (fun hp => .inl ⟨h, hp⟩) fun hp => .inr ⟨h, hp⟩⟩

/-- Union bound. -/
theorem card_or_le (s t : α → Prop) : card (fun x => s x ∨ t x) ≤ card s + card t := by
  rw [card_split (fun x => s x ∨ t x) s]
  exact Nat.add_le_add (card_mono fun x h => h.2) (card_mono fun x h => h.1.resolve_left h.2)

/-- The size of a disjoint union. -/
theorem card_or_disjoint {s t : α → Prop} (h : ∀ x, s x → ¬ t x) :
    card (fun x => s x ∨ t x) = card s + card t := by
  rw [card_split (fun x => s x ∨ t x) s]
  congr 1
  · exact card_congr fun x => ⟨And.right, fun hx => ⟨.inl hx, hx⟩⟩
  · exact card_congr fun x => ⟨fun hx => hx.1.resolve_left hx.2, fun hx => ⟨.inr hx, fun hs => h x hs hx⟩⟩

/-- A subset and its complement. -/
theorem card_compl (s : α → Prop) : card s + card (fun x => ¬ s x) = size α := by
  rw [← card_univ, card_split (fun _ => True) s]
  congr 1 <;> exact card_congr fun x => by simp

theorem card_eq_one (a : α) : card (fun x => x = a) = 1 :=
  card_eq_length (l := [a]) (by simp) (by simp)

theorem card_insert {s : α → Prop} {a : α} (h : ¬ s a) :
    card (fun x => s x ∨ x = a) = card s + 1 := by
  rw [card_or_disjoint (t := fun x => x = a) fun x hx (e : x = a) => h (e ▸ hx), card_eq_one]

theorem card_erase {s : α → Prop} {a : α} (h : s a) :
    card (fun x => s x ∧ x ≠ a) + 1 = card s := by
  rw [← card_insert (s := fun x => s x ∧ x ≠ a) (a := a) fun hx => hx.2 rfl]
  exact card_congr fun x => ⟨fun hx => hx.elim And.left (· ▸ h), fun hx =>
    (Classical.em (x = a)).elim .inr fun e => .inl ⟨hx, e⟩⟩

/-- A proper subset is smaller. -/
theorem card_lt {s t : α → Prop} (h : ∀ x, s x → t x) {a : α} (ha : t a) (hs : ¬ s a) :
    card s < card t := by
  rw [← card_erase ha]
  exact Nat.lt_succ_of_le (card_mono fun x hx => ⟨h x hx, fun e => hs (e ▸ hx)⟩)

/-- A subset of full size is everything. -/
theorem eq_of_card_le {s t : α → Prop} (h : ∀ x, s x → t x) (hc : card t ≤ card s) :
    ∀ x, t x → s x := by
  intro x hx
  apply Classical.byContradiction
  intro hs
  exact absurd (card_lt h hx hs) (Nat.not_lt.2 hc)

/-- At most one member. -/
theorem card_le_one {s : α → Prop} (h : ∀ x y, s x → s y → x = y) : card s ≤ 1 := by
  by_cases hs : ∃ a, s a
  · obtain ⟨a, ha⟩ := hs
    exact card_eq_one a ▸ card_mono fun x hx => h x a hx ha
  · rw [card_empty fun x hx => hs ⟨x, hx⟩]; exact Nat.zero_le _

end Card

/-! ## Instances -/

instance (n : Nat) : Fintype (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem size_fin (n : Nat) : size (Fin n) = n := List.length_finRange

instance : Fintype Bool := ⟨[false, true], by decide, by decide⟩

/-- Pairs over two finite types. -/
instance {α : Type u} {β : Type v} [Fintype α] [Fintype β] : Fintype (α × β) where
  elems := (Fintype.elems (α := α)).flatMap fun a => (Fintype.elems (α := β)).map fun b => (a, b)
  nodup := by
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, ?_⟩
    · exact nodup_map_of_inj Fintype.nodup fun x y _ _ e => (Prod.mk.inj e).2
    · refine (Fintype.nodup (α := α)).imp fun {a b} hab x hx y hy e => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact hab (Prod.mk.inj e).1
  complete := fun ⟨a, b⟩ => List.mem_flatMap.2
    ⟨a, Fintype.complete a, List.mem_map.2 ⟨b, Fintype.complete b, rfl⟩⟩

/-- Disjoint unions of two finite types. -/
instance {α : Type u} {β : Type v} [Fintype α] [Fintype β] : Fintype (α ⊕ β) where
  elems := (Fintype.elems (α := α)).map .inl ++ (Fintype.elems (α := β)).map .inr
  nodup := by
    refine List.nodup_append.2 ⟨nodup_map_of_inj Fintype.nodup fun x y _ _ e => Sum.inl.inj e,
      nodup_map_of_inj Fintype.nodup fun x y _ _ e => Sum.inr.inj e, ?_⟩
    intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    cases e
  complete := fun
    | .inl a => List.mem_append.2 (.inl (List.mem_map_of_mem (Fintype.complete a)))
    | .inr b => List.mem_append.2 (.inr (List.mem_map_of_mem (Fintype.complete b)))

theorem size_sum (α : Type u) (β : Type v) [Fintype α] [Fintype β] :
    size (α ⊕ β) = size α + size β := by
  simp [size, Fintype.elems]

/-- Counting a subset of a disjoint union. -/
theorem card_sum {α : Type u} {β : Type v} [Fintype α] [Fintype β] (s : α ⊕ β → Prop) :
    card s = card (fun a => s (.inl a)) + card (fun b => s (.inr b)) := by
  obtain ⟨l, hn, hl, hs⟩ := exists_list fun a => s (.inl a)
  obtain ⟨m, hn', hl', hs'⟩ := exists_list fun b => s (.inr b)
  rw [← hl, ← hl', ← List.length_map (f := Sum.inl (β := β)) (as := l),
    ← List.length_map (f := Sum.inr (α := α)) (as := m), ← List.length_append]
  refine card_eq_length (List.nodup_append.2 ⟨nodup_map_of_inj hn fun _ _ _ _ e => Sum.inl.inj e,
    nodup_map_of_inj hn' fun _ _ _ _ e => Sum.inr.inj e, ?_⟩) ?_
  · intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    cases e
  · rintro (a | b) <;> simp [hs, hs']

/-- A subtype of a finite type is finite. -/
noncomputable instance {α : Type u} [Fintype α] (p : α → Prop) : Fintype {x // p x} where
  elems := by
    classical
    exact (Fintype.elems (α := α)).filterMap fun x => if h : p x then some ⟨x, h⟩ else none
  nodup := by
    classical
    refine List.Pairwise.filterMap _ ?_ Fintype.nodup
    intro a b hab x hx y hy e
    split at hx <;> simp at hx
    split at hy <;> simp at hy
    subst hx; subst hy
    exact hab (congrArg Subtype.val e)
  complete := by
    classical
    intro x
    exact List.mem_filterMap.2 ⟨x.1, Fintype.complete _, by simp [x.2]⟩

end FiniteFieldsCyclotomy
