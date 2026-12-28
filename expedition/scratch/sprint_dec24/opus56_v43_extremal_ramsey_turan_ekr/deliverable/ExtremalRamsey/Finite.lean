/-!
# Finite types, cardinality of subsets, finite sums, extreme values

A subset of a type is a predicate `α → Prop`. A finite type is a type with a duplicate-free list of
all its elements. This file contains the counting tools used everywhere else.
-/

namespace ExtremalRamsey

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

/-! ## Pigeonhole for colourings -/

/-- A map into `Fin k`, or into numbers below `k`, that is injective on `s` gives `card s ≤ k`. -/
theorem card_le_of_colour {α : Type u} [Fintype α] {s : α → Prop} {k : Nat} (f : α → Nat)
    (hk : ∀ x, s x → f x < k) (hf : ∀ x y, s x → s y → f x = f y → x = y) : card s ≤ k := by
  have : card s ≤ card (fun _ : Fin k => True) :=
    card_le_of_rel (fun x (i : Fin k) => f x = i.1) (fun x hx => ⟨⟨f x, hk x hx⟩, trivial, rfl⟩)
      fun x x' i hx hx' h h' => hf x x' hx hx' (h.trans h'.symm)
  rwa [card_univ, size_fin] at this

/-- An injective colouring of a `k`-element set by numbers below `k` uses every colour. -/
theorem colour_surj {α : Type u} [Fintype α] {s : α → Prop} {k : Nat} (f : α → Nat)
    (hk : ∀ x, s x → f x < k) (hf : ∀ x y, s x → s y → f x = f y → x = y) (hc : card s = k)
    {i : Nat} (hi : i < k) : ∃ x, s x ∧ f x = i := by
  apply Classical.byContradiction
  intro hn
  have h1 : card s ≤ card (fun j : Fin k => True ∧ j ≠ ⟨i, hi⟩) :=
    card_le_of_rel (fun x (j : Fin k) => f x = j.1)
      (fun x hx => ⟨⟨f x, hk x hx⟩, ⟨trivial, fun e => hn ⟨x, hx, congrArg Fin.val e⟩⟩, rfl⟩)
      fun x x' j hx hx' h h' => hf x x' hx hx' (h.trans h'.symm)
  have h2 := card_erase (s := fun _ : Fin k => True) (a := ⟨i, hi⟩) trivial
  rw [card_univ, size_fin] at h2
  omega

/-- The members of a finite subset can be numbered from `0` to `card s - 1`. -/
theorem exists_numbering {α : Type u} [Fintype α] (s : α → Prop) :
    ∃ f : α → Nat, (∀ x, s x → f x < card s) ∧ ∀ x y, s x → s y → f x = f y → x = y := by
  classical
  obtain ⟨l, _, hl, hs⟩ := exists_list s
  refine ⟨fun x => l.idxOf x, fun x hx => hl ▸ List.idxOf_lt_length_of_mem ((hs x).2 hx), ?_⟩
  intro x y hx hy e
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hs x).2 hx))
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hs y).2 hy))
  simp only at e
  rw [← h1, ← h2]
  simp only [e]

/-! ## Finite sums -/

/-- The sum of a natural-number function over a finite type. -/
def sum {α : Type u} [Fintype α] (f : α → Nat) : Nat := ((Fintype.elems (α := α)).map f).sum

theorem list_sum_add {α : Type u} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_mono {α : Type u} {l : List α} {f g : α → Nat} (h : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (.head _)) (ih fun x hx => h x (.tail _ hx))

theorem list_sum_const {α : Type u} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem list_sum_mul {α : Type u} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem list_sum_congr {α : Type u} {l : List α} {f g : α → Nat} (h : ∀ x, x ∈ l → f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-- Exchanging two finite sums over lists. -/
theorem list_sum_comm {α : Type u} {β : Type v} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map fun b => f a b).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => exact ((list_sum_const m 0).trans (Nat.mul_zero _)).symm
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, list_sum_add]

/-- Counting as a sum of zeros and ones. -/
theorem list_length_filter {α : Type u} (l : List α) (s : α → Prop) [DecidablePred s] :
    (l.filter fun x => decide (s x)).length = (l.map fun x => if s x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : s a <;> simp [h, ih] <;> omega

section Sum

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

theorem sum_add (f g : α → Nat) : sum (fun x => f x + g x) = sum f + sum g := list_sum_add _ f g

theorem sum_mono {f g : α → Nat} (h : ∀ x, f x ≤ g x) : sum f ≤ sum g :=
  list_sum_mono fun x _ => h x

theorem sum_congr {f g : α → Nat} (h : ∀ x, f x = g x) : sum f = sum g := by rw [funext h]

theorem sum_const (c : Nat) : sum (fun _ : α => c) = size α * c := list_sum_const _ c

theorem sum_mul (c : Nat) (f : α → Nat) : sum (fun x => c * f x) = c * sum f := list_sum_mul _ f c

theorem sum_comm (f : α → β → Nat) : sum (fun a => sum fun b => f a b) = sum fun b => sum fun a => f a b :=
  list_sum_comm _ _ f

open Classical in
theorem card_eq_sum (s : α → Prop) : card s = sum fun x => if s x then 1 else 0 :=
  list_length_filter _ s

/-- Double counting of a relation between two finite types. -/
theorem double_count (R : α → β → Prop) :
    sum (fun a => card fun b => R a b) = sum fun b => card fun a => R a b := by
  classical
  simp only [card_eq_sum]
  exact sum_comm _

open Classical in
/-- Summing a constant over a subset. -/
theorem sum_ite_const (s : α → Prop) (c : Nat) : sum (fun x => if s x then c else 0) = c * card s := by
  rw [card_eq_sum, ← sum_mul]
  exact sum_congr fun x => by split <;> simp

/-- A sum with a single nonzero term. -/
theorem sum_single (a : α) (f : α → Nat) (h : ∀ x, x ≠ a → f x = 0) : sum f = f a := by
  classical
  have : sum f = sum fun x => if x = a then f a else 0 := sum_congr fun x => by
    by_cases e : x = a
    · simp [e]
    · simp [e, h x e]
  rw [this, sum_ite_const, card_eq_one, Nat.mul_one]

theorem le_sum (a : α) (f : α → Nat) : f a ≤ sum f := by
  classical
  have := sum_single a (fun x => if x = a then f x else 0) fun x h => by simp [h]
  simp only [↓reduceIte] at this
  rw [← this]
  exact sum_mono fun x => by split <;> omega

end Sum

/-! ## Greatest and least values -/

/-- `n` satisfies `p`, and nothing larger does. -/
def IsGreatest (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ m, p m → m ≤ n

/-- `n` satisfies `p`, and nothing smaller does. -/
def IsLeast (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ m, p m → n ≤ m

open Classical in
/-- The greatest number with property `p`, or `0` when there is none. -/
noncomputable def greatest (p : Nat → Prop) : Nat := if h : ∃ n, IsGreatest p n then h.choose else 0

open Classical in
/-- The least number with property `p`, or `0` when there is none. -/
noncomputable def least (p : Nat → Prop) : Nat := if h : ∃ n, IsLeast p n then h.choose else 0

theorem greatest_eq {p : Nat → Prop} {n : Nat} (h : IsGreatest p n) : greatest p = n := by
  have he : ∃ n, IsGreatest p n := ⟨n, h⟩
  simp only [greatest, he, ↓reduceDIte]
  exact Nat.le_antisymm (h.2 _ he.choose_spec.1) (he.choose_spec.2 _ h.1)

theorem least_eq {p : Nat → Prop} {n : Nat} (h : IsLeast p n) : least p = n := by
  have he : ∃ n, IsLeast p n := ⟨n, h⟩
  simp only [least, he, ↓reduceDIte]
  exact Nat.le_antisymm (he.choose_spec.2 _ h.1) (h.2 _ he.choose_spec.1)

/-- A bounded property that holds somewhere has a greatest instance. -/
theorem isGreatest_greatest {p : Nat → Prop} {b n₀ : Nat} (h₀ : p n₀) (hb : ∀ n, p n → n ≤ b) :
    IsGreatest p (greatest p) := by
  have key : ∀ d n, p n → b - n = d → ∃ m, IsGreatest p m := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro n hn e
      by_cases h : ∃ m, p m ∧ n < m
      · obtain ⟨m, hm, hlt⟩ := h
        have := hb m hm
        exact ih (b - m) (by omega) m hm rfl
      · exact ⟨n, hn, fun m hm => Nat.not_lt.1 fun hlt => h ⟨m, hm, hlt⟩⟩
  obtain ⟨m, hm⟩ := key _ n₀ h₀ rfl
  rw [greatest_eq hm]; exact hm

/-- A property that holds somewhere has a least instance. -/
theorem isLeast_least {p : Nat → Prop} {n₀ : Nat} (h₀ : p n₀) : IsLeast p (least p) := by
  have key : ∀ n, p n → ∃ m, IsLeast p m := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases h : ∃ m, p m ∧ m < n
      · obtain ⟨m, hm, hlt⟩ := h
        exact ih m hlt hm
      · exact ⟨n, hn, fun m hm => Nat.not_lt.1 fun hlt => h ⟨m, hm, hlt⟩⟩
  obtain ⟨m, hm⟩ := key n₀ h₀
  rw [least_eq hm]; exact hm

/-! ## Binomial coefficients and subsets -/

/-- The binomial coefficient, by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose, choose_eq_zero (Nat.lt_of_succ_lt_succ h), choose_eq_zero (Nat.lt_of_succ_lt h)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose, choose_self n, choose_eq_zero (Nat.lt_succ_self n)]

/-- All subsets of the members of a list. -/
def subsets {α : Type u} : List α → List (α → Prop)
  | [] => [fun _ => False]
  | a :: l => subsets l ++ (subsets l).map fun A x => A x ∨ x = a

theorem mem_subsets {α : Type u} {l : List α} {A : α → Prop} :
    A ∈ subsets l ↔ ∀ x, A x → x ∈ l := by
  induction l generalizing A with
  | nil =>
    simp only [subsets, List.mem_singleton, List.not_mem_nil]
    exact ⟨fun h x hx => by rw [h] at hx; exact hx, fun h => funext fun x => propext ⟨h x, False.elim⟩⟩
  | cons a l ih =>
    simp only [subsets, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (h | ⟨B, hB, rfl⟩) x hx
      · exact .inr (ih.1 h x hx)
      · exact hx.symm.imp id (ih.1 hB x)
    · intro h
      by_cases ha : A a
      · refine .inr ⟨fun x => A x ∧ x ≠ a, ih.2 fun x hx => (h x hx.1).resolve_left hx.2, ?_⟩
        exact funext fun x => propext ⟨fun hx => hx.elim And.left (· ▸ ha), fun hx =>
          (Classical.em (x = a)).elim .inr fun e => .inl ⟨hx, e⟩⟩
      · exact .inl (ih.2 fun x hx => (h x hx).resolve_left fun e => ha (e ▸ hx))

theorem nodup_subsets {α : Type u} {l : List α} (h : l.Nodup) : (subsets l).Nodup := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have hnot : ∀ A, A ∈ subsets l → ¬ A a := fun A hA ha => h.1 (mem_subsets.1 hA a ha)
    refine List.nodup_append.2 ⟨ih h.2, nodup_map_of_inj (ih h.2) fun A B hA hB e => ?_, ?_⟩
    · funext x
      by_cases hx : x = a
      · subst hx; exact propext ⟨fun h => absurd h (hnot A hA), fun h => absurd h (hnot B hB)⟩
      · have := congrFun e x
        simpa [hx] using this
    · rintro A hA B hB rfl
      obtain ⟨C, _, rfl⟩ := List.mem_map.1 hB
      exact hnot _ hA (.inr rfl)

/-- The subsets of a finite type form a finite type. -/
instance {α : Type u} [Fintype α] : Fintype (α → Prop) :=
  ⟨subsets Fintype.elems, nodup_subsets Fintype.nodup, fun _ => mem_subsets.2 fun x _ =>
    Fintype.complete x⟩

theorem length_subsets {α : Type u} (l : List α) : (subsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [subsets, List.length_append, List.length_map, ih, List.length_cons]; omega

/-- An `n`-element set has `C(n, k)` subsets with `k` elements. -/
theorem card_layer (α : Type u) [Fintype α] (k : Nat) :
    card (fun A : α → Prop => card A = k) = choose (size α) k := by
  classical
  have key : ∀ (l : List α), l.Nodup → ∀ k,
      ((subsets l).filter fun A => decide (card A = k)).length = choose l.length k := by
    intro l
    induction l with
    | nil =>
      intro _ k
      have : card (fun _ : α => False) = 0 := card_empty fun _ h => h
      cases k <;> simp [subsets, this, choose]
    | cons a l ih =>
      intro h k
      rw [List.nodup_cons] at h
      have hins : ∀ A, A ∈ subsets l → card (fun x => A x ∨ x = a) = card A + 1 := fun A hA =>
        card_insert (s := A) fun ha => h.1 (mem_subsets.1 hA a ha)
      have hmap : ((subsets l).map fun A x => A x ∨ x = a).filter (fun A => decide (card A = k)) =
          ((subsets l).filter fun A => decide (card A + 1 = k)).map fun A x => A x ∨ x = a := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun A hA => ?_
        simp only [Function.comp, hins A hA]
      rw [subsets, List.filter_append, List.length_append, hmap, List.length_map, ih h.2]
      cases k with
      | zero => simp [choose]
      | succ k =>
        simp only [Nat.add_right_cancel_iff, List.length_cons, choose]
        rw [ih h.2, Nat.add_comm]
  rw [card_eq_length (l := (subsets Fintype.elems).filter fun A : α → Prop => decide (card A = k))
    ((nodup_subsets Fintype.nodup).filter _) fun A => ?_, key _ Fintype.nodup k]
  · rfl
  · rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨mem_subsets.2 fun x _ => Fintype.complete x, h⟩⟩

end ExtremalRamsey
