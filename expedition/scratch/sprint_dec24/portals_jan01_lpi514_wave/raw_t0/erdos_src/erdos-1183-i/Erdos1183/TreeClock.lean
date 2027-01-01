import Erdos1183.TreeTrace
import Mathlib.Data.Finset.Max

/-! The optional interval of an element under the cardinality clock on ideals.
The two endpoints are strict along every comparison. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α]

noncomputable def down (x : α) : Finset α := univ.filter (· ≤ x)
noncomputable def avoid (x : α) : Finset α := univ.filter (fun y => ¬ x ≤ y)
noncomputable def first (x : α) : ℕ := (down x).card
noncomputable def last (x : α) : ℕ := (avoid x).card
noncomputable def span (x : α) : ℕ := last x + 1 - first x
noncomputable def possible (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ) : Finset α :=
  univ.filter fun x => first x ≤ t
noncomputable def required (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ) : Finset α :=
  univ.filter fun x => last x < t

variable {x y : α} {i j t : ℕ} {X Y : Finset α}

@[simp] theorem mem_down : y ∈ down x ↔ y ≤ x := by simp [down]
@[simp] theorem mem_avoid : y ∈ avoid x ↔ ¬ x ≤ y := by simp [avoid]
@[simp] theorem mem_possible : x ∈ possible α t ↔ first x ≤ t := by simp [possible]
@[simp] theorem mem_required : x ∈ required α t ↔ last x < t := by simp [required]

theorem down_ideal (x : α) : IsIdeal (down x) :=
  fun _ _ h hy => mem_down.mpr (h.trans (mem_down.mp hy))

theorem avoid_ideal (x : α) : IsIdeal (avoid x) :=
  fun _ _ h hy => mem_avoid.mpr fun e => mem_avoid.mp hy (e.trans h)

theorem first_strict : StrictMono (first (α := α)) := by
  intro x y h
  apply card_lt_card
  exact ⟨fun _ hx => mem_down.mpr ((mem_down.mp hx).trans h.le),
         fun hs => h.not_ge (mem_down.mp (hs (mem_down.mpr le_rfl)))⟩

theorem last_strict : StrictMono (last (α := α)) := by
  intro x y h
  apply card_lt_card
  refine ⟨fun _ hx => mem_avoid.mpr fun e => mem_avoid.mp hx (h.le.trans e), ?_⟩
  exact fun hs => mem_avoid.mp (hs (mem_avoid.mpr h.not_ge)) le_rfl

theorem first_le_succ_last (x : α) : first x ≤ last x + 1 := by
  have hs : down x ⊆ insert x (avoid x) := by
    intro y hy
    by_cases he : x ≤ y
    · exact mem_insert.mpr (Or.inl (le_antisymm (mem_down.mp hy) he))
    · exact mem_insert.mpr (Or.inr (mem_avoid.mpr he))
  simpa [first,last] using card_le_card hs

theorem possible_mono (α : Type*) [PartialOrder α] [Fintype α] :
    Monotone (possible α) :=
  fun _ _ h _ hx => mem_possible.mpr ((mem_possible.mp hx).trans h)

theorem required_mono (α : Type*) [PartialOrder α] [Fintype α] :
    Monotone (required α) :=
  fun _ _ h _ hx => mem_required.mpr ((mem_required.mp hx).trans_le h)

theorem possible_ideal (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ) :
    IsIdeal (possible α t) :=
  fun _ _ h hy => mem_possible.mpr ((first_strict.monotone h).trans (mem_possible.mp hy))

theorem required_ideal (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ) :
    IsIdeal (required α t) :=
  fun _ _ h hy => mem_required.mpr ((last_strict.monotone h).trans_lt (mem_required.mp hy))

theorem required_possible (α : Type*) [PartialOrder α] [Fintype α] (h : i ≤ j) :
    required α i ⊆ possible α j :=
  fun x hx => mem_possible.mpr ((first_le_succ_last x).trans
    ((Nat.succ_le_of_lt (mem_required.mp hx)).trans h))

theorem ideal_in_box (hX : IsIdeal X) (ht : X.card = t) :
    X ∈ box (required α t) (possible α t) := by
  refine mem_box.mpr ⟨hX,?_,?_⟩
  · intro x hx
    by_contra hn
    have hs : X ⊆ avoid x := fun _ hy => mem_avoid.mpr fun e => hn (hX e hy)
    exact (mem_required.mp hx).not_ge (ht ▸ card_le_card hs)
  · intro x hx
    have hs : down x ⊆ X := fun _ hy => hX (mem_down.mp hy) hx
    exact mem_possible.mpr (ht ▸ card_le_card hs)


/-- Add a single element without overshooting any specified upper ideal. -/
theorem add_one (hi : IsIdeal X) (hu : IsIdeal Y) (h : X ⊆ Y) (hlt : X.card < Y.card) :
    ∃ Z ∈ box X Y, Z.card = X.card + 1 := by
  obtain ⟨x,hx,hmin⟩ := (Y \ X).exists_min_image first (sdiff_nonempty_of_card_lt_card hlt)
  obtain ⟨hy,hx'⟩ := mem_sdiff.mp hx
  refine ⟨insert x X,mem_box.mpr ⟨?_,subset_insert _ _,insert_subset hy h⟩,
          card_insert_of_notMem hx'⟩
  intro a b hab hb
  rcases mem_insert.mp hb with hbx|hb
  · subst b
    by_cases he : a = x
    · exact mem_insert.mpr (Or.inl he)
    by_cases ha : a ∈ X
    · exact mem_insert.mpr (Or.inr ha)
    have hle := hmin a (mem_sdiff.mpr ⟨hu hab hy,ha⟩)
    exact False.elim ((first_strict (lt_of_le_of_ne hab he)).not_ge hle)
  · exact mem_insert.mpr (Or.inr (hi hab hb))

/-- A saturated increasing chain of ideals starting at X and ending at Y. -/
theorem reference_chain (hi : IsIdeal X) (hu : IsIdeal Y) (h : X ⊆ Y) :
    ∃ J : ℕ → Finset α, Monotone J ∧ ∀ t, J t ∈ box X Y ∧
      (J t).card = min (X.card+t) Y.card := by
  let step (Z : Finset α) :=
    if ha : ∃ W ∈ box Z Y, W.card = Z.card + 1 then ha.choose else Z
  have inc (Z) : Z ⊆ step Z := by
    dsimp [step]
    split
    · rename_i ha
      exact (mem_box.mp ha.choose_spec.1).2.1
    · exact Subset.rfl
  let J (t : ℕ) := Nat.rec (motive := fun _ => Finset α) X (fun _ Z => step Z) t
  refine ⟨J,monotone_nat_of_le_succ (fun t => inc (J t)),?_⟩
  intro t
  induction t with
  | zero =>
    exact ⟨mem_box.mpr ⟨hi, Subset.rfl, h⟩,(min_eq_left (card_le_card h)).symm⟩
  | succ t ih =>
    obtain ⟨ha,hcard⟩ := ih
    obtain ⟨hp,hq,hr⟩ := mem_box.mp ha
    change step (J t) ∈ box X Y ∧ (step (J t)).card = _
    dsimp only [step]
    split
    · rename_i he
      obtain ⟨h1,h2⟩ := he.choose_spec
      obtain ⟨h3,h4,h5⟩ := mem_box.mp h1
      refine ⟨mem_box.mpr ⟨h3,hq.trans h4,h5⟩,?_⟩
      have := card_le_card h5
      omega
    · rename_i hn
      refine ⟨ha,?_⟩
      have hl : ¬ (J t).card < Y.card := fun hlt => hn (add_one hp hu hr hlt)
      omega


theorem exists_between (hi : IsIdeal X) (hu : IsIdeal Y) (h : X ⊆ Y)
    (hl : X.card ≤ t) (hr : t ≤ Y.card) :
    ∃ Z ∈ box X Y, Z.card = t := by
  obtain ⟨J,_,hJ⟩ := reference_chain hi hu h
  exact ⟨J (t-X.card),(hJ _).1,by rw [(hJ _).2]; omega⟩

theorem levels_nonempty (α : Type*) [PartialOrder α] [Fintype α] (ht : t ≤ Fintype.card α) :
    ∃ X : Finset α, IsIdeal X ∧ X.card = t := by
  have h0 : IsIdeal (∅ : Finset α) := by intro a b h hb; simp at hb
  have h1 : IsIdeal (univ : Finset α) := fun _ _ _ _ => mem_univ _
  obtain ⟨X,hX,he⟩ := exists_between h0 h1 (empty_subset _) (by simp) (by simpa using ht)
  exact ⟨X,(mem_box.mp hX).1,he⟩

theorem possible_realized (ht : t ≤ Fintype.card α) (hx : x ∈ possible α t) :
    ∃ X : Finset α, IsIdeal X ∧ X.card = t ∧ x ∈ X := by
  have h1 : IsIdeal (univ : Finset α) := fun _ _ _ _ => mem_univ _
  obtain ⟨X,hX,he⟩ := exists_between (down_ideal x) h1 (subset_univ _) (mem_possible.mp hx)
    (by simpa using ht)
  exact ⟨X,(mem_box.mp hX).1,he,(mem_box.mp hX).2.1 (mem_down.mpr le_rfl)⟩

theorem optional_omitted (hx : x ∉ required α t) :
    ∃ X : Finset α, IsIdeal X ∧ X.card = t ∧ x ∉ X := by
  have h0 : IsIdeal (∅ : Finset α) := by intro a b h hb; simp at hb
  have hl : t ≤ (avoid x).card := le_of_not_gt (fun h => hx (mem_required.mpr h))
  obtain ⟨X,hX,he⟩ := exists_between h0 (avoid_ideal x) (empty_subset _) (by simp) hl
  exact ⟨X,(mem_box.mp hX).1,he,fun ha => (mem_avoid.mp ((mem_box.mp hX).2.2 ha)) le_rfl⟩



theorem reference (α : Type*) [PartialOrder α] [Fintype α] :
    ∃ J : ℕ → Finset α, Monotone J ∧ ∀ t, t ≤ Fintype.card α →
      IsIdeal (J t) ∧ (J t).card = t := by
  have h0 : IsIdeal (∅ : Finset α) := by intro a b h hb; simp at hb
  have h1 : IsIdeal (univ : Finset α) := fun _ _ _ _ => mem_univ _
  obtain ⟨J,hJ,he⟩ := reference_chain h0 h1 (empty_subset _)
  refine ⟨J,hJ,fun t ht => ⟨(mem_box.mp (he t).1).1,?_⟩⟩
  simpa [min_eq_left ht] using (he t).2

theorem card_required (α : Type*) [PartialOrder α] [Fintype α] (ht : t ≤ Fintype.card α) :
    (required α t).card ≤ t := by
  obtain ⟨X,hX,h⟩ := levels_nonempty α ht
  exact (card_le_card (mem_box.mp (ideal_in_box hX h)).2.1).trans h.le

theorem card_possible (α : Type*) [PartialOrder α] [Fintype α] (ht : t ≤ Fintype.card α) :
    t ≤ (possible α t).card := by
  obtain ⟨X,hX,h⟩ := levels_nonempty α ht
  exact h.ge.trans (card_le_card (mem_box.mp (ideal_in_box hX h)).2.2)

theorem clock_paths (α : Type u) [PartialOrder α] [Fintype α] (T : ℕ) :
    ∃ (Ω : Type u) (s : Finset Ω) (p : Ω → ℕ → Finset α),
      PathLaw (required α) (possible α) T s p := by
  apply pathLaw_exists _ _ (required_mono α) (possible_mono α)
  exact fun t _ => ⟨required α t,mem_box.mpr
    ⟨required_ideal _ _,Subset.rfl,required_possible _ le_rfl⟩⟩

variable [DecidableEq α]

noncomputable def optional (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (t : ℕ) :
    Finset α := possible α t \ required α t

@[simp] theorem mem_optional : x ∈ optional α t ↔ first x ≤ t ∧ t ≤ last x := by
  simp [optional]

/-- Uniform cap on the number of optional elements at every time. -/
def Cap (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (A : ℕ) : Prop :=
  ∀ t, t ≤ Fintype.card α → (optional α t).card ≤ A

variable {A : ℕ}

theorem Cap.gap (h : Cap α A) (ht : t ≤ Fintype.card α) :
    (possible α t).card ≤ (required α t).card + A := by
  have h' := h t ht
  rw [optional,card_sdiff_of_subset (required_possible α le_rfl)] at h'
  omega

theorem Cap.near (h : Cap α A) (ht : t ≤ Fintype.card α)
    (hx : X ∈ box (required α t) (possible α t)) :
    t ≤ X.card + A ∧ X.card ≤ t + A := by
  obtain ⟨_,h1,h2⟩ := mem_box.mp hx
  have h3 := h.gap ht
  have h4 := card_required α ht
  have h5 := card_possible α ht
  have h6 := card_le_card h1
  have h7 := card_le_card h2
  omega

theorem Cap.wider (h : Cap α A) (ht : t ≤ Fintype.card α)
    (hx : X ∈ box (required α t) (possible α t))
    (hs : t+2*A+1 ≤ j) (hj : j ≤ Fintype.card α)
    (hy : Y ∈ box (required α j) (possible α j)) : X.card < Y.card := by
  have h1 := h.near ht hx
  have h2 := h.near hj hy
  omega

end Erdos1183.Tree

