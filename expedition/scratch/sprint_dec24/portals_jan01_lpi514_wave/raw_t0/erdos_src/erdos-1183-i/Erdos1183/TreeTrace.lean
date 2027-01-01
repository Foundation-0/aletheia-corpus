import Erdos1183.TreePath

/-! Traces of ideals on induced subposets, projection, and products. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {A B C U X Y : Finset α}

noncomputable def traces (S : Finset α) : Finset (Finset α) :=
  (ideals α).image (· ∩ S)

theorem trace_of_ideal (A : Finset α) (h : IsIdeal X) : X ∩ A ∈ traces A :=
  mem_image.mpr ⟨X, mem_ideals.mpr h, rfl⟩

theorem mem_traces :
    X ∈ traces A ↔ X ⊆ A ∧ ∀ ⦃x y : α⦄, x ∈ A → y ∈ X → x ≤ y → x ∈ X := by
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp h
    exact ⟨inter_subset_right, fun x y hx hy hxy =>
      mem_inter.mpr ⟨(mem_ideals.mp hY) hxy (mem_inter.mp hy).1, hx⟩⟩
  · rintro ⟨hs,h⟩
    let Y := Finset.univ.filter fun x => ∃ y ∈ X, x ≤ y
    have hY : IsIdeal Y := by
      intro a b hab hb
      obtain ⟨c,hc,hbc⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _, c, hc, hab.trans hbc⟩
    have he : Y ∩ A = X := by
      ext x
      constructor
      · intro hx
        obtain ⟨hy,ha⟩ := mem_inter.mp hx
        obtain ⟨z,hz,hxz⟩ := (mem_filter.mp hy).2
        exact h ha hz hxz
      · exact fun hx => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, x, hx, le_rfl⟩, hs hx⟩
    exact mem_image.mpr ⟨Y, mem_ideals.mpr hY, he⟩

theorem trace_empty (A : Finset α) : ∅ ∈ traces A := by
  rw [mem_traces]
  simp

theorem trace_nonempty (A : Finset α) : (traces A).Nonempty := ⟨_, trace_empty A⟩

theorem trace_full (A : Finset α) : A ∈ traces A :=
  mem_traces.mpr ⟨Subset.rfl, fun _ _ hx _ _ => hx⟩

theorem trace_restrict (h : A ⊆ B) (hX : X ∈ traces B) : X ∩ A ∈ traces A := by
  obtain ⟨_, iX⟩ := mem_traces.mp hX
  exact mem_traces.mpr ⟨inter_subset_right, fun _ _ hx hy hxy =>
    mem_inter.mpr ⟨iX (h hx) (mem_inter.mp hy).1 hxy, hx⟩⟩

theorem trace_card_mono (h : A ⊆ B) : (traces A).card ≤ (traces B).card := by
  refine card_le_card_of_surjOn (fun X => X ∩ A) ?_
  intro X hX
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
  refine ⟨Y ∩ B, trace_of_ideal B (mem_ideals.mp hY), ?_⟩
  change Y ∩ B ∩ A = Y ∩ A
  rw [inter_assoc, inter_eq_right.mpr h]



/-- Complete incomparability across the two sets. -/
def Apart (A B : Finset α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ A → y ∈ B → ¬ x ≤ y ∧ ¬ y ≤ x

omit [Fintype α] [DecidableEq α] in
theorem Apart.symm (h : Apart A B) : Apart B A :=
  fun _ _ hx hy => (h hy hx).symm

omit [Fintype α] [DecidableEq α] in
theorem Apart.disjoint (h : Apart A B) : Disjoint A B :=
  disjoint_left.mpr fun _ hx hy => (h hx hy).1 le_rfl

theorem Apart.trace_pair (h : Apart A B) (ha : X ∈ traces A) (hb : Y ∈ traces B) :
    X ∪ Y ∈ traces (A ∪ B) := by
  obtain ⟨sa,ia⟩ := mem_traces.mp ha
  obtain ⟨sb,ib⟩ := mem_traces.mp hb
  refine mem_traces.mpr ⟨union_subset_union sa sb, ?_⟩
  intro x y hx hy hxy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact mem_union_left _ (ia hx hy hxy)
  · exact False.elim ((h hx (sb hy)).1 hxy)
  · exact False.elim ((h (sa hy) hx).2 hxy)
  · exact mem_union_right _ (ib hx hy hxy)

theorem Apart.trace_pair_left (h : Apart A B) (ha : X ∈ traces A) (hb : Y ∈ traces B) :
    (X ∪ Y) ∩ A = X := by
  have sa := (mem_traces.mp ha).1
  have sb := (mem_traces.mp hb).1
  ext x
  constructor
  · intro hx
    obtain ⟨hu,hx⟩ := mem_inter.mp hx
    exact (mem_union.mp hu).elim id (fun hz => False.elim ((h hx (sb hz)).1 le_rfl))
  · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx, sa hx⟩

theorem Apart.trace_pair_right (h : Apart A B) (ha : X ∈ traces A) (hb : Y ∈ traces B) :
    (X ∪ Y) ∩ B = Y := by
  rw [union_comm]
  exact h.symm.trace_pair_left hb ha

theorem trace_pair_split (h : X ∈ traces (A ∪ B)) : (X ∩ A) ∪ (X ∩ B) = X := by
  rw [← inter_union_distrib_left]
  exact inter_eq_left.mpr (mem_traces.mp h).1

theorem Apart.card_traces (h : Apart A B) :
    (traces (A ∪ B)).card = (traces A).card * (traces B).card := by
  rw [← card_product]
  refine card_nbij' (fun X => (X ∩ A, X ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · exact fun _ hx => mem_product.mpr ⟨trace_restrict subset_union_left hx,
      trace_restrict subset_union_right hx⟩
  · exact fun _ hx => h.trace_pair (mem_product.mp hx).1 (mem_product.mp hx).2
  · exact fun _ hx => trace_pair_split hx
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact Prod.ext (h.trace_pair_left hx hy) (h.trace_pair_right hx hy)


theorem Apart.expect_trace (h : Apart A B) (f : Finset α → ℝ) :
    (𝔼 X ∈ traces (A ∪ B), f (X ∩ A)) = 𝔼 X ∈ traces A, f X := by
  calc
    _ = 𝔼 p ∈ traces A ×ˢ traces B, f p.1 := by
      refine expect_nbij' (fun X => (X ∩ A, X ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
      · exact fun _ hx => mem_product.mpr ⟨trace_restrict subset_union_left hx,
          trace_restrict subset_union_right hx⟩
      · exact fun _ hx => h.trace_pair (mem_product.mp hx).1 (mem_product.mp hx).2
      · exact fun _ hx => trace_pair_split hx
      · intro p hp
        obtain ⟨hx,hy⟩ := mem_product.mp hp
        exact Prod.ext (h.trace_pair_left hx hy) (h.trace_pair_right hx hy)
      · exact fun _ _ => rfl
    _ = _ := by
      rw [expect_product]
      exact expect_congr rfl fun x _ => expect_const (trace_nonempty B) (f x)

theorem trace_double (h : A ⊆ B) {x : α} (hx : x ∈ B) (ha : Apart A {x}) :
    2 * (traces A).card ≤ (traces B).card := by
  have hsub : A ∪ {x} ⊆ B := union_subset h (singleton_subset_iff.mpr hx)
  apply le_trans _ (trace_card_mono hsub)
  rw [ha.card_traces, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  have hcard : ({∅, {x}} : Finset (Finset α)).card = 2 := by simp
  rw [← hcard]
  refine card_le_card ?_
  intro z hz
  rcases mem_insert.mp hz with he|he
  · rw [he]
    exact trace_empty _
  · rw [mem_singleton.mp he]
    exact trace_full _


theorem box_trace (h : X ∈ box C U) : X \ C ∈ traces (U \ C) := by
  obtain ⟨hx,_,hxu⟩ := mem_box.mp h
  have he : X ∩ (U \ C) = X \ C := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hxu h.1,h.2⟩⟩
  rw [← he]
  exact trace_of_ideal _ hx

theorem trace_box (ic : IsIdeal C) (iu : IsIdeal U) (hcu : C ⊆ U)
    (h : X ∈ traces (U \ C)) : C ∪ X ∈ box C U := by
  obtain ⟨hs,hi⟩ := mem_traces.mp h
  refine mem_box.mpr ⟨?_,subset_union_left,union_subset hcu (hs.trans sdiff_subset)⟩
  intro x y hxy hy
  rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (ic hxy hy)
  · by_cases hc : x ∈ C
    · exact mem_union_left _ hc
    · have hu := iu hxy (mem_sdiff.mp (hs hy)).1
      exact mem_union_right _ (hi (mem_sdiff.mpr ⟨hu,hc⟩) hy hxy)

theorem box_reassemble (h : X ∈ box C U) : C ∪ (X \ C) = X := by
  rw [union_sdiff_self_eq_union,union_eq_right.mpr (mem_box.mp h).2.1]

theorem trace_reassemble (h : X ∈ traces (U \ C)) : (C ∪ X) \ C = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨hu,hc⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hu).resolve_left hc
  · exact fun hx => mem_sdiff.mpr ⟨mem_union_right _ hx,
      (mem_sdiff.mp ((mem_traces.mp h).1 hx)).2⟩

theorem card_box (ic : IsIdeal C) (iu : IsIdeal U) (hcu : C ⊆ U) :
    (box C U).card = (traces (U \ C)).card :=
  card_nbij' (fun X => X \ C) (fun Y => C ∪ Y)
    (fun _ hx => box_trace hx) (fun _ hy => trace_box ic iu hcu hy)
    (fun _ hx => box_reassemble hx) (fun _ hy => trace_reassemble hy)

theorem box_expect (ic : IsIdeal C) (iu : IsIdeal U) (hcu : C ⊆ U) (f : Finset α → ℝ) :
    (𝔼 X ∈ box C U, f (X \ C)) = 𝔼 Y ∈ traces (U \ C), f Y :=
  expect_nbij' (fun X => X \ C) (fun Y => C ∪ Y)
    (fun _ hx => box_trace hx) (fun _ hy => trace_box ic iu hcu hy)
    (fun _ hx => box_reassemble hx) (fun _ hy => trace_reassemble hy)
    (fun _ _ => rfl)


/-- A factor of an ideal interval that is independent of all other choices. -/
structure Factor (C U A : Finset α) : Prop where
  low : IsIdeal C
  high : IsIdeal U
  le : C ⊆ U
  sub : A ⊆ U \ C
  apart : Apart A ((U \ C) \ A)

omit [Fintype α] in
theorem Factor.parts (h : Factor C U A) : A ∪ ((U \ C) \ A) = U \ C := by
  rw [union_sdiff_self_eq_union, union_eq_right.mpr h.sub]

theorem Factor.card (h : Factor C U A) :
    (box C U).card = (traces A).card * (traces ((U \ C) \ A)).card := by
  rw [card_box h.low h.high h.le, ← h.apart.card_traces, h.parts]

theorem Factor.uniform (h : Factor C U A) (f : Finset α → ℝ) :
    (𝔼 X ∈ box C U, f (X ∩ A)) = 𝔼 Y ∈ traces A, f Y := by
  have h1 := box_expect h.low h.high h.le (fun X => f (X ∩ A))
  have h2 := h.apart.expect_trace f
  rw [h.parts] at h2
  refine Eq.trans ?_ (h1.trans h2)
  refine expect_congr rfl fun X _ => congrArg f ?_
  ext x
  simp only [mem_inter, mem_sdiff]
  exact ⟨fun hx => ⟨⟨hx.1, (mem_sdiff.mp (h.sub hx.2)).2⟩,hx.2⟩,
    fun hx => ⟨hx.1.1,hx.2⟩⟩

variable {l r : ℕ → Finset α} {T : ℕ} {Ω : Type*} {s : Finset Ω}
    {p : Ω → ℕ → Finset α} {a b : ℕ}

theorem PathLaw.on_factor (h : PathLaw l r T s p) (ha : a ≤ T)
    (hf : Factor (l a) (r a) A) (f : Finset α → ℝ) :
    (𝔼 w ∈ s, f (p w a ∩ A)) = 𝔼 X ∈ traces A, f X :=
  (h.uniform a ha (fun X => f (X ∩ A))).trans (hf.uniform f)

theorem PathLaw.same_factor (h : PathLaw l r T s p) (hab : a ≤ b) (hb : b ≤ T)
    (ha' : Factor (l a) (r a) A) (hb' : Factor (l b) (r b) A)
    {w : Ω} (hw : w ∈ s) : p w a ∩ A = p w b ∩ A := by
  have hs : ∀ v ∈ s, p v a ∩ A ⊆ p v b ∩ A :=
    fun v hv => inter_subset_inter (h.increasing v hv hab) Subset.rfl
  let f (X : Finset α) := (X.card : ℝ)
  have he := (h.on_factor (hab.trans hb) ha' f).trans (h.on_factor hb hb' f).symm
  by_contra hn
  have hlt : (𝔼 v ∈ s, f (p v a ∩ A)) < 𝔼 v ∈ s, f (p v b ∩ A) := by
    apply expect_lt_expect
    · exact fun v hv => Nat.cast_le.mpr (card_le_card (hs v hv))
    · refine ⟨w,hw, Nat.cast_lt.mpr (card_lt_card ⟨hs w hw, ?_⟩)⟩
      exact fun hi => hn (Subset.antisymm (hs w hw) hi)
  exact ne_of_lt hlt he

end Erdos1183.Tree

