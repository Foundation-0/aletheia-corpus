import Erdos1183.TreeOrigin

/-! The clean-index selection on arbitrary nested integer periods.
At each covered time, every admissible index picks exactly one ancestor. -/

namespace Erdos1183.Tree

open Finset
open scoped Classical BigOperators

variable {T U V : Tile} {G : Finset Tile} {o i j t k : ℕ}

def Tile.Above (U T : Tile) : Prop := U.b ≤ T.b ∧ T.c ≤ U.c ∧ T.D < U.D

theorem Tile.Above.trans (h : U.Above T) (h' : V.Above U) : V.Above T :=
  ⟨h'.1.trans h.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

theorem Tile.Above.contains (h : U.Above T) (ht : T.Contains t) : U.Contains t :=
  ⟨h.1.trans ht.1,ht.2.trans h.2.1⟩

theorem Tile.Contains.meet (ht : T.Contains t) (hu : U.Contains t) : ¬ T.Separated U :=
  fun h => h.elim (fun hl => hl.not_ge (hu.1.trans ht.2)) (fun hl => hl.not_ge (ht.1.trans hu.2))

noncomputable def cleanIndex (G : Finset Tile) (T : Tile) : ℕ :=
  (G.filter fun U => U.Above T).card

theorem cleanIndex_lt (hu : U ∈ G) (h : U.Above T) : cleanIndex G U < cleanIndex G T := by
  apply card_lt_card
  refine ⟨fun V hv => mem_filter.mpr
    ⟨(mem_filter.mp hv).1,h.trans (mem_filter.mp hv).2⟩,?_⟩
  intro hi
  have := (mem_filter.mp (hi (mem_filter.mpr ⟨hu,h⟩))).2.2.2
  exact lt_irrefl _ this

def Laminar (G : Finset Tile) : Prop := ∀ T ∈ G, ∀ U ∈ G,
    ¬ T.Separated U → T = U ∨ U.Above T ∨ T.Above U

theorem Laminar.separated (h : Laminar G) (ht : T ∈ G) (hu : U ∈ G)
    (he : cleanIndex G T = cleanIndex G U) (hne : T ≠ U) : T.Separated U := by
  by_contra hn
  rcases h _ ht _ hu hn with ha|ha|ha
  · exact hne ha
  · exact (cleanIndex_lt hu ha).ne he.symm
  · exact (cleanIndex_lt ht ha).ne he

theorem Laminar.covers (h : Laminar G)
    (hk : k < (G.filter fun T => T.Contains t).card) :
    ∃ T ∈ G, T.Contains t ∧ cleanIndex G T = k := by
  let P := G.filter fun T => T.Contains t
  have hmap : Set.MapsTo (cleanIndex G) P (range P.card) := by
    intro T ht
    obtain ⟨_,ht'⟩ := mem_filter.mp ht
    apply mem_range.mpr
    apply card_lt_card
    refine ⟨fun U hu => mem_filter.mpr
      ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.contains ht'⟩,?_⟩
    intro hi
    have := (mem_filter.mp (hi ht)).2.2.2
    exact lt_irrefl _ this
  have hinj : Set.InjOn (cleanIndex G) P := by
    intro T ht U hu he
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact by_contra fun hn => ht'.meet hu' (h.separated ht hu he hn)
  have hsurj := surjOn_of_injOn_of_card_le _ hmap hinj (by rw [card_range])
  obtain ⟨T,ht,hk⟩ := hsurj (show k ∈ range P.card from mem_range.mpr hk)
  exact ⟨T,(mem_filter.mp ht).1,(mem_filter.mp ht).2,hk⟩

/-- A band of periods, listed from coarsest to finest, with an allotted
number of clean-index choices. Zero extension after the final level is allowed. -/
structure Scales where
  D : ℕ → ℕ
  n : ℕ
  R : ℕ
  positive : 0 < R
  nonempty : 0 < n
  decreasing : Antitone D
  size : ∀ i < n, 0 < D i
  strict : ∀ i j, i < j → j < n → D j < D i
  divides : ∀ i j, i ≤ j → j < n → D j ∣ D i

namespace Scales

variable (s : Scales)

noncomputable def level (T : Tile) : ℕ :=
  if h : ∃ i < s.n, T.D = s.D i then h.choose else 0

theorem inj (hi : i < s.n) (hj : j < s.n) (he : s.D i = s.D j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((s.strict i j h hj).ne he.symm).elim
  · exact h
  · exact ((s.strict j i h hi).ne he).elim

theorem level_eq (hi : i < s.n) (hd : T.D = s.D i) : s.level T = i := by
  have h : ∃ i < s.n, T.D = s.D i := ⟨i,hi,hd⟩
  rw [level,dite_eq_left h]
  exact s.inj h.choose_spec.1 hi (h.choose_spec.2.symm.trans hd)

def atStart (i b : ℕ) : Tile := ⟨b,max 1 (s.D i), by omega⟩

theorem atStart_width (hi : i < s.n) (b : ℕ) : (s.atStart i b).D = s.D i := by
  exact max_eq_right (s.size i hi)

theorem eq_atStart (hi : i < s.n) (hd : T.D = s.D i) : s.atStart i T.b = T := by
  have h := (s.atStart_width hi T.b).trans hd.symm
  cases T
  simp only [atStart] at *
  congr

variable (α : Type*) [PartialOrder α] [Fintype α]

noncomputable def candidates (o : ℕ) : Finset Tile :=
  (((range s.n ×ˢ range (Fintype.card α+1)).image
    (fun z => s.atStart z.1 z.2))).filter fun T => T.Whole α ∧ T.Clean α ∧ T.Aligned o

theorem mem_candidates :
    T ∈ s.candidates α o ↔
      (∃ i < s.n, T.D = s.D i) ∧ T.Whole α ∧ T.Clean α ∧ T.Aligned o := by
  rw [candidates,mem_filter]
  constructor
  · rintro ⟨ht,hs⟩
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp ht
    have hi' := mem_range.mp (mem_product.mp hi).1
    exact ⟨⟨i,hi',s.atStart_width hi' b⟩,hs⟩
  · rintro ⟨⟨i,hi,hd⟩,hw,hc,ha⟩
    exact ⟨mem_image.mpr ⟨(i,T.b),mem_product.mpr
      ⟨mem_range.mpr hi,mem_range.mpr (Nat.lt_succ_iff.mpr (T.ordered.trans hw))⟩,
      s.eq_atStart hi hd⟩,hw,hc,ha⟩



variable {α}

theorem candidate_level (ht : T ∈ s.candidates α o) :
    s.level T < s.n ∧ T.D = s.D (s.level T) := by
  obtain ⟨i,hi,hd⟩ := ((s.mem_candidates α).mp ht).1
  rw [s.level_eq hi hd]
  exact ⟨hi,hd⟩

theorem nested (ht : T ∈ s.candidates α o) (hu : U ∈ s.candidates α o)
    (hn : ¬ T.Separated U) (h : s.level U < s.level T) : U.Above T := by
  obtain ⟨hi,h1⟩ := s.candidate_level ht
  obtain ⟨_,h2⟩ := s.candidate_level hu
  have ha := ((s.mem_candidates α).mp ht).2.2.2
  have hb := ((s.mem_candidates α).mp hu).2.2.2
  have hd : T.D ∣ U.D := by rw [h1,h2]; exact s.divides _ _ h.le hi
  have h3 := ha.nested hb hd hn
  exact ⟨h3.1,h3.2,by rw [h1,h2]; exact s.strict _ _ h hi⟩

theorem unique (ht : T ∈ s.candidates α o) (hu : U ∈ s.candidates α o)
    (hn : ¬ T.Separated U) (he : s.level T = s.level U) : T = U := by
  have h1 := ((s.mem_candidates α).mp ht).2.2.2
  have h2 := ((s.mem_candidates α).mp hu).2.2.2
  apply h1.unique h2 _ hn
  rw [(s.candidate_level ht).2,(s.candidate_level hu).2,he]

theorem laminar (α : Type*) [PartialOrder α] [Fintype α] (o : ℕ) :
    Laminar (s.candidates α o) := by
  intro T ht U hu hn
  rcases lt_trichotomy (s.level U) (s.level T) with h|h|h
  · exact .inr (.inl (s.nested ht hu hn h))
  · exact .inl (s.unique ht hu hn h.symm)
  · exact .inr (.inr (s.nested hu ht (fun hh => hn hh.symm) h))

variable (keep : ℕ → Tile → Prop)

noncomputable def retained (α : Type*) [PartialOrder α] [Fintype α] (o : ℕ) :=
  (s.candidates α o).filter fun T =>
    cleanIndex (s.candidates α o) T < s.R ∧ keep o T

theorem schedule (α : Type*) [PartialOrder α] [Fintype α] (o : ℕ) :
    Schedule α s.D s.n s.R (s.retained keep α o) s.level
      (cleanIndex (s.candidates α o)) := by
  have hm : ∀ T ∈ s.retained keep α o, T ∈ s.candidates α o :=
    fun _ ht => (mem_filter.mp ht).1
  refine ⟨fun T ht => (s.candidate_level (hm T ht)).1,
          fun _ ht => (mem_filter.mp ht).2.1,fun T ht => (s.candidate_level (hm T ht)).2,
          fun T ht => ((s.mem_candidates α).mp (hm T ht)).2.1,
          fun T ht => ((s.mem_candidates α).mp (hm T ht)).2.2.1,?_,?_⟩
  · intro T ht U hu he hn
    exact by_contra fun h => hn (s.unique (hm T ht) (hm U hu) h he)
  · exact fun T ht U hu => (s.laminar α o).separated (hm T ht) (hm U hu)

noncomputable def grid (α : Type*) [PartialOrder α] [Fintype α] : Grid α where
  D := s.D
  n := s.n
  R := s.R
  origins := range (s.D 0)
  tiles := s.retained keep α
  level := fun _ => s.level
  index := fun o => cleanIndex (s.candidates α o)
  nonempty := nonempty_range_iff.mpr (s.size _ s.nonempty).ne'
  positive := s.positive
  decreasing := s.decreasing
  schedule := fun o _ => s.schedule keep α o

theorem periodic (α : Type*) [PartialOrder α] [Fintype α] :
    (s.grid keep α).Periodic := by
  refine ⟨rfl,fun i hi => s.divides _ _ (Nat.zero_le i) hi,?_⟩
  intro o _ T ht
  exact ((s.mem_candidates α).mp (mem_filter.mp ht).1).2.2.2


/-- Good scales are defined without reference to the origin. -/
noncomputable def goodLevels (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ) :=
  (range s.n).filter fun i => Tile.Good α t (s.D i)

theorem candidate_through (hi : i ∈ s.goodLevels α t)
    (hl : s.D 0 ≤ t) (hr : t+s.D 0 ≤ Fintype.card α) (o : ℕ) :
    ∃ T ∈ s.candidates α o, T.Contains t ∧ s.level T = i := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  let b := t - (t+o) % (s.D i)
  let T := s.atStart i b
  have hd : T.D = s.D i := s.atStart_width hi b
  have hb : T.b = t - (t+o) % (s.D i) := rfl
  have hmod := Nat.mod_lt (t+o) (s.size _ hi)
  have hm := s.decreasing (Nat.zero_le i)
  have hw := T.width
  have ht : T.Contains t := ⟨by omega,by omega⟩
  have hc : T.Clean α := Tile.Good.clean (hd.symm ▸ hg) ht
  have ha : T.Aligned o := by
    unfold Tile.Aligned
    rw [hd]
    refine ⟨(t+o) / (s.D i),?_⟩
    have := Nat.mod_add_div (t+o) (s.D i)
    omega
  exact ⟨T,(s.mem_candidates α).mpr ⟨⟨i,hi,hd⟩,show T.c ≤ Fintype.card α by omega,hc,ha⟩,
    ht,s.level_eq hi hd⟩

theorem enough (hl : s.D 0 ≤ t) (hr : t+s.D 0 ≤ Fintype.card α) (o : ℕ) :
    (s.goodLevels α t).card ≤ ((s.candidates α o).filter fun T => T.Contains t).card := by
  apply le_trans _ (card_image_le (f := s.level))
  apply card_le_card
  intro i hi
  obtain ⟨T,ht,hc,he⟩ := s.candidate_through hi hl hr o
  exact mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,hc⟩,he⟩

theorem cover_raw (hl : s.D 0 ≤ t) (hr : t+s.D 0 ≤ Fintype.card α)
    (hg : s.R ≤ (s.goodLevels α t).card) (o : ℕ) (hk : k < s.R) :
    ∃ T ∈ s.candidates α o, T.Contains t ∧ cleanIndex (s.candidates α o) T = k :=
  (s.laminar α o).covers (hk.trans_le (hg.trans (s.enough hl hr o)))

theorem cover (hl : s.D 0 ≤ t) (hr : t+s.D 0 ≤ Fintype.card α)
    (hg : s.R ≤ (s.goodLevels α t).card) (o : ℕ) (hk : k < s.R)
    (hk' : ∀ T ∈ s.candidates α o, T.Contains t → keep o T) :
    ∃ T ∈ (s.grid keep α).chosen o k, T.Contains t := by
  obtain ⟨T,ht,hc,he⟩ := s.cover_raw hl hr hg o hk
  exact ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,he.le.trans_lt hk,hk' _ ht hc⟩,he⟩,hc⟩

end Scales
end Erdos1183.Tree

