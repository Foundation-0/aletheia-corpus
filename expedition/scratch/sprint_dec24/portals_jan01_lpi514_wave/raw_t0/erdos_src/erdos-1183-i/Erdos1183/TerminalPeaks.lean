import Erdos1183.TerminalSelection

/-! Projections of ideals with many designated maximal items. The
joint form permits a different induced poset for each recorded trace. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {wt : α → ℕ} {d g h p : ℕ}
variable {I U V H K C J Y W Z : Finset α} {x y : α}

def Anti (H : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ H → y ∈ H → x ≤ y → x = y

def Apart (H Z : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ H → y ∈ Z → ¬ (x ≤ y ∨ y ≤ x)

omit [DecidableEq α] in
theorem Anti.sub (ha : Anti H) (hs : C ⊆ H) : Anti C :=
  fun _ _ hx hy => ha (hs hx) (hs hy)

omit [DecidableEq α] in
theorem Apart.sub (ha : Apart H Z) (hh : C ⊆ H) (hz : Y ⊆ Z) : Apart C Y :=
  fun _ _ hx hy => ha (hh hx) (hz hy)

omit [DecidableEq α] in
theorem Apart.symm (ha : Apart H Z) : Apart Z H :=
  fun _ _ hy hx h => ha hx hy h.symm

omit [DecidableEq α] in
theorem Apart.disj (ha : Apart H Z) : Disjoint H Z :=
  disjoint_left.mpr fun _ hx hy => ha hx hy (Or.inl le_rfl)

theorem Apart.anti (ha : Apart H Z) (hh : Anti H) (hz : Anti Z) : Anti (H ∪ Z) := by
  intro x y hx hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hh hx hy hxy
  · exact (ha hx hy (Or.inl hxy)).elim
  · exact (ha hy hx (Or.inr hxy)).elim
  · exact hz hx hy hxy

theorem apart_keep (H Z : Finset α) : Apart (keep H Z) Z :=
  fun _ _ hx hy => keep_avoid hy hx

/-- A selected collection of maximal items of a single weight. -/
structure Peaks (wt : α → ℕ) (d : ℕ) (I H : Finset α) : Prop where
  ideal : IsIdeal I
  sub : H ⊆ I
  equal : ∀ x ∈ H, wt x = d
  maximal : ∀ ⦃x y⦄, x ∈ H → y ∈ I → x ≤ y → x = y

def Rich (wt : α → ℕ) (d h : ℕ) (I : Finset α) : Prop :=
  ∃ H, Peaks wt d I H ∧ h ≤ H.card

omit [DecidableEq α] in
theorem Peaks.flat (h : Peaks wt d I H) : Flat wt d H :=
  ⟨h.equal,fun _ _ hx hy => h.maximal hx (h.sub hy)⟩

omit [DecidableEq α] in
theorem Peaks.restrict (h : Peaks wt d I H) (hs : C ⊆ H) : Peaks wt d I C :=
  ⟨h.ideal,hs.trans h.sub,fun x hx => h.equal x (hs hx),fun _ _ hx => h.maximal (hs hx)⟩

theorem Peaks.remove (h : Peaks wt d I H) : IsIdeal (I \ H) := by
  intro x y hxy hy
  obtain ⟨hyi,hyh⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨h.ideal hxy hyi,fun hx => hyh (h.maximal hx hyi hxy ▸ hx)⟩

theorem Peaks.cube (h : Peaks wt d I H) : Cube wt d (I \ H) H := by
  refine ⟨h.remove,sdiff_disjoint,?_,h.equal⟩
  intro x y hxy hy
  exact mem_sdiff.mpr ⟨h.ideal hxy.le (h.sub hy),
    fun hx => hxy.ne (h.maximal hx (h.sub hy) hxy.le)⟩

theorem Cube.peaks (h : Cube wt d I H) : Peaks wt d (I ∪ H) H :=
  ⟨h.top,subset_union_right,h.equal,fun _ _ hx hy => h.maximal hx hy⟩

theorem Peaks.touches (hp : Peaks wt d I H) (h : Balanced Y (Y ∩ I) g)
    (hx : x ∈ H) (hn : x ∉ Y) : (neighbors Y x).card ≤ 2*g := by
  have hx' := hp.restrict (singleton_subset_iff.mpr hx)
  have heq : Y ∩ (I \ {x}) = Y ∩ I := by
    ext y
    simp only [mem_inter,mem_sdiff,mem_singleton]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun e => hn (e ▸ h.1)⟩⟩
  exact h.touches hp.ideal rfl (hp.sub hx) hx'.remove heq (by simp)


/-- Every designated item touching W is on one common list K. Its
lower neighbors are present and its upper neighbors are absent. -/
def Listed (W K I H : Finset α) : Prop :=
  ∀ x ∈ H, (x ∈ K ∧ below W x ⊆ I ∧ Disjoint (above W x) I) ∨
    ∀ y ∈ W, ¬(y ≤ x ∨ x ≤ y)

omit [DecidableEq α] in
theorem Peaks.listed [Fintype α] (hp : Peaks wt d I H) (hd : Disjoint H W) :
    Listed W univ I H := by
  intro x hx
  refine Or.inl ⟨mem_univ _,?_,disjoint_left.mpr ?_⟩
  · intro y hy
    exact hp.ideal (mem_below.mp hy).2 (hp.sub hx)
  · intro y hy hi
    have hxy := hp.maximal hx hi (mem_above.mp hy).2
    exact disjoint_left.mp hd (hxy ▸ hx) (mem_above.mp hy).1

theorem Listed.neighbor_bound (hl : Listed W K I H) (hy : Y ⊆ W)
    (hr : ∀ x ∈ K, BalancedAt Y (Y ∩ I) g x) (hx : x ∈ H) :
    (neighbors Y x).card ≤ 2*g := by
  have hsub : neighbors Y x ⊆ below Y x ∪ above Y x := by
    intro y h
    obtain ⟨hy,hxy⟩ := mem_neighbors.mp h
    exact mem_union.mpr (hxy.imp (fun l => mem_below.mpr ⟨hy,l⟩) (fun l => mem_above.mpr ⟨hy,l⟩))
  rcases hl x hx with ⟨hxK,hlo,hhi⟩ | ha
  · have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (below Y x).card ≤ g := by
      apply (hr x hxK).lo
      intro y h
      obtain ⟨hy',hxy⟩ := mem_below.mp h
      exact mem_inter.mpr ⟨hy',hlo (mem_below.mpr ⟨hy hy',hxy⟩)⟩
    have h3 : (above Y x).card ≤ g := by
      apply (hr x hxK).hi
      apply disjoint_left.mpr
      intro y h hyi
      obtain ⟨hy',hxy⟩ := mem_above.mp h
      exact disjoint_left.mp hhi (mem_above.mpr ⟨hy hy',hxy⟩) (mem_inter.mp hyi).2
    omega
  · have hn : neighbors Y x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y h
      exact ha y (hy (mem_neighbors.mp h).1) (mem_neighbors.mp h).2
    simp [hn]

/-- A restriction on incompatible elements in antichains.
It is enough to have this for each target separately. -/
def Opposite (H W : Finset α) (h p : ℕ) : Prop :=
  ∀ C ⊆ H, h ≤ C.card → ∀ Z ⊆ W, Anti Z → Apart C Z → Z.card ≤ p

variable {F : Finset (Finset α)}

theorem joint_trace_count (hg : 0 < g) (hK : K.card*2 < 2^g) (hW : W.card ≤ 2^g)
    (hdown : ∀ I ∈ F, ∀ x ∈ W, ∀ y ∈ W, x ≤ y → y ∈ I → x ∈ I)
    (hpeak : ∀ I ∈ F, ∃ H, 8*h ≤ 7*H.card ∧ Listed W K I H ∧ Opposite H W h p) :
    (traces F W).card ≤ 2^((g+1)*(16*g*(p+1))) := by
  apply trace_count_on hW
  intro Y hy hs
  by_contra! hlarge
  have ha : Anti Y := by
    intro x y hx hy' hxy
    obtain ⟨I,hi,he⟩ := hs.exists_inter_eq_singleton hy'
    have hyi : y ∈ Y ∩ I := he.symm ▸ mem_singleton_self y
    have hxi := hdown I hi x (hy hx) y (hy hy') hxy (mem_inter.mp hyi).2
    have hmem := mem_inter.mpr ⟨hx,hxi⟩
    exact mem_singleton.mp (he ▸ hmem : x ∈ ({y} : Finset α))
  obtain ⟨T,ht,hb⟩ := exists_balanced_on Y K hK
  obtain ⟨I,hi,rfl⟩ := hs ht
  obtain ⟨H,he,hl,ho⟩ := hpeak I hi
  obtain ⟨Z,hz,hz',hk⟩ := select_incomparable (H := H) hg (le_of_lt hlarge)
    (fun _ hx => hl.neighbor_bound hy hb hx)
  have := ho _ keep_subset (by omega : h ≤ (keep H Z).card)
    Z (hz.trans hy) (ha.sub hz) (apart_keep _ _)
  omega

theorem incompatible_count [Fintype α] (hg : 0 < g) (hK : Fintype.card α * 2 < 2^g)
    (hW : ∀ x ∈ W, wt x ≠ d)
    (hr : ∀ I ∈ F, Rich wt d (2*h) I)
    (hop : ∀ H, Flat wt d H → h ≤ H.card → ∀ Z ⊆ W, Anti Z → Apart H Z → Z.card ≤ p) :
    (traces F W).card ≤ 2^((g+1)*(16*g*(p+1))) := by
  refine joint_trace_count (K := univ) (h := h) hg (by simpa using hK) ?_ ?_ ?_
  · have := card_le_univ W
    omega
  · intro I hi x _ y _ hxy hy
    obtain ⟨_,hp,-⟩ := hr I hi
    exact hp.ideal hxy hy
  · intro I hi
    obtain ⟨H,hp,hh⟩ := hr I hi
    have hd : Disjoint H W := disjoint_left.mpr fun x hx hx' => hW x hx' (hp.equal x hx)
    exact ⟨H,by omega,hp.listed hd,fun C hc => hop C (hp.flat.sub hc)⟩

end Erdos1183.Terminal
