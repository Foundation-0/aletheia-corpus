import Erdos1183.TerminalWindow
import Erdos1183.TerminalPeaks

/-! A sparse menu of traces on a specified set of giants. The price
of following the activity statuses through time is linear in the
number being tested. The larger moving lists are used only for the
balanced-trace estimate on a fixed status. -/

namespace Erdos1183.Terminal.Giant.Window
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {x y : α} {t u q h p g k : ℕ}
variable {I J W G A H : Finset α} {F : Finset (Finset α)} {wt : α → ℕ}

def entered (V : Window α) (W : Finset α) (t : ℕ) := W.filter fun x => V.lo x ≤ t
def expired (V : Window α) (W : Finset α) (t : ℕ) := W.filter fun x => V.hi x < t
def mask (V : Window α) (W : Finset α) (t : ℕ) :=
  (V.entered W t).card + (V.expired W t).card

omit [Fintype α] [DecidableEq α] in
theorem mask_le (V : Window α) (W : Finset α) (t : ℕ) : V.mask W t ≤ 2*W.card := by
  rw [two_mul]
  exact Nat.add_le_add (card_filter_le ..) (card_filter_le ..)

omit [Fintype α] [DecidableEq α] in
theorem ordered_mask (he : V.mask W u = V.mask W t) (hu : u ≤ t) :
    V.entered W u = V.entered W t ∧ V.expired W u = V.expired W t := by
  have h1 : V.entered W u ⊆ V.entered W t := fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hu⟩
  have h2 : V.expired W u ⊆ V.expired W t := fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hu⟩
  have h3 := card_le_card h1
  have h4 := card_le_card h2
  unfold mask at he
  exact ⟨eq_of_subset_of_card_le h1 (by omega),eq_of_subset_of_card_le h2 (by omega)⟩

omit [Fintype α] [DecidableEq α] in
theorem mask_eq (he : V.mask W u = V.mask W t) :
    V.entered W u = V.entered W t ∧ V.expired W u = V.expired W t := by
  rcases le_total u t with h | h
  · exact ordered_mask he h
  · exact ⟨(ordered_mask he.symm h).1.symm,(ordered_mask he.symm h).2.symm⟩

theorem active_mask (he : V.mask W u = V.mask W t) :
    W ∩ V.active u = W ∩ V.active t := by
  have hh (s) : W ∩ V.active s = V.entered W s \ V.expired W s := by
    ext x
    simp only [mem_inter,mem_active,mem_sdiff,entered,expired,mem_filter,not_and,not_lt]
    tauto
  rw [hh,hh,(mask_eq he).1,(mask_eq he).2]

structure Sample (V : Window α) (G : Finset α) (h p t : ℕ) (I H : Finset α) : Prop where
  ideal : IsIdeal I
  may : ∀ x ∈ G, x ∈ I → V.lo x ≤ t
  must : ∀ x ∈ G, x ∉ I → t ≤ V.hi x
  sub : H ⊆ I
  active : H ⊆ V.active t
  maximal : ∀ ⦃x y⦄, x ∈ H → y ∈ I → x ≤ y → x = y
  disj : Disjoint H G
  many : 2*h ≤ H.card
  opposite : Opposite H G h p

def Seen (V : Window α) (G : Finset α) (h p : ℕ) (I : Finset α) :=
  ∃ t H, V.Sample G h p t I H

theorem Sample.listed (hs : V.Sample G h p t I H) (ha : A ⊆ G)
    (ht : A ⊆ V.active t) : Listed A (V.around A) I H := by
  intro x hx
  by_cases hn : x ∈ V.around A
  · refine Or.inl ⟨hn,?_,disjoint_left.mpr ?_⟩
    · exact fun _ hy => hs.ideal (mem_below.mp hy).2 (hs.sub hx)
    · intro y hy hi
      exact disjoint_left.mp hs.disj (hs.maximal hx hi (mem_above.mp hy).2 ▸ hx)
        (ha (mem_above.mp hy).1)
  · exact Or.inr fun y hy hc => hn (neighbor ht hy (hs.active hx) hc.symm)

theorem Sample.reduce (hs : V.Sample G h p t I H) (hw : W ⊆ G)
    (he : V.mask W u = V.mask W t) :
    W ∩ I = V.expired W u ∪ ((W ∩ V.active u) ∩ I) := by
  rw [(mask_eq he).2,active_mask he]
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hi⟩ := mem_inter.mp hx
    rcases lt_or_ge (V.hi x) t with hh | hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr
        ⟨hx,mem_active.mpr ⟨hs.may x (hw hx) hi,hh⟩⟩,hi⟩)
  · intro hx
    rcases mem_union.mp hx with hh | hh
    · obtain ⟨hx,hh⟩ := mem_filter.mp hh
      exact mem_inter.mpr ⟨hx,Classical.byContradiction fun hi => hh.not_ge (hs.must x (hw hx) hi)⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hh).1).1,(mem_inter.mp hh).2⟩


theorem fixed_mask (hb : V.Bound q) (hg : 0 < g) (hW : W.card ≤ 2^g)
    (hK : W.card*(2*q)*2 < 2^g) (hw : W ⊆ G)
    (hs : ∀ I ∈ F, ∃ t H, V.Sample G h p t I H ∧ V.mask W t = k) :
    (traces F W).card ≤ 2^((g+1)*(16*g*(p+1))) := by
  rcases F.eq_empty_or_nonempty with he | ⟨J,hj⟩
  · simp [he,traces]
  obtain ⟨u,_,_,hu⟩ := hs J hj
  let A := W ∩ V.active u
  have ha : A ⊆ W := inter_subset_left
  have hf : traces F W ⊆ (traces F A).image (fun U => V.expired W u ∪ U) := by
    intro U hu'
    obtain ⟨I,hi,rfl⟩ := mem_traces.mp hu'
    obtain ⟨t,H,ht,he⟩ := hs I hi
    exact mem_image.mpr ⟨A ∩ I,mem_traces.mpr ⟨I,hi,rfl⟩,
      (ht.reduce hw (hu.trans he.symm)).symm⟩
  have hc := (hb.around_size A).trans (Nat.mul_le_mul_right _ (card_le_card ha))
  refine ((card_le_card hf).trans card_image_le).trans
    (joint_trace_count (K := V.around A) (h := h) hg
      ((Nat.mul_le_mul_right 2 hc).trans_lt hK) ((card_le_card ha).trans hW) ?_ ?_)
  · intro I hi x _ y _ hxy hy
    obtain ⟨_,_,ht,_⟩ := hs I hi
    exact ht.ideal hxy hy
  · intro I hi
    obtain ⟨t,H,ht,he⟩ := hs I hi
    have hsub : A ⊆ V.active t := by
      rw [show A = W ∩ V.active t from active_mask (hu.trans he.symm)]
      exact inter_subset_right
    exact ⟨H,by have := ht.many; omega,ht.listed (ha.trans hw) hsub,
      fun _ h1 h2 _ h3 => ht.opposite _ h1 h2 _ (h3.trans (ha.trans hw))⟩

def menuCost (g p n : ℕ) := (2*n+1)*2^((g+1)*(16*g*(p+1)))

theorem menu (hb : V.Bound q) (hg : 0 < g) (hW : W.card ≤ 2^g)
    (hK : W.card*(2*q)*2 < 2^g) (hw : W ⊆ G)
    (hs : ∀ I ∈ F, V.Seen G h p I) :
    (traces F W).card ≤ menuCost g p W.card := by
  let R k := F.filter fun I => ∃ t H, V.Sample G h p t I H ∧ V.mask W t = k
  let B k := traces (R k) W
  have hf : traces F W ⊆ (range (2*W.card+1)).biUnion B := by
    intro U hu
    obtain ⟨I,hi,rfl⟩ := mem_traces.mp hu
    obtain ⟨t,H,ht⟩ := hs I hi
    exact mem_biUnion.mpr ⟨V.mask W t,mem_range.mpr (Nat.lt_succ_of_le (V.mask_le _ _)),
      mem_traces.mpr ⟨I,mem_filter.mpr ⟨hi,t,H,ht,rfl⟩,rfl⟩⟩
  have h1 : ∀ k ∈ range (2*W.card+1), (B k).card ≤ 2^((g+1)*(16*g*(p+1))) :=
    fun _ _ => fixed_mask hb hg hW hK hw (fun _ h => (mem_filter.mp h).2)
  have hh := (card_le_card hf).trans (card_biUnion_le_card_mul _ B _ h1)
  rwa [card_range] at hh

end Erdos1183.Terminal.Giant.Window
