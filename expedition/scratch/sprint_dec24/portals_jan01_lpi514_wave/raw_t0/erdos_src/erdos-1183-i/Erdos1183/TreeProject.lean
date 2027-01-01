import Erdos1183.TreeSegment

/-! Project any descendant copy onto the crossing parent's old traces
and heavy optional items. Its position differs from the projected weight
plus a fixed rank by at most the light-item cap and one short interval. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {X Y V : Finset α}
    {A T s t z : ℕ} {U : Tile}

namespace Node

def Copy (P : Node α) (wt : α → ℕ) (V : Finset α) (z : ℕ) : Prop :=
  ∃ u < P.length wt, P.start wt V + u = z

noncomputable def projected (P : Node α) (wt : α → ℕ) (T t : ℕ) : Finset α :=
  P.carry ∪ extend (free (P.subwt wt) T t)

noncomputable def projWt (P : Node α) (wt : α → ℕ) (T t : ℕ) (V : Finset α) : ℕ :=
  weight wt (V ∩ P.projected wt T t)

omit [Fintype α] in
theorem projected_eq (he : groupAt (P.subwt wt) T s = groupAt (P.subwt wt) T t) :
    P.projected wt T s = P.projected wt T t := by
  rw [projected,projected,free_eq he]

omit [Fintype α] in
theorem projected_sub (hT : 0 < T) (hu : (P.child wt U).length wt < T) (ht : U.Contains t) :
    P.projected wt T t ⊆ (P.child wt U).carry := by
  rw [P.child_length] at hu
  exact union_subset_union Subset.rfl (extend_mono (free_fixed hT hu ht))

omit [Fintype α] in
theorem rest_sub (hv : V ⊆ (P.child wt U).carry) (T t : ℕ) :
    V \ (V ∩ P.projected wt T t) ⊆ extend (U.fixedPart ↥P.active) := by
  intro x hx
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
  rcases mem_union.mp (hv hx) with h | h
  · exact (hy (mem_inter.mpr ⟨hx,mem_union_left _ h⟩)).elim
  · exact h

omit [Fintype α] in
theorem rest_light (hv : V ⊆ (P.child wt U).carry) (ht : U.Contains t)
    (hc : U.Clean ↥P.active) (hT : 0 < T)
    {x : α} (hx : x ∈ V \ (V ∩ P.projected wt T t)) : wt x < T := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (rest_sub hv T t hx)
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
  by_contra! hh
  have hb : u ∈ big (P.subwt wt) T := (mem_big hT).mpr hh
  exact hy (mem_inter.mpr ⟨hx,mem_union_right _ (mem_extend.mpr
    (fixed_free hc ht (mem_inter.mpr ⟨hu,hb⟩)))⟩)

omit [Fintype α] in
theorem copy_weight_range (hv : V ⊆ (P.child wt U).carry) (ht : U.Contains t)
    (hc : U.Clean ↥P.active) (hw : U.Whole ↥P.active) (hT : 0 < T)
    (ha : Cap ↥P.active A) :
    P.projWt wt T t V ≤ weight wt V ∧ weight wt V ≤ P.projWt wt T t V + A*T := by
  let Y := V ∩ P.projected wt T t
  have he : weight wt (V \ Y) + weight wt Y = weight wt V := by
    rw [weight,weight,weight,← sum_union sdiff_disjoint,
      sdiff_union_of_subset (show Y ⊆ V from inter_subset_left)]
  have hs : (V \ Y).card ≤ A :=
    (card_le_card (rest_sub hv T t)).trans (card_image_le.trans
      ((card_le_card (hc.fixed_optional ht)).trans (ha _ (ht.2.trans hw))))
  have h1 : weight wt (V \ Y) ≤ A*T := by
    calc
      _ ≤ ∑ _x ∈ V \ Y, T := sum_le_sum fun _ hx => (rest_light hv ht hc hT hx).le
      _ = (V \ Y).card*T := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  change weight wt Y ≤ _ ∧ weight wt V ≤ weight wt Y + A*T
  omega

omit [Fintype α] in
theorem inside (hv : V ⊆ (P.child wt U).carry)
    (hc : U.Clean ↥P.active) (hw : U.Whole ↥P.active) (hT : 0 < T)
    (ha : Cap ↥P.active A) (hu : (P.child wt U).length wt < T)
    (hz : (P.child wt U).Copy wt V z) :
    (axis (P.subwt wt) T).Inside P.base A T U.b (P.projWt wt T U.b V) z := by
  obtain ⟨u,h1,h2⟩ := hz
  obtain ⟨h3,h4⟩ := copy_weight_range hv (show U.Contains U.b from ⟨le_rfl,U.ordered⟩) hc hw hT ha
  let base := weight (P.subwt wt) (required ↥P.active U.b)
  let y := P.projWt wt T U.b V
  change P.base + base + weight wt V + u = z at h2
  change P.base + base + y ≤ z ∧ z < P.base + base + y + (A+1)*T
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem Separated.parent_copy (hs : P.Separated) (hc : U.Clean ↥P.active)
    (hv : V ∈ traces (P.child wt U).carry) (hz : (P.child wt U).Copy wt V z) :
    P.Copy wt (V ∩ P.carry) z := by
  obtain ⟨hv',hx,he⟩ := split_extend (X := U.fixedPart ↥P.active) (B := P.carry) hv
  obtain ⟨u,hu,hh⟩ := hz
  rw [P.child_length] at hu
  have hi := mem_range.mp (hc.foot_inside (P.subwt wt) (Tile.mem_foot.mpr ⟨_,hx,u,hu,rfl⟩))
  rw [P.subwt_full] at hi
  have h := hs.start_child hc hv' hx wt
  rw [he] at h
  rw [h,Nat.add_assoc] at hh
  exact ⟨_,hi,hh⟩

end Node

/-- Both the carry and each individual rank interval are inherited. -/
structure Parent (P Q : Node α) (wt : α → ℕ) : Prop where
  sub : P.carry ⊆ Q.carry
  copy : ∀ {V z}, V ∈ traces Q.carry → Q.Copy wt V z → P.Copy wt (V ∩ P.carry) z

namespace Parent
variable {Q R : Node α}

theorem refl (P : Node α) (wt : α → ℕ) : Parent P P wt where
  sub := Subset.rfl
  copy := by
    intro V z hv hz
    rw [inter_eq_left.mpr (mem_traces.mp hv).1]
    exact hz

theorem trans (h : Parent P Q wt) (h' : Parent Q R wt) : Parent P R wt where
  sub := h.sub.trans h'.sub
  copy := by
    intro V z hv hz
    have he := h.copy (trace_restrict h'.sub hv) (h'.copy hv hz)
    rwa [inter_assoc,inter_eq_right.mpr h.sub] at he

theorem child (h : P.Separated) (hc : U.Clean ↥P.active) (wt : α → ℕ) :
    Parent P (P.child wt U) wt :=
  ⟨subset_union_left,fun hv hz => h.parent_copy hc hv hz⟩

theorem projected_trace (h : Parent (P.child wt U) Q wt)
    (hu : (P.child wt U).length wt < T) (hT : 0 < T) (ht : U.Contains t)
    (hv : V ∈ traces Q.carry) :
    V ∩ P.projected wt T t ∈ traces (P.projected wt T t) :=
  trace_restrict ((Node.projected_sub hT hu ht).trans h.sub) hv

theorem inside (h : Parent (P.child wt U) Q wt)
    (hu : (P.child wt U).length wt < T) (hT : 0 < T)
    (hc : U.Clean ↥P.active) (hw : U.Whole ↥P.active) (ha : Cap ↥P.active A)
    (hv : V ∈ traces Q.carry) (hz : Q.Copy wt V z) :
    (axis (P.subwt wt) T).Inside P.base A T U.b (P.projWt wt T U.b V) z := by
  have h1 := Node.inside ((mem_traces.mp (trace_restrict h.sub hv)).1)
    hc hw hT ha hu (h.copy hv hz)
  have h2 := Node.projected_sub hT hu (show U.Contains U.b from ⟨le_rfl,U.ordered⟩)
  rwa [Node.projWt,inter_assoc,inter_eq_right.mpr h2] at h1

end Parent

namespace Network
variable {ι : Type*} [Fintype ι] {D : Flow ι} (G : Network wt ι) {v w : ι}

omit [Fintype α] in
theorem edge_tile (he : D.edge = G.edge) (hw : 0 < D.edge v w) :
    ∃ U : Tile, U.Clean ↥(G.state v).active ∧ U.Whole ↥(G.state v).active ∧
      G.state w = (G.state v).child wt U := by
  rw [he] at hw
  have h := G.live hw
  obtain ⟨o,ho,k,hk,U,hu,heq⟩ := G.witness hw h
  have h1 := (G.expand v h).grid.schedule o ho
  have h2 := (mem_filter.mp hu).1
  exact ⟨U,h1.clean U h2,h1.whole U h2,by rw [← heq]; exact (G.fits v h).child o ho k hk U hu⟩

theorem parent_step (he : D.edge = G.edge) (hw : 0 < D.edge v w) :
    Parent (G.state v) (G.state w) wt := by
  obtain ⟨U,hc,_,heq⟩ := G.edge_tile he hw
  rw [heq]
  exact Parent.child (G.sep v) hc wt

theorem parent_below (he : D.edge = G.edge) (hw : D.Below v w) :
    Parent (G.state v) (G.state w) wt := by
  unfold Flow.Below at hw
  induction hw with
  | refl => exact Parent.refl _ _
  | tail _ h ih => exact ih.trans (G.parent_step he h)

end Network
end Erdos1183.Tree

