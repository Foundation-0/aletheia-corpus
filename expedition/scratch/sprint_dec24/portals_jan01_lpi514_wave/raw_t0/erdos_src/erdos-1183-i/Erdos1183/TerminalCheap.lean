import Erdos1183.TerminalOpening

/-! A failure to admit a refinement forces almost all exceptional
coordinates on either chosen side to have a costly cone. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R : ℕ}
variable {B U I J H X Y W : Finset α} {x y : α}

def exceptions (wt : α → ℕ) (e T : ℕ) (X : Finset α) : Finset α :=
  X.filter fun x => ¬(e ∣ wt x ∧ wt x ≤ T*e)

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
@[simp] theorem mem_exceptions :
    x ∈ exceptions wt e T X ↔ x ∈ X ∧ ¬(e ∣ wt x ∧ wt x ≤ T*e) := mem_filter

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem exceptions_sub : exceptions wt e T X ⊆ X := filter_subset _ _

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem trim_cost (Y : Finset α) (P : α → Prop)
    (hb : ∀ Z ⊆ Y, (∀ y ∈ Z, ¬P y) → Z.card < Q*Q) :
    ∃ Z ⊆ Y, Y.card ≤ Z.card + Q*Q ∧ ∀ y ∈ Z, P y := by
  let Z := Y.filter P
  have hm := hb (Y.filter fun y => ¬P y) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hk := card_filter_add_card_filter_not (s := Y) P
  exact ⟨Z,filter_subset _ _,by dsimp [Z]; omega,fun _ h => (mem_filter.mp h).2⟩

theorem ClosedAt.cheap (hc : ClosedAt wt d Q h T e B U I)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hp : Peaks wt d I H) (hh : H ⊆ U \ B) (hs : 7*need h (Q-d/e) ≤ 8*H.card)
    (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y) (hap : Apart H Y)
    (P : α → Finset α) (hself : ∀ y ∈ Y, y ∈ P y)
    (hsub : ∀ y ∈ Y, P y ⊆ U \ B)
    (hsup : ∀ W ⊆ Y, changes B U W I ⊆ W.biUnion P)
    (hcheap : ∀ y ∈ Y, Q*weight wt (P y) < T*e) :
    Y.card < Q*Q := by
  by_contra! hlarge
  have hy' := hy.trans exceptions_sub
  have hd : ∀ x ∈ U \ B, e ∣ Q*wt x :=
    fun _ hx => s.step.weight (s.compat _ hx).1
  have hsmall : ∀ y ∈ Y, (P y).card ≤ T ∧ wt y ≤ T*e := by
    intro y h
    exact noncostly hr.pos hr.qpos (fun x hx => hd x (hsub y h hx)) (hself y h) (hcheap y h)
  obtain ⟨u,hu,W,hw,hw',heq⟩ := equal_group hr.qpos
    (fun x hx => hd x (hy' hx)) hlarge
  have hno : ¬e ∣ wt u := fun h =>
    (mem_exceptions.mp (hy hu)).2 ⟨h,(hsmall u hu).2⟩
  have hdu := (s.compat _ (hy' hu)).1
  have hlt := s.step.increase hr.dpos hr.qpos hdu hno
  have hle := ((s.step.refine hdu).ratio hr.dpos hr.qpos).2.1
  have hhalf := need_half h (show 0 < Q-d/e by omega)
  have hcard := union_cost (hsup W hw) (fun x hx => (hsmall x (hw hx)).1)
  rw [hw'] at hcard
  apply hc W
  exact ⟨hw.trans hy',ha.sub hw,hw',fun x hx => (hsmall x (hw hx)).2,
    ⟨_,hdu,hno,heq⟩,hcard,⟨H,hp,hh,by omega,hap.sub (Subset.refl _) hw⟩⟩

omit [Fintype α] [DecidableEq α] in
theorem neighbors_sub (hy : Y ⊆ X) : neighbors Y x ⊆ neighbors X x := by
  intro y h
  exact mem_neighbors.mpr ⟨hy (mem_neighbors.mp h).1,(mem_neighbors.mp h).2⟩

omit [Fintype α] [DecidableEq α] in
theorem above_sub (hy : Y ⊆ X) : above Y x ⊆ above X x := by
  intro y h
  exact mem_above.mpr ⟨hy (mem_above.mp h).1,(mem_above.mp h).2⟩

omit [Fintype α] [DecidableEq α] in
theorem below_sub (hy : Y ⊆ X) : below Y x ⊆ below X x := by
  intro y h
  exact mem_below.mpr ⟨hy (mem_below.mp h).1,(mem_below.mp h).2⟩

theorem Apart.post (ha : Apart H Y) (hy : y ∈ Y) :
    above (J \ B) y ⊆ above ((J \ H) \ floorBox B H) y := by
  intro x hx
  obtain ⟨hx,hxy⟩ := mem_above.mp hx
  obtain ⟨hj,hb⟩ := mem_sdiff.mp hx
  have hn : x ∉ H := fun hh => ha hh hy (Or.inr hxy)
  refine mem_above.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,hn⟩,?_⟩,hxy⟩
  intro h
  obtain ⟨z,hz,hxz⟩ := mem_predSet.mp ((mem_union.mp h).resolve_left hb)
  exact ha hz hy (Or.inr (hxy.trans hxz.le))

theorem Apart.pre (ha : Apart H Y) (hy : y ∈ Y) :
    below (U \ J) y ⊆ below (ceilBox U H \ (J \ H)) y := by
  intro x hx
  obtain ⟨hx,hxy⟩ := mem_below.mp hx
  obtain ⟨hu,hj⟩ := mem_sdiff.mp hx
  refine mem_below.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,?_⟩,
    fun hx => hj (sdiff_subset hx)⟩,hxy⟩
  intro h
  obtain ⟨z,hz,hzx⟩ := mem_upSet.mp h
  exact ha hz hy (Or.inl (hzx.trans hxy))

end Erdos1183.Terminal
