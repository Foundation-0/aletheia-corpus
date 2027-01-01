import Erdos1183.TreeOverlap
import Erdos1183.TreeWeight
import Mathlib.Tactic.Choose

/-! Child footprints include every site of every carried interval, even
ranks that are not themselves weights of ideals. -/

namespace Erdos1183.Tree
open Finset Terminal Nest
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {T : Tile} {G : Finset Tile} {wt : α → ℕ}
    {t u z m A L : ℕ} {X : Finset α}

def Tile.times (T : Tile) := (range T.D).image (T.b + ·)

@[simp] theorem Tile.mem_times : t ∈ T.times ↔ T.Contains t := by
  have := T.width
  rw [times,mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [mem_range] at hu
    exact ⟨by omega,by omega⟩
  · rintro ⟨ht,hc⟩
    exact ⟨t-T.b,mem_range.mpr (by omega),Nat.add_sub_of_le ht⟩

@[simp] theorem Tile.times_card (T : Tile) : T.times.card = T.D := by
  rw [times,card_image_of_injective,card_range]
  intro a b h
  exact Nat.add_left_cancel h

def timesOf (G : Finset Tile) := G.biUnion Tile.times

@[simp] theorem mem_timesOf : t ∈ timesOf G ↔ ∃ T ∈ G, T.Contains t := by
  simp [timesOf]

theorem timesOf_card (h : UniqueTiles G) : (timesOf G).card = ∑ T ∈ G, T.D := by
  have hs : (G : Set Tile).PairwiseDisjoint Tile.times := by
    intro T ht U hu hn
    exact disjoint_left.mpr fun _ hx hy =>
      (Tile.mem_times.mp hx).meet (Tile.mem_times.mp hy) (h T ht U hu hn)
  rw [timesOf,card_biUnion hs]
  simp

noncomputable def Tile.foot (T : Tile) (wt : α → ℕ) :=
  (traces (T.fixedPart α)).biUnion fun X =>
    (range (childLength wt T)).image fun z => weight wt (T.low X) + z

theorem Tile.mem_foot :
    z ∈ T.foot wt ↔ ∃ X ∈ traces (T.fixedPart α),
      ∃ u < childLength wt T, weight wt (T.low X) + u = z := by
  simp [foot]

theorem Tile.foot_nonempty (T : Tile) (wt : α → ℕ) : (T.foot wt).Nonempty := by
  exact ⟨_,mem_foot.mpr ⟨_,trace_empty _,0,Nat.zero_lt_succ _,rfl⟩⟩

theorem Tile.foot_card (T : Tile) (wt : α → ℕ) :
    (T.foot wt).card ≤ (traces (T.fixedPart α)).card * childLength wt T := by
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _X ∈ traces (T.fixedPart α), childLength wt T :=
      sum_le_sum fun _ _ => card_image_le.trans (card_range _).le
    _ = _ := by simp

theorem Tile.Clean.foot_interval (hc : T.Clean α) :
    z ∈ T.foot wt ↔ ∃ X ∈ traces (T.fixedPart α),
      weight wt (T.low X) ≤ z ∧ z ≤ weight wt (T.high X) := by
  rw [mem_foot]
  constructor
  · rintro ⟨X,hx,u,hu,rfl⟩
    rw [childLength] at hu
    exact ⟨X,hx,Nat.le_add_right _ _,by rw [hc.high_weight hx]; omega⟩
  · rintro ⟨X,hx,hl,hu⟩
    rw [hc.high_weight hx] at hu
    exact ⟨X,hx,z-weight wt (T.low X),by unfold childLength; omega,Nat.add_sub_of_le hl⟩

theorem Tile.Clean.foot_inside (hc : T.Clean α) (wt : α → ℕ) :
    T.foot wt ⊆ range (weight wt univ+1) := by
  intro z hz
  obtain ⟨X,hx,_,hu⟩ := hc.foot_interval.mp hz
  exact mem_range.mpr (Nat.lt_succ_iff.mpr (hu.trans (weight_mono wt (subset_univ _))))

theorem Tile.Clean.link (hc : T.Clean α) (hw : T.Whole α) (ha : Cap α A)
    (ht : T.Contains t) (hL : T.D ≤ L) (hm : T.D ≤ m) (hz : z ∈ T.foot wt) :
    ∃ X Y, Link wt m (A+L) z t X Y := by
  obtain ⟨X,hx,hl,hu⟩ := hc.foot_interval.mp hz
  have h1 := mem_box.mp (hc.low_inside hx)
  have h2 := mem_box.mp (hc.high_inside hx)
  have hb := T.ordered.trans hw
  have h3 := card_le_card h2.2.2
  have h4 := card_le_card h1.2.1
  have h5 := ha.gap hw
  have h6 := ha.gap hb
  have h7 := card_possible α hb
  have h8 := card_required α hw
  have h9 := T.width
  obtain ⟨ht,hc'⟩ := ht
  refine ⟨T.low X,T.high X,h1.1,h2.1,subset_union_left,by omega,by omega,hl,hu,?_⟩
  intro x hs he
  rcases mem_union.mp he with he|he
  · exact he
  · exact ((mem_moving.mp he).2.2.not_ge (hm.trans hs)).elim

section Contact

variable {ι β : Type*} [DecidableEq β]

/-- Time union of the members whose footprint contains a prescribed key. -/
def contact (G : Finset ι) (times : ι → Finset ℕ) (foot : ι → Finset β) (y : β) :=
  (G.filter (fun i => y ∈ foot i)).biUnion times

@[simp] theorem mem_contact {G : Finset ι} {times : ι → Finset ℕ}
    {foot : ι → Finset β} {y : β} :
    t ∈ contact G times foot y ↔ ∃ i ∈ G, y ∈ foot i ∧ t ∈ times i := by
  simp [contact,and_assoc]

end Contact

theorem foot_contact (ha : Cap α A) (hw : ∀ T ∈ G, T.Whole α)
    (hc : ∀ T ∈ G, T.Clean α) (hL : ∀ T ∈ G, T.D ≤ L) (hm : L ≤ m)
    (ht : t ∈ contact G Tile.times (fun T => T.foot wt) z) :
    t ≤ Fintype.card α ∧ ∃ X Y, Link wt m (A+L) z t X Y := by
  obtain ⟨T,hT,hz,ht⟩ := mem_contact.mp ht
  have hu := Tile.mem_times.mp ht
  exact ⟨hu.2.trans (hw T hT),(hc T hT).link (hw T hT) ha hu
    (hL T hT) ((hL T hT).trans hm) hz⟩



theorem Nest.Rows.foot_bound (r : Rows) {b n Q : ℕ} {E : Finset ℕ}
    (hk : b+n ≤ r.N) (hn : 4 ≤ n) (hr : Fintype.card α+1 ≤ r.D 0)
    (hA : ∀ i < n, A+L ≤ 2*r.cells b i) (hm : ∀ i < n, m ≤ 2*r.cells b i)
    (hwt : ∀ x, 0 < wt x) (ha : Cap α A) (hw : ∀ T ∈ G, T.Whole α)
    (hc : ∀ T ∈ G, T.Clean α) (hL : ∀ T ∈ G, T.D ≤ L) (hl : L ≤ m)
    (hact : ∀ t ≤ Fintype.card α, t ∉ E → (traces (busy α m t)).card ^ (8*16384) ≤ 2^n)
    (hQ : 4*(r.D 0 : ℝ) ≤ Q * gainBase^n) (z : ℕ) :
    (contact G Tile.times (fun T => T.foot wt) z).card ≤ E.card + Q := by
  let Z := contact G Tile.times (fun T => T.foot wt) z
  have hz : ∀ t ∈ Z, t ≤ Fintype.card α ∧ ∃ X Y, Link wt m (A+L) z t X Y :=
    fun _ ht => foot_contact ha hw hc hL hl ht
  choose! X Y hxy using (show ∀ t ∈ Z, ∃ X Y, Link wt m (A+L) z t X Y from
    fun _ ht => (hz _ ht).2)
  have h1 : ((Z \ E).card : ℝ) * gainBase^n ≤ 4 * (r.D 0 : ℝ) := by
    apply r.overlap (X := X) (Y := Y) hk hn hr hA hm (z := z) (wt := wt)
    · exact fun _ ht => hxy _ (mem_sdiff.mp ht).1
    · exact hwt
    · exact fun _ ht => (hz _ (mem_sdiff.mp ht).1).1
    · exact fun t ht => hact t (hz _ (mem_sdiff.mp ht).1).1 (mem_sdiff.mp ht).2
  have h2 : (Z \ E).card ≤ Q := Nat.cast_le.mp (le_of_mul_le_mul_right (h1.trans hQ)
    (pow_pos (zero_lt_one.trans gainBase_gt) _))
  have h3 : Z ⊆ E ∪ (Z \ E) := by rw [union_sdiff_self_eq_union]; exact subset_union_right
  exact ((card_le_card h3).trans (card_union_le _ _)).trans (Nat.add_le_add_left h2 _)

end Erdos1183.Tree

