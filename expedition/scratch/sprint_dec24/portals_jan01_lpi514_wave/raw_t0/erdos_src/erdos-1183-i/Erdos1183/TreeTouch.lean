import Erdos1183.TreeRaw
import Erdos1183.TreeSubtree

/-! Hit probabilities for *uniform* incoming traces. A hit at any
descendant forces a hit in the corresponding copy of its ancestor. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

noncomputable def mark (Z : Finset ℕ) (z : ℕ) : ℝ := if z ∈ Z then 1 else 0

theorem mark_nn (Z : Finset ℕ) (z : ℕ) : 0 ≤ mark Z z := by
  unfold mark
  split <;> simp

theorem mark_interval (Z : Finset ℕ) (W a : ℕ) :
    intervalCost (mark Z) W a ≤ (Z.card : ℝ) := by
  let U := (range (W+1)).filter fun z => a+z ∈ Z
  have hc : (U.image (a+·)).card ≤ Z.card :=
    card_le_card fun _ ht => by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hz).2
  rw [card_image_of_injOn (fun _ _ _ _ => Nat.add_left_cancel)] at hc
  simpa [intervalCost,mark,U] using (Nat.cast_le (α := ℝ)).mpr hc

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {X Z : Finset ℕ} {T : Tile}

namespace Node

def Hits (P : Node α) (wt : α → ℕ) (X : Finset ℕ) (V : Finset α) : Prop :=
  ∃ u < P.length wt, P.start wt V + u ∈ X

noncomputable def touch (P : Node α) (wt : α → ℕ) (X : Finset ℕ) : ℝ :=
  𝔼 V ∈ traces P.carry, if P.Hits wt X V then 1 else 0

def CoversHits (P : Node α) (wt : α → ℕ) (X Z : Finset ℕ) : Prop :=
  ∀ V ∈ traces P.carry, P.Hits wt X V → ∀ u < P.length wt, P.start wt V + u ∈ Z

theorem touch_nn (P : Node α) (wt : α → ℕ) (X : Finset ℕ) : 0 ≤ P.touch wt X := by
  refine expect_nonneg fun _ _ => ?_
  split <;> simp

theorem touch_eq (P : Node α) (wt : α → ℕ) (X : Finset ℕ) :
    P.touch wt X = (((traces P.carry).filter (P.Hits wt X)).card : ℝ) / P.copies := by
  simp [touch,expect_eq_sum_div_card,copies]

theorem touch_of_many {p : ℝ} (hp : 0 ≤ p) {U : Finset (Finset α)}
    (hs : U ⊆ traces P.carry) (hu : (P.copies : ℝ) ≤ p*U.card)
    (hh : ∀ V ∈ U, P.Hits wt X V) : 1 ≤ p * P.touch wt X := by
  rw [touch_eq,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr P.copies_pos),one_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card fun V hv => mem_filter.mpr ⟨hs hv,hh V hv⟩)) hp)

theorem average_mark (P : Node α) (wt : α → ℕ) (Z : Finset ℕ) :
    P.average wt (mark Z) ≤ (Z.card : ℝ) :=
  le_trans (expect_le_expect fun _ _ => mark_interval Z _ _)
    (expect_const (trace_nonempty _) _).le

theorem CoversHits.pay (h : P.CoversHits wt X Z) :
    P.touch wt X * P.length wt ≤ P.average wt (mark Z) := by
  rw [touch,expect_mul,average]
  refine expect_le_expect fun V hv => ?_
  by_cases hh : P.Hits wt X V
  · rw [ite_eq_left hh,one_mul]
    have he : ∀ u ∈ range (weight wt P.active + 1), mark Z (P.start wt V + u) = 1 :=
      fun u hu => ite_eq_left (h V hv hh u (mem_range.mp hu))
    rw [intervalCost,sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,card_range]
    exact le_rfl
  · rw [ite_eq_right hh,zero_mul]
    exact sum_nonneg fun _ _ => mark_nn _ _

theorem cover_if_small {L : ℕ} (h : P.length wt ≤ L)
    (he : ∀ x ∈ X, ∀ z, z ≤ x+L → x ≤ z+L → z ∈ Z) :
    P.CoversHits wt X Z := by
  rintro V _ ⟨t,ht,hx⟩ u hu
  exact he _ hx _ (by omega) (by omega)

theorem Separated.hit_parent (hs : P.Separated) (hc : T.Clean ↥P.active)
    {V : Finset α} {U : Finset ↥P.active} (hv : V ∈ traces P.carry)
    (hu : U ∈ traces (T.fixedPart ↥P.active))
    (hh : (P.child wt T).Hits wt X (V ∪ extend U)) : P.Hits wt X V := by
  obtain ⟨z,hz,hx⟩ := hh
  rw [P.child_length] at hz
  rw [hs.start_child hc hv hu,Nat.add_assoc] at hx
  have hi := mem_range.mp (hc.foot_inside (P.subwt wt)
    (Tile.mem_foot.mpr ⟨U,hu,z,hz,rfl⟩))
  rw [P.subwt_full] at hi
  exact ⟨_,hi,hx⟩

theorem Separated.touch_child (hs : P.Separated) (hc : T.Clean ↥P.active)
    (wt : α → ℕ) (X : Finset ℕ) :
    (P.child wt T).touch wt X ≤ P.touch wt X := by
  rw [touch,hs.child_expect,touch]
  refine expect_le_expect fun V hv => ?_
  refine le_trans ?_ (expect_const (trace_nonempty (T.fixedPart ↥P.active)) _).le
  refine expect_le_expect fun U hu => ?_
  by_cases hh : (P.child wt T).Hits wt X (V ∪ extend U)
  · rw [ite_eq_left hh,ite_eq_left (hs.hit_parent hc hv hu hh)]
  · rw [ite_eq_right hh]
    split <;> simp

end Node


namespace Network
variable {V : Type*} [Fintype V] {D : Flow V} (G : Network wt V)
   {v w : V} {a : ℝ} {charge : V → ℝ}

theorem touch_step (he : D.edge = G.edge) (hw : 0 < D.edge v w) (X : Finset ℕ) :
    (G.state w).touch wt X ≤ (G.state v).touch wt X := by
  rw [he] at hw
  have h := G.live hw
  obtain ⟨o,ho,k,hk,T,ht,heq⟩ := G.witness hw h
  rw [← heq,(G.fits v h).child o ho k hk T ht]
  exact (G.sep v).touch_child (((G.expand v h).grid.schedule o ho).clean T (mem_filter.mp ht).1)
    wt X

theorem touch_below (he : D.edge = G.edge) (hw : D.Below v w) (X : Finset ℕ) :
    (G.state w).touch wt X ≤ (G.state v).touch wt X := by
  unfold Flow.Below at hw
  induction hw with
  | refl => exact le_rfl
  | tail _ h ih => exact (G.touch_step he h X).trans ih

omit [Fintype α] [Fintype V] in
theorem price_nn (v : V) : 0 ≤ Flow.price G.r G.stop G.n v := by
  unfold Flow.price
  split
  · exact G.n_nn _
  · exact mul_nonneg (G.low _) (G.n_nn _)

theorem charge_below (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (h : D.Acyclic) (ha : 0 ≤ a) (hl : (G.state v).CoversHits wt X Z)
    (hc : ∀ w, D.Below v w → charge w ≤
      a * (G.state w).touch wt X * Flow.price G.r G.stop G.n w) :
    h.subtotal charge v ≤ 2 * a * G.average (mark Z) v := by
  have ha' := mul_nonneg ha ((G.state v).touch_nn wt X)
  have hc' : ∀ w, D.Below v w → charge w ≤
      a * (G.state v).touch wt X * Flow.price G.r G.stop G.n w :=
    fun w hw => (hc w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (G.touch_below he hw X) ha) (G.price_nn _))
  refine (h.subtree (G.rates he) (D.below_closed v) G.n_nn
    (G.length he hwt) ha' hc' v (D.below_self v)).trans ?_
  rw [← mul_assoc,mul_assoc (2*a)]
  exact mul_le_mul_of_nonneg_left hl.pay (by positivity)

end Network
end Erdos1183.Tree

