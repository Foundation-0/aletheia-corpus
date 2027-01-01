import Erdos1183.StockInspection
import Erdos1183.CleanWordInputs

/-! Select one state with a common schedule for all ambient
lengths. Only the finite horizon and its terminal address change. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

def supportAt (N : ℕ) := range (N+(N+1)^4+1)

structure Supply (H τ C N U : ℕ) where
  P : World
  origin : P.H = H
  offset : P.B = τ
  zero : P.shift = 0
  fast : P.fast = 0
  high : border (idx (N+1)+3) ≤ P.top
  top : idx (N+1) < P.top
  roof : N < P.book.D (P.top-1)
  room : U < P.top
  ready : P.Conditions C
  t : ℕ
  last : U < P.day (t+1)
  tree : Scan.treeEnd N < P.day (t+1)
  z : P.State (supportAt N) C (t+1)

theorem supplies (v : Kit H) (C : ℕ) :
    ∀ᶠ τ in atTop, ∀ N U, Nonempty (Supply H τ C N U) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (v.prepared.and (within_slab.and late_signs))
  filter_upwards [eventually_ge_atTop k,signed_before,eventually_ge_atTop 100,
    conditions v C,Stock.ready] with τ h hs hb hc hr
  intro N U
  let t := U+Scan.treeEnd N
  let m := slab (first τ t) + border (idx (N+1)+3) + idx (N+1) + N + U + 3
  let P : World := ⟨H,v,τ,m,0,0,hb,fun _ hi => (hk _ (h.trans hi.le)).1,hs,
    fun _ hi => (hk _ (h.trans hi.le)).2.1,fun _ hi => (hk _ (h.trans hi.le)).2.2⟩
  have hm : slab (P.day t) ≤ P.top := by
    change slab (first τ t) ≤ m
    unfold m
    omega
  have hv : P.Conditions C := hc P rfl rfl
  obtain ⟨z⟩ := Stock.build hv hr hm (supportAt N)
  have hh : t+1 ≤ P.day (t+1) := P.day_mono.id_le _
  have ht : N < P.book.D (P.top-1) := by
    apply lt_of_lt_of_le _ (place_lower v.pane (by change 0 < m-1;unfold m;omega : 0 < P.top-1))
    exact lt_of_le_of_lt (by change N ≤ m-1;unfold m;omega : N ≤ P.top-1)
      (Nat.lt_two_pow_self.trans (Nat.lt_two_pow_self))
  refine ⟨P,rfl,rfl,rfl,rfl,?_,?_,ht,?_,hv,t,?_,?_,z⟩
  · change _ ≤ m
    unfold m
    omega
  · change _ < m
    unfold m
    omega
  · change U < m
    unfold m
    omega
  · exact lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right ..)) hh
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left ..)) hh

end
end Erdos1183.World
