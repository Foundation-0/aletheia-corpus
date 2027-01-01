import Erdos1183.TerminalCheap

/-! The low-density branch uses the original maximal d-items as a
column. The sweep can spend at most the entire progression allowance. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R k M : ℕ}
variable {B U I J H X Y Z : Finset α}

def Sparse (Y : Finset α) (Q g T M : ℕ) : Prop :=
  (Y.card - Q*Q - Q*g)*T ≤ Q*g*M

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem sparse_of_sweep (hy : Y.card ≤ Z.card+Q*Q) (hs : (Z.card-Q*g)*T ≤ Q*g*k)
    (hk : k ≤ M) : Sparse Y Q g T M :=
  (Nat.mul_le_mul_right T (show Y.card-Q*Q-Q*g ≤ Z.card-Q*g by omega)).trans
    (hs.trans (Nat.mul_le_mul_left _ hk))

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem Sparse.mono (hs : Sparse Y Q g T M) (hk : M ≤ k) : Sparse Y Q g T k :=
  hs.trans (Nat.mul_le_mul_left _ hk)

theorem Stage.peak_column (s : Stage wt S d Q h T B U a e R)
    (hr : Rules wt S d Q h g A T)
    (hh : H ⊆ U \ B) (hf : Flat wt d H) (hs : 7*need h (Q-d/e) ≤ 8*H.card) :
    ∃ N, Anchor wt S (floorBox B H) (ceilBox U H) a e N ∧
      Small wt (floorBox B H) (ceilBox U H) e Q N := by
  obtain ⟨hp,hq,heq⟩ := s.step.ratio hr.dpos hr.qpos
  have hm := need_two h (Q-d/e)
  have hl := Nat.le_mul_of_pos_right H.card hp
  exact ⟨_,s.anchor.column hh hf heq (hq.trans (s.width_min hr).2),
    (s.small hr).restrict floor_sub ceil_sub (by omega)⟩

theorem ClosedAt.low (hc : ClosedAt wt d Q h T e B U I)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hp : Peaks wt d I H) (hh : H ⊆ U \ B) (hs : 7*need h (Q-d/e) ≤ 8*H.card)
    (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y) (hap : Apart H Y)
    (hin : Y ⊆ clampIdeal B U I)
    (hdeg : ∀ x ∈ clampIdeal B U I, (below Y x).card ≤ g) :
    Sparse Y Q g T A := by
  let J := clampIdeal B U I
  let P := above (J \ B)
  have hj := s.valid.clamp hp.ideal
  have hy' := hy.trans exceptions_sub
  have hpb : ∀ y ∈ Y, y ∈ P y := by
    intro y h
    exact mem_above.mpr ⟨mem_sdiff.mpr ⟨hin h,(mem_sdiff.mp (hy' h)).2⟩,le_rfl⟩
  have hps : ∀ y ∈ Y, P y ⊆ U \ B := fun _ _ _ hx =>
    varying_sub (Subset.refl _) (mem_box.mp hj).2.2 (mem_above.mp hx).1
  obtain ⟨Z,hz,hz',hz''⟩ := trim_cost Y (fun y => T*e ≤ Q*weight wt (P y)) (Q := Q) (by
    intro Z hz h
    exact hc.cheap s hr hp hh hs (hz.trans hy) (ha.sub hz)
      (hap.sub (Subset.refl _) hz) P (fun y h => hpb y (hz h)) (fun y h => hps y (hz h))
      (fun _ hw => changes_inside hp.ideal (hw.trans (hz.trans hin)) s.valid)
      (fun y hy => lt_of_not_ge (h y hy)))
  obtain ⟨N,hcol,hsmall⟩ := s.peak_column hr hh hp.flat hs
  have hv := s.valid.free hp.flat.anti hh
  have hi := (hp.clamp s.valid hh).residual hj hh
  have hd : ∀ x ∈ (J \ H) \ floorBox B H, (below Z x).card ≤ g := by
    intro x hx
    exact (card_le_card (below_sub hz)).trans (hdeg x (sdiff_subset (sdiff_subset hx)))
  have hcost : ∀ y ∈ Z, T*e ≤ Q*weight wt (above ((J \ H) \ floorBox B H) y) := by
    intro y h
    exact (hz'' y h).trans (Nat.mul_le_mul_left _ (weight_mono wt (hap.post (hz h))))
  obtain ⟨k,b,hk,-,hrow⟩ := hcol.descend hv s.step.pos hr.qpos hsmall hi hd hcost
  have := hr.cap s.step hrow
  exact sparse_of_sweep hz' hk (by omega)

theorem ClosedAt.high (hc : ClosedAt wt d Q h T e B U I)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hp : Peaks wt d I H) (hh : H ⊆ U \ B) (hs : 7*need h (Q-d/e) ≤ 8*H.card)
    (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y) (hap : Apart H Y)
    (hout : Disjoint Y (clampIdeal B U I))
    (hdeg : ∀ x ∉ clampIdeal B U I, (above Y x).card ≤ g) :
    Sparse Y Q g T A := by
  let J := clampIdeal B U I
  let P := below (U \ J)
  have hj := s.valid.clamp hp.ideal
  have hy' := hy.trans exceptions_sub
  have hpb : ∀ y ∈ Y, y ∈ P y := by
    intro y h
    exact mem_below.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (hy' h)).1,
      fun hj => disjoint_left.mp hout h hj⟩,le_rfl⟩
  have hps : ∀ y ∈ Y, P y ⊆ U \ B := fun _ _ _ hx =>
    varying_sub (mem_box.mp hj).2.1 (Subset.refl _) (mem_below.mp hx).1
  obtain ⟨Z,hz,hz',hz''⟩ := trim_cost Y (fun y => T*e ≤ Q*weight wt (P y)) (Q := Q) (by
    intro Z hz h
    exact hc.cheap s hr hp hh hs (hz.trans hy) (ha.sub hz)
      (hap.sub (Subset.refl _) hz) P (fun y h => hpb y (hz h)) (fun y h => hps y (hz h))
      (fun _ hw => changes_outside hp.ideal (hout.mono_left (hw.trans hz)) s.valid)
      (fun y hy => lt_of_not_ge (h y hy)))
  obtain ⟨N,hcol,hsmall⟩ := s.peak_column hr hh hp.flat hs
  have hv := s.valid.free hp.flat.anti hh
  have hi := (hp.clamp s.valid hh).residual hj hh
  have hd : ∀ x ∈ ceilBox U H \ (J \ H), (above Z x).card ≤ g := by
    intro x hx
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hx
    refine (card_le_card (above_sub hz)).trans (hdeg x ?_)
    intro h
    exact hn (mem_sdiff.mpr ⟨h,fun hx => (mem_sdiff.mp hc).2 (sub_upSet hx)⟩)
  have hcost : ∀ y ∈ Z, T*e ≤ Q*weight wt (below (ceilBox U H \ (J \ H)) y) := by
    intro y h
    exact (hz'' y h).trans (Nat.mul_le_mul_left _ (weight_mono wt (hap.pre (hz h))))
  obtain ⟨k,hk,hrow⟩ := hcol.ascend hv s.step.pos hr.qpos hsmall hi hd hcost
  have := hr.cap s.step hrow
  exact sparse_of_sweep hz' hk (by omega)

end Erdos1183.Terminal
