import Erdos1183.TerminalLow

/-! The near-saturation branch can spend only the clearance at its
two endpoints, even after thinning the free e-column by one eighth. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R M : ℕ}
variable {B U C V H G Y Z : Finset α} {x : α}

theorem Near.column (hn : Near wt C V G e T A M) (hm : 4*M ≤ A)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hl : B ⊆ C) (hu : V ⊆ U) (hh : H ⊆ G) (hs : 7*G.card ≤ 8*H.card) :
    A < 2*H.card ∧ Anchor wt S (floorBox B H) (ceilBox U H) a e (H.card+R) ∧
      Small wt (floorBox B H) (ceilBox U H) e Q (H.card+R) := by
  have ha := hn.large
  have hp := hr.hpos
  have hb := hr.range
  have hH := hh.trans (hn.inside.trans (varying_sub hl hu))
  have hr' := hr.qpos.trans_le (s.width_min hr).2
  have hcol := s.anchor.column hH (hn.flat.sub hh) (q := 1) (by simp) hr'
  rw [Nat.mul_one] at hcol
  exact ⟨by omega,hcol,(s.small hr).restrict floor_sub ceil_sub (by omega)⟩

theorem Stage.take_heavy (s : Stage wt S d Q h T B U a e R)
    (hr : Rules wt S d Q h g A T) (hh : H ⊆ U \ B) (hf : Flat wt e H)
    (hs : A < 2*H.card) (hy : Y ⊆ exceptions wt e T (U \ B))
    (ha : Anti Y) (hap : Apart H Y) :
    ∃ Z ⊆ Y, Y.card ≤ Z.card + Q*Q ∧ ∀ y ∈ Z, T*e < wt y := by
  apply trim_cost
  intro Z hz hc
  have hz' := hz.trans hy
  refine s.anchor.no_cheap s.valid hr.cap s.step hr.qpos s.width_base
    (hr.qpos.trans_le (s.width_min hr).2) hh hf hs (hz'.trans exceptions_sub)
    (ha.sub hz) (hap.sub (Subset.refl _) hz) ?_
  intro y h
  have ht := le_of_not_gt (hc y h)
  obtain ⟨hu,hn⟩ := mem_exceptions.mp (hz' h)
  exact ⟨(s.compat y hu).1,fun he => hn ⟨he,ht⟩,ht⟩

theorem box_free_sub (hl : B ⊆ C) (hu : V ⊆ U) :
    box (floorBox C H) (ceilBox V H) ⊆ box (floorBox B H) (ceilBox U H) :=
  box_sub (union_subset_union hl (Subset.refl _)) (varying_sub (Subset.refl _) hu)

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem heavy_cost (hQ : 0 < Q) (hx : x ∈ Y) (hw : T*e < wt x) :
    T*e ≤ Q*weight wt Y :=
  hw.le.trans ((show wt x ≤ weight wt Y by
    simpa [weight] using weight_mono wt (singleton_subset_iff.mpr hx)).trans
      (Nat.le_mul_of_pos_left _ hQ))

theorem Near.low (hn : Near wt C V G e T A M) (hm : 4*M ≤ A)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hl : B ⊆ C) (hu : V ⊆ U) (hh : H ⊆ G) (hs : 7*G.card ≤ 8*H.card)
    (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y) (hap : Apart H Y)
    (hin : Y ⊆ C) (hdeg : ∀ x ∈ V, (below Y x).card ≤ g) :
    Sparse Y Q g T (2*M) := by
  obtain ⟨hsize,hcol,hsmall⟩ := hn.column hm s hr hl hu hh hs
  have hH := hh.trans (hn.inside.trans (varying_sub hl hu))
  have hf := hn.flat.sub hh
  obtain ⟨Z,hz,hz',hw⟩ := s.take_heavy hr hH hf hsize hy ha hap
  have hv := s.valid.free hf.anti hH
  have hv' := hn.valid.free hf.anti (hh.trans hn.inside)
  have hi := box_free_sub hl hu hv'.lower
  have hd : ∀ x ∈ floorBox C H \ floorBox B H, (below Z x).card ≤ g := by
    intro x hx
    exact (card_le_card (below_sub hz)).trans (hdeg x (ceil_sub (hv'.sub (sdiff_subset hx))))
  have hy' := hap.symm.stays (hy.trans exceptions_sub)
  have hcost : ∀ y ∈ Z, T*e ≤ Q*weight wt (above (floorBox C H \ floorBox B H) y) := by
    intro y h
    have hm : y ∈ floorBox C H \ floorBox B H :=
      mem_sdiff.mpr ⟨floor_sub (hin (hz h)),(mem_sdiff.mp (hy' (hz h))).2⟩
    exact heavy_cost hr.qpos (mem_above.mpr ⟨hm,le_rfl⟩) (hw y h)
  obtain ⟨k,b,hk,hb,hrow⟩ := hcol.descend hv s.step.pos hr.qpos hsmall hi hd hcost
  have hrm := hn.room hh (s.anchor.restrict hl hu) s.step.pos
    (s.width_min hr).1 (hr.cap s.step)
  exact sparse_of_sweep hz' hk (hrm.1 k b hb hrow)

theorem Near.high (hn : Near wt C V G e T A M) (hm : 4*M ≤ A)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hl : B ⊆ C) (hu : V ⊆ U) (hh : H ⊆ G) (hs : 7*G.card ≤ 8*H.card)
    (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y) (hap : Apart H Y)
    (hout : Disjoint Y V) (hdeg : ∀ x ∉ C, (above Y x).card ≤ g) :
    Sparse Y Q g T (2*M) := by
  obtain ⟨hsize,hcol,hsmall⟩ := hn.column hm s hr hl hu hh hs
  have hH := hh.trans (hn.inside.trans (varying_sub hl hu))
  have hf := hn.flat.sub hh
  obtain ⟨Z,hz,hz',hw⟩ := s.take_heavy hr hH hf hsize hy ha hap
  have hv := s.valid.free hf.anti hH
  have hv' := hn.valid.free hf.anti (hh.trans hn.inside)
  have hi := box_free_sub hl hu hv'.upper
  have hd : ∀ x ∈ ceilBox U H \ ceilBox V H, (above Z x).card ≤ g := by
    intro x hx
    refine (card_le_card (above_sub hz)).trans (hdeg x ?_)
    exact fun hc => (mem_sdiff.mp hx).2 (hv'.sub (floor_sub hc))
  have hy' := hap.symm.stays (hy.trans exceptions_sub)
  have hcost : ∀ y ∈ Z, T*e ≤ Q*weight wt (below (ceilBox U H \ ceilBox V H) y) := by
    intro y h
    have hm : y ∈ ceilBox U H \ ceilBox V H :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hy' (hz h))).1,
        fun hx => disjoint_left.mp hout (hz h) (ceil_sub hx)⟩
    exact heavy_cost hr.qpos (mem_below.mpr ⟨hm,le_rfl⟩) (hw y h)
  obtain ⟨k,hk,hrow⟩ := hcol.ascend hv s.step.pos hr.qpos hsmall hi hd hcost
  have hrm := hn.room hh (s.anchor.restrict hl hu) s.step.pos
    (s.width_min hr).1 (hr.cap s.step)
  exact sparse_of_sweep hz' hk (hrm.2 k hrow)

end Erdos1183.Terminal
