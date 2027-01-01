import Erdos1183.TreeReverse

/-! Keep the active coordinate of each supplied rank through an
incoming RUN piece. A fixed incoming peak then witnesses the whole
interval at exactly that active coordinate for overlap purposes. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run
open scoped Classical BigOperators
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Extension α}
    {u v t s j k d e a z x n : ℕ} {Y : Finset α}
    {σ : Scope} {K G : Finset β} {S : Finset ℕ}

def Centre (J : Extension α) (wt : α → ℕ) (cw : β → ℕ) (u v x : ℕ) :=
  ∀ Z ∈ Tree.traces (liftBlock (light J u v) β),
    ∃ I, IsIdeal I ∧ weight wt I = x+weight (combined wt cw) Z ∧
      ∀ K : Finset β, (clock α β).Between u v (I.disjSum K)

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem replace_right {W : Finset (α ⊕ β)}
    (h : (clock α β).Between u v W) (hb : u ≤ Fintype.card α) (K : Finset β) :
    (clock α β).Between u v (W.toLeft.disjSum K) := by
  constructor
  · rintro (x|x) hx
    · exact h.may _ (mem_toLeft.mp (inl_mem_disjSum.mp hx))
    · exact Nat.zero_le _
  · rintro (x|x) hx
    · exact h.must _ fun hw => hx (inl_mem_disjSum.mpr (mem_toLeft.mpr hw))
    · exact hb

theorem fixed_right {Z W : Finset (α ⊕ β)} (hz : Z ∈ Tree.traces (liftBlock Y β)) :
    (W ∪ Z).toRight = W.toRight := by
  ext x
  rw [mem_toRight,mem_toRight,mem_union]
  exact or_iff_left fun hx => notMem_empty _ (inr_mem_disjSum.mp ((Tree.mem_traces.mp hz).1 hx))

omit [PartialOrder α] [PartialOrder β] [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem components (wt : α → ℕ) (cw : β → ℕ) (W : Finset (α ⊕ β)) :
    weight (combined wt cw) W = weight wt W.toLeft + weight cw W.toRight := by
  simpa only [toLeft_disjSum_toRight] using weight_combined wt cw W.toLeft W.toRight

theorem centre_of_patch (J : Extension α) (hu : u ≤ v) (hv : v ≤ Fintype.card α)
    {I : Finset ↥(largeBlock α β u v)} (hi : IsIdeal I) :
    ∃ x K, Centre J wt cw u v x ∧ IsIdeal K ∧
      weight (combined wt cw) (anchor J β u v) +
        weight (inducedWeight (combined wt cw) (largeBlock α β u v)) I =
          weight cw K+x := by
  let D := anchor J β u v
  let W := lift D I ∅
  have hp := clock_patch (β := β) J hu hv
  have hh : IsIdeal W := hp.support hi (Tree.trace_empty _)
  have he := hp.weight (combined wt cw) I (Tree.trace_empty _)
  rw [show weight (combined wt cw) ∅ = 0 by simp [weight],Nat.add_zero] at he
  refine ⟨weight wt W.toLeft,W.toRight,?_,ideal_right hh,?_⟩
  · intro Z hz
    refine ⟨_,ideal_left (hp.support hi hz),?_,replace_right (hp.inside I hz) (hu.trans hv)⟩
    have hr : (lift D I Z).toRight = W.toRight := by
      simpa only [W,lift,union_empty,← union_assoc] using
        fixed_right (W := D ∪ Tree.extend I) hz
    have he' := hp.weight (combined wt cw) I hz
    rw [← he,components wt cw W,components,hr] at he'
    omega
  · rw [← he,components wt cw W,Nat.add_comm]

namespace Centre
variable (h : Centre J wt cw u v x)
include h

theorem fits : x + weight (combined wt cw) (liftBlock (light J u v) β) ≤ weight wt univ := by
  obtain ⟨I,_,he,_⟩ := h _ (Tree.trace_full _)
  exact he.ge.trans (weight_mono _ (subset_univ I))

theorem attach
    (hs : ∀ I, IsIdeal I → ∀ y ∈ row z e k, y+weight wt I ∈ S) :
    AllStarts S (combined wt cw) (liftBlock (light J u v) β) ⟨z+x,e,k⟩ := by
  intro Z hz y hy
  obtain ⟨I,hi,he,_⟩ := h Z hz
  obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hy
  have hh := hs I hi _ (mem_row.mpr ⟨t,ht,rfl⟩)
  rw [he] at hh
  convert hh using 1
  dsimp only
  omega

theorem lit (hb : Giant.Band J wt σ.H σ.M s u v)
    (hl : σ.L ≤ weight wt (light J u v)) (hw : ∀ x, 0 < wt x)
    (hp : Peaks cw d K G) (hg : 2*σ.h ≤ G.card) (hd : Legal (combined wt cw) σ.T σ.h σ.p d)
    (hj : j ≤ weight wt (light J u v)) :
    Lit σ J wt cw a σ.H s (a + weight cw K + (x+j)) := by
  obtain ⟨Z,hz,h₁,h₂⟩ := approximate (wt := combined wt cw)
    (Y := liftBlock (light J u v) β) (H := σ.H)
    (by rintro (r|r) hr
        · exact hw r
        · exact (notMem_empty _ (inr_mem_disjSum.mp hr)).elim)
    (by rintro (r|r) hr
        · exact light_tiny hb.toStable _ (inl_mem_disjSum.mp hr)
        · exact (notMem_empty _ (inr_mem_disjSum.mp hr)).elim)
    (by rwa [lift_weight] : j ≤ _)
  obtain ⟨I,hi,he,hh⟩ := h _ hz
  have hx : ((∅ : Finset α).disjSum G) ⊆ (clock α β).active v :=
    fun _ hm => persistent (β := β) hb.ordered le_rfl hb.bound
      (disjSum_mono (empty_subset _) (subset_univ G) hm)
  have hq := sample (constant_clock hb.toStable σ.light) hd (hh K)
    (right_peaks hi hp wt) hx (by simpa using hg)
  refine ⟨u,v,hb,hl,I.disjSum K,⟨hh K,_,hq⟩,?_⟩
  rw [weight_combined]
  omega

end Centre
end
end Erdos1183.Tree.Compare

