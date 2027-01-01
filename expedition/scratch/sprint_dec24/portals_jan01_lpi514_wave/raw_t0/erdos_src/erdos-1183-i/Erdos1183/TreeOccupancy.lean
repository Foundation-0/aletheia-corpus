import Erdos1183.TreeCompanion

/-! Overlap for the cost of the distant comparison. A single fixed
incoming peak marks the active centre at every time, including when
the selected primary row uses different incoming ranks. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key} {Y : ι → ℕ}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Extension α}
    {u v t s j k d e a z x n N B Z q i : ℕ}
    {σ : Scope} {K G : Finset β} {S D A : Finset ℕ}
    {E : Finset (Finset (α ⊕ β))} {p : RunRow} {R : Plan}
    {W : Finset (Finset β)} {L : Cuts}

def marked (σ : Scope) (J : Extension α) (wt : α → ℕ) (cw : β → ℕ)
    (a : ℕ) (K : Finset β) (D : Finset ℕ) (s : ℕ) :=
  (D.image (a+weight cw K+·)).filter (Lit σ J wt cw a σ.H s)

theorem Crowd.marked (t : Crowd U Y N (weight wt (light J u v)) R.d B x R.event A)
    (hx : Centre J wt cw u v x) (hb : Giant.Band J wt σ.H σ.M s u v)
    (hl : σ.L ≤ weight wt (light J u v)) (hw : ∀ x, 0 < wt x)
    (hp : Peaks cw d K G) (hg : 2*σ.h ≤ G.card) (hd : Legal (combined wt cw) σ.T σ.h σ.p d)
    (a : ℕ) :
    weight (combined wt cw) (liftBlock (light J u v) β)+1 ≤ R.event*
      (Compare.marked σ J wt cw a K (events U Y N R.d B A) s).card := by
  obtain ⟨T,hT,ht,hh⟩ := t
  rw [lift_weight]
  refine ht.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun j => a+weight cw K+(x+j))
  · intro j hj
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hh _ hj),hx.lit hb hl hw hp hg hd
      (Nat.le_of_lt_succ (mem_range.mp (hT hj)))⟩
  · intro j _ l _ he
    exact Nat.add_left_cancel (Nat.add_left_cancel he)

theorem marked_sum (hs : Suitable σ wt β) (J : Extension α)
    (cw : β → ℕ) (a k n : ℕ) (K : Finset β) (D : Finset ℕ) :
    ∑ s ∈ range n, k*(marked σ J wt cw a K D s).card ≤ (k*σ.spread σ.H)*D.card := by
  let F := marked σ J wt cw a K D
  have hh : (range n).biUnion F ⊆ D.image (a+weight cw K+·) := by
    apply biUnion_subset_iff_forall_subset.mpr
    exact fun _ _ => filter_subset _ _
  refine (lit_total hs (J := J) (cw := cw) (a := a)
    (Y := F) (fun _ _ _ hz => (mem_filter.mp hz).2) (fun _ _ => le_rfl)).trans ?_
  exact Nat.mul_le_mul_left _ ((card_le_card hh).trans card_image_le)

namespace Companion
variable (C : Companion wt cw a N B S A R U Y)
include C

theorem paid (hg : R.Good σ U) (ht : R.Tests σ S key)
    (hi : R.Inputs σ (combined wt cw) S)
    (hs : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S)
    (hc : CrossTests R σ S key)
    (hb : Giant.Band J wt σ.H σ.M s u v)
    (hf : Run.Frame (combined wt cw) E (largeBlock α β u v) (liftBlock (rim J u v) β)
      (liftBlock (light J u v) β) D σ.H R.d (2*R.b) σ.g)
    (hK : High cw R.d (2*R.b) K) (hr : 0 < R.d) :
    E.card ≤ R.charge σ*(marked σ J wt cw a K (events U Y N R.d B A) s).card + R.err := by
  obtain ⟨p,hp,hh⟩ := focal hg ht hi hs hb hf
  rcases le_total (weight wt (light J u v)) σ.L with hn|hn
  · exact (hp.small hg (by rw [lift_weight];exact hn)).trans (Nat.le_add_left _ _)
  rcases C.passage hg ht hc hp hh hn with he|⟨x,hx,hw⟩
  · exact he.trans (Nat.le_add_left _ _)
  obtain ⟨d,hl,hu,G,hp',hc'⟩ := hK
  have hd : R.Allowed d := ⟨hr.trans_le hl,hl.trans (Nat.le_mul_of_pos_left _ hg.positive),hu⟩
  have h₁ : 2*σ.h ≤ G.card := (Nat.mul_le_mul_left _ hg.high).trans hc'
  have h₂ := hw.marked hx hb hn (fun t => hi.pos (Sum.inl t)) hp' h₁ (hg.legal hi hd) a
  exact (hp.charge (by rw [lift_weight];exact hn) h₂).trans (Nat.le_add_right _ _)


theorem one_band (H : BandInputs R σ L i (2*R.b) wt cw U S a q)
    (hc : CrossTests R σ S key) (hr : Reserve U Y B Z)
    (hi : i ∈ L.bands) (hh : 0 < 2*R.b)
    (hW : ∀ K ∈ W, High cw R.d (2*R.b) K) :
    W.card*(ideals α).card ≤
      R.charge σ * σ.spread σ.H * (Fintype.card ι*(A.card*A.card)*(N/Z)) +
      L.size (weight wt univ) i*R.err := by
  rcases W.eq_empty_or_nonempty with he|⟨K,hK⟩
  · rw [he,card_empty,zero_mul]; exact Nat.zero_le _
  let J : Extension α := (extension_exists _).some
  let D := events U Y N R.d B A
  let f := fun s => R.charge σ*(marked σ J wt cw a K D s).card
  let n := L.size (weight wt univ) i
  have hpaid (s) (_hs : s < n) (u v)
      (hb : Run.Batch J wt (L.H i) (L.M i) s u v) :
      (bundle (allAt J wt (L.H i) (L.M i) s) W).card ≤
        f s + R.err + 0 * weight wt (light J u v) := by
    have hstep : L.H i < R.d := (L.tiny i hi).trans_eq H.link.step
    have hf := hb.frame hh hstep ⟨K,hK⟩ hW H.cap H.room
    have hg : Giant.Band J wt σ.H σ.M s u v := by
      rw [← H.link.tiny,← H.link.width]
      exact hb.toBand
    rw [H.link.tiny] at hf ⊢
    refine (C.paid H.valid H.tests H.data H.support hc hg hf (hW _ hK)
      ((Nat.zero_le _).trans_lt hstep)).trans ?_
    exact Nat.le_add_right _ _
  have h := batch_total (fun t => Nat.lt_succ_of_le (index_bound J wt (L.order i hi) t)) hpaid
  rw [zero_mul,Nat.add_zero] at h
  exact h.trans (Nat.add_le_add_right ((marked_sum H.small J cw a _ n K D).trans
    (Nat.mul_le_mul_left _ (hr.total _ _ _))) _)

end Companion
end
end Erdos1183.Tree.Compare

