import Erdos1183.TerminalBandNormal

/-! When the incoming weights cannot be reduced to a half-mass
bounded box, every expensive bin at one scale uses the same pair
of populous classes. -/

namespace Erdos1183.Terminal.Run.BandInputs
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {a s h i A k loss P top j : ℕ} {J : Tree.Extension α} {C : Cuts} {L : Finset Tree.Tile}
variable (H : BandInputs R σ C i h wt cw U S a A)
include H

theorem popular (hk : 3*R.base ≤ k) (hl : R.err ≤ loss)
    (hp : 2*σ.q*2^((σ.g+1)*σ.p) ≤ P)
    (ht : σ.E+σ.E ≤ top) (hn : ¬Dominant cw top)
    (hs : s ∈ C.activeFlags J wt L h (ideals β).card k loss i) :
    R.d ≤ σ.N ∧ Nonempty (Twin σ cw P) := by
  obtain ⟨u,t,hP,_⟩ := H.flag hk hl hs
  obtain ⟨e,h₁,h₂,G,_,hG,hc⟩ := hP.flat
  obtain ⟨x,hx⟩ := card_pos.mp (hP.count.trans_le hc)
  rw [H.link.step] at h₁ h₂
  have hq := H.valid.positive
  have ha : R.Allowed e := ⟨(Nat.zero_le _).trans_lt (hP.scale.trans_le
    (H.link.step.le.trans h₁)),h₁.trans (Nat.le_mul_of_pos_left e hq),h₂⟩
  have hpos : σ.h ≤ G.card :=
    H.valid.high.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))).trans
      (H.link.count.ge.trans hc))
  have hsize : Fintype.card β ≤ 2^σ.g := by have := H.room; omega
  refine ⟨?_,twin H.small hsize hp ht hn hG hpos (H.valid.legal H.data ha)⟩
  have hw : wt x ≤ weight wt univ := single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact h₁.trans ((hG.equal x hx).ge.trans (hw.trans H.small.len))

theorem twins (hk : 3*R.base ≤ k) (hl : R.err ≤ loss)
    (hp : 2*σ.q*2^((σ.g+1)*σ.p) ≤ P)
    (hr : P*2^(boundaryCost σ.g σ.p) ≤ 2^(boundaryCost σ.g R.p))
    (ht : σ.E+σ.E ≤ top) (hn : ¬Dominant cw top) (he : σ.E ≤ j*R.d)
    {tax : ι → ℕ}
    (hpaid : ∀ l, Paid wt cw U a σ.N P (R.charge σ*σ.spread (σ.H+σ.E)) j l (tax l))
    (J : Tree.Extension α) (L : Finset Tree.Tile) :
    C.activeBill J wt L h (ideals β).card k loss i ≤
      σ.bill (R.charge σ) (Fintype.card ι) R.gain + ∑ l, tax l := by
  unfold Cuts.activeBill
  rcases (C.activeFlags J wt L h (ideals β).card k loss i).eq_empty_or_nonempty with h₀ | ⟨s,hs⟩
  · rw [h₀,sum_empty]
    exact Nat.zero_le _
  obtain ⟨hd,⟨T⟩⟩ := H.popular hk hl hp ht hn hs
  apply H.valid.density.twins (J := J) (T := T) H.small he hd _ hpaid
  intro s hs
  obtain ⟨u,t,hP,hcost⟩ := H.flag hk hl hs
  obtain ⟨hb,v,hf⟩ := H.active hP
  have hm := (hf.twins (T := T) hb H.small H.valid H.tests H.data H.support hr).resolve_left hcost.not_ge
  rw [withCarry_card] at hm
  exact hm

end
end Erdos1183.Terminal.Run.BandInputs
