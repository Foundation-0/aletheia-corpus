import Erdos1183.TerminalBandCost
import Erdos1183.TerminalBandInputs

/-! Bounds on per-scale payments in the two normal-span cases. -/

namespace Erdos1183.Terminal.Run.BandInputs
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {a s h i A k loss : ℕ} {J : Tree.Extension α} {C : Cuts} {L : Finset Tree.Tile}
variable (H : BandInputs R σ C i h wt cw U S a A)
include H

theorem flag (hk : 3*R.base ≤ k) (hl : R.err ≤ loss)
    (hs : s ∈ C.activeFlags J wt L h (ideals β).card k loss i) :
    ∃ u t, Piece J wt L (C.H i) (C.M i) (2^i) h (C.targets J wt L h (i,s)) u t ∧
      R.err + 3*R.base*weight wt (light J u t) <
        (withCarry (C.targets J wt L h (i,s)) β).card := by
  obtain ⟨u,t,hP,hcase⟩ := (mem_filter.mp hs).2
  rcases hcase with ⟨hh,hw⟩ | ⟨_,hw⟩
  · exact (hw.not_ge ((H.at_larger hP hh).trans hl)).elim
  · refine ⟨u,t,hP,?_⟩
    rw [withCarry_card]
    exact (Nat.add_le_add hl (Nat.mul_le_mul_right _ hk)).trans_lt hw

theorem normal (hk : 3*R.base ≤ k) (hl : R.err ≤ loss)
    (hr : ((σ.N+weight cw univ:ℕ):ℤ) ≤ M*σ.N) (J : Tree.Extension α) (L : Finset Tree.Tile) :
    C.activeBill J wt L h (ideals β).card k loss i ≤
      σ.bill (R.charge σ) (Fintype.card ι) R.gain := by
  apply H.valid.density.normal (J := J) (a := a) H.small hr
  intro s hs
  obtain ⟨u,t,hP,hcost⟩ := H.flag hk hl hs
  obtain ⟨hb,v,hf⟩ := H.active hP
  have he := (hf.normal hb H.small H.valid H.tests H.data H.support).resolve_left hcost.not_ge
  rw [withCarry_card] at he
  exact he

theorem incoming_normal {V : ℕ → Finset (Finset β)}
    (hk : 3*R.base ≤ k) (hl : R.err ≤ loss)
    (hr : ((σ.N+weight cw univ:ℕ):ℤ) ≤ M*σ.N) (J : Tree.Extension α)
    (hh : 0 < h) (hi : i ∈ C.bands) (hv : ∀ j ∈ C.bands, ∀ K ∈ V j, High cw (2^j) h K) :
    C.incomingBill J wt V k loss i ≤ σ.bill (R.charge σ) (Fintype.card ι) R.gain := by
  apply H.valid.density.normal (J := J) (a := a) H.small hr
  intro s hs
  obtain ⟨u,t,hb,hcost⟩ := (mem_filter.mp hs).2
  unfold Cuts.incomingCost at hcost
  have hn : (V i).Nonempty := by
    rw [bundle_card] at hcost
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,zero_mul] at hcost
    omega
  by_cases hexp : Exposed C V i
  · rw [ite_eq_left hexp] at hcost
    obtain ⟨hband,v,hf⟩ := H.incoming hh (C.tiny _ hi) hn (hv i hi) hb
    have hx := (Nat.add_le_add hl (Nat.mul_le_mul_right _ hk)).trans_lt hcost
    exact (hf.normal hband H.small H.valid H.tests H.data H.support).resolve_left hx.not_ge
  · exact (hcost.not_ge (((H.outside_top hh hi hv hn hexp hb).trans hl).trans
      (Nat.le_add_right _ _))).elim

end
end Erdos1183.Terminal.Run.BandInputs
