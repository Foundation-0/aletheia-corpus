import Erdos1183.TerminalBandTwin
import Erdos1183.TerminalBandRestrict

/-! No selection of a local branch is charged more than twice.
The choice of the branch can even be made separately on each band. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {a h i A m m' k k' loss loss' P j top : ℕ}
variable {C : Cuts} {L : Finset Tree.Tile} {J : Tree.Extension α}

theorem Cuts.active_reduce (C : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (L : Finset Tree.Tile) (h i : ℕ) (hm : m ≤ 2*m')
    (hk : 2*k' ≤ k) (hl : 2*loss' ≤ loss) :
    C.activeBill J wt L h m k loss i ≤ 2*C.activeBill J wt L h m' k' loss' i := by
  have hle : ∀ s, C.activeCost J wt L h m i s ≤ 2*C.activeCost J wt L h m' i s := by
    intro s
    rw [activeCost,activeCost,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  have hsub : C.activeFlags J wt L h m k loss i ⊆ C.activeFlags J wt L h m' k' loss' i := by
    intro s hs
    obtain ⟨hi,u,t,hP,hcase⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hi,u,t,hP,?_⟩
    have hh := hle s
    rcases hcase with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁,by omega⟩
    · have hv := Nat.mul_le_mul_right (weight wt (light J u t)) hk
      rw [Nat.mul_assoc] at hv
      exact Or.inr ⟨h₁,by omega⟩
  unfold activeBill
  rw [mul_sum]
  exact (sum_le_sum (fun s _ => hle s)).trans (sum_le_sum_of_subset hsub)

namespace BandInputs
variable (H : BandInputs R σ C i h wt cw U S a A)
include H

theorem dominant (hk : 2*(3*R.base) ≤ k) (hl : 2*R.err ≤ loss)
    (hr : ((σ.N+σ.q*top:ℕ):ℤ) ≤ M*σ.N) (hd : Dominant cw top)
    (J : Tree.Extension α) (L : Finset Tree.Tile) :
    C.activeBill J wt L h (ideals β).card k loss i ≤
      2*σ.bill (R.charge σ) (Fintype.card ι) R.gain := by
  obtain ⟨B,V,hB,hV,hsub,hc,hm⟩ := hd
  rw [Tree.card_box hB hV hsub,Tree.card_traces_ideals] at hm
  have hspan : weight (inducedWeight cw (V \ B)) univ ≤ σ.q*top :=
    (Tree.extend_weight_full cw _).le.trans (cap_weight hc ((card_le_univ _).trans H.small.ext))
  have ht : ((σ.N+weight (inducedWeight cw (V \ B)) univ:ℕ):ℤ) ≤ M*σ.N :=
    le_trans (by exact_mod_cast (Nat.add_le_add_left hspan σ.N)) hr
  exact (C.active_reduce J wt L h i hm hk hl).trans
    (Nat.mul_le_mul_left 2 ((H.restrict ⟨hB,hV,hsub⟩).normal le_rfl le_rfl ht J L))

theorem active_bill (hk : 2*(3*R.base) ≤ k) (hl : 2*R.err ≤ loss)
    (hsize : ((σ.N+σ.q*(σ.E+σ.E):ℕ):ℤ) ≤ M*σ.N)
    (hp : 2*σ.q*2^((σ.g+1)*σ.p) ≤ P)
    (hr : P*2^(boundaryCost σ.g σ.p) ≤ 2^(boundaryCost σ.g R.p))
    (he : σ.E ≤ j*R.d) {tax : ι → ℕ}
    (hpaid : ∀ l, Paid wt cw U a σ.N P (R.charge σ*σ.spread (σ.H+σ.E)) j l (tax l))
    (J : Tree.Extension α) (L : Finset Tree.Tile) :
    C.activeBill J wt L h (ideals β).card k loss i ≤
      2*σ.bill (R.charge σ) (Fintype.card ι) R.gain + ∑ l, tax l := by
  by_cases hd : Dominant cw (σ.E+σ.E)
  · exact (H.dominant hk hl hsize hd J L).trans (Nat.le_add_right _ _)
  · have hm := H.twins (show 3*R.base ≤ k by omega) (show R.err ≤ loss by omega)
      hp hr le_rfl hd he hpaid J L
    exact hm.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) _)

end BandInputs
end
end Erdos1183.Terminal.Run
