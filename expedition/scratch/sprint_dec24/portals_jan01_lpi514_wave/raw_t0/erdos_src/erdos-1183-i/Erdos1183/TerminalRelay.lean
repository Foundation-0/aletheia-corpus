import Erdos1183.TerminalTwinFee
import Erdos1183.TreeSignalPoint

/-! Portable measured payment over an independent incoming factor.
Both shifts vary over entire sets of incoming ideals. The positions
are first selected in the unshifted interval. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ}
variable {J : Tree.Extension α} {σ : Scope}
variable {P a d k h t x z b : ℕ} {S : Finset ℕ} {fee : ℕ → ℕ} {T : Twin σ cw P}

def Relay (wt : α → ℕ) (cw : β → ℕ) (a P B c : ℕ) (R : ℕ → ℕ → Prop) :=
  ∃ (F G : Finset (Finset β)) (Y : Finset ℕ), F ⊆ ideals β ∧ G ⊆ ideals β ∧
    (ideals β).card ≤ P*F.card ∧ (ideals β).card ≤ P*G.card ∧ c ≤ B*Y.card ∧
    ∀ x ∈ Y, (a ≤ x ∧ x ≤ a+weight wt univ) ∧
      ∀ V ∈ F, ∀ W ∈ G, R (x+weight cw V) (x+weight cw W)

theorem near_bucket {V : Finset β} (hb : Fintype.card β ≤ σ.q)
    (he : σ.E ≤ h*d) (hv : V ∈ bucket cw σ.T b)
    (hx : x+b ≤ z ∧ z ≤ x+b+σ.E) :
    |((x+weight cw V:ℕ):ℤ)-z| ≤ (h:ℤ)*d := by
  have hm := mass_range (T := σ.T) (cw := cw) V hb
  rw [(mem_filter.mp hv).2] at hm
  change b ≤ _ ∧ _ ≤ b + σ.E at hm
  rw [abs_le,← Nat.cast_mul]
  omega

theorem Twin.relay (hb : Suitable σ wt β)
    (he : σ.E ≤ h*d) (hd : d ≤ t)
    (hs : ∀ s ∈ S, Twin.Measured σ J wt cw T U a d s i k (fee s)) :
    Relay wt cw a P (k*σ.spread (σ.H+σ.E)) (∑ s ∈ S, fee s)
      (Tree.Sweep.Match (U.data i) h t) := by
  obtain ⟨Y,hc,hY⟩ := Twin.transfer hb hs
  refine ⟨bucket cw σ.T T.lo,bucket cw σ.T T.hi,Y,filter_subset _ _,filter_subset _ _,
    T.first,T.second,hc,?_⟩
  intro x hx
  obtain ⟨hr,z,w,hs,hz,hw⟩ := hY x hx
  refine ⟨hr,?_⟩
  intro V hv W hW
  exact Tree.Sweep.match_of_signal hs hd (near_bucket hb.ext he hv hz) (near_bucket hb.ext he hW hw)

end
end Erdos1183.Terminal.Giant
