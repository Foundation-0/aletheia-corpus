import Erdos1183.TerminalRemoteBox
import Erdos1183.Bits

/-! Explicit bit cost for the unwrapped displacement neighbourhood.
The bound is independent of the vertical step. -/

namespace Erdos1183.Word.Layout
open Finset Erdos1183.Terminal Erdos1183.Terminal.Neighbourhood
open scoped Classical
noncomputable section

variable {U : Layout} {a b c n k q s t z : ℕ} {d : ℤ}

structure RemoteSize (U : Layout) (a c b : ℕ) : Prop where
  base : Bits (U.D a) b
  slots : ∀ i < c, Bits (U.P i) b

def aliasCost (b c : ℕ) := (b+3)*(c+3)
def choiceCost (b c : ℕ) := (5*b+aliasCost b c+6)*(c+3)

theorem RemoteSize.box (h : U.RemoteSize a c b) (hs : Bits s b) (ht : Bits n t)
    (d : ℤ) :
    Bits ((U.remoteBox a c d s).sets n).card ((b+t+2)*(c+3)) := by
  have hv (x : ℕ) (hx : Bits x b) : Bits (2*(n*x)+1) (b+t+2) := by
    have h2 : Bits 2 1 := le_rfl
    exact ((h2.mul (ht.mul hx)).succ).mono (by omega)
  have hp : Bits (∏ i ∈ Ico a c, (2*(n*(U.P i-1))+1)) ((b+t+2)*c) := by
    refine (Bits.uniform (k := b+t+2) (fun i hi => hv (U.P i-1)
      ((h.slots i (mem_Ico.mp hi).2).sub (Nat.sub_le _ _)))).mono ?_
    rw [Nat.card_Ico]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hn : Bits (2*n+1) (b+t+2) := by simpa using hv 1 (Bits.one _)
  have hu := (((hv _ hs).mul (hv _ (h.base.sub (Nat.sub_le (U.D a) 1)))).mul hp).mul hn
  exact (hu.sub (remoteBox_card U a c d s n)).mono (by ring_nf;omega)

theorem RemoteSize.cell (h : U.RemoteSize a c b) (hs : Bits s b) (d : ℤ)
    (hn : n ≤ 2) :
    Bits ((U.remoteBox a c d s).sets n).card (aliasCost b c) :=
  h.box hs (t := 1) hn d

theorem RemoteSize.menu (h : U.RemoteSize a c b)
    (hs : Bits s b) (hk : Bits k b) (hq : Bits q b) (d : ℤ) :
    let D := U.remoteBox a c d s
    Bits (D.sets (q*pairRadius (D.errorSize k))).card (choiceCost b c) := by
  let D := U.remoteBox a c d s
  have hn : Bits (D.errorSize k) (3*b+aliasCost b c) :=
    (((hk.mul hk).mul hk).mul (h.cell hs d (le_refl 2))).mono (by omega)
  have hp : Bits (pairRadius (D.errorSize k)) (3*b+aliasCost b c+4) := by
    have h8 : Bits 8 3 := le_rfl
    refine ((h8.mul hn.succ).mono (by omega)).sub ?_
    unfold pairRadius
    omega
  exact (h.box hs (hq.mul hp) d).mono (by unfold choiceCost; ring_nf; exact le_rfl)

end
end Erdos1183.Word.Layout
