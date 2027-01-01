import Erdos1183.TreeOccupancy
import Erdos1183.TerminalRecipeChecked

/-! The one-band comparison saves a factor F against the complete
score. This suffices even after choosing a dominant short source. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key} {Y : ι → ℕ}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {P : Recipe}
    {n a b c q i : ℕ} {A S : Finset ℕ} {W : Finset (Finset β)}

theorem extra_saving (H : P.Valid) (ha : a ≤ P.N/P.F^6) (hb : b ≤ P.N/P.F^4) :
    P.F*(a+b) ≤ P.N := by
  have h₁ := ha.trans
    (Nat.div_le_div_left (P.power (by decide : 4 ≤ 6)) (Nat.pow_pos P.positive))
  have h₂ : 2*P.F ≤ P.F^4 := by
    refine le_trans ?_ (P.power (by decide : 2 ≤ 4))
    rw [sq]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)
  calc
    _ ≤ P.F*(P.N/P.F^4 + P.N/P.F^4) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ hb)
    _ = (P.N/P.F^4)*(2*P.F) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ h₂).trans (Nat.div_mul_le_self _ _)

theorem fast_saving (H : P.Valid) (hi : i ∈ P.bands)
    (ha : a ≤ P.F) (hb : b ≤ P.F) :
    (P.plan i).charge (H.scope hi) * (H.scope hi).spread (P.heavy i) *
      (a*(b*b)*(P.N/P.F^128)) ≤ P.N/P.F^6 := by
  apply H.cleared
  rw [mul_assoc _ (a*(b*b)*(P.N/P.F^128)),mul_assoc (a*(b*b))]
  refine (Nat.mul_le_mul (H.numerator hi)
    (Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.mul_le_mul hb hb))
      (Nat.div_mul_le_self _ _))).trans ?_
  rw [show P.F^49 * (P.F*(P.F*P.F)*P.N) = P.F^52*P.N by ring]
  exact Nat.mul_le_mul_right _ (P.power (by decide))

theorem Companion.saving (H : P.Valid) (G : P.Geometry U) (hi : i ∈ P.bands)
    (D : BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b) wt cw U S a q)
    (hc : CrossTests (P.plan i) (H.scope hi) S key)
    (hr : Reserve U Y (P.F^3) (P.F^128))
    (ha : A.card ≤ P.F)
    (C : Companion wt cw a P.N (P.F^3) S A (P.plan i) U Y)
    (hW : ∀ K ∈ W, High cw (2^i) (2*P.b) K) :
    P.F*(W.card*(ideals α).card) ≤ P.N := by
  have h := C.one_band D hc hr hi (Nat.mul_pos (by decide) H.positive) hW
  refine (Nat.mul_le_mul_left P.F h).trans (extra_saving H (fast_saving H hi G.slots ha) ?_)
  refine le_trans ?_ (H.clock_error hi D.small.len)
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)))

end
end Erdos1183.Tree.Compare
