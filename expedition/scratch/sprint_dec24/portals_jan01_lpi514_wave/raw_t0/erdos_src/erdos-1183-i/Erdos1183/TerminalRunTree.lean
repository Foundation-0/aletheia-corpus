import Erdos1183.TerminalBandAll
import Erdos1183.TerminalRelayTree

/-! Conversion of the one-band estimate to real crossing budgets. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {h i A k loss P j : ℕ} {C : Cuts} {Q : Tree.Node α}

def Crosses (Q : Tree.Node α) (wt : α → ℕ) (U : Angle.Frame ι M key)
    (P B j : ℕ) (tax : ι → ℝ) : Prop :=
  ∀ l c, Q.length wt < Threshold.cutoff (U.data l) →
    Q.Measured wt (c:ℕ) ((B:ℝ)*P)
        (Echo Q wt (Tree.Sweep.Match (U.data l) j (Threshold.cutoff (U.data l)))) →
    (c:ℝ) ≤ tax l

theorem BandInputs.active_real
    (H : BandInputs R σ C i h (Q.subwt wt) (Q.carrywt wt) U S Q.base A)
    (hn : σ.N = Q.length wt)
    (hk : 2*(3*R.base) ≤ k) (hl : 2*R.err ≤ loss)
    (hsize : ((σ.N+σ.q*(σ.E+σ.E):ℕ):ℤ) ≤ M*σ.N)
    (hp : 2*σ.q*2^((σ.g+1)*σ.p) ≤ P)
    (hr : P*2^(boundaryCost σ.g σ.p) ≤ 2^(boundaryCost σ.g R.p))
    (he : σ.E ≤ j*R.d) {tax : ι → ℝ} (hnn : ∀ l, 0 ≤ tax l)
    (hpaid : Crosses Q wt U P (R.charge σ*σ.spread (σ.H+σ.E)) j tax)
    (J : Tree.Extension ↥Q.active) (L : Finset Tree.Tile) :
    (C.activeBill J (Q.subwt wt) L h Q.copies k loss i : ℝ) ≤
      2*(σ.bill (R.charge σ) (Fintype.card ι) R.gain:ℝ) + ∑ l, tax l := by
  have hpay : ∀ l, Paid (Q.subwt wt) (Q.carrywt wt) U Q.base σ.N P
      (R.charge σ*σ.spread (σ.H+σ.E)) j l ⌊tax l⌋₊ := by
    intro l c hc hs
    rw [hn] at hc
    exact Nat.le_floor (hpaid l c hc hs.measured)
  rw [Q.copy_count]
  refine le_trans ?_ (add_le_add (le_refl _)
    (sum_le_sum fun l _ => Nat.floor_le (hnn l)))
  exact_mod_cast H.active_bill hk hl hsize hp hr he hpay J L

end
end Erdos1183.Terminal.Run
