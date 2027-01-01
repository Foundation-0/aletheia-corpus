import Erdos1183.CleanLidKnown
import Erdos1183.CleanLidProbability

/-!
A simultaneous final guarantee on any specified finite footprint.
The count of possible rays does not enter the probability bound,
which charges only the actual footprint sites.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {C n i d : ℕ}

theorem lateCost_scaled (hi : 5 ≤ i) (d : ℕ) :
    lateCost (d+1) i * 2^(2^(d*i):ℕ) ≤ 1 := by
  have hh : 2^(d*i)+9 ≤ 2^((d+1)*i)/2 := by
    have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show d*i+5 ≤ (d+1)*i by rw [add_mul]; omega)
    rw [pow_add] at he
    have hp : 1 ≤ 2^(d*i) := Nat.pow_pos (by decide)
    omega
  have he : 8*Real.exp 3 ≤ 2^9 := by
    have hx : Real.exp 3 ≤ 2^6 := by
      rw [show (3:ℝ) = ((6:ℕ):ℝ)/2 by norm_num]
      exact exp_bits _
    linarith only [hx]
  rw [lateCost,div_mul_eq_mul_div,div_le_one (by positivity)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) hh

structure Window (P : World) (S T : Finset ℕ) (n i : ℕ) (R : Record) : Prop where
  full : ∀ r : Ray, i ≤ r.i → r.i < P.day (n+1) → r.Full P S →
    (∀ j < r.n, r.point j ∈ T) → ∀ a ≤ r.n, ∀ b : Bool,
    (∀ j < r.n, R.output P (P.day n) (r.point j) = (b ^^ decide (a ≤ j))) → False
  deficient : ∀ r : Ray, i ≤ r.i → r.i < P.beginSign (n+1) → r.Fits P S → r.Deficient P →
    (∀ j < r.n, r.point j ∈ T) → ∀ c ∈ cuts r.n,
    (∀ j < r.n, R.output P (P.day n) (r.point j) = cutBit c j) → False

namespace Endpoint
variable (w : P.State S C (n+1)) (hv : Available P.B C) (hd : 2*(d+1)+1 ≤ C)
include hv hd

theorem window {a : w.sample} (ha : 0 < w.law.mass a)
    (hn : a ∉ affected P (d+1) (P.day (n+1)) i T w.read) :
    Window P S T n i (w.read a) :=
  ⟨fun _ h₁ h₂ hr ht _ hj b he =>
    hn ((cap w ha hv hd hr h₂ hj b he).affected h₁ ht),
    fun _ h₁ h₂ hr hf ht _ hc he =>
      hn ((deficient w ha hv hd hr hf h₂ hc he).affected h₁ ht)⟩

theorem window_price (hi : 5 ≤ i) (ht : T ⊆ S) :
    w.law.P {a | ¬ Window P S T n i (w.read a)} * 2^(2^(d*i):ℕ) ≤ T.card := by
  have he := late_set w.ledger ht i (d+1)
  have hs : w.law.P {a | ¬ Window P S T n i (w.read a)} ≤
      w.law.P (affected P (d+1) (P.day (n+1)) i T w.read) := by
    apply E_mono_support
    intro a ha
    by_cases hn : a ∈ affected P (d+1) (P.day (n+1)) i T w.read
    · rw [ind_of_mem hn]
      exact ind_le _ _
    have hh : a ∉ {a | ¬ Window P S T n i (w.read a)} :=
      fun hm => hm (window w hv hd ha hn)
    rw [ind_of_notMem hh,ind_of_notMem hn]
  refine (mul_le_mul_of_nonneg_right (hs.trans he) (by positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (lateCost_scaled hi d) (Nat.cast_nonneg _)).trans_eq
    (mul_one _)

end Endpoint
end
end Erdos1183.World.Lid
