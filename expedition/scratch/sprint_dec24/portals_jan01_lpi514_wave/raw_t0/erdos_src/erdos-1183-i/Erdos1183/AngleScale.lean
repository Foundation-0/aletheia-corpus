import Erdos1183.AngleLinear

/-! One numerical contract shared by drift tests and the three-match
rigidity lemma. D is left variable, including for part-slot traversals. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}


structure Regime (b : Choice p) (M q L B C V : ℤ) (w G : ℕ) : Prop extends Tame b M q L B C where
  wide : 3*M*L ≤ (w:ℤ)
  gap : ∀ x : ℤ, x ≠ 0 → NearZero b (3*M*L) x → (G:ℤ) < |x|
  lowerDrift : ∀ x y : ℤ, joint b L B x = joint b L B y →
    ¬(radix p:ℤ) ∣ x-y → (G:ℤ) < |delta (radix p) (phaseNum b*x) (phaseNum b*y)|
  size : G ≤ radix p
  driftBudget : 3*M^2*V ≤ (G:ℤ)^2
  nowrap : 4*M^2*C+3*M^2*(B+2*M*V) < (radix p:ℤ)
  sharp : 2*q*(3*M^2*(B+2*M*V)) < (radix p:ℤ)

theorem gap_square {P K : ℕ} (hk : 0 < K) (hp : 4*K^2 ≤ P) :
    P ≤ (P/K)^2 := by
  have hv : P < (P/K+1)*K :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have ht : 1 ≤ P/K :=
    (Nat.le_div_iff_mul_le hk).mpr (by nlinarith only [hp,hk])
  have hh : P ≤ 2*(P/K)*K := hv.le.trans (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P by nlinarith only [hk,hp])
  calc
    _ ≤ 2*(P/K)*K*(2*(P/K)*K) := Nat.mul_le_mul hh hh
    _ = (P/K)^2*(4*K^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem wide_room {q : ℕ} (hq : 4 ≤ q) {w : ℕ} (hm : 6 ≤ m) (hw : (4*w)^4 ≤ q)
    (hl : ∀ i, q ≤ p i) : 4*(q*(4*w)^m)^2 ≤ radix p := by
  apply le_trans _ (radix_min hl)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 4^2*q^4*((4*w)^4)^m := by
      rw [← pow_mul (4*w) 4 m,mul_comm 4 m,pow_mul]; ring
    _ ≤ q^2*q^4*q^m := by gcongr
    _ = q^6*q^m := by ring
    _ ≤ q^m*q^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm)
    _ = _ := by ring

end
end Erdos1183.Angle
