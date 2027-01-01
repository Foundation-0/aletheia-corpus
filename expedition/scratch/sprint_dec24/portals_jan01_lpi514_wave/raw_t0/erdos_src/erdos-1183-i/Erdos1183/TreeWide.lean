import Erdos1183.GrowthGaps
import Erdos1183.GrowthTame
import Erdos1183.TreeCompass

/-! At the actual broad resolution the squared gap also absorbs the
factor 2M from rounding the angular cutoff. -/

namespace Erdos1183.Tree.Remote
open Finset Slot Erdos1183.Angle Growth Growth.Design
open scoped Classical BigOperators

variable {M h m : ℕ} {p : Fin m → ℕ}

theorem stronger_gap {P K : ℕ} (hk : 0 < K) (hM : 0 < M) (hp : 8*M*K^2 ≤ P) :
    2*M*P ≤ (P/K)^2 := by
  have hu : K ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*M)).trans hp)
  have hv : P < (P/K+1)*K :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have ht : 1 ≤ P/K :=
    (Nat.le_div_iff_mul_le hk).mpr (by simpa using hu)
  have hh : P ≤ 2*(P/K)*K := hv.le.trans (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (hk.trans_le hu)
  calc
    _ = 2*M*(P*P) := by ring
    _ ≤ 2*M*(2*(P/K)*K*(2*(P/K)*K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)
    _ = (P/K)^2*(8*M*K^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem stronger_room {q : ℕ} (hM : 0 < M) (hq : 8*M ≤ q) {w : ℕ} (hm : 6 ≤ m) (hw : (4*w)^4 ≤ q)
    (hl : ∀ i, q ≤ p i) : 8*M*(q*(4*w)^m)^2 ≤ radix p := by
  apply le_trans _ (radix_min hl)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (8*M)^2*q^4*((4*w)^4)^m := by
      rw [← pow_mul (4*w) 4 m,mul_comm 4 m,pow_mul]; ring
    _ ≤ q^2*q^4*q^m := by gcongr
    _ = q^6*q^m := by ring
    _ ≤ q^m*q^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm)
    _ = _ := by ring

theorem gap_paid (v : Space h) (U : Datum h) (hp : 0 < M) (hm : Bits M (leash h)) :
    2*M*radix U.prime ≤ (gapSize (radix U.prime) U.q (broad h) (dimension h))^2 := by
  have h1 : 8*M ≤ size h := by
    have := v.stretch_big
    exact (strict_size ((Bits.nat _).mul hm) (by unfold leash;omega)).le
  have hq := h1.trans (v.qlarge U)
  have hq' : 0 < U.q := (show 0 < 8*M by positivity).trans_le hq
  have hw := broad_pos h
  apply stronger_gap (by positivity) hp
  exact stronger_room hp hq (dim_min _) (v.fits U).hw (fun i => (U.narrow i).1)

end Erdos1183.Tree.Remote

