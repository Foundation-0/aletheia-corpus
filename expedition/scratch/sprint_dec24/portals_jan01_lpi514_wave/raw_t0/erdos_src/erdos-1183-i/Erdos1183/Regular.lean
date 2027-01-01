import Erdos1183.Precision

/-! The selected slot has all the required paired-label and midpoint estimates. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {a M L w R z : ℕ} [NeZero R] {banned : Finset ℕ}


namespace Data
variable (A : Data a m L w R banned)

def B (z : ℕ) := fineWidth (radix A.prime) A.q z
def C (z : ℕ) := roughWidth (radix A.prime) A.q z

theorem square_le (ha : 0 < a) (hm : 2 ≤ m) : A.q^2 ≤ radix A.prime :=
  (Nat.pow_le_pow_right ((show 0 < a^100 by positivity).trans_le A.qlow) hm).trans
    (radix_min (fun j => (A.narrow j).1))

theorem estimate (ha : 0 < a) (hm : 2 ≤ m) (hz : 0 < z) (hza : z ≤ a) :
    Precision (radix A.prime) A.q z (A.B z) (A.C z) := by
  have hq := (Nat.le_self_pow (by decide : 100 ≠ 0) a).trans A.qlow
  apply precision _ (ha.trans_le hq) hz
  exact (Nat.mul_le_mul_left A.q (hza.trans hq)).trans ((sq A.q).symm.le.trans (A.square_le ha hm))

theorem regular (ha : 3 ≤ a) (hm : 2 ≤ m) (hL : 0 < L)
    (hmz : 12*M^4 < z) (hza : z ≤ a) (hM : 0 < M) (hl : 2*m*L^2 ≤ z) :
    Regular A.choice M A.q L (A.B z) (A.C z) := by
  have ha' : 0 < a := by omega
  have hz : 0 < z := by omega
  have hq := (Nat.le_self_pow (by decide : 100 ≠ 0) a).trans A.qlow
  have h2 : z^2 ≤ A.q := (Nat.pow_le_pow_left hza 2).trans
    ((Nat.pow_le_pow_right ha' (by decide : 2 ≤ 100)).trans A.qlow)
  have hsmall : 2*M < z := by
    have := Nat.le_self_pow (by decide : 4 ≠ 0) M
    omega
  have hzc := A.estimate ha' hm hz hza
  obtain ⟨hf,hr,hm',hs⟩ := hzc.envelope hmz h2
  have hu : 2*M ≤ a^6 := hsmall.le.trans (hza.trans (Nat.le_self_pow (by decide) a))
  have ht := hzc.threshold ha' hsmall.le A.qlow
  have hshort : 2*M*L < A.q := by
    have ll : L ≤ z := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*m)).trans hl)
    apply lt_of_lt_of_le _ h2
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_right hsmall hL).trans_le (Nat.mul_le_mul_left z ll)
  have hupper (i : Fin m) : A.prime i ≤ 2*A.q := by
    have h8 := (Nat.pow_le_pow_right ha' (by decide : 98 ≤ 100)).trans A.qlow
    have := A.narrow i
    omega
  have hq' : (2 : ℤ) < A.q := by omega
  have hf' : 2*M*A.B z < radix A.prime := by omega
  refine ⟨⟨A.isPrime,A.inj,by omega,?_,?_,hq',by omega,?_,?_,?_,?_,?_,?_,
    phase_clear A.certified hu ht hf⟩,⟨?_,?_,by omega⟩⟩
  · intro i; exact_mod_cast (A.narrow i).1
  · intro i; exact_mod_cast hupper i
  · exact_mod_cast hzc.pos
  · exact_mod_cast hzc.cg hz
  · exact_mod_cast hshort
  · exact_mod_cast hf'
  · exact_mod_cast hr
  · exact_mod_cast hzc.area hl
  · exact_mod_cast hm'
  · exact_mod_cast hs

end Data
end
end Erdos1183.Slot
