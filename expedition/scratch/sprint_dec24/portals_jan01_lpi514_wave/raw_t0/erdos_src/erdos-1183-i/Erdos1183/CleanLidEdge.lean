import Erdos1183.CleanLidRows

/-!
Every segment of two padded lengths contains one admissible padded
subrow. This applies to an arbitrary phase, including an interval
that meets the edge of a slab.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {j x d n t : ℕ}

theorem double_span (ha : P.B < j) (hb : P.book.Band j d) :
    (2*pad j)*d ≤ P.book.D (border j) := by
  have hp := P.large
  have hd : d < P.book.D (j+1) := by exact_mod_cast hb.high
  have hv : pad j*d ≤ 2^(j+2 + (2^(j+1)+1)) :=
    (length_bits (n := pad j) (i := j) le_rfl).mul
      (hd.le.trans (P.kit.place (Nat.succ_pos _)).2.le)
  have hm : j+4 ≤ 2^(j+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := j)
    omega
  have hk : j+2+(2^(j+1)+1)+1 ≤ 2^(j+2) := by
    rw [show j+2=j+1+1 by omega,pow_succ 2 (j+1)]
    omega
  have hu := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (P.ready _ ha).footprint
  have hn : 0 < border j := by have := (P.ready _ ha).footprint; omega
  rw [Nat.mul_assoc,Nat.mul_comm 2]
  exact (Nat.mul_le_mul_right 2 hv).trans ((pow_succ _ _).ge.trans
    ((Nat.pow_le_pow_right (by decide) (hk.trans hu)).trans (P.kit.place hn).1))

theorem between (P : World) {y z : ℕ} (hx : x ≤ y) (hy : y ≤ z)
    (he : P.book.Q t (P.atPos z) = P.book.Q t (P.atPos x)) :
    P.book.Q t (P.atPos y) = P.book.Q t (P.atPos x) := by
  have hp : (0 : ℤ) < P.book.D t := by exact_mod_cast P.book.pos t
  have hm : Monotone fun a : ℕ => P.book.Q t (P.atPos a) := by
    intro a b h
    apply Int.ediv_le_ediv hp
    simp only [atPos,Phase.place]
    omega
  exact le_antisymm ((hm hy).trans_eq he) (hm hx)

theorem half (ha : P.B < j) (hb : P.book.Band j d) (x : ℕ) :
    ∃ a ≤ pad j, P.book.Q (border j) (P.atPos (x+a*d+pad j*d)) =
      P.book.Q (border j) (P.atPos (x+a*d)) := by
  let q := fun a : ℕ => P.book.Q (border j) (P.atPos (x+a))
  have hp : (0 : ℤ) < P.book.D (border j) := by exact_mod_cast P.book.pos _
  have hm : Monotone q := by
    intro a b h
    apply Int.ediv_le_ediv hp
    simp only [atPos,Phase.place]
    omega
  have hn : q (pad j*d+pad j*d) ≤ q 0+1 := by
    have hd := double_span ha hb
    rw [two_mul,add_mul] at hd
    have hh : P.atPos (x+(pad j*d+pad j*d)) ≤ P.atPos (x+0)+P.book.D (border j) := by
      simp only [atPos,Phase.place]
      omega
    have hu := Int.ediv_le_ediv hp hh
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hp.ne'] at hu
    exact hu
  by_cases h : q (pad j*d) = q 0
  · exact ⟨0,Nat.zero_le _,by simpa only [q,zero_mul,add_zero] using h⟩
  refine ⟨pad j,le_rfl,?_⟩
  rw [add_assoc]
  change q (pad j*d+pad j*d) = q (pad j*d)
  have := hm (Nat.zero_le (pad j*d))
  have := hm (Nat.le_add_right (pad j*d) (pad j*d))
  omega

end
end Erdos1183.World.Lid
