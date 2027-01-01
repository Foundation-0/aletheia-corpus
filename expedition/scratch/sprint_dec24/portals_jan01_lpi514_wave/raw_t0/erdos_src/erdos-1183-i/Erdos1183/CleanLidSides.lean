import Erdos1183.CleanLidTrace

/-!
An entire padded ray meets at most two slabs of a remote dyadic
group. This geometric fact is independent of the exacting depth,
and remains valid when the slab cut exceeds the physical top.
-/
namespace Erdos1183.World.Ray.Fits
open Finset Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {r : Ray} {A J i j k : ℕ} (hr : r.Fits P S)

include hr in
theorem span (hi : r.i < 2*A) : pad r.i * r.d < P.book.D (6*A) := by
  have hp := hr.ipos
  have hd : r.d < P.book.D (r.i+1) := by exact_mod_cast hr.band.high
  have hv : pad r.i * r.d ≤ 2^(r.i+2 + (2^(r.i+1)+1)) :=
    (length_bits (n := pad r.i) (i := r.i) le_rfl).mul
      (hd.le.trans (P.kit.place (Nat.succ_pos _)).2.le)
  have hm : r.i+3 ≤ 2^(r.i+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := r.i)
    omega
  have hk : r.i+2+(2^(r.i+1)+1) ≤ 2^(r.i+2) := by
    rw [show r.i+2=r.i+1+1 by omega,pow_succ 2 (r.i+1)]
    omega
  have hg : 2^(r.i+2) < 2^(6*A) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact hv.trans_lt ((Nat.pow_lt_pow_right (by decide) (hk.trans_lt hg)).trans_le
    (P.kit.place (by omega : 0 < 6*A)).1)

include hr in
theorem endpoints (hi : r.i < 2*A) (hj : j ≤ pad r.i) :
    P.book.Q (6*A) (r.place P j) = P.book.Q (6*A) (r.place P 0) ∨
    P.book.Q (6*A) (r.place P j) = P.book.Q (6*A) (r.place P (pad r.i)) := by
  let D := (P.book.D (6*A):ℤ)
  have hp : 0 < D := by unfold D; exact_mod_cast P.book.pos (6*A)
  have h₁ : r.place P 0 ≤ r.place P j := by
    simp only [Ray.place,Ray.point,atPos,Phase.place]
    omega
  have h₂ : r.place P j ≤ r.place P (pad r.i) := by
    simp only [Ray.place,Ray.point,atPos,Phase.place]
    have := Nat.mul_le_mul_right r.d hj
    omega
  have h₃ : r.place P (pad r.i) ≤ r.place P 0+D := by
    simp only [Ray.place,Ray.point,atPos,Phase.place,D]
    have := hr.span hi
    omega
  have a := Int.ediv_le_ediv hp h₁
  have b := Int.ediv_le_ediv hp h₂
  have c := Int.ediv_le_ediv hp h₃
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hp.ne'] at c
  unfold Layout.Q
  unfold D at *
  omega

theorem stable (hj : j ≤ pad r.i) (hk : k ≤ pad r.i)
    (he : P.book.Q (6*A) (r.place P j) = P.book.Q (6*A) (r.place P k)) :
    P.phase.roof (6*A) (hr.name J j) = P.phase.roof (6*A) (hr.name J k) := by
  rw [hr.name_at hj,hr.name_at hk,P.phase.roof_key,P.phase.roof_key,P.phase.high_eq]
  rcases le_total (6*A) P.top with hl|hl
  · exact Layout.Agree.of_quot he hl
  have hh := (hr.higher hr.top hj).trans (hr.higher hr.top hk).symm
  exact (Layout.Agree.of_quot (b := 0) (e := P.phase.exacted J) hh le_rfl).mono hl le_rfl le_rfl

theorem sides (hi : r.i < 2*A) (hj : j ≤ pad r.i) :
    P.phase.roof (6*A) (hr.name J j) = P.phase.roof (6*A) (hr.name J 0) ∨
    P.phase.roof (6*A) (hr.name J j) = P.phase.roof (6*A) (hr.name J (pad r.i)) :=
  (hr.endpoints hi hj).imp (hr.stable hj (Nat.zero_le _)) (hr.stable hj le_rfl)

end
end Erdos1183.World.Ray.Fits
