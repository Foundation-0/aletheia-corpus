import Erdos1183.WorldRay

/-!
A later sign table is constant on each quotient block above the
moving band. Even the full padded ray crosses at most one such
boundary. The product of all later signs is a single change.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem one_change {q : ℕ → ℤ} {f : ℕ → Bool} (hn : 0 < n)
    (hq : Monotone q) (hb : ∀ j < n, q j ≤ q 0+1)
    (hf : ∀ j < n, ∀ k < n, q j = q k → f j = f k) :
    ∃ k ≤ n, ∀ j < n, f j = (f 0 ^^ decide (k ≤ j)) := by
  by_cases h : ∃ j < n, f j ≠ f 0
  · let k := Nat.find h
    have hk : k < n ∧ f k ≠ f 0 := Nat.find_spec h
    have he : q k ≠ q 0 := fun h => hk.2 (hf k hk.1 0 hn h)
    refine ⟨k,hk.1.le,?_⟩
    intro j hj
    by_cases hv : k ≤ j
    · have hm : q k = q j := by
        have := hq hv
        have := hq (Nat.zero_le k)
        have := hb j hj
        omega
      rw [← hf k hk.1 j hj hm,decide_eq_true hv]
      have hh := hk.2
      revert hh
      cases f k <;> cases f 0 <;> decide
    have hu : f j = f 0 := of_not_not fun hn => hv (Nat.find_min' h ⟨hj,hn⟩)
    rw [hu,decide_eq_false hv,Bool.xor_false]
  refine ⟨n,le_rfl,?_⟩
  intro j hj
  rw [decide_eq_false hj.not_ge,Bool.xor_false]
  exact of_not_not fun he => h ⟨j,hj,he⟩

end
end Erdos1183.World.Lid

namespace Erdos1183.World.Ray
open Finset Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {r : Ray} {j : ℕ}

def high (P : World) (r : Ray) (j : ℕ) := P.book.Q (r.i+2) (r.place P j)

theorem monotone (P : World) (r : Ray) : Monotone (high P r) := by
  intro j k hk
  apply Int.ediv_le_ediv (by exact_mod_cast P.book.pos (r.i+2))
  have := Nat.mul_le_mul_right r.d hk
  simp only [place,point,atPos,Phase.place]
  omega

namespace Fits
variable (hr : r.Fits P S)
include hr

theorem span_next : pad r.i*r.d ≤ P.book.D (r.i+2) := by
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
  exact hv.trans ((Nat.pow_le_pow_right (by decide) hk).trans
    (P.kit.place (by omega : 0 < r.i+2)).1)

theorem across (hj : j < r.n) : high P r j ≤ high P r 0+1 := by
  let D := (P.book.D (r.i+2):ℤ)
  have hp : 0 < D := by unfold D; exact_mod_cast P.book.pos _
  have he : r.place P j ≤ r.place P 0+D := by
    simp only [place,point,atPos,Phase.place,D]
    have := (Nat.mul_le_mul_right r.d (hj.le.trans hr.bound)).trans hr.span_next
    omega
  have hh := Int.ediv_le_ediv hp he
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hp.ne'] at hh
  exact hh

theorem change {f : ℕ → Bool}
    (hf : ∀ j < r.n, ∀ k < r.n, high P r j = high P r k → f j = f k) :
    ∃ k ≤ r.n, ∀ j < r.n, f j = (f 0 ^^ decide (k ≤ j)) :=
  Lid.one_change hr.positive (monotone ..) (fun _ hj => hr.across hj) hf

end Fits
end
end Erdos1183.World.Ray
