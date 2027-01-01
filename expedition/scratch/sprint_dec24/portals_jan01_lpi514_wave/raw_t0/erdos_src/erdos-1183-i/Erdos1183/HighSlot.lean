import Erdos1183.MatchDigit

/-! Parameters for applying the arithmetic trajectory estimate to a high
slot. N is the entire projection cost, not the reference count. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction

variable {S : Finset ℕ} {k N M D m : ℕ} {p : Fin m → ℕ} {b : Choice p} {q L B C : ℤ}

open Erdos1183.Metric

structure High (M N m : ℕ) where
  p : Fin m → ℕ
  b : Choice p
  q : ℤ
  L : ℤ
  B : ℤ
  C : ℤ
  H : ℤ
  tame : Tame b M q L B C
  small : ∀ i, 4*(N:ℤ)*L < (p i:ℤ)
  round : Rounding p q H (2*(N:ℤ)*L) N (N*(2*(M:ℤ)+1)) B

theorem room {a z K : ℕ} (ha : 3 ≤ a) (hm : 0 < m) (hl : 0 < K)
    (hn : 64*N^2*(M+1) ≤ z) (hz : z ≤ a) (hw : 2*m*K^2 ≤ z) :
    4*N*K < a^100 ∧ 8*m*(2*N*K)^2 < a^100 ∧
    4*m*a^98*(2*N*K)^2 < a^100 ∧ 8*(N^2+2*N*(N*(2*M+1))) ≤ z := by
  have hh : 64*N^2 ≤ z :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < M+1)).trans hn
  have hv : 16*m*(2*N*K)^2 ≤ z^2 := by
    have h := Nat.mul_le_mul hh hw
    linarith only [h,show 0 ≤ N^2*m*K^2 by positivity]
  have hq : z^2 < a^100 := (Nat.pow_le_pow_left hz 2).trans_lt
    (Nat.pow_lt_pow_right (by omega) (by decide))
  have hp : 0 < a^100 := pow_pos (by omega) _
  refine ⟨?_,?_,?_,?_⟩
  · have h1 : N*K ≤ (N*K)^2 := Nat.le_self_pow (by decide) _
    have h2 := Nat.le_mul_of_pos_left ((N*K)^2) hm
    linarith only [h1,h2,hv,hq,show 0 ≤ N*K by positivity]
  · linarith only [hv,hq,show 0 ≤ m*(2*N*K)^2 by positivity]
  · have h1 := Nat.mul_le_mul_right (a^98) (hv.trans (Nat.pow_le_pow_left hz 2))
    have h2 : a^2*a^98 = a^100 := by rw [← pow_add]
    rw [h2] at h1
    linarith only [h1,hp]
  · linarith only [hn,show 0 ≤ N^2*M by positivity,show 0 ≤ N^2 by positivity]


variable {a z K w R : ℕ} [NeZero R] {banned : Finset ℕ}

def highOfData (U : Data a m K w R banned)
    (ha : 3 ≤ a) (hm : 2 ≤ m) (hL : 0 < K)
    (hmz : 12*M^4 < z) (hza : z ≤ a) (hM : 0 < M) (hl : 2*m*K^2 ≤ z)
    (hn : 64*N^2*(M+1) ≤ z) : High M N m := by
  have t := U.regular ha hm hL hmz hza hM hl
  obtain ⟨h1,h2,h3,h4⟩ := room ha (by omega : 0 < m) hL hn hza hl
  have hh := U.estimate (by omega) hm (by omega) hza
  refine ⟨U.prime,U.choice,U.q,K,U.B z,U.C z,(↑(a^98:ℕ):ℤ),t.toTame,?_,
    ⟨U.isPrime,by have := t.qpos; omega,t.lower,?_,?_,?_,t.bpos,?_⟩⟩
  · intro i
    exact_mod_cast h1.trans_le (U.qlow.trans (U.narrow i).1)
  · intro i; exact_mod_cast (U.narrow i).2.le
  · exact_mod_cast h2.trans_le U.qlow
  · exact_mod_cast h3.trans_le U.qlow
  · unfold loss
    have hu : 2*U.q*(4*((N^2+2*N*(N*(2*M+1)))*U.B z)) ≤ radix U.prime := by
      apply le_trans _ hh.fine_bound
      calc
        _ = U.B z*(U.q*(8*(N^2+2*N*(N*(2*M+1))))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    exact_mod_cast hu

end
end Erdos1183.Trajectory
