import Erdos1183.DigitGap
import Erdos1183.AngleIdentity

/-! Passage from physical displacements to the unwrapped digit scale. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

open Erdos1183.Digits

structure Pair where
  u : ℤ
  v : ℤ

namespace Pair

def offset (a : Pair) := a.v-a.u
def g (D : ℕ) (a : Pair) := a.v/(D:ℤ)-a.u/(D:ℤ)
def p (D P : ℕ) (a : Pair) := change D P a.v a.u
def tail (D : ℕ) (a : Pair) := below D a.v a.u

theorem basic (D : ℕ) (a : Pair) : a.offset = a.tail D + D*a.g D := by
  unfold offset tail below g
  linarith only [Int.emod_add_mul_ediv a.v (D:ℤ),Int.emod_add_mul_ediv a.u (D:ℤ)]

theorem pdvd (D P : ℕ) (a : Pair) : (P:ℤ) ∣ a.g D - a.p D P := by
  unfold p change Digits.read
  rw [Int.emod_def,Int.emod_def]
  refine ⟨a.v/(D:ℤ)/(P:ℤ)-a.u/(D:ℤ)/(P:ℤ),?_⟩
  unfold g
  ring

theorem reduce (D P : ℕ) {a b : Pair} (h : (P:ℤ) ∣ b.g D - a.g D) :
    (P:ℤ) ∣ b.p D P - a.p D P := by
  have hh := dvd_add (dvd_sub h (b.pdvd D P)) (a.pdvd D P)
  rwa [show b.g D-a.g D-(b.g D-b.p D P)+(a.g D-a.p D P) = b.p D P-a.p D P by ring] at hh

theorem zero {D P : ℕ} (hp : 0 < P) {a : Pair} (h : (P:ℤ) ∣ a.g D) : a.p D P = 0 := by
  have hh := dvd_sub h (a.pdvd D P)
  rw [sub_sub_cancel] at hh
  exact Int.eq_zero_of_abs_lt_dvd hh (change_bound hp D _ _)

end Pair

open Gaps
variable {D R : ℕ} {a b c : Pair}

theorem transfer (h : Gaps M r s) (hd : 0 < D) (a b c : Pair) :
    |(D:ℤ)*form r s (a.g D) (b.g D) (c.g D)| ≤
      |form r s a.offset b.offset c.offset| + 3*M*D := by
  have hh := h.bound (low_bound hd a.v a.u) (low_bound hd b.v b.u) (low_bound hd c.v c.u)
  have he : (D:ℤ)*form r s (a.g D) (b.g D) (c.g D) =
      form r s a.offset b.offset c.offset - form r s (a.tail D) (b.tail D) (c.tail D) := by
    rw [a.basic D,b.basic D,c.basic D]
    unfold form; ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add le_rfl hh)

end
end Erdos1183.Angle
