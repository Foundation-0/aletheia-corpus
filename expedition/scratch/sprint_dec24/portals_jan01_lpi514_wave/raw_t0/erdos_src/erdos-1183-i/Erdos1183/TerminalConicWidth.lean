import Erdos1183.TerminalConicGrid
import Erdos1183.TerminalConicForce

/-! Finite margins for the conic certificates. The scale N dominates
the grid side lengths, and M is the angular parameter. -/

namespace Erdos1183.Terminal.Conic
open Angle

structure Broad (s N : ℕ) (M : ℤ) : Prop where
  big : 256 ≤ N
  span : 2*(s+1) ≤ N
  room : (N:ℤ)^32 ≤ M

variable {M a b W : ℤ} {s N k j : ℕ} {x y : Point} {e : Line}

namespace Broad
variable (H : Broad s N M)
include H

theorem size : 256 ≤ (N:ℤ) := by exact_mod_cast H.big

theorem pos : 0 < (N:ℤ) := by have := H.size;omega

theorem pow (h : k ≤ j) : (N:ℤ)^k ≤ (N:ℤ)^j :=
  pow_le_pow_right₀ (by have := H.size;omega) h

theorem room_at (h : k ≤ 32) : (N:ℤ)^k ≤ M := (H.pow h).trans H.room

theorem times (h : a ≤ (N:ℤ)) (h' : 0 ≤ b) (hu : b ≤ (N:ℤ)^k) : a*b ≤ (N:ℤ)^(k+1) := by
  rw [pow_succ']
  exact mul_le_mul h hu h' H.pos.le

omit H in
theorem lift (h : |a| ≤ (N:ℤ)^k) (h' : |b| ≤ (N:ℤ)^j) :
    |a*b| ≤ (N:ℤ)^(k+j) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul h h' (abs_nonneg _) (by positivity)

theorem det_bound (hx : Bounded N x) (hy : Bounded N y) :
    |det x y| ≤ (N:ℤ)^3 := by
  have hu : 2*(N:ℤ)^2 ≤ (N:ℤ)^3 :=
    H.times (by have := H.size;omega) (sq_nonneg _) le_rfl
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hx.1 hy.2 (abs_nonneg _) H.pos.le)
    (mul_le_mul hx.2 hy.1 (abs_nonneg _) H.pos.le)).trans ?_
  exact le_trans (le_of_eq (by ring)) hu

theorem side (ha : Bounded s e.1) (hb : Bounded s e.2) : Bounded N (direction e) :=
  direction_size (by have := H.span;omega) ha hb

theorem total : 3*(N:ℤ)^3 ≤ (N:ℤ)^4 :=
  H.times (by have := H.size;omega) (by positivity) le_rfl

theorem scaled (h : a.natAbs ≤ budget 5 (N^2)) : |a| ≤ (N:ℤ)^11 := by
  have h1 : budget 5 (N^2) ≤ N^11 := by
    change 120*(N^2)^5 ≤ N^11
    rw [← pow_mul,pow_succ' N 10]
    exact Nat.mul_le_mul_right _ (by have := H.big;omega)
  have := h.trans h1
  rw [← Int.natCast_natAbs,← Int.natCast_pow]
  exact_mod_cast this

theorem error (ha : |a| ≤ (N:ℤ)^4) (hb : |b| ≤ (N:ℤ)^3) :
    |2*a*b| ≤ (N:ℤ)^8 := by
  rw [mul_assoc,abs_mul,abs_of_pos (by decide : 0 < (2:ℤ))]
  exact H.times (k := 7) (by have := H.size;omega) (abs_nonneg _) (lift ha hb)

theorem row_cost (hw : 0 ≤ W) : (N:ℤ)^6*W + (N:ℤ)^8*W ≤ (N:ℤ)^9*W := by
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hw
  have h1 : 2*(N:ℤ)^8 ≤ (N:ℤ)^9 := H.times (by have := H.size;omega) (by positivity) le_rfl
  have h2 := H.pow (by decide : 6 ≤ 8)
  omega

theorem bill (hw : 0 ≤ W) : 5*((N:ℤ)^11*((N:ℤ)^9*W)) ≤ M*W := by
  rw [← mul_assoc ((N:ℤ)^11),← pow_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw
  exact (H.times (by have := H.size;omega) (by positivity) le_rfl).trans (H.room_at (by decide))

theorem force_bound (h : |a| ≤ (N:ℤ)^17) : |a| * ((N:ℤ)^2)^2 ≤ 4*M^2 := by
  rw [← pow_mul]
  have hl : (N:ℤ)^21 ≤ M := H.room_at (by decide)
  have hm : M ≤ 4*M^2 := by
    have hm : 1 ≤ M := by simpa using H.room_at (k := 0) (by decide)
    nlinarith only [hm]
  apply le_trans _ (hl.trans hm)
  rw [show (21:ℕ) = 17+2*2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Broad
end Erdos1183.Terminal.Conic
