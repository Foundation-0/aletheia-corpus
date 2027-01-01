import Erdos1183.AngleChannel

/-! Scaled square forcing. A short rotated increment may be a
polynomially bounded combination of several equality edges. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle Row Slot
open scoped Classical

variable {M K a g x : ℤ} {U : Channel M}

def allowance (U : Channel M) := 3*M^2*(U.B+2*M*(U.Z*U.B))

theorem fee (U : Channel M) : M*U.B ≤ allowance U := by
  have hm := U.control.mpos
  have hz := U.expand
  have hb := U.control.bpos
  have h1 : M ≤ 3*M^2 := by nlinarith only [hm]
  have h2 : U.B ≤ U.B+2*M*(U.Z*U.B) := le_add_of_nonneg_right (by positivity)
  exact mul_le_mul h1 h2 hb.le (by positivity)

theorem gap (U : Channel M) : M ≤ (U.G:ℤ) := by
  by_contra! h
  have hm := U.control.mpos
  have hz := U.expand
  have hb := U.control.bpos
  have hp : 1 ≤ U.Z*U.B := by nlinarith only [hz,hb]
  have hs := le_mul_of_one_le_right (show 0 ≤ 3*M^2 by positivity) hp
  have ht := hs.trans U.control.driftBudget
  nlinarith only [h,hm,Int.natCast_nonneg U.G,ht]

theorem positive_force (h : NearZero U.b (K*U.L) g) (ha : 0 < a)
    (ht : a*K^2 ≤ 4*M^2)
    (he : ShortMod (radix U.p) (allowance U) (a*(phaseNum U.b*g^2))) :
    (radix U.p:ℤ) ∣ g := by
  by_contra hn
  obtain ⟨v,hv,hb⟩ := h.witness
  have hq : 0 < U.q := by have := U.control.qpos; omega
  have h1 := sq_lower U.control.upper (by positivity)
    (hv.nonzero U.control.prime U.control.inj hn)
  have h2 : sqValue U.p v ≤ K^2*U.C := by
    apply le_of_mul_le_mul_left _ hq
    have hs := sq_upper U.control.lower hb
    rw [mul_pow] at hs
    have hl := mul_le_mul_of_nonneg_left U.control.area (sq_nonneg K)
    linarith only [hs,hl]
  obtain ⟨z,hz,hz'⟩ := he
  have hp := sq_nn U.p v
  have hh : a*sqValue U.p v = z := by
    apply sub_eq_zero.mp
    apply cast_zero_small (P := radix U.p)
    · rw [Int.cast_sub,← hz',Int.cast_mul,Int.cast_mul a,hv.phase U.control.prime,sub_self]
    · refine (abs_sub _ _).trans_lt ((add_le_add ?_ hz).trans_lt U.control.nowrap)
      rw [abs_of_nonneg (mul_nonneg ha.le hp)]
      exact (mul_le_mul_of_nonneg_left h2 ha.le).trans
        ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ht U.control.cpos.le))
  have hh' : sqValue U.p v ≤ allowance U :=
    (le_mul_of_one_le_left hp (by omega : 1 ≤ a)).trans (hh.le.trans ((le_abs_self _).trans hz))
  exact U.control.sharp.not_ge
    (h1.trans (mul_le_mul_of_nonneg_left hh' (by positivity)))

theorem force (h : NearZero U.b (K*U.L) g) (ha : a ≠ 0)
    (ht : |a| * K^2 ≤ 4*M^2)
    (he : ShortMod (radix U.p) (M*U.B) (a*(phaseNum U.b*g^2))) :
    (radix U.p:ℤ) ∣ g := by
  apply positive_force h (abs_pos.mpr ha) ht
  rcases le_or_gt 0 a with hs|hs
  · rw [abs_of_nonneg hs]
    exact he.mono (fee U)
  · rw [abs_of_neg hs,neg_mul]
    exact he.neg.mono (fee U)

theorem near (U : Channel M) {e : Pair} (h : U.Agrees e) :
    NearZero U.b U.L (e.g U.D) :=
  joint_near U.control.prime U.control.lpos h.1

theorem fine (U : Channel M) {e : Pair} (h : U.Agrees e) :
    ShortMod (radix U.p) U.B (phaseNum U.b * (e.g U.D)) ∧
    ShortMod (radix U.p) U.B
      (phaseNum U.b*(e.v/(U.D:ℤ))^2 - phaseNum U.b*(e.u/(U.D:ℤ))^2) := by
  rw [Pair.g,mul_sub]
  exact ⟨ShortMod.of_bin U.control.bpos (same_phase h.1),
    ShortMod.of_bin U.control.bpos (same_rough h.1)⟩

end Erdos1183.Terminal.Conic
