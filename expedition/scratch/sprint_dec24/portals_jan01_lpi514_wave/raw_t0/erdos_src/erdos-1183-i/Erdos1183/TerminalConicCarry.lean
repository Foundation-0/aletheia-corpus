import Erdos1183.TerminalConicWidth

/-! Every short linear relation between three physical equality
edges holds on their unwrapped increments at an angular slot. -/

namespace Erdos1183.Terminal.Conic
open Angle Row Slot

variable {M t L a b c x y z : ℤ} {m : ℕ} {p : Fin m → ℕ} {v : Choice p}
variable {A B C : Pair} {U : Channel M} {D : ℕ}

def mix (a b c x y z : ℤ) := a*x-b*y-c*z

theorem mix_le (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hz : |z| ≤ L) :
    |mix a b c x y z| ≤ 3*t*L := by
  have ht : 0 ≤ t := (abs_nonneg _).trans ha
  unfold mix
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (le_refl _)).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul ha hx (abs_nonneg _) ht)
    (mul_le_mul hb hy (abs_nonneg _) ht)) (mul_le_mul hc hz (abs_nonneg _) ht)).trans ?_
  exact le_of_eq (by ring)

theorem mix_near (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t)
    (hx : NearZero v L x) (hy : NearZero v L y) (hz : NearZero v L z) :
    NearZero v (3*t*L) (mix a b c x y z) := by
  obtain ⟨u,hu,he⟩ := hx.witness
  obtain ⟨w,hw,hf⟩ := hy.witness
  obtain ⟨r,hr,hg⟩ := hz.witness
  refine ⟨fun i => mix a b c (u i) (w i) (r i),?_,fun i =>
    mix_le ha hb hc (he i) (hf i) (hg i)⟩
  intro i
  unfold mix
  push_cast
  rw [hu i,hw i,hr i]
  unfold coord
  push_cast
  ring

theorem mix_bound (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t)
    (hd : 0 < D) (h : a*A.offset = b*B.offset+c*C.offset) :
    |mix a b c (A.g D) (B.g D) (C.g D)| ≤ 3*t := by
  have hp : (0:ℤ) < D := by exact_mod_cast hd
  have he : mix a b c (A.g D) (B.g D) (C.g D) * (D:ℤ) =
      -mix a b c (A.tail D) (B.tail D) (C.tail D) := by
    rw [A.basic D,B.basic D,C.basic D] at h
    unfold mix
    linear_combination h
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_neg,abs_of_pos hp]
  exact mix_le ha hb hc (Digits.low_bound hd _ _) (Digits.low_bound hd _ _) (Digits.low_bound hd _ _)

theorem mix_zero (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t)
    (ht : 3*t ≤ M) (h : a*A.offset = b*B.offset+c*C.offset)
    (hA : U.Agrees A) (hB : U.Agrees B) (hC : U.Agrees C) :
    mix a b c (A.g U.D) (B.g U.D) (C.g U.D) = 0 := by
  by_contra hn
  have hu := (mix_bound ha hb hc U.pos h).trans (ht.trans (gap U))
  apply (U.control.gap _ hn _).not_ge hu
  have hm : t ≤ M := by have := U.control.mpos;omega
  have hr := mix_near ha hb hc (near U hA) (near U hB) (near U hC)
  obtain ⟨v,hv,he⟩ := hr.witness
  exact ⟨v,hv,fun i => (he i).trans
    (mul_le_mul_of_nonneg_right (by omega) U.control.lpos.le)⟩

end Erdos1183.Terminal.Conic
