import Erdos1183.AngleIdentity
import Erdos1183.MetricTags

/-! A small signed residue vector with a sufficiently small scaled square
must vanish at every prime. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}


structure NearZero (b : Choice p) (L g : ℤ) : Prop where
  witness : ∃ v : Fin m → ℤ, Represents b v g ∧ ∀ i, |v i| ≤ L

theorem NearZero.sub (h : NearZero b L x) (h' : NearZero b L y) : NearZero b (2*L) (x-y) := by
  obtain ⟨v,hv,h1⟩ := h.witness
  obtain ⟨w,hw,h2⟩ := h'.witness
  refine ⟨v-w,Metric.rep_sub hv hw,?_⟩
  intro i
  rw [Pi.sub_apply]
  exact (abs_sub _ _).trans (by linarith only [h1 i,h2 i])

theorem force (H : Tame b M q L B C) {g a : ℤ}
    (hl : NearZero b (2*L) g) (ha : 0 < a) (hu : a ≤ M^2)
    (hs : 4*M^2*C + 3*M^2*V < (radix p:ℤ))
    (hsharp : 2*q*(3*M^2*V) < (radix p:ℤ))
    (he : ShortMod (radix p) (3*M^2*V) (a*(phaseNum b*g^2))) :
    (radix p:ℤ) ∣ g := by
  by_contra hn
  obtain ⟨v,hv,hb⟩ := hl.witness
  have hq : 0 < q := by have := H.qpos; omega
  have h1 := sq_lower H.upper (by positivity) (hv.nonzero H.prime H.inj hn)
  have h2 : sqValue p v ≤ 4*C := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [sq_upper H.lower hb,H.area]
  obtain ⟨z,hz,hz'⟩ := he
  have hp := sq_nn p v
  have hh : a*sqValue p v = z := by
    apply sub_eq_zero.mp
    apply cast_zero_small (P := radix p)
    · rw [Int.cast_sub,← hz',Int.cast_mul,Int.cast_mul a,hv.phase H.prime,sub_self]
    · refine (abs_sub _ _).trans_lt ((add_le_add ?_ hz).trans_lt hs)
      rw [abs_of_nonneg (mul_nonneg ha.le hp)]
      exact (mul_le_mul hu h2 hp (sq_nonneg _)).trans_eq (by ring)
  have hh' : sqValue p v ≤ 3*M^2*V :=
    (le_mul_of_one_le_left hp (by omega : 1 ≤ a)).trans
      (hh.le.trans ((le_abs_self _).trans hz))
  exact hsharp.not_ge (h1.trans (mul_le_mul_of_nonneg_left hh' (by positivity)))


theorem triple_mod (H : Tame b M q L B C)
    (hg : Gaps M r s) (he : Gaps.form r s x y z = 0)
    (hx : NearZero b L x) (hy : NearZero b L y) (hz : NearZero b L z)
    (hs : 4*M^2*C + 3*M^2*V < (radix p:ℤ))
    (hsharp : 2*q*(3*M^2*V) < (radix p:ℤ))
    (ha : ShortMod (radix p) V (phaseNum b*x^2+J*x))
    (hb : ShortMod (radix p) V (phaseNum b*y^2+J*y))
    (hc : ShortMod (radix p) V (phaseNum b*z^2+J*z)) :
    ((radix p:ℤ) ∣ y-x) ∧ ((radix p:ℤ) ∣ z-x) := by
  obtain ⟨h1,h2⟩ := hg.eliminate he ha hb hc
  have hr := hg.left
  have ht := hg.right
  have hm := hg.pos
  exact ⟨force H (hy.sub hx) (by positivity)
    ((mul_le_mul hg.sl hg.total (by positivity) hm.le).trans_eq (sq M).symm) hs hsharp h2,
    force H (hz.sub hx) (by positivity)
      ((mul_le_mul hg.rl hg.sl ht.le hm.le).trans_eq (sq M).symm) hs hsharp h1⟩

end
end Erdos1183.Angle
