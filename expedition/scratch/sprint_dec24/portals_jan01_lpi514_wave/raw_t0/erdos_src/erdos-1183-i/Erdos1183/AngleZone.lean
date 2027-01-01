import Erdos1183.AngleTilt
import Erdos1183.AngleStrip

/-! Each allowed position may have its own scale, displacement
within an interval, and translation within the drift tolerance. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


namespace Channel
variable {U : Channel M} {a a' : Pair} {d E W A N Z : ℤ}

def Zone (U : Channel M) (W E J x : ℤ) :=
  ∃ d a, U.Seen d a ∧ |a.offset-W| ≤ E ∧ |x-a.u| ≤ J*(d+(U.D:ℤ))

theorem zone_count {T : Finset ℤ} (hJ : 1 ≤ J) (hz : 0 < Z)
    (hm : 128*Z*J ≤ M) (hn : 0 ≤ N) (hs : U.size ≤ 2*M*N)
    (he : 2*E+2*(U.D:ℤ) < U.size)
    (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (ht : ∀ x ∈ T, U.Zone W E J x) :
    (T.card:ℤ)*Z ≤ N := by
  rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simpa [h] using hn
  obtain ⟨d,a,ha,hw,_⟩ := ht x hx
  have hd := ha.lower
  have hl := (U.power_room hJ hz hm hn hs).trans (mul_le_mul_of_nonneg_left hd.le hn)
  refine strip_count (b := (U.D:ℤ)*U.speed a*U.changeOf a)
    (radix_pos U.control.prime) (by exact_mod_cast U.pos) hn hz
    ((Int.natCast_nonneg _).trans_lt hd) (ha.upper.trans (U.tolerates hJ))
    (U.width_room hJ hz hm) hl hspan ?_
  intro y hy
  obtain ⟨d',a',ha',hw',hy'⟩ := ht y hy
  exact ha.shift ha' (ha.unique ha' he hw hw') hJ hy'

theorem Seen.fits (h : U.Seen d a) (he : 2*E ≤ 3*M^2*d) :
    2*E+2*(U.D:ℤ) < U.size := by
  have hD : 2*(U.D:ℤ) ≤ 3*M^2*U.D :=
    mul_le_mul_of_nonneg_right (by nlinarith only [U.control.mpos]) (by positivity)
  linarith only [he,hD,h.extent]

theorem Seen.radius (h : U.Seen d a) (he : 2*E ≤ 3*M^2*d) (hw : |a.offset-W| ≤ E) :
    U.size ≤ 2*W := by
  have := h.fits he
  have := h.distant
  have := abs_le.mp hw
  omega

end Channel
end
end Erdos1183.Angle
