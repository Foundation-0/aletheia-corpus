import Erdos1183.GrowthPane

/-! Gap bounds at the broad and narrow resolutions. They remain
valid with the larger phase threshold used in the remote projection. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
open Angle

def scaleY (h : ℕ) := seed h ^ 50

namespace Space
variable (v : Space h) (U : Datum h)
include v

theorem qlarge : size h ≤ U.q :=
  seed_ge.trans ((Nat.le_self_pow (by decide : 100 ≠ 0) (seed h)).trans U.qlow)

theorem gap (hk : 0 < k) (hw : k ≤ broad h) :
    radix U.prime ≤ (gapSize (radix U.prime) U.q k (dimension h))^2 := by
  have hq : 4 ≤ U.q := (le_trans (by decide : 4 ≤ 512) v.size_big).trans (v.qlarge U)
  have hp : 0 < U.q := by omega
  apply gap_square (by positivity)
  apply wide_room hq (dim_min _)
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) 4).trans (v.fits U).hw
  · exact fun i => (U.narrow i).1

theorem separated (hk : k ≤ size h) : (v.fits U).pane.Separate k := by
  have ht := v.gap U (cell_pos _) (v.fits U).hwide
  have ha := (size_pos _).trans_le (seed_ge (h := h))
  have hm : 2 ≤ dimension h := le_trans (by decide) (dim_min _)
  have hu := U.square_le ha hm
  exact (v.fits U).separate _ (hk.trans ((v.qlarge U).trans
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hu.trans ht))))

theorem broad_payment :
    (scaleY h)^2*U.B (size h)*size h ≤ radix U.prime := by
  have ht := U.estimate ((size_pos _).trans_le seed_ge)
    (le_trans (by decide : 2 ≤ 6) (dim_min _)) (size_pos _) seed_ge
  rw [scaleY,← pow_mul,mul_comm _ (U.B _),mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ U.qlow)).trans ht.fine_bound

theorem remote_margin {M : ℕ} (hm : 4*M ≤ size h) :
    scaleY h * U.B (size h) ≤ radix U.prime ∧
    4*M*(scaleY h*U.B (size h)) ≤
      (gapSize (radix U.prime) U.q (broad h) (dimension h))^2 := by
  have ha := Nat.mul_le_mul_right (U.B (size h)) (Nat.le_self_pow (by decide : 2 ≠ 0) (scaleY h))
  have hs := v.broad_payment U
  refine ⟨ha.trans ((Nat.le_mul_of_pos_right _ (size_pos _)).trans hs),?_⟩
  rw [mul_comm (4*M)]
  exact (Nat.mul_le_mul ha hm).trans (hs.trans (v.gap U (broad_pos _) le_rfl))
end Space
end Design
end
end Erdos1183.Growth
