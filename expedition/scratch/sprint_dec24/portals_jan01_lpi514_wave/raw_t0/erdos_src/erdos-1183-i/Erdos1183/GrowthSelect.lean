import Erdos1183.GrowthSpace
import Erdos1183.GrowthAvoid
import Erdos1183.WordSource

/-! The simultaneous slot choice with exact period, size and
coprimality obligations. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

abbrev Datum (h : ℕ) :=
  Data (seed h) (dimension h) (cell h) (broad h) (periodSize h) (banned (seed h))

namespace Space
variable (v : Space h)
include v

theorem period_bound : (cell h+2)*periodSize h ≤ 2^reserve h := by
  have hL : Bits (cell h+2) (grain h+1) :=
    (Bits.refl _).add ((Bits.refl 1).mono (grain_pos h))
  have he : 4*grain h ≤ reserve h := by
    rw [show (4:ℕ)=2^2 by decide,grain,reserve,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold binLog reserveLog
    omega
  have := grain_pos h
  exact ((hL.mul v.paid).mono (by omega : grain h+1+reserve h/2 ≤ reserve h)).le

theorem reserve_small : reserve h ≤ size h := Nat.pow_le_pow_right (by decide) v.bit

theorem pool :
    dimension h * (cell h * (cell h*((2*cell h+3)*reserve h)) + 1) ≤ seed h^95 := by
  have hw : Bits (cell h) (stretch h) := v.cell_small
  have hm : Bits (dimension h) (stretch h) := v.dim_small.trans Nat.lt_two_pow_self.le
  have hr : Bits (reserve h) (stretch h) := v.reserve_small
  have hh := v.stretch_big
  have he := (Bits.nat 2).mul hw
  have ht := he.add ((Bits.nat 3).mono (by omega : 3 ≤ 2+stretch h))
  have hu := hm.mul (hw.mul (hw.mul (ht.mul hr))).succ
  rw [seed,size,← pow_mul,← pow_mul]
  exact (hu.mono (by omega)).le


theorem enough :
    4*periodSize h^2*3^dimension h ≤ cell h^dimension h := by
  have hh := ((Bits.refl 2).mul (v.paid.pow 2)).mul ((Bits.nat 3).pow (dimension h))
  rw [cell,← pow_mul]
  have := v.cover
  have := v.capacity
  have := reserve_pos h
  exact (hh.mono (by omega)).le

theorem chosen : Nonempty (Datum h) := by
  have hb : 4 ≤ seed h := le_trans (by decide) v.seed_big
  have hr : reserve h ≤ seed h^51 :=
    (v.reserve_small.trans seed_ge).trans (Nat.le_self_pow (by decide) _)
  exact select_slot _ v.seed_big (dim_pos _)
    ((Nat.pow_le_pow_right (by decide) v.dim_small).trans seed_ge)
    (cell_pos _) (broad_pos _) v.period_bound (free_card hb hr) v.pool v.enough

def datum (v : Space h) : Datum h := v.chosen.some

theorem fits (U : Datum h) : Pane.Fits U (size h) := by
  refine ⟨le_trans (by decide) v.seed_big,dim_min _,cell_pos _,size_pos _,seed_ge,
    v.fine_room,?_,v.cell_small.trans (Nat.le_self_pow (by decide) _)⟩
  refine le_trans ?_ U.qlow
  rw [broad,seed,← pow_mul]
  have hf : 4 ≤ size h := le_trans (by decide) v.size_big
  calc
    _ ≤ (size h * size h^3)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hf) 4
    _ = size h^16 := by rw [← pow_succ',← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (size_pos h) (by decide)
end Space
end Design
end
end Erdos1183.Growth
