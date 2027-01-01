import Erdos1183.GrowthSelect
import Erdos1183.GrowthBills

/-! Bit lengths of each scalar bill and full hidden radix. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

def costLog (h : ℕ) := rank h+4*order h+256
def cost (h : ℕ) := 2^costLog h

theorem cost_mono : Monotone cost := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide) (show costLog i ≤ costLog j by
    have := rank_mono h
    have := order_mono h
    unfold costLog
    omega)

theorem fee_size (v : Space h) : fee h * dimension h ≤ cost h := by
  have hh : lg h ≤ rank h := (Nat.le_add_right _ _).trans (rank_pair h).1
  have hi : 10 ≤ rank h := by
    have ht := v.stretch_big
    by_contra! he
    have hw : stretch h ≤ 2^0 := Nat.pow_le_pow_right (by decide)
      (show scaleLog h ≤ 0 by unfold scaleLog;omega)
    omega
  have hp := v.stretch_big
  have hn : 1 ≤ scaleLog h := by
    by_contra! ht
    rw [stretch,show scaleLog h = 0 by omega] at hp
    omega
  rw [fee,stretch,dimension,show (1024:ℕ)=2^10 by decide,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold dimLog costLog
  unfold scaleLog at *
  omega

namespace Space
variable (v : Space h) (U : Datum h)
include v

theorem qbound : Bits U.q (816*stretch h+2) := by
  apply Bits.sub _ U.qhigh
  exact ((Bits.nat 2).mul (((Bits.refl (stretch h)).pow 8).pow 102)).mono (by omega)

theorem prime_bits (i : Fin (dimension h)) : Bits (U.prime i) (fee h) := by
  have ht := v.stretch_big
  have hp := (Nat.pow_le_pow_right (show 0 < seed h from
    (size_pos _).trans_le seed_ge) (by decide : 98 ≤ 100)).trans U.qlow
  have he : U.prime i ≤ U.q+U.q :=
    (U.narrow i).2.le.trans (Nat.add_le_add_left hp _)
  exact (((v.qbound U).add (v.qbound U)).sub he).mono (by unfold fee;omega)

theorem radix_bits : Bits (radix U.prime) (cost h) := by
  have ht := Bits.uniform (S := univ) (f := U.prime) (fun i _ => v.prime_bits U i)
  rw [card_univ,Fintype.card_fin] at ht
  exact ht.mono (fee_size v)


theorem bin_bits : Bits (radix U.prime / U.B (size h)+1) (fee h) := by
  have hn := U.estimate (le_trans (by decide : 1 ≤ 512) v.seed_big)
    (le_trans (by decide : 2 ≤ 6) (dim_min _)) (size_pos h) seed_ge
  have hu : radix U.prime / U.B (size h) ≤ 2*(U.q*size h) := by
    apply Nat.le_of_mul_le_mul_right _ hn.pos
    refine (Nat.div_mul_le_self _ _).trans (hn.enough.trans_eq ?_)
    ring
  have he := v.stretch_big
  exact ((((Bits.nat 2).mul ((v.qbound U).mul (Bits.refl (stretch h)))).sub hu).succ).mono
    (by unfold fee; omega)

theorem large_radix : 1 < radix U.prime := by
  have hm : 2 ≤ dimension h := (le_trans (by decide : 2 ≤ 6) (dim_min h))
  have hp := v.seed_big
  have hq := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans U.qlow
  have hr := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (U.square_le (by omega) hm)
  omega

theorem coprime (i : ℕ) : (radix U.prime).Coprime (channels i).period :=
  avoids (le_trans (by decide : 4 ≤ 512) v.seed_big) U i
end Space
end Design
end
end Erdos1183.Growth
