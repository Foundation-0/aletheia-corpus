import Erdos1183.CleanLidCap
import Erdos1183.CleanLidLate
import Erdos1183.CleanLidEarly
import Erdos1183.CleanYRows

/-!
A remote slab uses one auxiliary-witness class at each band and
one cap class for each length and error allowance. The bit budget
of a class includes the full class index set.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

variable {P : World} {A i m h J U : ℕ}

abbrev Tag := ℕ × Option (ℕ × ℕ)

def tags (A : ℕ) : Finset Tag :=
  (Ico A (2*A)) ×ˢ insert none
    (((range (pad (2*A)+1)) ×ˢ (range (pad (2*A)+1))).image some)

def tagBits (A : ℕ) := 16*(A+1)

def cost : Tag → ℕ
  | (i,none) => witnessBits i
  | (i,some (_,h)) => priorBits i h+extraBits i

theorem labels (A : ℕ) : (tags A).card ≤ 2^tagBits A := by
  let T := range (pad (2*A)+1)
  have ht : Bits T.card (2*A+3) := by
    rw [show T = range (pad (2*A)+1) from rfl,card_range]
    exact (length_bits (i := 2*A) le_rfl).succ
  have hm : Bits (insert none ((T ×ˢ T).image some)).card (2*A+3+(2*A+3)+1) := by
    have hh : Bits (T ×ˢ T).card (2*A+3+(2*A+3)) := by
      rw [card_product]
      exact ht.mul ht
    exact (hh.sub card_image_le).succ.sub (card_insert_le ..)
  have hu : Bits (Ico A (2*A)).card (2*A) := by
    rw [Nat.card_Ico]
    exact (Bits.nat _).sub (Nat.sub_le ..)
  rw [tags,card_product]
  exact (hu.mul hm).mono (by unfold tagBits;omega)

theorem aux_tag (ha : A ≤ i) (hi : i < 2*A) : (i,none) ∈ tags A :=
  mem_product.mpr ⟨mem_Ico.mpr ⟨ha,hi⟩,mem_insert_self ..⟩

theorem cap_tag (ha : A ≤ i) (hi : i < 2*A) (hm : m ≤ pad i) (hh : h ≤ m) :
    (i,some (m,h)) ∈ tags A := by
  have hu : m ≤ pad (2*A) := hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi.le))
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨ha,hi⟩,mem_insert_of_mem (mem_image_of_mem some
    (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),
      mem_range.mpr (Nat.lt_succ_of_le (hh.trans hu))⟩))⟩

structure Funded (P : World) : Prop where
  early : Fees P
  detail : ∀ i > P.B, paid P i
  slack : ∀ i > P.B, tagBits i ≤ budget i ∧ 11*stretch i ≤ budget i

theorem funded {H : ℕ} (v : Kit H) :
    ∀ᶠ B in atTop, ∀ P : World, P.B = B → P.book = v.book → Funded P := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((budget_strong 16 1).and paid_soon)
  filter_upwards [fees v,paid_eventually v,eventually_ge_atTop t] with B he hp hb
  intro P hh hv
  subst B
  refine ⟨he P rfl hv,hp P rfl hv,?_⟩
  intro i hi
  obtain ⟨hg,hu⟩ := ht _ (hb.trans hi.le)
  rw [pow_one] at hg
  unfold fee at hu
  exact ⟨hg,by omega⟩

namespace Funded
variable (a : Funded P)
include a

theorem prices (hi : P.B < i) (ha : A ≤ i) (h : ℕ) :
    priorBits i h + extraBits i + tagBits A ≤ Remote.loadFactor i * (budget i + i*h) := by
  have hg : 1 ≤ rank i := le_trans (Nat.pow_pos (by decide) : 1 ≤ 2^order i) (rank_lower _)
  have hl : 3 * (rank i+1)^10 ≤ Remote.loadFactor i := by
    rw [Remote.loadFactor,show 12 = 2+10 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith only [hg])
  have he : extraBits i ≤ priorBits i h := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by positivity) (by decide : 6 ≤ (10:ℕ))) (Nat.le_add_right ..)
  have hu : tagBits A ≤ priorBits i h :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ ha)).trans
      ((a.slack i hi).1.trans ((Nat.le_add_right _ (i*h)).trans
        (Nat.le_mul_of_pos_left _ (by positivity))))
  have hh := Nat.mul_le_mul_right (budget i+i*h) hl
  rw [mul_assoc] at hh
  unfold priorBits at *
  omega

theorem cap (hi : P.B < i) (ha : A ≤ i) (h : ℕ) :
    ((priorBits i h + extraBits i : ℕ):ℝ) + tagBits A ≤ Remote.allowance i h := by
  unfold Remote.allowance
  exact_mod_cast a.prices hi ha h

theorem witness (hi : P.B < i) (ha : A ≤ i) :
    (witnessBits i:ℝ) + tagBits A ≤ Remote.allowance i (Remote.witnessBudget i) := by
  have hl : stretch i + 10*stretch i ≤ priorBits i 0 := by
    refine le_trans (by have := (a.slack i hi).2; omega : stretch i+10*stretch i ≤ budget i) ?_
    simpa only [mul_zero,add_zero,priorBits] using
      (Nat.le_mul_of_pos_left (budget i) (by positivity : 0 < (rank i+1)^10))
  have hv := a.cap hi ha 0
  rw [Nat.cast_zero] at hv
  refine le_trans ?_ (hv.trans ?_)
  · exact_mod_cast Nat.add_le_add_right
      (Nat.add_le_add_right hl (extraBits i)) (tagBits A)
  unfold Remote.allowance Remote.witnessBudget
  gcongr
  positivity

end Funded
end
end Erdos1183.World.Lid
