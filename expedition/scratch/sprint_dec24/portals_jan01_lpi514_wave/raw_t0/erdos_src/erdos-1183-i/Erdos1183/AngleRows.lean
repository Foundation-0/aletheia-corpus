import Erdos1183.AngleFrame
import Erdos1183.TerminalJoint

/-! Match an arbitrary translated row to a primary row. Only the lengths
and the primary step enter the short angular comparison. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


def point (u : RunRow) (j t : ℕ) := u.base+j+t*u.step
def columns (u v : RunRow) (j t i : ℕ) : Pair := ⟨point u j t,point v j i⟩

def contact (key : ℤ → β) (u v : RunRow) (j : ℕ) :=
  (range (v.gaps+1)).filter fun i => ∃ t ≤ u.gaps, key (point u j t) = key (point v j i)

theorem mem_contact {i : ℕ} :
    i ∈ contact key u v j ↔ i ≤ v.gaps ∧
      ∃ t ≤ u.gaps, key (point u j t) = key (point v j i) := by
  simp only [contact,mem_filter,mem_range,Nat.lt_succ_iff]

def clear (U : Frame ι M key) (u v : RunRow) (j : ℕ) :=
  ∀ t ≤ u.gaps, ∀ i ≤ v.gaps, U.ok u.step (columns u v j t i)

theorem near_point (hu : (u.gaps:ℤ) ≤ M) {t : ℕ} (ht : t ≤ u.gaps) (j : ℕ) :
    |(point u j t:ℤ)-((u.base:ℤ)+j)| ≤ M*u.step := by
  unfold point
  push_cast
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((Int.ofNat_le.mpr ht).trans hu) (by positivity)

theorem align_ends (hu : (u.gaps:ℤ) ≤ M) (hv : (v.gaps:ℤ) ≤ M)
    (hs : clear U u v j) {i k l : ℕ} (hik : i < k) (hkl : k < l)
    (hi : i ∈ contact key u v j) (hk : k ∈ contact key u v j)
    (hl : l ∈ contact key u v j) : (l-i)*v.step ≤ u.gaps*u.step := by
  obtain ⟨hi,x,hx,hex⟩ := mem_contact.mp hi
  obtain ⟨hk,y,hy,hey⟩ := mem_contact.mp hk
  obtain ⟨hl,z,hz,hez⟩ := mem_contact.mp hl
  let r := (k:ℤ)-i
  let s := (l:ℤ)-k
  have h : Gaps M r s := by
    unfold r s; constructor <;> omega
  let a := columns u v j x i
  let b := columns u v j y k
  let c := columns u v j z l
  let X := (u.base:ℤ)+j
  have h1 : |a.u-X| ≤ M*u.step := near_point hu hx j
  have h2 : |b.u-X| ≤ M*u.step := near_point hu hy j
  have h3 : |c.u-X| ≤ M*u.step := near_point hu hz j
  have he : Gaps.form r s a.offset b.offset c.offset =
      -Gaps.form r s (a.u-X) (b.u-X) (c.u-X) := by
    simp only [Gaps.form,Pair.offset,a,b,c,columns,point,Nat.cast_add,Nat.cast_mul,r,s]
    ring
  have hb : |Gaps.form r s a.offset b.offset c.offset| ≤ 3*M^2*u.step := by
    rw [he,abs_neg]
    exact (h.bound h1 h2 h3).trans_eq (by ring)
  have hc := (U.aligned (a := a) (a' := b) (a'' := c) h (Int.natCast_nonneg u.step)
    h1 h2 h3 hex hey hez (hs x hx i hi) (hs y hy k hk) (hs z hz l hl) hb).2
  simp only [Pair.offset,a,c,columns,point,Nat.cast_add,Nat.cast_mul] at hc
  have hh := Nat.mul_le_mul_right u.step hz
  have ht : ((l:ℤ)-i)*v.step ≤ (u.gaps:ℤ)*u.step := by
    have hx' : (0 : ℤ) ≤ (x:ℤ)*u.step := by positivity
    have hz' : (z:ℤ)*u.step ≤ (u.gaps:ℤ)*u.step := by exact_mod_cast hh
    linarith only [hc,hz',hx']
  rwa [← Int.ofNat_le,Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (by omega)]


theorem contacts (hu : (u.gaps:ℤ) ≤ M) (hv : (v.gaps:ℤ) ≤ M) (hs : clear U u v j) :
    ((contact key u v j).card-2)*v.step ≤ u.gaps*u.step := by
  let T := contact key u v j
  change (T.card-2)*_ ≤ _
  by_cases ht : T.card ≤ 2
  · simp [Nat.sub_eq_zero_of_le ht]
  have hn : T.Nonempty := card_pos.mp (by omega)
  let i := T.min' hn
  let l := T.max' hn
  have hi : i ∈ T := min'_mem _ hn
  have hl : l ∈ T := max'_mem _ hn
  have hb : T ⊆ Icc i l := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
  have he : ∃ k ∈ T, i < k ∧ k < l := by
    by_contra! hf
    have hm : T ⊆ {i,l} := by
      intro k hk
      have h0 := mem_Icc.mp (hb hk)
      have h1 := hf k hk
      simp only [mem_insert,mem_singleton]
      omega
    have hc := (card_le_card hm).trans (card_insert_le _ _)
    rw [card_singleton] at hc
    omega
  obtain ⟨k,hk,h1,h2⟩ := he
  have hh := card_le_card hb
  rw [Nat.card_Icc] at hh
  exact (Nat.mul_le_mul_right v.step (show T.card-2 ≤ l-i by omega)).trans
    (align_ends hu hv hs h1 h2 hi hk hl)

def letters (key : ℤ → β) (u : RunRow) (j : ℕ) :=
  (range (u.gaps+1)).image (fun t => key (point u j t))

theorem intersection (hu : (u.gaps:ℤ) ≤ M) (hv : (v.gaps:ℤ) ≤ M) (hs : clear U u v j) :
    ((letters key u j ∩ letters key v j).card-2)*v.step ≤ u.gaps*u.step := by
  have hc : letters key u j ∩ letters key v j ⊆
      (contact key u v j).image (fun i => key (point v j i)) := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_inter.mp hy
    obtain ⟨t,ht,he⟩ := mem_image.mp h1
    obtain ⟨i,hi,hf⟩ := mem_image.mp h2
    exact mem_image.mpr ⟨i,mem_contact.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hi),
      t,Nat.le_of_lt_succ (mem_range.mp ht),he.trans hf.symm⟩,hf⟩
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
    ((card_le_card hc).trans card_image_le) 2)).trans (contacts hu hv hs)

end
end Erdos1183.Angle
