import Erdos1183.AngleLong

/-! A bound for the set defined by row labels alone, or a
positive-density event with one designated pair and one slot. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


variable {a b c w n l : ℕ}

theorem nominee_count (U : Frame ι M key) (u v : RunRow) (c : ℕ) (d : ℤ) :
    (nominees U u v c d).card ≤ (u.gaps+1)*(v.gaps+1)*Fintype.card ι := by
  unfold nominees
  apply (card_filter_le ..).trans
  rw [card_product,card_product,card_range,card_range,card_univ]

theorem guarded (hd : 0 ≤ d) (hw : w+a+b+2*c ≤ (u.sites 0 ∪ v.sites 0).card)
    (hl : ∀ p ∈ nominees U u v c d, (long U u v d n p.1.1 p.1.2 p.2).card ≤ l) :
    ((sparse key u v n a b w).filter (fun j : ℕ => U.safe d (menu u v) j)).card ≤
      (u.gaps+1)*(v.gaps+1)*Fintype.card ι*l := by
  let Q (p : (ℕ × ℕ) × ι) := long U u v d n p.1.1 p.1.2 p.2
  refine le_trans (b := ((nominees U u v c d).biUnion Q).card) ?_ ?_
  · apply card_le_card
    intro j hj
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr (nominate hd hw hj hs)
  · exact (card_biUnion_le_card_mul _ Q l hl).trans
      (Nat.mul_le_mul_right _ (nominee_count ..))

theorem sparse_count (hd : 0 ≤ d) (hw : w+a+b+2*c ≤ (u.sites 0 ∪ v.sites 0).card)
    (hh : 0 ≤ H) (he : d ≤ H*n) (hz : ∀ i, Z ≤ (U.data i).Z) (hz' : 0 ≤ Z)
    (hl : ∀ p ∈ nominees U u v c d, (long U u v d n p.1.1 p.1.2 p.2).card ≤ l) :
    ((sparse key u v n a b w).card : ℤ)*Z ≤
      ((u.gaps:ℤ)+1)*(v.gaps+1:ℤ)*Fintype.card ι*(l*Z+(16+112*H)*n) := by
  let S := sparse key u v n a b w
  let q := fun j : ℕ => U.safe d (menu u v) j
  have h1 : ((S.filter q).card:ℤ) ≤
      ((u.gaps:ℤ)+1)*(v.gaps+1:ℤ)*Fintype.card ι*l := by
    exact_mod_cast guarded hd hw hl
  have h2 := rare_nat (T := S.filter (¬q ·)) (U := U) (menu u v) hh he hz
    (fun _ hj => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1))
    (fun _ hj => (mem_filter.mp hj).2)
  have h3 : ((menu u v).card:ℤ) ≤ ((u.gaps:ℤ)+1)*(v.gaps+1:ℤ) := by
    exact_mod_cast menu_card u v
  change (S.card:ℤ)*Z ≤ _
  rw [← card_filter_add_card_filter_not (s := S) q,Nat.cast_add,add_mul,mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hz')
    (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
      (by positivity)) (by positivity)))

end
end Erdos1183.Angle
