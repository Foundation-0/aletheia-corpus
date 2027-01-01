import Erdos1183.TerminalJointDensity
import Erdos1183.TerminalGiantMarks

/-! In the ordinary switching test, nonzero offsets are smaller
than the large-distance cutoff. No lead slot is needed. -/

namespace Erdos1183.Terminal.Giant

open Finset
open scoped Classical

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {S : Finset ℕ} {primary p q : RunRow}
variable {n X C δ w A H k Z d e r h b : ℕ}

theorem staggered (b r : ℕ) (hp : 0 < h) (hs : h < e) :
    ((RunRow.mk b e r).sites 0 ∪ (RunRow.mk (b+h) e r).sites 0).card = 2*(r+1) := by
  have he := hp.trans hs
  unfold RunRow.sites
  dsimp only
  rw [card_union_of_disjoint _,row_card he,row_card he]
  · omega
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j,hj,hz'⟩ := mem_row.mp hz'
    have hj' : b+0+j*e ∈ row (b+0) e r := mem_row.mpr ⟨j,hj,rfl⟩
    have hm := row_gap hj' hz (by omega)
    omega

theorem Budget.switch (B : Budget U A H C k Z)
    (hp : 0 < h) (hs : h < e) (hr : r ≤ A) (hd : d ≤ H*n)
    (hw : w+δ+δ ≤ 2*(r+1)) (he : ((r*e+h:ℕ):ℤ) ≤ 3*M^2*(d:ℤ))
    (hwins : JointWins S key primary ⟨b,e,r⟩ ⟨b+h,e,r⟩ n X C δ w) :
    (success S n [primary,⟨b,e,r⟩,⟨b+h,e,r⟩]).card ≤ X := by
  have hu : w+δ+δ+2*0 ≤
      ((RunRow.mk b e r).sites 0 ∪ (RunRow.mk (b+h) e r).sites 0).card := by
    rw [staggered b r hp hs]
    omega
  refine (B.nominate hr hr hd hu hwins).resolve_right ?_
  rintro ⟨t,l,i,hm,-⟩
  obtain ⟨-,ht,-,hl,hgap⟩ := nominated hm
  have ht' := Nat.mul_le_mul_right e (show t ≤ r from ht)
  have hl' := Nat.mul_le_mul_right e (show l ≤ r from hl)
  change 3*M^2*(d:ℤ) < |((b+h+0+l*e:ℕ):ℤ)-((b+0+t*e:ℕ):ℤ)| at hgap
  rw [lt_abs] at hgap
  omega

end Erdos1183.Terminal.Giant
