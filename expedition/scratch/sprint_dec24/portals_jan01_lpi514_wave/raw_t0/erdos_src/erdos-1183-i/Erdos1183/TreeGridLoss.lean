import Erdos1183.TreeGridPlan
import Erdos1183.TreeGridAuto

/-! The grid loss fits both time slices. The argument is uniform
in the entropy bound and the AP ratio once both are at most u. -/

namespace Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Recipe.Tuning Growth Incoming
open scoped Classical
noncomputable section

variable {H B c e s u n w l a b k C m t g D : ℕ} {R : Recipe.Tuning}

theorem cost_aux (hu : 128 ≤ u) (hg : g ≤ u) :
    (g+1)^2 ≤ u^3 ∧ lossBits (level u) g ≤ u^3 ∧ 2*level u+1 ≤ u^2 := by
  have hm : 4*u^2 ≤ u^3 := by
    rw [show u^3=u*u^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hx : 8*u^2 ≤ u^3 := by
    rw [show u^3=u*u^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have hl : 5*u ≤ u^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have ha : g+1 ≤ 2*u := by omega
  unfold level lossBits
  refine ⟨(Nat.pow_le_pow_left ha 2).trans ?_,?_,by omega⟩
  · rw [mul_pow]
    exact hm
  refine (Nat.mul_le_mul (by omega : g+1+(2*u+3) ≤ 4*u) ha).trans ?_
  rw [show 4*u*(2*u)=8*u^2 by ring]
  exact hx

variable (h : R.Large n u w l)
include h

theorem loss (hD : D ≤ u^3) :
    gridLoss (level u) D (depth u (lg n))+1 ≤ u^8*side u (lg n) := by
  have hu := le_trans (by decide : 128 ≤ 2^32) h.big
  have h₂ := (cost_aux hu le_rfl).2.2
  have h₄ : D+1 ≤ u^4 := by
    have hw : 2*u^3 ≤ u^4 := by
      rw [show u^4=u*u^3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.pow_pos (n := 3) h.pos
    omega
  have hv : gridLoss (level u) D (depth u (lg n)) ≤ u^7*side u (lg n) := by
    unfold gridLoss blockSize
    refine (Nat.mul_le_mul h₂ (Nat.mul_le_mul h₄
      (Nat.mul_le_mul_right (side u (lg n)) (by omega : 4 ≤ u)))).trans_eq ?_
    ring
  have hh := Nat.mul_le_mul_right (u^7*side u (lg n)) (by omega : 2 ≤ u)
  rw [← mul_assoc u,← pow_succ',show (7:ℕ)+1=8 by decide] at hh
  have := Nat.mul_pos (Nat.pow_pos (n := 7) h.pos) (side_pos h)
  omega

theorem slow (hg : g ≤ u) (hD : D ≤ u^3) (hC : C ≤ u) :
    (g+1)^2*(gridLoss (level u) D (depth u (lg n))+1)*C ≤ lg n := by
  have hx := (cost_aux (le_trans (by decide) h.big) hg).1
  refine (Nat.mul_le_mul (Nat.mul_le_mul hx (loss h hD)) hC).trans ?_
  rw [show u^3*(u^8*side u (lg n))*u = u^12*side u (lg n) by ring]
  exact Nat.mul_div_le _ _

theorem save (hD : D ≤ u^3) : gridLoss (level u) D (depth u (lg n)) ≤ R.B*lg n := by
  refine (Nat.le_succ _).trans ((loss h hD).trans ?_)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.pos (by decide : 8 ≤ 12))).trans ?_
  exact (Nat.mul_div_le _ _).trans (Nat.le_mul_of_pos_left _ R.capRatio)

end
end Erdos1183.Tree.Compare.Clock

