import Erdos1183.TerminalRecipeMargins

/-! The enlarged boundary budget pays the inverse frequency of the
two incoming sum classes. Both the geometric masks and the trees of
omissions have explicit uniform size bounds. -/

namespace Erdos1183.Terminal.Run.Recipe.Valid
open Finset Giant Giant.Window
open scoped Classical
noncomputable section

variable {P : Recipe} {i n : ℕ} (H : P.Valid)
include H

theorem mass_lower : 2*P.q*2^((P.g+1)*P.p) ≤ P.mass := by
  unfold mass
  rw [mul_add,mul_one,pow_add,mul_comm _ (2^(P.g+1)),pow_succ' 2 P.g]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ H.qlt.le)

theorem mass_upper :
    (P.g+1)*(P.p+1) + boundaryCost P.g P.p ≤ boundaryCost P.g P.big := by
  unfold boundaryCost
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  have h : P.p+1 ≤ 16*P.g*(P.p+1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) H.scale.positive)
  unfold big
  nlinarith

theorem mass_pay : P.mass*2^(boundaryCost P.g P.p) ≤ 2^(boundaryCost P.g P.big) := by
  rw [mass,← pow_add]
  exact Nat.pow_le_pow_right (by decide) H.mass_upper

theorem boundary : boundaryCost P.g P.big ≤ P.w :=
  (Nat.le_add_left _ _).trans H.size

theorem mass : P.mass ≤ P.F :=
  Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ _).trans (H.mass_upper.trans H.boundary))

theorem omit_count : (P.q+1)^(P.p+1) ≤ P.F := by
  refine (Nat.pow_le_pow_left (show P.q+1 ≤ 2^P.g from H.qlt) _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans H.mass

theorem masks (hn : n ≤ 2^P.g) : menuCost P.g P.p n ≤ P.F^3 := by
  have h₁ : 2*n+1 ≤ P.F^2 := by
    have hh : 2*n+1 ≤ 3*P.F := by
      have := hn.trans H.two
      have := P.positive
      omega
    rw [sq]
    exact hh.trans (Nat.mul_le_mul_right _ (le_trans (by decide) H.bits))
  have h₂ : 2^(boundaryCost P.g P.p) ≤ P.F :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans (H.mass_upper.trans H.boundary))
  exact (Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by ring))

theorem menu (hi : i ∈ P.bands) : (H.scope hi).menus ≤ P.F^3 :=
  H.masks H.pool

theorem trees : treeCost P.g P.p P.q ≤ P.F^5 :=
  (Nat.mul_le_mul H.omit_count
    (Nat.mul_le_mul (H.masks H.scale.size) H.omit_count)).trans (le_of_eq (by ring))

theorem ratio : P.ratio ≤ P.F^3 :=
  (Nat.mul_le_mul H.coef H.unit).trans (le_of_eq (by ring))

theorem charge (hi : i ∈ P.bands) : (P.plan i).charge (H.scope hi) ≤ P.F^30 :=
  (Nat.mul_le_mul_right (P.F^28) (Nat.mul_le_mul H.root H.extra)).trans (le_of_eq (by ring))

end
end Erdos1183.Terminal.Run.Recipe.Valid
