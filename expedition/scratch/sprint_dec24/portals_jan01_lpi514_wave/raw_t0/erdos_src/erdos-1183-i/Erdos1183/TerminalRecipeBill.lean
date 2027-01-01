import Erdos1183.TerminalRecipeSpread
import Erdos1183.TerminalRunTotal

/-! All nonprojected charges, including the discretization at the
heavy clock, cost at most N/F^2 in total. -/

namespace Erdos1183.Terminal.Run.Recipe.Valid
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i n a b : ℕ} (H : P.Valid)
include H

theorem numerator (hi : i ∈ P.bands) :
    (P.plan i).charge (H.scope hi) * (H.scope hi).spread (P.heavy i) ≤ P.F^49 :=
  mul_power (H.charge hi) (H.spread hi (Nat.le_add_right _ _))

theorem raw_area (hi : i ∈ P.bands) (ha : a ≤ P.F) :
    ((P.plan i).charge (H.scope hi) * (H.scope hi).spread (P.heavy i)) *
      (a * ((H.scope hi).area * P.N)) ≤ P.F^66*P.N := by
  exact (Nat.mul_le_mul (H.numerator hi) (Nat.mul_le_mul ha
    (Nat.mul_le_mul_right _ (H.area hi)))).trans (le_of_eq (by ring))

theorem raw_twin (hi : i ∈ P.bands) (ha : a ≤ P.F) :
    a * (((P.plan i).charge (H.scope hi) * (H.scope hi).spread (P.heavy i)) *
      (P.N+(H.scope hi).E+1)) ≤ P.F^66*P.N := by
  have hn : P.N+(H.scope hi).E+1 ≤ P.F^5*P.N := by
    have h₁ : P.N ≤ P.F^4*P.N := Nat.le_mul_of_pos_left _ (Nat.pow_pos P.positive)
    have h₂ : 3*(P.F^4*P.N) ≤ P.F^5*P.N := by
      rw [pow_succ' P.F 4,mul_assoc P.F]
      exact Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)
    have := H.node
    have := H.perturb hi
    omega
  refine (Nat.mul_le_mul ha (Nat.mul_le_mul (H.numerator hi) hn)).trans ?_
  rw [show P.F*(P.F^49*(P.F^5 * P.N)) = P.F^55*P.N by ring]
  exact Nat.mul_le_mul_right _ (P.power (by decide))

theorem cleared (hb : b*P.F^128 ≤ P.F^66*P.N) : b ≤ P.N/P.F^6 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos P.positive)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos P.positive (n := 66))
  calc
    _ = b * P.F^72 := by ring
    _ ≤ b * P.F^128 := Nat.mul_le_mul_left _ (P.power (by decide))
    _ ≤ _ := hb

theorem bill (hi : i ∈ P.bands) (ha : a ≤ P.F) :
    (H.scope hi).bill ((P.plan i).charge (H.scope hi)) a (P.plan i).gain ≤
      P.N/P.F^6 := by
  refine max_le (H.cleared ?_) (H.cleared ?_)
  · exact (Nat.div_mul_le_self _ _).trans (H.raw_area hi ha)
  · rw [Scope.twinBill,mul_assoc]
    exact (Nat.mul_le_mul_left a (Nat.div_mul_le_self _ _)).trans (H.raw_twin hi ha)


theorem raw_error (hi : i ∈ P.bands) (hn : n ≤ P.N) :
    H.cuts.size n i*2^i ≤ 13*(P.F*P.N) := by
  have hs : 2^i < (P.heavy i+1)*(4*P.Q) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) H.pos)).mp (Nat.lt_succ_self _)
  have hl : n/(P.heavy i+1)*2^i ≤ 4*(P.F*P.N) := by
    calc
      _ ≤ n/(P.heavy i+1)*((P.heavy i+1)*(4*P.Q)) := Nat.mul_le_mul_left _ hs.le
      _ = n/(P.heavy i+1)*(P.heavy i+1)*(4*P.Q) := (mul_assoc _ _ _).symm
      _ ≤ P.N*(4*P.F) := Nat.mul_le_mul ((Nat.div_mul_le_self _ _).trans hn)
        (Nat.mul_le_mul_left _ H.unit)
      _ = _ := by ring
  have ht := (H.high hi).trans (Nat.mul_le_mul_right _ H.unit)
  change (3*(n/(P.heavy i+1))+1)*2^i ≤ _
  rw [add_mul,one_mul,mul_assoc]
  omega

theorem clock_error (hi : i ∈ P.bands) (hn : n ≤ P.N) :
    H.cuts.size n i * P.loss i ≤ P.N/P.F^4 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos P.positive)).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos P.positive (n := 2))
  calc
    _ = 2*(H.cuts.size n i*(2^i/P.F^6*P.F^6)) := by unfold Recipe.loss; ring
    _ ≤ 2*(H.cuts.size n i*2^i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ ≤ 2*(13*(P.F*P.N)) := Nat.mul_le_mul_left _ (H.raw_error hi hn)
    _ = 26*(P.F*P.N) := by ring
    _ ≤ P.F*(P.F*P.N) := Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)
    _ = _ := by ring

theorem all (hn : n ≤ P.N) :
    (∑ _ ∈ H.cuts.bands, 2*(P.N/P.F^6)) + H.cuts.errors n P.loss ≤ P.N/P.F^2 := by
  have ht : P.N/P.F^6 ≤ P.N/P.F^4 :=
    Nat.div_le_div_left (P.power (by decide)) (Nat.pow_pos P.positive)
  have hs : ∀ i ∈ H.cuts.bands, 2*(P.N/P.F^6)+H.cuts.size n i * P.loss i ≤
      3*(P.N/P.F^4) := by
    intro i hi
    have := H.clock_error hi hn
    omega
  rw [Cuts.errors,← sum_add_distrib]
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos P.positive)).mpr
  calc
    _ ≤ P.F*(P.F*(P.N/P.F^4))*P.F^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul H.card
        (Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)))
    _ = P.N/P.F^4*P.F^4 := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _

end
end Erdos1183.Terminal.Run.Recipe.Valid
