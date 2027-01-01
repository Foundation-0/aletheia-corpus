import Erdos1183.CleanCone

/-! Explicit uniform estimate for the simultaneous three-bin
phase count, including the small-prime cutoff. -/
namespace Erdos1183.Fast
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cone_count (Y I U : Finset K) (Q : ℕ)
    (h : ∀ x ∈ I, ∀ y ∈ I, x+y ∈ U)
    (hi : Q*I.card ≤ 3*Fintype.card K)
    (hu : Q*U.card ≤ 5*Fintype.card K)
    (hy : Q*Y.card ≤ 3*Fintype.card K)
    (hq : Q^4 ≤ Fintype.card K) :
    Q^3*(cone Y I).card ≤ 53*(Fintype.card K)^2 := by
  rcases I.eq_empty_or_nonempty with rfl|hn
  · simp [cone]
  let p : ℝ := Fintype.card K
  let q : ℝ := Q
  let a : ℝ := I.card
  let b : ℝ := U.card
  let y : ℝ := Y.card
  have ha : 0 < a := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hp : 0 < p := Nat.cast_pos.mpr (Fintype.card_pos)
  have hi' : q*a ≤ 3*p := by unfold q a p; exact_mod_cast hi
  have hu' : q*b ≤ 5*p := by unfold q b p; exact_mod_cast hu
  have hy' : q*y ≤ 3*p := by unfold q y p; exact_mod_cast hy
  have hq' : q^4 ≤ p := by unfold q p; exact_mod_cast hq
  have hb := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (cone_discrepancy Y I U h)
      (by positivity : 0 ≤ (Q:ℝ)^2*(Fintype.card K:ℝ)^2)).trans
      (cone_variance Y I U Q)) (show 0 ≤ q by unfold q; positivity)
  have h₁ : p^2*a*(q*y*(q*a)*(q*b)) ≤ p^2*a*(3*p*(3*p)*(5*p)) := by
    have : 0 ≤ q := Nat.cast_nonneg _
    have : 0 ≤ y := Nat.cast_nonneg _
    have : 0 ≤ b := Nat.cast_nonneg _
    gcongr
  have h₂ : p^3*a*(q^4*(q*b)) ≤ p^3*a*(p*(5*p)) := by
    have : 0 ≤ q := Nat.cast_nonneg _
    have : 0 ≤ b := Nat.cast_nonneg _
    gcongr
  have h₃ := mul_le_mul_of_nonneg_left hy' (show 0 ≤ a*p^4 by positivity)
  have ht : q^3*(cone Y I).card ≤ 53*p^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < p^3*a by positivity)
    change q*(q^2*p^2*(p*a*(cone Y I).card-y*a^2*b)) ≤
      q*(q^4*(p^3*a*b)+y*a*p^4) at hb
    linarith only [hb,h₁,h₂,h₃]
  unfold q p at ht
  exact_mod_cast ht

end
end Erdos1183.Fast
