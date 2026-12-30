module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.CramerTangentVector

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Descent
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities

namespace TangentQuotients

theorem cubic_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hS : AbcNumberFields.V.Four.Step a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have hfair : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold AbcNumberFields.V.Four.fair
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have hid : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le hfair n
  have hG9 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (hid 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have hfa : (g + 2) ^ 4 ≤ AbcNumberFields.V.Four.fair a g := by
    unfold AbcNumberFields.V.Four.fair
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (hfa.trans ((hS.1.2 g).trans (hG9.trans (hS.2 g))))

end TangentQuotients

open TangentQuotients TangentQuotOf in
theorem tangentQuotients : TangentQuotients := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (jacobian ρ).det ≠ 0 := by rw [aeval_det_jacobian]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := cubic_le_of_step hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have hhB : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, bounded_mono hhB (bounded_numerator hρ s l),
    bounded_mono hhB (bounded_det_jacobian hρ), hD, det_mul_eq_numerator hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((det_mul_eq_numerator hT' s l).trans (det_mul_eq_numerator hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, bounded_zero _, bounded_one _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, tangentJac]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, bounded_mono ?_ (bounded_det _ fun s t => bounded_numerator hρ s (I t)),
    bounded_mono ?_ (bounded_prod Finset.univ _ fun t _ => bounded_mul (bounded_det_jacobian hρ) (bounded_X (I t))),
    ?_, aeval_prod_mul_tangentJac hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end AbcNumberFields.Extra.Towers.Descent
