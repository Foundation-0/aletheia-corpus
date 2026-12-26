/- Reading edition
Extends tower estimates to reciprocals, logarithms and finite cardinalities, then extracts
bounded constants controlling theta coordinate norms and exponential decay of selected
products.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus

set_option autoImplicit false
namespace GrowthBounds
open Siegel2
namespace AbsLe
variable {j R b : ℕ} {x y : ℝ}
theorem mkLabeled (h : x ≤ R) (h0 : 0 ≤ x) : AbsLe j R x := pairSub h0 h
theorem isBetweenAt_of_affine (hx : AbsLe j R x) (hy : AbsLe j R y⁻¹) : AbsLe (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem sub2 (hx : AbsLe j R x) (hy : AbsLe j R y) : AbsLe (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.of_le2 (abs_neg y).le)
theorem inv_mul2 (hx : AbsLe j R x⁻¹) (hy : AbsLe j R y⁻¹) : AbsLe (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem inv_pow2 (hx : AbsLe j R x⁻¹) (hb : Le j R b) : AbsLe (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem inv_div2 (hy : AbsLe j R y) (hx : AbsLe j R x⁻¹) : AbsLe (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.isBetweenAt_of_affine hx
theorem sqrt_of_le_base (h : x ≤ R) : AbsLe j R (Real.sqrt x) := pairSub (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem valuation_derivation_le_of_over (hx : AbsLe j R x) (hy : AbsLe j R x⁻¹) : AbsLe (j + 1) R (Real.log x) := by
  refine (hx.abs2.add hy.abs2).of_le2 (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end AbsLe
variable {g M R n : ℕ} {x y : ℝ}
theorem real_le_E_one_of_abs_le (hR : ScaleAtLeast65536 R) (h : AbsLe 99 R x) : x ≤ E 1 R := real_le_E_succ_of_abs_le (k := 0) hR h
theorem mul_le_E_succ {k : ℕ} (hR : ScaleAtLeast65536 R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : AbsLe 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (real_le_E_succ_of_abs_le hR ((AbsLe.splitting_map (Le.pairSub le_rfl)).mul h))
theorem inv_min_le (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem ScaleAtLeast65536.inv_one_le (hR : ScaleAtLeast65536 R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem lt_two_pow_of_le (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem card_self_prod_le_E_one {ι : Type} [Fintype ι] (hR : ScaleAtLeast65536 R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  le_E_one_of_Le hR (by rw [Fintype.card_prod]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
theorem hMeetEstimate (hR : ScaleAtLeast65536 R) (h : g ≤ R) : Fintype.card (SymplecticIndex g) ≤ E 1 R :=
  le_E_one_of_Le hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
theorem hEvalBound3 (hR : ScaleAtLeast65536 R) (h : g ≤ R) : Fintype.card (SymplecticIndex g × SymplecticIndex g) ≤ E 1 R :=
  le_E_one_of_Le hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
theorem card_sum_index_products_le_E_one (hR : ScaleAtLeast65536 R) (h : g ≤ R) : Fintype.card (SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × SymplecticIndex g) ≤ E 1 R :=
  le_E_one_of_Le hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
theorem tower_block_succ_bound {r a : ℕ} (hR : ScaleAtLeast65536 R) (h : Le 99 (slotDegree (99 * r) R) a) : a ≤ slotDegree (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← tower_comp]; exact h (hR.slotDegree _)
theorem tower_le_E_two (h : n ≤ E 1 R) : slotDegree n R ≤ E 2 R := (tower_mono_height h R).trans (tower_mono_base _ (le_E 1 R))
theorem large_base_and_genus_le_of_growth (G : Good g M R) : ScaleAtLeast65536 R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((tower_mono_height (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((exponent_le_slotDegree _ _).trans h)⟩
  exact (show 65536 = slotDegree 2 4 by norm_num [slotDegree]).trans_le (tower_mono_base 2 (by omega))
theorem exists_bounded_theta_constants (G : Good g M R) : ∃ c C δ : ℝ, c = 1 / N.reduce2 g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (admissibleFamilies g M) ∧
    (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : CoordinateFamily g, IsReduced3 c τ → (∃ i, δ ≤ ‖thetaConstantAtLevel M τ i‖) ∧ (∀ i, ‖thetaConstantAtLevel M τ i‖ ≤ C) ∧
      ∀ T ∈ admissibleFamilies g M, ‖∏ i ∈ T, thetaConstantAtLevel M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (large_base_and_genus_le_of_growth G).1.inv_one_le
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.siegelConstant_pos g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end GrowthBounds
