/- Reading edition
Collects elementary estimates for the symmetric domain. These include the real part of a
half imaginary combination, conjugates of cube-nilpotent elements, a norm bound for
nilpotent vectors, a coordinate lower bound and linear profile bounds.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
variable {D : Datum2}

theorem re_half_I_mul_sub (a b : ℝ) : ((2 : ℂ)⁻¹ * (I * a - b)).re = -b / 2 := by
  have : (I * a - b : ℂ).re = -b := by simp
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp, re_ofReal_mul, this]
  ring
theorem conj_cube_nilpotent {R : Type} [Ring R] {g g' A : R} (e : g * g' = 1) (h : A ^ 3 = 0) : (g' * A * g) ^ 3 = 0 :=
  calc _ = g' * A * (g * g') * A * (g * g') * A * g := by simp only [pow_three, mul_assoc]
    _ = g' * A ^ 3 * g := by rw [e]; simp only [pow_three, mul_assoc, one_mul, mul_one]
    _ = 0 := by rw [h, mul_zero, zero_mul]
theorem nilpotent_norm_bound_by_projection : ∃ C : ℝ, 0 < C ∧ ∀ x : Vec2 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ C * ‖D.pm D.y₀ *ᵥ permutationTags x‖ := by
  obtain ⟨s, s0, hs⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower D.mem.2
  obtain ⟨C, C0, hC⟩ := FunctionalTranscendence.BoundedDomainChart.exists_biadditive_polarization (toBilin' (killingMatrix2 D.L ℝ))
  refine ⟨4 * C / s, by positivity, fun x h => ?_⟩
  have hKillingZero : x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 := by
    rw [killing_eq_trace_ad_mul]
    exact (isNilpotent_trace_of_isNilpotent ⟨2, by rw [← sq, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h, zero_mul]⟩).eq_zero
  have hsx := hs x
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq (ad D.L ℝ D.y₀), ← mulVec_mulVec, mulVec_add, mulVec_smul,
    dotProduct_neg, dotProduct_add, dotProduct_smul, hKillingZero, smul_eq_mul] at hsx
  have hAdSqNorm : ‖ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x‖ ≤ 2 * ‖D.pm D.y₀ *ᵥ permutationTags x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have e : ((D.pm D.y₀ *ᵥ permutationTags x) i).re = -(ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x) i / 2 := by
      rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq, complexAdjoint_complexify, complexAdjoint_complexify]; exact re_half_I_mul_sub _ _
    have := (abs_re_le_norm ((D.pm D.y₀ *ᵥ permutationTags x) i)).trans (norm_le_pi_norm _ i)
    rw [e, abs_div, abs_neg, abs_two] at this
    rw [Real.norm_eq_abs]
    linarith
  have b := hC x (ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x)
  rw [toBilin'_apply', Real.norm_eq_abs] at b
  rcases (norm_nonneg x).eq_or_lt with z | z
  · rw [← z]; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ z
  linarith only [hsx, b, neg_abs_le (x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x),
    mul_le_mul_of_nonneg_left hAdSqNorm (mul_pos C0 z).le]
theorem exists_coord_ge_one_of_ne_zero (γ : IntGL D.n) {v : Vec2 D.n ℤ} (h : v ≠ 0) : ∃ i, 1 ≤ |(hgZero2 ℝ γ *ᵥ fun i => (v i : ℝ)) i| := by
  have n : γ.1 *ᵥ v ≠ 0 := fun z => h (by
    have := congrArg (γ⁻¹.1 *ᵥ ·) z
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n
  refine ⟨i, le_of_le_of_eq ?_ (congrArg abs ((Int.castRingHom ℝ).map_mulVec γ.1 v i))⟩
  rw [eq_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi
theorem profile_norm_linear_bound (a : D.NilpotentConeData) : ∃ B : ℝ, 0 ≤ B ∧ ∀ K : ℝ, 1 ≤ K → ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ K) → ∀ x ∈ a.K, ∀ y,
    D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y → ‖y‖ ≤ B * K := by
  obtain ⟨B, hB⟩ := a.rowSchedule
  refine ⟨|B| + ∑ j, ‖fun i => (a.N j i : ℝ)‖, by positivity, fun K K1 t ht x hx y h => ?_⟩
  have e := norm_sub_le (y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) (∑ j, (t j / 2) • fun i => (a.N j i : ℝ))
  rw [add_sub_cancel_right] at e
  rw [add_mul, Finset.sum_mul]
  refine e.trans (add_le_add ((hB t (fun j => (ht j).1) x hx y h).trans ((le_abs_self B).trans
    (le_mul_of_one_le_right (abs_nonneg B) K1))) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [norm_smul, Real.norm_of_nonneg (by linarith [(ht j).1]), mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [(ht j).1, (ht j).2]) (norm_nonneg _)

end PureShimura2.Z.Lattice5
