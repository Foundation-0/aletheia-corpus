import PCurvature.KatzTheorems.Defs
import PCurvature.Basic.LinearDescent

noncomputable section
namespace PCurvatureTheory.Conjugate.Rational
open Polynomial Matrix
open scoped PowerSeries

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

theorem regular_of_puiseux {u : K[X]} {B : Matrix ι ι K[X]} (hu : u ≠ 0) (h : Puiseux u B) : Regular u B := by
  obtain ⟨H, e, hH, h⟩ := puiseux_iff.1 h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ¬ PowerSeries.X ^ m ∣ (u : K⟦X⟧) * H.det := by
    obtain ⟨k, hk⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.2 (mul_ne_zero (a := (u : K⟦X⟧)) (by simpa) hH)
    exact ⟨k + 1, fun h => hk (PowerSeries.X_pow_dvd_iff.1 h k k.lt_succ_self)⟩
  let π := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ m})
  have hz (p : K[X]) : X ^ m ∣ p ↔ π p = 0 := by simp [π, Ideal.Quotient.eq_zero_iff_dvd, PowerSeries.X_pow_dvd_iff, X_pow_dvd_iff]
  have ht (n) (hn : m ≤ n) (f : K⟦X⟧) : π (f.trunc n : K[X]) = π f := by
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_))
    rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt (hk.trans_le hn), sub_self]
  let G : Matrix ι ι K[X] := H.map (·.trunc (m + 1))
  have hG (i j) : π (G i j) = π (H i j) := ht _ m.le_succ _
  have hG' (i j) : π (derivative (G i j) : K[X]) = π (PowerSeries.derivative (H i j)) := by
    rw [← ht m le_rfl (PowerSeries.derivative _), PowerSeries.trunc_derivative]; rfl
  have hd : ¬ X ^ m ∣ u * G.det := by
    have : π (G.det : K[X]) = π H.det :=
      ((π.comp coeToPowerSeries.ringHom).map_det G).trans ((congrArg det (Matrix.ext hG)).trans (π.map_det H).symm)
    rwa [hz, coe_mul, map_mul, this, ← map_mul, Ideal.Quotient.eq_zero_iff_dvd]
  have h0 : u * G.det ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  obtain ⟨a, v, hv, ha⟩ := WfDvdMonoid.max_power_factor h0 (irreducible_X (R := K))
  have ham : a ≤ m := le_of_not_ge fun h => hd (ha ▸ (pow_dvd_pow X h).mul_right v)
  let D : Matrix ι ι K[X] := diagonal fun i => C (e i : K)
  have (i j : ι) : X ^ a ∣ (u • ((X : K[X]) • G.map derivative + G * D) - B * G) i j := by
    refine (pow_dvd_pow X ham).trans ((hz _).2 ?_)
    have := congrArg π (h i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, D, mul_diagonal]
    rw [← coeToPowerSeries.ringHom_apply]
    simp only [Matrix.mul_apply, smul_eq_mul, map_sub, map_mul, map_add, map_sum] at this ⊢
    simp only [coeToPowerSeries.ringHom_apply, Matrix.map_apply, hG, hG', coe_X, coe_C]
    linear_combination this
  choose E hE using this
  replace hE : u • ((X : K[X]) • G.map derivative + G * D) - B * G = (X : K[X]) ^ a • Matrix.of E := Matrix.ext hE
  refine ⟨G, v • D - G.adjugate * .of E, v, right_ne_zero_of_mul h0, by rwa [X_dvd_iff] at hv, ?_⟩
  rw [mul_sub, ← mul_assoc, mul_adjugate, Matrix.smul_mul, one_mul, Matrix.mul_smul]
  linear_combination (norm := module) v • hE - ha • Matrix.of E

end PCurvatureTheory.Conjugate.Rational
