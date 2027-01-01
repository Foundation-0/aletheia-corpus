import Ising.Shared.Foundations.PressureSeries

/-!
# `exp(G)^ℓ ≡ 1 (mod ℓ)` for a power series `G` with `ℓ`-integral coefficients
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- For a prime `ℓ` and `k ≠ 0`, `ℓ ^ k / k! = ℓ * (t / s)` with `t, s` natural and `ℓ ∤ s`
(Legendre: the `ℓ`-adic valuation of `k!` is `< k`). -/
theorem exists_natCast_pow_div_factorial_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ} (hk : k ≠ 0) :
    ∃ t s : ℕ, ¬ ℓ ∣ s ∧ (ℓ : ℂ) ^ k / (k.factorial : ℂ) = ℓ * (t / s) := by
  have := Fact.mk hℓ
  set v := k.factorial.factorization ℓ with hv
  have hvk : v < k := by
    rw [hv, Nat.factorization_def _ hℓ]
    exact multiplicity_factorial_lt_of_ne_zero ℓ hk
  refine ⟨ℓ ^ (k - 1 - v), k.factorial / ℓ ^ v,
    Nat.not_dvd_ordCompl hℓ (Nat.factorial_ne_zero k), ?_⟩
  have hfac : (k.factorial : ℂ) = (ℓ : ℂ) ^ v * ((k.factorial / ℓ ^ v : ℕ) : ℂ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self k.factorial ℓ).symm
  have hs : ((k.factorial / ℓ ^ v : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.ordProj_le ℓ (Nat.factorial_ne_zero k))
      (pow_pos hℓ.pos _)).ne'
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hpow : (ℓ : ℂ) ^ k = ℓ ^ v * (ℓ * ℓ ^ (k - 1 - v)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hpow, hfac]
  push_cast
  field_simp

/-- Let `B ⊆ ℂ` be a subring closed under division by integers prime to `ℓ`. If `G` has zero
constant term and coefficients in `B`, then every coefficient of `exp(G)^ℓ = exp(ℓ G)` of
positive degree lies in `ℓ B`. -/
theorem exists_coeff_exp_subst_pow_eq_natCast_mul (B : Subring ℂ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hB : ∀ s : ℕ, ¬ ℓ ∣ s → ∀ x ∈ B, x / (s : ℂ) ∈ B) (G : ℂ⟦X⟧)
    (hG0 : PowerSeries.constantCoeff G = 0) (hG : ∀ n, PowerSeries.coeff n G ∈ B) (n : ℕ)
    (hn : n ≠ 0) :
    ∃ y ∈ B, PowerSeries.coeff n ((PowerSeries.exp ℂ).subst G ^ ℓ) = (ℓ : ℂ) * y := by
  classical
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  have hpowB : ∀ k m, PowerSeries.coeff m (G ^ k) ∈ B := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs
      · exact B.one_mem
      · exact B.zero_mem
    | succ k ih =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul]
      exact B.sum_mem fun p _ ↦ B.mul_mem (ih _) (hG _)
  have hvan : ∀ k, n < k → PowerSeries.coeff n (G ^ k) = 0 := by
    intro k hk
    obtain ⟨H, hH⟩ := PowerSeries.X_dvd_iff.mpr hG0
    rw [hH, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ k ≤ n by omega]
  have hpow : (PowerSeries.exp ℂ).subst G ^ ℓ =
      (PowerSeries.rescale (ℓ : ℂ) (PowerSeries.exp ℂ)).subst G := by
    rw [← PowerSeries.exp_pow_eq_rescale_exp, ← PowerSeries.coe_substAlgHom hsub, map_pow]
  have hterm : ∀ k ∈ Finset.range (n + 1), ∃ y ∈ B,
      PowerSeries.coeff k (PowerSeries.rescale (ℓ : ℂ) (PowerSeries.exp ℂ)) •
        PowerSeries.coeff n (G ^ k) = (ℓ : ℂ) * y := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, B.zero_mem, by simp [PowerSeries.coeff_one, hn]⟩
    · obtain ⟨t, s, hs, hts⟩ := exists_natCast_pow_div_factorial_eq hℓ hk.ne'
      refine ⟨t * PowerSeries.coeff n (G ^ k) / s,
        hB s hs _ (B.mul_mem (natCast_mem B t) (hpowB k n)), ?_⟩
      have h1 : (ℓ : ℂ) ^ k * algebraMap ℚ ℂ (1 / k.factorial) =
          (ℓ : ℂ) ^ k / k.factorial := by
        simp [div_eq_mul_inv]
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul, h1, hts]
      ring
  choose! y hyB hy using hterm
  refine ⟨∑ k ∈ Finset.range (n + 1), y k, B.sum_mem hyB, ?_⟩
  rw [hpow, PowerSeries.coeff_subst' hsub, Finset.mul_sum, ← Finset.sum_congr rfl hy]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact (Function.mem_support.mp hk) (by rw [hvan k (by omega), smul_zero])

end Ising3D
