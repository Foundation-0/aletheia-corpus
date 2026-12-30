import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements
import AbcConjecture.NumberFields.HeightInequalities.Relative.Roots.CoprimeNaturalsUnits

noncomputable section
namespace AbcNumberFields.Relative
open Polynomial NumberField Module AbcNumberFields.TorusTowers

private theorem slope_smul {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : slope x₀ (π • u) = algebraMap k F π * slope x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [slope]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem logSlope_smul {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    logSlope t (π • u) f = π * logSlope t u f := by
  simp only [logSlope, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem logSlope_of_eq_zero {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : logSlope t u f = 0 := by
  simp only [logSlope, h, div_zero]

private theorem finitePlace_isNonarchimedean {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem finitePlace_intCast_le_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (finitePlace_isNonarchimedean v)

theorem rowPlaceOf : RowPlaceOf := by
  intro hSB hOV k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 hlies hπ harc hc hint
  obtain ⟨m, hm, hPw⟩ := hlies
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have hN0 : 0 < N := zero_lt_one.trans hN1
  have hPnn : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have hwnn : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have hsl : P (slope x₀ u) * P (algebraMap k F π) = P (slope x₀ (π • u)) := by
    rw [slope_smul, map_mul, mul_comm]
  by_cases hπ0 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [hπ0]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (hPnn _) (hPnn _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have hwπ : w π = N⁻¹ := by
    rw [(hOV k w).1 π hπ0, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := harc π
  have hbound : ∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (logSlope (charCoeff k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [logSlope_smul, hPw]
    refine pow_le_one₀ (hwnn _) ?_
    by_cases ha : MvPolynomial.aeval (charCoeff k d x₀) f = 0
    · simp [logSlope_of_eq_zero _ _ _ ha]
    have h := hint f hf ha
    set L := logSlope (charCoeff k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (finitePlace_intCast_le_one w o) (hwnn _) hN0.le
            _ = N := mul_one N
    rw [map_mul, hwπ]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 hN0.le)
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (finitePlace_isNonarchimedean P)) hbound
  refine ⟨by rw [hsl]; exact h1, fun q hq hdq hPq => ?_⟩
  obtain ⟨h2a, h2b⟩ := h2 q hq hdq hPq
  refine ⟨by rw [hsl]; exact h2a, fun hx => ?_⟩
  rw [hsl]
  have hPfac : P (d.factorial : F) = 1 :=
    AbcNumberFields.Relative.natCastUnit F P.1 q d.factorial hq (finitePlace_isNonarchimedean P) hPq
      (by rw [hq.dvd_factorial, not_le]; exact hdq)
  have hwfac : w (d.factorial : k) = 1 := by
    have h := hPw (d.factorial : k)
    rw [map_natCast, hPfac] at h
    exact (pow_eq_one_iff_of_nonneg (hwnn _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [hPw, map_mul, hwπ]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 hN0.le) (hwnn _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hN0.le)
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  intro f hf ha
  have hord : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f) =
      order w (MvPolynomial.aeval (charCoeff k d x₀) f) := by
    have hne : (d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have hv := (hOV k w).1 _ hne
    rw [map_mul, map_pow, hwfac, one_pow, one_mul, (hOV k w).1 _ ha] at hv
    have := zpow_right_injective₀ hN0 hN1.ne' hv
    omega
  refine ⟨order w (MvPolynomial.aeval (charCoeff k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [hPw, (hOV k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [logSlope_smul, hPw, show π * logSlope (charCoeff k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (charCoeff k d x₀) f) : k) = π * (logSlope (charCoeff k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charCoeff k d x₀) f) : k)) by rw [hord]; ring,
      map_mul, hwπ]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 hN0.le) (hwnn _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN0.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end AbcNumberFields.Relative
