import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Coefficients.MixedDifference
import Ising.Shared.Analysis.PowerSeries.LogSubstMul
import Ising.Shared.Analysis.PowerSeries.ExpSubstLog
import Ising.Shared.Lattice.Series.HalfSeriesMul

/-!
# Euler integrality of the reduced free energy (Theorem E of the handoff)
-/

namespace Ising3D

/-- The logarithm `log (halfSeries G)` has zero constant coefficient. -/
theorem constantCoeff_logSeries (G : Finset Bond) :
    MvPowerSeries.constantCoeff (logSeries G) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [constantCoeff_halfSeries]) _
    PowerSeries.constantCoeff_log

/-- `log 1 = 0` for multivariate power series over `ℚ`. -/
theorem log_subst_one_sub_one {σ : Type*} :
    (PowerSeries.log ℚ).subst (1 - 1 : MvPowerSeries σ ℚ) = 0 := by
  simp

/-- `log` turns finite products of power series with constant coefficient `1` into sums. -/
theorem log_subst_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℚ)
    (hf : ∀ i ∈ s, MvPowerSeries.constantCoeff (f i) = 1) :
    (PowerSeries.log ℚ).subst (∏ i ∈ s, f i - 1) =
      ∑ i ∈ s, (PowerSeries.log ℚ).subst (f i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : MvPowerSeries.constantCoeff (∏ j ∈ s, f j) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      log_subst_mul _ _ (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- `log g = - log f` when `f * g = 1` and `f` has constant coefficient `1`. -/
theorem log_subst_of_mul_eq_one {σ : Type*} (f g : MvPowerSeries σ ℚ)
    (hf : MvPowerSeries.constantCoeff f = 1) (hfg : f * g = 1) :
    (PowerSeries.log ℚ).subst (g - 1) = -(PowerSeries.log ℚ).subst (f - 1) := by
  have hg : MvPowerSeries.constantCoeff g = 1 := by
    have h := congrArg MvPowerSeries.constantCoeff hfg
    rwa [map_mul, hf, one_mul, map_one] at h
  have h := log_subst_mul f g hf hg
  rw [hfg, log_subst_one_sub_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The integer power series `halfPoly G` maps to `halfSeries G`. -/
theorem map_coe_halfPoly (G : Finset Bond) :
    MvPowerSeries.map (Int.castRingHom ℚ) (halfPoly G : MvPowerSeries (Fin 3) ℤ) =
      halfSeries G := by
  ext m
  rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, halfSeries, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map]

/-- `± log (halfSeries G)` is the logarithm of an integer power series with constant
coefficient `1` (for the minus sign, the inverse of `halfPoly G`). -/
theorem exists_int_log_subst_eq_signed_logSeries (G : Finset Bond) (k : ℕ) :
    ∃ U : MvPowerSeries (Fin 3) ℤ, MvPowerSeries.constantCoeff U = 1 ∧
      (PowerSeries.log ℚ).subst (MvPowerSeries.map (Int.castRingHom ℚ) U - 1) =
        (-1 : ℚ) ^ k • logSeries G := by
  have hZ : MvPowerSeries.constantCoeff (halfPoly G : MvPowerSeries (Fin 3) ℤ) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      coeff_zero_halfPoly]
  rcases Nat.even_or_odd k with hk | hk
  · refine ⟨halfPoly G, hZ, ?_⟩
    rw [map_coe_halfPoly, hk.neg_one_pow, one_smul]
    rfl
  · refine ⟨MvPowerSeries.invOfUnit (halfPoly G) 1, by simp, ?_⟩
    have hmul : halfSeries G *
        MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.invOfUnit (halfPoly G) 1) = 1 := by
      rw [← map_coe_halfPoly, ← map_mul, MvPowerSeries.mul_invOfUnit _ _ (by simpa using hZ),
        map_one]
    rw [log_subst_of_mul_eq_one _ _ (constantCoeff_halfSeries G) hmul, hk.neg_one_pow,
      neg_one_smul]
    rfl

/-- The reduced free energy has zero constant coefficient. -/
theorem constantCoeff_htFreeEnergy : MvPowerSeries.constantCoeff htFreeEnergy = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_htFreeEnergy_eq_mixedDifference 0 (fun _ ↦ 1) (fun _ ↦ by simp)]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logSeries, mul_zero]

/-- For every `n`, the coefficients of `exp f` in total degree `≤ n` are those of an integer
power series with constant coefficient `1`: the signed product of the eight box series
`halfPoly (bonds (box (L - ε)))^{±1}` with `L = 2 n + 1`. -/
theorem exists_int_coeff_exp_htFreeEnergy (n : ℕ) :
    ∃ R : MvPowerSeries (Fin 3) ℤ, MvPowerSeries.constantCoeff R = 1 ∧
      ∀ m : Fin 3 →₀ ℕ, m.degree ≤ n →
        MvPowerSeries.coeff m ((PowerSeries.exp ℚ).subst htFreeEnergy) =
          ((MvPowerSeries.coeff m R : ℤ) : ℚ) := by
  choose U hU1 hUlog using fun ε : Fin 3 → Fin 2 ↦
    exists_int_log_subst_eq_signed_logSeries (bonds (box fun d ↦ 2 * n + 1 - (ε d : ℕ)))
      (∑ d, (ε d : ℕ))
  have hR1 : MvPowerSeries.constantCoeff (∏ ε, U ε) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun ε _ ↦ hU1 ε
  refine ⟨∏ ε, U ε, hR1, fun m hm ↦ ?_⟩
  have hmap1 : MvPowerSeries.constantCoeff
      (MvPowerSeries.map (Int.castRingHom ℚ) (∏ ε, U ε)) = 1 := by
    rw [MvPowerSeries.constantCoeff_map, hR1, map_one]
  have hlog : (PowerSeries.log ℚ).subst
      (MvPowerSeries.map (Int.castRingHom ℚ) (∏ ε, U ε) - 1) =
        ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) •
          logSeries (bonds (box fun d ↦ 2 * n + 1 - (ε d : ℕ))) := by
    rw [map_prod, log_subst_prod]
    · exact Finset.sum_congr rfl fun ε _ ↦ hUlog ε
    · intro ε _
      rw [MvPowerSeries.constantCoeff_map, hU1, map_one]
  have hb : MvPowerSeries.constantCoeff ((PowerSeries.log ℚ).subst
      (MvPowerSeries.map (Int.castRingHom ℚ) (∏ ε, U ε) - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by rw [map_sub, hmap1, map_one, sub_self]) _
      PowerSeries.constantCoeff_log
  rw [coeff_exp_subst_congr _ _ constantCoeff_htFreeEnergy hb n ?_ m hm,
    exp_subst_log_subst _ hmap1, MvPowerSeries.coeff_map, eq_intCast]
  intro m' hm'
  rw [coeff_htFreeEnergy_eq_mixedDifference m' (fun _ ↦ 2 * n + 1) (fun _ ↦ by omega), hlog,
    map_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- **Theorem E.** `exp f ∈ 1 + (q, u, v) ℤ⟦q, u, v⟧`: the exponential of the reduced
high-temperature free energy has integer coefficients. -/
theorem exp_htFreeEnergy_integral :
    ∃ F : MvPowerSeries (Fin 3) ℤ, MvPowerSeries.constantCoeff F = 1 ∧
      (PowerSeries.exp ℚ).subst htFreeEnergy = MvPowerSeries.map (Int.castRingHom ℚ) F := by
  choose R hR1 hR using exists_int_coeff_exp_htFreeEnergy
  obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries (Fin 3) ℤ,
      ∀ m, MvPowerSeries.coeff m F = MvPowerSeries.coeff m (R m.degree) :=
    ⟨fun m ↦ MvPowerSeries.coeff m (R m.degree), fun _ ↦ rfl⟩
  refine ⟨F, ?_, ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hF, map_zero,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hR1]
  · ext m
    rw [MvPowerSeries.coeff_map, hR m.degree m le_rfl, hF, eq_intCast]

end Ising3D
