import Ising.Shared.ClosedForms.Onsager.Definitions
import Ising.Shared.Pressure.Convergence.AnisoPressureSeries
import Ising.Shared.Consequences.Arithmetic.Polydisc

/-!
# The pressure as a convergent power series in `t = tanh K`

`onsager_an_hasSum_pressureSeries`: for real `t` with `|t_d| < 1/100` the coefficients of
`onsager_pressureSeries` sum, against the monomials `t^e`, to the pressure `ψ(K, 0)` at the
couplings `K_d = artanh t_d`.

The three parts of `onsager_pressureSeries = ln 2 - ½ Σ_d log(1 - t_d²) + f(t_0², t_1², t_2²)`
are handled separately: the logarithms through the Taylor series of `log(1 + z)`, the free energy
through the polydisc summability `htFreeEnergy_summable_polydisc`, and the sum is identified with
the pressure by `pressure_eq_elementary_add_series_aniso`.
-/

open Finset

namespace Ising3D

/-- The coefficient of `t^e` in `F(t_0², …, t_{n-1}²)` is `Σᶠ_μ [t^μ] F · [e = 2μ]`. -/
theorem onsager_an_coeff_sq {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_sq F) =
      ∑ᶠ μ : Fin n →₀ ℕ, MvPowerSeries.coeff μ F * if e = 2 • μ then 1 else 0 := by
  have ha : MvPowerSeries.HasSubst
      (fun i : Fin n ↦ (MvPowerSeries.X i : MvPowerSeries (Fin n) ℂ) ^ 2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by simp
  rw [onsager_sq, MvPowerSeries.coeff_subst ha]
  refine finsum_congr fun μ ↦ ?_
  have hprod : (μ.prod fun s k ↦ ((MvPowerSeries.X s : MvPowerSeries (Fin n) ℂ) ^ 2) ^ k) =
      MvPowerSeries.monomial (2 • μ) 1 := by
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp_rw [← pow_mul, MvPowerSeries.X_pow_eq]
    rw [MvPowerSeries.prod_monomial, Finset.prod_const_one]
    have hs : ∑ s, Finsupp.single s (2 * μ s) = 2 • μ := by
      ext i
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hs]
  rw [hprod, MvPowerSeries.coeff_monomial, smul_eq_mul]

/-- Doubling of exponents is injective. -/
theorem onsager_an_two_smul_injective {n : ℕ} :
    Function.Injective fun μ : Fin n →₀ ℕ ↦ 2 • μ := by
  intro μ ν h
  ext i
  have h1 := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply, smul_eq_mul] at h1
  omega

/-- `[t^{2μ}] F(t²) = [t^μ] F`. -/
theorem onsager_an_coeff_sq_two_smul {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (2 • μ) (onsager_sq F) = MvPowerSeries.coeff μ F := by
  rw [onsager_an_coeff_sq, finsum_eq_single _ μ]
  · simp
  · intro ν hν
    have h : 2 • μ ≠ 2 • ν := fun h ↦ hν (onsager_an_two_smul_injective h).symm
    simp [h]

/-- The coefficients of `F(t²)` at exponents that are not even vanish. -/
theorem onsager_an_coeff_sq_of_not {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (e : Fin n →₀ ℕ)
    (he : ∀ μ, e ≠ 2 • μ) : MvPowerSeries.coeff e (onsager_sq F) = 0 := by
  rw [onsager_an_coeff_sq]
  simp [he]

/-- If `Σ_μ F_μ (t²)^μ` sums to `v`, then `Σ_e [t^e] F(t²) · t^e` sums to `v`. -/
theorem onsager_an_hasSum_sq {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (t : Fin n → ℂ) (v : ℂ)
    (h : HasSum (fun μ ↦ MvPowerSeries.coeff μ F * ∏ d, (t d ^ 2) ^ μ d) v) :
    HasSum (fun e ↦ MvPowerSeries.coeff e (onsager_sq F) * ∏ d, t d ^ e d) v := by
  refine (onsager_an_two_smul_injective.hasSum_iff fun e he ↦ ?_).mp (h.congr_fun fun μ ↦ ?_)
  · rw [onsager_an_coeff_sq_of_not F e fun μ hμ ↦ he ⟨μ, hμ.symm⟩, zero_mul]
  · simp only [Function.comp_apply, onsager_an_coeff_sq_two_smul, Finsupp.smul_apply,
      smul_eq_mul, pow_mul]

/-- The series of `log(1 - t_d²)`: `Σ_e [t^e] log(1 - X_d²) · t^e = log(1 - t_d²)` for
`|t_d| < 1`. -/
theorem onsager_an_hasSum_log_sq {n : ℕ} (d : Fin n) (t : Fin n → ℂ) (ht : ‖t d‖ < 1) :
    HasSum (fun e ↦ MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst
        (-(MvPowerSeries.X d : MvPowerSeries (Fin n) ℂ) ^ 2)) * ∏ d', t d' ^ e d')
      (Complex.log (1 - t d ^ 2)) := by
  set a : MvPowerSeries (Fin n) ℂ := -(MvPowerSeries.X d) ^ 2 with ha_def
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [a])
  have hak : ∀ (k : ℕ) (e : Fin n →₀ ℕ), MvPowerSeries.coeff e (a ^ k) =
      if e = Finsupp.single d (2 * k) then (-1 : ℂ) ^ k else 0 := by
    intro k e
    have h1 : a ^ k = ((-1 : ℂ) ^ k) • (MvPowerSeries.X d : MvPowerSeries (Fin n) ℂ) ^ (2 * k) := by
      rw [ha_def, neg_pow, pow_mul, Algebra.smul_def, map_pow, map_neg, map_one]
    rw [h1, map_smul, MvPowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hφ : Function.Injective fun k : ℕ ↦ Finsupp.single d (2 * k) := by
    intro j k h
    have h1 := Finsupp.single_injective d h
    omega
  have hcoeff : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single d (2 * k))
      ((PowerSeries.log ℂ).subst a) = PowerSeries.coeff k (PowerSeries.log ℂ) * (-1 : ℂ) ^ k := by
    intro k
    rw [PowerSeries.coeff_subst ha, finsum_eq_single _ k]
    · rw [hak, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul]
    · intro j hj
      rw [hak, ite_eq_right_iff.mpr fun h ↦ (hj (hφ h).symm).elim, smul_zero]
  have hzero : ∀ e ∉ Set.range fun k : ℕ ↦ Finsupp.single d (2 * k),
      MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst a) * ∏ d', t d' ^ e d' = 0 := by
    intro e he
    rw [PowerSeries.coeff_subst ha]
    have h0 : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.log ℂ) •
        MvPowerSeries.coeff e (a ^ k) = 0 := fun k ↦ by
      rw [hak, ite_eq_right_iff.mpr fun h ↦ (he ⟨k, h.symm⟩).elim, smul_zero]
    simp only [h0, finsum_zero, zero_mul]
  refine (hφ.hasSum_iff hzero).mp ?_
  have hz : ‖-t d ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]
    nlinarith [norm_nonneg (t d)]
  refine (Complex.hasSum_taylorSeries_log hz).congr_fun fun k ↦ ?_
  rw [Function.comp_apply, hcoeff, PowerSeries.coeff_log]
  have hp : ∏ d', t d' ^ (Finsupp.single d (2 * k)) d' = t d ^ (2 * k) := by
    simp [Finsupp.single_apply]
  rw [hp]
  split_ifs with hk
  · subst hk
    simp
  · push_cast
    rw [neg_pow, pow_mul]
    ring

/-- The constant series: `Σ_e [t^e] C c · t^e = c`. -/
theorem onsager_an_hasSum_C {n : ℕ} (c : ℂ) (t : Fin n → ℂ) :
    HasSum (fun e ↦ MvPowerSeries.coeff e (MvPowerSeries.C c : MvPowerSeries (Fin n) ℂ) *
      ∏ d, t d ^ e d) c := by
  have h := hasSum_single (f := fun e : Fin n →₀ ℕ ↦
    MvPowerSeries.coeff e (MvPowerSeries.C c : MvPowerSeries (Fin n) ℂ) * ∏ d, t d ^ e d) 0
    fun e he ↦ by simp [MvPowerSeries.coeff_C, he]
  simpa using h

/-- **The pressure as a power series in `t = tanh K`.** For real `t` with `|t_d| < 1/100` the
family `e ↦ [t^e] onsager_pressureSeries · t^e` sums to the pressure at the couplings
`K_d = artanh t_d`. -/
theorem onsager_an_hasSum_pressureSeries (t : Fin 3 → ℝ) (ht : ∀ d, |t d| < 1 / 100) :
    HasSum (fun e ↦ MvPowerSeries.coeff e onsager_pressureSeries * ∏ d, (t d : ℂ) ^ e d)
      ((pressure (fun d ↦ Real.artanh (t d)) 0 : ℝ) : ℂ) := by
  have hmem : ∀ d, t d ∈ Set.Ioo (-1 : ℝ) 1 := fun d ↦ by
    have := abs_lt.mp (ht d)
    constructor <;> linarith
  have htK : ∀ d, Real.tanh (Real.artanh (t d)) = t d := fun d ↦ Real.tanh_artanh (hmem d)
  have hsq : ∀ d, t d ^ 2 ≤ 1 / 10000 := fun d ↦ by
    have h1 := abs_lt.mp (ht d)
    nlinarith
  have hp := pressure_eq_elementary_add_series_aniso (Equiv.refl _) (fun d ↦ Real.artanh (t d))
    (by simp only [Equiv.refl_apply, htK]; linarith [hsq 0])
    (by simp only [Equiv.refl_apply, htK]; linarith [hsq 1])
    (by simp only [Equiv.refl_apply, htK]; linarith [hsq 2])
  simp only [htK] at hp
  rw [hp]
  -- the three parts
  have h1 := onsager_an_hasSum_C (n := 3) (Real.log 2 : ℂ) fun d ↦ (t d : ℂ)
  have h2 : ∀ d ∈ (univ : Finset (Fin 3)), HasSum (fun e ↦ MvPowerSeries.coeff e
      ((PowerSeries.log ℂ).subst (-(MvPowerSeries.X d : MvPowerSeries (Fin 3) ℂ) ^ 2)) *
        ∏ d', (t d' : ℂ) ^ e d') ((Real.log (1 - t d ^ 2) : ℝ) : ℂ) := by
    intro d _
    have h := onsager_an_hasSum_log_sq d (fun d ↦ (t d : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [ht d])
    rw [Complex.ofReal_log (by nlinarith [hsq d])]
    push_cast
    exact h
  have hsum := htFreeEnergy_summable_polydisc (Equiv.refl _) (fun d ↦ ((t d : ℂ)) ^ 2)
    (by simp only [Equiv.refl_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs];
        linarith [hsq 0])
    (by simp only [Equiv.refl_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs];
        linarith [hsq 1])
    (by simp only [Equiv.refl_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs];
        linarith [hsq 2])
  have h3 := onsager_an_hasSum_sq (MvPowerSeries.map (algebraMap ℚ ℂ) htFreeEnergy)
    (fun d ↦ (t d : ℂ)) _ (by simpa [MvPowerSeries.coeff_map] using hsum.hasSum)
  have hT := (h1.sub ((hasSum_sum h2).mul_left (1 / 2))).add h3
  convert hT using 1
  · funext e
    simp only [onsager_pressureSeries, map_add, map_sub, map_smul, map_sum, smul_eq_mul,
      Finset.sum_mul, add_mul, sub_mul, Finset.mul_sum, mul_assoc]
  · rw [Complex.ofReal_add, Complex.ofReal_tsum]
    push_cast
    rfl

end Ising3D
