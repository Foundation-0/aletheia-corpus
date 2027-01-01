import Ising.PaperI.Anisotropic.Functions.Bridge

/-!
# The exponential of a convergent double power series

If `G` is the absolutely convergent sum of the double power series `φ` (zero constant term) on a
polydisc, then `exp ∘ G` is the absolutely convergent sum of the formal composition
`exp(φ) = Σ_k φ^k / k!` on the same polydisc (`combR_anisoFun_DSOn_exp`).

The absolute sums of the terms are submultiplicative (`combR_anisoFun_norm_tsum_mul_le`), so the
double family `(k, e) ↦ [q^{e₀} u^{e₁}] φ^k · q^{e₀} u^{e₁} / k!` is absolutely summable with
majorant `Σ_k N^k / k! = e^N`. Summing it first over `e` gives `Σ_k G^k / k! = e^G`; summing it
first over `k` gives the coefficients of the formal composition (a finite sum for each `e`).
-/

open Filter Topology

namespace Ising3D

/-- The terms of a product of double power series at a point are the Cauchy products of the
terms of the factors. -/
theorem combR_anisoFun_term_mul (φ ψ : MvPowerSeries (Fin 2) ℂ) (x : ℂ × ℂ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (φ * ψ) * x.1 ^ e 0 * x.2 ^ e 1 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        (MvPowerSeries.coeff p.1 φ * x.1 ^ p.1 0 * x.2 ^ p.1 1) *
          (MvPowerSeries.coeff p.2 ψ * x.1 ^ p.2 0 * x.2 ^ p.2 1) := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
  ring

/-- Submultiplicativity of the absolute sums of the terms:
`Σ_e |terms of φψ| ≤ (Σ_e |terms of φ|) (Σ_e |terms of ψ|)`. -/
theorem combR_anisoFun_norm_tsum_mul_le {φ ψ : MvPowerSeries (Fin 2) ℂ} {x : ℂ × ℂ}
    (hφ : Summable fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖)
    (hψ : Summable fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e ψ * x.1 ^ e 0 * x.2 ^ e 1‖) :
    ∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e (φ * ψ) * x.1 ^ e 0 * x.2 ^ e 1‖ ≤
      (∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖) *
        ∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e ψ * x.1 ^ e 0 * x.2 ^ e 1‖ := by
  have hfg : Summable fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦
      ‖MvPowerSeries.coeff p.1 φ * x.1 ^ p.1 0 * x.2 ^ p.1 1‖ *
        ‖MvPowerSeries.coeff p.2 ψ * x.1 ^ p.2 0 * x.2 ^ p.2 1‖ :=
    Summable.mul_of_nonneg
      (f := fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖)
      (g := fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e ψ * x.1 ^ e 0 * x.2 ^ e 1‖)
      hφ hψ (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _
  have hsn := summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖)
    (g := fun e : Fin 2 →₀ ℕ ↦ ‖MvPowerSeries.coeff e ψ * x.1 ^ e 0 * x.2 ^ e 1‖) hfg
  have hle : ∀ e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e (φ * ψ) * x.1 ^ e 0 * x.2 ^ e 1‖ ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        ‖MvPowerSeries.coeff p.1 φ * x.1 ^ p.1 0 * x.2 ^ p.1 1‖ *
          ‖MvPowerSeries.coeff p.2 ψ * x.1 ^ p.2 0 * x.2 ^ p.2 1‖ := by
    intro e
    rw [combR_anisoFun_term_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ norm_mul_le _ _)
  rw [hφ.tsum_mul_tsum_eq_tsum_sum_antidiagonal hψ hfg]
  exact Summable.tsum_le_tsum hle (hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle) hsn

/-- The powers of a convergent double power series are the sums of the formal powers. -/
theorem combR_anisoFun_DSOn_pow {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (k : ℕ) : lowTA_DSOn (φ ^ k) (fun x ↦ G x ^ k) r := by
  induction k with
  | zero =>
    have h := lowTA_DSOn_coe (1 : MvPolynomial (Fin 2) ℂ) r
    rw [MvPolynomial.coe_one] at h
    simpa using h
  | succ k ih =>
    rw [pow_succ]
    refine lowTA_DSOn_congr (lowTA_DSOn_mul ih hφ) fun x _ ↦ ?_
    rw [Pi.mul_apply, pow_succ]

/-- The absolute sum of the terms of `φ^k` is at most the `k`-th power of that of `φ`. -/
theorem combR_anisoFun_norm_tsum_pow_le {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) {x : ℂ × ℂ} (hx : x ∈ lowTA_polydisc r) (k : ℕ) :
    ∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1‖ ≤
      (∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, tsum_eq_single 0 fun e he ↦ by simp [MvPowerSeries.coeff_one, he]]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine (combR_anisoFun_norm_tsum_mul_le ((combR_anisoFun_DSOn_pow hφ k) x hx).1
      (hφ x hx).1).trans ?_
    exact mul_le_mul_of_nonneg_right ih (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- **Exponential.** If `G` is the sum of the convergent double power series `φ` with zero
constant term on a polydisc, then `exp ∘ G` is the sum of the formal composition `exp(φ)`. -/
theorem combR_anisoFun_DSOn_exp {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (h0 : MvPowerSeries.constantCoeff φ = 0) :
    lowTA_DSOn ((PowerSeries.exp ℂ).subst φ) (fun x ↦ Complex.exp (G x)) r := by
  refine combR_anisoFun_DSOn_of_hasSum fun x hx ↦ ?_
  have hsub : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero h0
  set N : ℝ := ∑' e : Fin 2 →₀ ℕ, ‖MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1‖ with hN
  set T : ℕ × (Fin 2 →₀ ℕ) → ℂ := fun p ↦ ((p.1.factorial : ℂ))⁻¹ *
    (MvPowerSeries.coeff p.2 (φ ^ p.1) * x.1 ^ p.2 0 * x.2 ^ p.2 1) with hT
  have hTn : Summable fun p ↦ ‖T p‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun k ↦ ?_, ?_⟩
    · refine (((combR_anisoFun_DSOn_pow hφ k) x hx).1.mul_left
        ‖((k.factorial : ℂ))⁻¹‖).congr fun e ↦ ?_
      simp only [hT]
      exact (norm_mul _ _).symm
    · refine (Real.summable_pow_div_factorial N).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      calc ∑' e, ‖T (k, e)‖ = ∑' e : Fin 2 →₀ ℕ, ‖((k.factorial : ℂ))⁻¹‖ *
            ‖MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1‖ :=
            tsum_congr fun e ↦ by simp only [hT]; exact norm_mul _ _
        _ = ‖((k.factorial : ℂ))⁻¹‖ * ∑' e : Fin 2 →₀ ℕ,
            ‖MvPowerSeries.coeff e (φ ^ k) * x.1 ^ e 0 * x.2 ^ e 1‖ := tsum_mul_left
        _ ≤ ‖((k.factorial : ℂ))⁻¹‖ * N ^ k :=
            mul_le_mul_of_nonneg_left (combR_anisoFun_norm_tsum_pow_le hφ hx k) (by positivity)
        _ = N ^ k / k.factorial := by
            rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  have hsum := hTn.of_norm.hasSum
  have hrow : ∀ k : ℕ, HasSum (fun e ↦ T (k, e)) (((k.factorial : ℂ))⁻¹ * G x ^ k) := by
    intro k
    have h := ((combR_anisoFun_DSOn_pow hφ k) x hx).2.mul_left ((k.factorial : ℂ))⁻¹
    simp only [hT]
    exact h
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ))⁻¹ * G x ^ k) (Complex.exp (G x)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (G x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [div_eq_inv_mul] using h
  have htot : ∑' p, T p = Complex.exp (G x) := (hsum.prod_fiberwise hrow).unique hexp
  have hcol : ∀ e : Fin 2 →₀ ℕ, HasSum (fun k ↦ T (k, e))
      (MvPowerSeries.coeff e ((PowerSeries.exp ℂ).subst φ) * x.1 ^ e 0 * x.2 ^ e 1) := by
    intro e
    have hfin := PowerSeries.coeff_subst_finite hsub (PowerSeries.exp ℂ) e
    have hT' : ∀ k, T (k, e) = (PowerSeries.coeff k (PowerSeries.exp ℂ) •
        MvPowerSeries.coeff e (φ ^ k)) * (x.1 ^ e 0 * x.2 ^ e 1) := by
      intro k
      simp only [hT, PowerSeries.coeff_exp, smul_eq_mul, eq_ratCast, Rat.cast_div, Rat.cast_one,
        Rat.cast_natCast]
      ring
    have hs := ((summable_of_hasFiniteSupport (L := .unconditional ℕ) hfin).mul_right
      (x.1 ^ e 0 * x.2 ^ e 1)).hasSum
    rw [tsum_mul_right, tsum_eq_finsum hfin, ← PowerSeries.coeff_subst hsub, ← mul_assoc] at hs
    convert hs using 1
    funext k
    exact hT' k
  have hswap := ((Equiv.prodComm (Fin 2 →₀ ℕ) ℕ).hasSum_iff.2 hsum).prod_fiberwise hcol
  rw [htot] at hswap
  exact hswap

end Ising3D
