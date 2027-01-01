import Ising.Shared.Anisotropic.Domain.DomainSeries
import Ising.Shared.Anisotropic.Rays.SeriesCoeff
import Ising.Shared.Anisotropic.DifferentialEquations.Definitions

/-!
# Corollary `aniso:slice`: convergence of the specialised slice

Combined manuscript, Corollary `aniso:slice` (convergence clause). For `|q₀|, |u| < 121/10000`
the specialised series `Σ_n T_n(q₀) uⁿ`, where `T_n ∈ ℚ(q)` is the rational function whose
expansion is the transverse coefficient `[uⁿ] F(q, u)`, converges to `f(q₀, u, u)`
(`combD_slice_convergent`).

* A rational function whose Laurent expansion is a power series converging absolutely at `z`
  has no pole at `z` and takes the value of the series there (`combD_ratFunc_hasSum`): the
  numerator and denominator are coprime, and `num = den · φ` holds for the sums.
* Grouping the absolutely convergent triple series `Σ_m [t^m] f · q₀^{m₀} u^{m₁ + m₂}` by
  `(m₀, m₁ + m₂)` gives the double series `Σ_{a, n} [q^a] T_n · q₀^a uⁿ`; summing over `a` first
  gives the slice.
-/

open scoped PowerSeries Polynomial LaurentSeries

namespace Ising3D

/-! ### Values of rational functions given by convergent power series -/

/-- **Evaluation of a rational function through its expansion.** If the Laurent expansion of
`T ∈ ℚ(q)` is the power series `φ` and `Σ_a φ_a z^a` converges absolutely, then `T` has no pole
at `z` and `T(z) = Σ_a φ_a z^a`. -/
theorem combD_ratFunc_hasSum (T : RatFunc ℚ) (φ : ℚ⟦X⟧) (hT : (T : ℚ⸨X⸩) = (φ : ℚ⸨X⸩))
    (z : ℂ) (hs : Summable fun a ↦ ‖((PowerSeries.coeff a φ : ℚ) : ℂ) * z ^ a‖) :
    HasSum (fun a ↦ ((PowerSeries.coeff a φ : ℚ) : ℂ) * z ^ a)
      (RatFunc.eval (algebraMap ℚ ℂ) z T) := by
  set num := T.num
  set den := T.denom
  -- `φ · den = num` as power series
  have hden0 : algebraMap ℚ[X] (RatFunc ℚ) den ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))]
    exact RatFunc.denom_ne_zero T
  have hrat : T * algebraMap ℚ[X] (RatFunc ℚ) den = algebraMap ℚ[X] (RatFunc ℚ) num := by
    conv_lhs => rw [← RatFunc.num_div_denom T]
    exact div_mul_cancel₀ _ hden0
  have hlaur := congrArg (fun x : RatFunc ℚ ↦ (x : ℚ⸨X⸩)) hrat
  rw [map_mul] at hlaur
  have hps : φ * (den : ℚ⟦X⟧) = (num : ℚ⟦X⟧) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
    rw [PowerSeries.coe_mul, RatFunc.coe_coe, RatFunc.coe_coe, ← hT]
    exact hlaur
  -- evaluation of the identity at `z`
  set S : ℂ := ∑' a, ((PowerSeries.coeff a φ : ℚ) : ℂ) * z ^ a with hS
  have hpoly : ∀ p : ℚ[X], HasSum (fun j ↦ ((p.coeff j : ℚ) : ℂ) * z ^ j)
      (p.eval₂ (algebraMap ℚ ℂ) z) := by
    intro p
    rw [Polynomial.eval₂_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hj), Rat.cast_zero, zero_mul]
  have hpolyn : ∀ p : ℚ[X], Summable fun j ↦ ‖((p.coeff j : ℚ) : ℂ) * z ^ j‖ := by
    intro p
    refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun j hj ↦ ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hj), Rat.cast_zero, zero_mul,
      norm_zero]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs (hpolyn den)
  have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((PowerSeries.coeff kl.1 φ : ℚ) : ℂ) * z ^ kl.1 * (((den.coeff kl.2 : ℚ) : ℂ) * z ^ kl.2) =
        ((num.coeff n : ℚ) : ℂ) * z ^ n := by
    intro n
    have h := congrArg (PowerSeries.coeff n) hps
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h
    rw [← h, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [Polynomial.coeff_coe, ← hkl, pow_add]
    push_cast
    ring
  simp only [hterm] at hcauchy
  rw [(hpoly num).tsum_eq, (hpoly den).tsum_eq] at hcauchy
  -- the denominator does not vanish at `z`
  have hden : den.eval₂ (algebraMap ℚ ℂ) z ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom T
    have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) z) hab
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_one,
      ← hcauchy, h0, mul_zero, mul_zero] at h1
    simp at h1
  have hval : RatFunc.eval (algebraMap ℚ ℂ) z T = S := by
    rw [RatFunc.eval, eq_comm, eq_div_iff hden]
    exact hcauchy
  rw [hval]
  exact hs.of_norm.hasSum

/-! ### Rearranging the triple series -/

/-- The monomial `q^a u^k v^l`. -/
noncomputable def combD_mono3 (a k l : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 k + Finsupp.single 2 l

/-- The coefficients of the transverse coefficient `T_n = [uⁿ] F(q, u)`. -/
theorem combD_coeff_transverseCoeff (a n : ℕ) :
    PowerSeries.coeff a (transverseCoeff n) =
      ∑ k ∈ Finset.range (n + 1), MvPowerSeries.coeff (combD_mono3 a k (n - k)) htFreeEnergy := by
  rw [transverseCoeff, PowerSeries.coeff_mk]
  have h : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) =
      Finsupp.single 0 a + Finsupp.single 1 n := by
    ext i
    fin_cases i <;> simp
  rw [h, coeff_equalTransverse]
  rfl

/-- The fibre of `m ↦ (m₀, m₁ + m₂)` over `(a, n)`. -/
theorem combD_fiber_eq (a n : ℕ) :
    (fun m : Fin 3 →₀ ℕ ↦ (m 0, m 1 + m 2)) ⁻¹' {(a, n)} =
      (((Finset.range (n + 1)).image fun k ↦ combD_mono3 a k (n - k) :
        Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ)) := by
  ext m
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.coe_image,
    Finset.coe_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨h0, h12⟩
    refine ⟨m 1, by omega, ?_⟩
    ext i
    fin_cases i <;> simp [combD_mono3] <;> omega
  · rintro ⟨k, hk, rfl⟩
    simp [combD_mono3]
    omega

/-- **Corollary `aniso:slice`, convergence clause.** For `|q₀|, |u| < 121/10000` the series
`Σ_n T_n(q₀) uⁿ` converges to `f(q₀, u, u)`. -/
theorem combD_slice_convergent (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (q₀ u : ℂ) (hq₀ : ‖q₀‖ < 121 / 10000) (hu : ‖u‖ < 121 / 10000) :
    HasSum (fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n) * u ^ n)
      (∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
        ∏ i, (![q₀, u, u] i) ^ m i) := by
  set t : (Fin 3 →₀ ℕ) → ℂ := fun m ↦
    ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (![q₀, u, u] i) ^ m i with ht
  have hts : Summable fun m ↦ ‖t m‖ := combD_summable_norm_htFreeEnergy _ fun d ↦ by
    fin_cases d <;> simp <;> linarith
  have hfib := hts.of_norm.hasSum.tsum_fiberwise fun m : Fin 3 →₀ ℕ ↦ (m 0, m 1 + m 2)
  have hG : ∀ p : ℕ × ℕ, ∑' m : (fun m : Fin 3 →₀ ℕ ↦ (m 0, m 1 + m 2)) ⁻¹' {p}, t m =
      ((PowerSeries.coeff p.1 (transverseCoeff p.2) : ℚ) : ℂ) * q₀ ^ p.1 * u ^ p.2 := by
    rintro ⟨a, n⟩
    have hinj : Set.InjOn (fun k ↦ combD_mono3 a k (n - k)) ↑(Finset.range (n + 1)) := by
      intro k _ l _ h
      simpa [combD_mono3] using congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) h
    rw [tsum_congr_set_coe t (combD_fiber_eq a n), Finset.tsum_subtype',
      Finset.sum_image hinj, combD_coeff_transverseCoeff, Rat.cast_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [ht, Fin.prod_univ_three, combD_mono3]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
  simp only [hG] at hfib
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hfib
  refine hswap.prod_fiberwise fun n ↦ ?_
  -- the inner series over `a`
  have hR : (0 : ℝ) < (14 / 125) ^ 2 := by norm_num
  set R : ℝ := (14 / 125) ^ 2 with hRdef
  have hcoef : ∀ a, ‖((PowerSeries.coeff a (transverseCoeff n) : ℚ) : ℂ) * q₀ ^ a‖ ≤
      3 * (n + 1) / R ^ n * (‖q₀‖ / R) ^ a := by
    intro a
    have hk : ∀ k ∈ Finset.range (n + 1),
        |((MvPowerSeries.coeff (combD_mono3 a k (n - k)) htFreeEnergy : ℚ) : ℝ)| ≤
          3 / R ^ (a + n) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hdeg : (combD_mono3 a k (n - k)).degree = a + n := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
        simp [combD_mono3]
        omega
      have h := combD_abs_coeff_htFreeEnergy_le (combD_mono3 a k (n - k))
      rw [hdeg] at h
      rw [le_div_iff₀ (pow_pos hR _)]
      exact h
    rw [norm_mul, norm_pow, combD_coeff_transverseCoeff, Complex.norm_ratCast, Rat.cast_sum]
    calc |∑ k ∈ Finset.range (n + 1),
          ((MvPowerSeries.coeff (combD_mono3 a k (n - k)) htFreeEnergy : ℚ) : ℝ)| * ‖q₀‖ ^ a
        ≤ (∑ _k ∈ Finset.range (n + 1), 3 / R ^ (a + n)) * ‖q₀‖ ^ a :=
          mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum hk)) (by positivity)
      _ = 3 * (n + 1) / R ^ n * (‖q₀‖ / R) ^ a := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, pow_add]
          push_cast
          field_simp
  have hsum : Summable fun a ↦ ‖((PowerSeries.coeff a (transverseCoeff n) : ℚ) : ℂ) * q₀ ^ a‖ :=
    ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hR).2 (hq₀.trans (by norm_num)))).mul_left _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hcoef
  have h := (combD_ratFunc_hasSum (T n) (transverseCoeff n) (hT n) q₀ hsum).mul_right (u ^ n)
  refine h.congr_fun fun a ↦ ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]

end Ising3D
