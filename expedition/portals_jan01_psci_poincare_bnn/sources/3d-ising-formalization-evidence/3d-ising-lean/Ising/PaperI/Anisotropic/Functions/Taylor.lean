import Ising.PaperI.Anisotropic.Functions.Exp
import Ising.Shared.Anisotropic.Domain.DomainSeries
import Ising.Shared.Anisotropic.Rays.SeriesCoeff

/-!
# Taylor expansions of the anisotropic germs on the polydisc `|q|, |u| < 121/10000`

* `combR_anisoFun_hasSum_equalTransverse`: the triple series `Σ_m [m] f · q^{m₀} u^{m₁ + m₂}`
  regrouped along the fibres of `m ↦ (m₀, m₁ + m₂)` is the double series of the equal-transverse
  germ `F(q, u) = f(q, u, u)`; the regrouping is legitimate because the triple series converges
  absolutely for `|t_a| ≤ 121/10000` (`combD_summable_norm_htFreeEnergy`).
* `combR_anisoFun_hasSum_elementary`: on `|q|, |u| < 1` the double series of the elementary part
  `h₀ = log 2 - ½ log(1 - q) - log(1 - u)` sums to the same expression with principal
  logarithms (`log(1 - z) = -Σ_{n ≥ 1} zⁿ / n`).
-/

open Filter Topology

namespace Ising3D

/-- A constant is the sum of its own double power series. -/
theorem combR_anisoFun_hasSum_C (c : ℂ) (x : ℂ × ℂ) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e (MvPowerSeries.C c) *
      x.1 ^ e 0 * x.2 ^ e 1) c := by
  classical
  have h := hasSum_single (f := fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e (MvPowerSeries.C c) *
      x.1 ^ e 0 * x.2 ^ e 1) 0 fun e he ↦ by simp [MvPowerSeries.coeff_C, he]
  simpa [MvPowerSeries.coeff_C] using h

/-- Coefficients of a one-variable series composed with `-X_i`: only the monomials `X_i^d`
occur, with coefficient `(-1)^d [Xᵈ] f`. -/
theorem combR_anisoFun_coeff_subst_negX (f : PowerSeries ℂ) (i : Fin 2) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (f.subst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ))) =
      if e = Finsupp.single i (e i) then (-1) ^ (e i) * PowerSeries.coeff (e i) f else 0 := by
  classical
  have hsub : PowerSeries.HasSubst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hpow : ∀ d : ℕ, (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ)) ^ d =
      MvPowerSeries.C ((-1 : ℂ) ^ d) * MvPowerSeries.X i ^ d := by
    intro d
    rw [neg_pow, map_pow, map_neg, map_one]
  rw [PowerSeries.coeff_subst hsub, finsum_eq_single _ (e i)]
  · rw [hpow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs <;> ring
  · intro d hd
    rw [hpow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, smul_eq_mul]
    have hne : e ≠ Finsupp.single i d := by
      rintro rfl
      exact hd (by simp)
    simp [hne]

/-- The double series of `f(-X_i)` at `x` sums to the value of the one-variable series of `f`
at `-x_i`. -/
theorem combR_anisoFun_hasSum_subst_negX (f : PowerSeries ℂ) (i : Fin 2) (x : ℂ × ℂ) {a : ℂ}
    (h : HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * (-(![x.1, x.2] i)) ^ n) a) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e
      (f.subst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ))) * x.1 ^ e 0 * x.2 ^ e 1) a := by
  classical
  have hinj : Function.Injective (Finsupp.single i : ℕ → Fin 2 →₀ ℕ) :=
    Finsupp.single_injective i
  have hzero : ∀ e ∉ Set.range (Finsupp.single i : ℕ → Fin 2 →₀ ℕ),
      MvPowerSeries.coeff e (f.subst (-(MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ))) *
        x.1 ^ e 0 * x.2 ^ e 1 = 0 := by
    intro e he
    have hne : e ≠ Finsupp.single i (e i) := fun h' ↦ he ⟨e i, h'.symm⟩
    rw [combR_anisoFun_coeff_subst_negX, ite_eq_right hne, zero_mul, zero_mul]
  refine (hinj.hasSum_iff hzero).1 (h.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, combR_anisoFun_coeff_subst_negX, Finsupp.single_eq_same,
    ↓reduceIte]
  rw [neg_pow (![x.1, x.2] i)]
  fin_cases i <;> simp <;> ring

/-- `log(1 - z)` (principal branch) is the sum of `[zⁿ] log(1 + X) · (-z)ⁿ` for `|z| < 1`. -/
theorem combR_anisoFun_hasSum_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.log ℂ) * (-z) ^ n)
      (Complex.log (1 - z)) := by
  have h := (Complex.hasSum_taylorSeries_neg_log hz).neg
  rw [neg_neg] at h
  refine h.congr_fun fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [PowerSeries.coeff_log, ite_eq_right hn.ne', neg_pow z n]
    push_cast
    rw [pow_succ]
    linear_combination (-(z ^ n / n)) * h1

/-- **The elementary part.** On `|q|, |u| < 1` the double series of
`h₀ = log 2 - ½ log(1 - q) - log(1 - u)` sums to the same expression with principal
logarithms. -/
theorem combR_anisoFun_hasSum_elementary (x : ℂ × ℂ) (h1 : ‖x.1‖ < 1) (h2 : ‖x.2‖ < 1) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e elementaryPart₂ * x.1 ^ e 0 *
      x.2 ^ e 1) ((Real.log 2 : ℂ) - (1 / 2) * Complex.log (1 - x.1) -
        Complex.log (1 - x.2)) := by
  have hq := combR_anisoFun_hasSum_subst_negX (PowerSeries.log ℂ) 0 x
    (by simpa using combR_anisoFun_hasSum_log h1)
  have hu := combR_anisoFun_hasSum_subst_negX (PowerSeries.log ℂ) 1 x
    (by simpa using combR_anisoFun_hasSum_log h2)
  have h := ((combR_anisoFun_hasSum_C (Real.log 2 : ℂ) x).sub (hq.mul_left (1 / 2))).sub hu
  refine h.congr_fun fun e ↦ ?_
  simp only [elementaryPart₂, map_sub, MvPowerSeries.coeff_smul]
  ring

/-- **Regrouping.** At a point of the polydisc `|q|, |u| < 121/10000`, the double series of the
equal-transverse germ `F(q, u) = f(q, u, u)` sums to the triple series
`Σ_m [m] f · q^{m₀} u^{m₁ + m₂}`. -/
theorem combR_anisoFun_hasSum_equalTransverse (x : ℂ × ℂ)
    (hx : x ∈ lowTA_polydisc (121 / 10000)) :
    HasSum (fun e : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff e
        (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) * x.1 ^ e 0 * x.2 ^ e 1)
      (∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
        (x.1 ^ m 0 * x.2 ^ (m 1 + m 2))) := by
  classical
  have htb : ∀ d, ‖(![x.1, x.2, x.2] : Fin 3 → ℂ) d‖ ≤ 121 / 10000 := by
    intro d
    fin_cases d
    · exact hx.1.le
    · exact hx.2.le
    · exact hx.2.le
  set f : (Fin 3 →₀ ℕ) → ℂ := fun m ↦ ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
    (x.1 ^ m 0 * x.2 ^ (m 1 + m 2)) with hf
  have hfn : Summable fun m ↦ ‖f m‖ := by
    refine (combD_summable_norm_htFreeEnergy _ htb).congr fun m ↦ ?_
    simp only [hf, Fin.prod_univ_three, pow_add]
    simp [mul_assoc]
  set g : (Fin 3 →₀ ℕ) → (Fin 2 →₀ ℕ) := Finsupp.mapDomain (![0, 1, 1] : Fin 3 → Fin 2)
    with hg
  have hreg := hfn.of_norm.hasSum.tsum_fiberwise g
  refine hreg.congr_fun fun e ↦ ?_
  have hfin := TendstoCofinite.finite_preimage_singleton g e
  rw [tsum_congr_set_coe f hfin.coe_toFinset.symm, Finset.tsum_subtype', MvPowerSeries.coeff_map,
    equalTransverse, MvPowerSeries.coeff_rename, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, hg,
    mapDomain_equalTransverse_index] at hm
  subst hm
  simp [hf, eq_ratCast, mul_assoc]

end Ising3D
