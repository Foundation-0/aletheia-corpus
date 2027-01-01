import Ising.PaperII.DifferentialAlgebra.Layers.Kernels

set_option autoImplicit false

/-!
# Paper II, Appendix I: the endpoints `y = 0`, `y = 1` and the zero-field curve

Source: App. I l.316-331 and l.561-568.

* `p2Q_closed_forms_zero`: at `y = 0` one has `f(t, 0) = 0` and the closed forms
  `𝓕(ξ, 0) = log(2/(1 + √(1-4ξ)))`, `𝓑(ξ, 0) = 1/(2√(1-4ξ)) - 1/2` as formal power series.
* `p2Q_endpoint_zero` (audit I.40, first clause): these two germs are differentially algebraic.
* `p2Q_endpoint_one` (audit I.40, second clause): at `y = 1` the map `ξ = (1-y) t/(1+t)²` is
  identically zero and has no local inverse at `t = 0`.
* `p2Q_zero_field_chain` (audit I.59): for `S(y) = 𝓕(ξ₀(y), y)`, `ξ₀(y) = (1-y)/4`,
  `S'(y) = (∂_y - ¼ ∂_ξ) 𝓕(ξ, y)` at `ξ = ξ₀(y)`, wherever `𝓕` is differentiable there as a
  function of two variables; `p2Q_zero_field_truncated` is the unconditional identity for the
  partial sums of `𝓕`.
-/

open PowerSeries
open scoped Polynomial Topology

namespace Ising3D

noncomputable section

/-! ## The endpoint `y = 0` -/

/-- `f(t, 0) = 0` (App. I l.318-319): the degree bound and `f(0, y) = 0` leave no monomial
`t^n y^0`. -/
theorem p2Q_fser_zero (E : Type*) [CommRing E] [Algebra ℚ E] : p2Q_fser E 0 = 0 := by
  ext m
  rw [p2Q_fser, PowerSeries.coeff_mk, map_zero, ← Polynomial.coeff_zero_eq_aeval_zero',
    isoFldS_fieldCoeff_coeff]
  by_cases h : MvPowerSeries.coeff (lowT_mono m 0) isoFld_freeEnergy = 0
  · rw [h, map_zero]
  · obtain ⟨h1, h2⟩ := isoFld_coeff_law.1 m 0 h
    have h3 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ h1
    omega

/-- At `y = 0`, (eq:ftransform) reads `𝓕(t/(1+t)², 0) = log(1 + t)`. -/
theorem p2Q_calF_zero_subst (E : Type*) [CommRing E] [Algebra ℚ E] :
    ((p2Q_calF E 0).subst (p2Q_xi E 1) : E⟦X⟧) = PowerSeries.log E := by
  have h := p2Q_ftransform E 0
  rw [p2Q_fser_zero, sub_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- **The endpoint `y = 0`** (audit I.40, first clause; App. I l.316-328). Over every field `E`
of characteristic zero, the germs `𝓕(ξ, 0)` and `𝓑(ξ, 0)` are differentially algebraic over
`E(ξ)`, in the field form and in the cleared form. -/
theorem p2Q_endpoint_zero (E : Type*) [Field E] [CharZero E] :
    (p2Q_DAlg (p2Q_calF E 0) ∧ p2Q_DAlg (p2Q_calB E 0)) ∧
      p2Q_DAlgField (p2Q_calF E 0) ∧ p2Q_DAlgField (p2Q_calB E 0) := by
  have hF : p2Q_DAlg (p2Q_calF E 0) := by
    rw [← p2Q_DAlg_subst_xi_iff (one_ne_zero : (1 : E) ≠ 0), p2Q_calF_zero_subst]
    exact p2Q_DAlg_log E
  have hB : p2Q_DAlg (p2Q_calB E 0) := by
    rw [p2Q_calB_eq_X_mul, p2Q_DAlg_X_mul_iff]
    exact p2Q_DAlg_derivative hF
  exact ⟨⟨hF, hB⟩, (p2Q_DAlgField_iff _).mpr hF, (p2Q_DAlgField_iff _).mpr hB⟩

/-- **The closed forms at `y = 0`** (App. I l.319-327), identifying the two germs of
`p2Q_endpoint_zero`. There are power series `s = √(1 - 4ξ)` (`s(0) = 1`, `s² = 1 - 4ξ`) and
`T` (`T(0) = 0`, `1 + T = 2/(1 + s)`; this is the branch `t = 0` of `ξ = t/(1+t)²`) with
`𝓕(ξ, 0) = log(1 + T)` and `𝓑(ξ, 0) = 1/(2s) - 1/2`. -/
theorem p2Q_closed_forms_zero (E : Type*) [Field E] [CharZero E] :
    ∃ s T : E⟦X⟧, (constantCoeff s = 1 ∧ s ^ 2 = 1 - 4 * X) ∧
      (constantCoeff T = 0 ∧ (1 + T) * (1 + s) = 2 ∧ T = X * (1 + T) ^ 2) ∧
      p2Q_calF E 0 = ((PowerSeries.log E).subst T : E⟦X⟧) ∧
      2 * s * p2Q_calB E 0 = 1 - s := by
  have hone : (1 : E) ≠ 0 := one_ne_zero
  obtain ⟨hT0, hT1, hT2, -, -, -⟩ := p2D_tinv_spec (1 : E) hone
  set T : E⟦X⟧ := p2D_tinv (1 : E) with hT
  rw [map_one, one_mul] at hT1
  have hTs : HasSubst T := HasSubst.of_constantCoeff_zero' hT0
  have hu0 : constantCoeff (1 + T) ≠ 0 := by
    rw [map_add, map_one, hT0, add_zero]
    exact hone
  have hune : (1 + T) ≠ 0 := fun h ↦ hu0 (by rw [h, map_zero])
  have hinv : (1 + T) * (1 + T)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hu0
  have hF : p2Q_calF E 0 = ((PowerSeries.log E).subst T : E⟦X⟧) := by
    rw [← p2Q_calF_zero_subst]
    have h1 : (PowerSeries.subst T ((p2Q_calF E 0).subst (p2Q_xi E 1) : E⟦X⟧) : E⟦X⟧) =
        p2Q_calF E 0 := by
      rw [PowerSeries.subst_comp_subst_apply (p2Q_xi_hasSubst E 1) hTs]
      have h3 : ((p2Q_xi E 1).subst T : E⟦X⟧) = X := hT2
      rw [h3]
      exact PowerSeries.X_subst _
    exact h1.symm
  set s : E⟦X⟧ := (1 - T) * (1 + T)⁻¹ with hs
  have hsu : s * (1 + T) = 1 - T := by
    rw [hs]
    linear_combination (1 - T) * hinv
  have hs2 : s ^ 2 = 1 - 4 * X := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hune) ?_
    linear_combination (s * (1 + T) + (1 - T)) * hsu - 4 * hT1
  refine ⟨s, T, ⟨?_, hs2⟩, ⟨hT0, by linear_combination hsu, hT1⟩, hF, ?_⟩
  · have h1 := congrArg (constantCoeff (R := E)) hsu
    rw [map_mul, map_add, map_sub, map_one, hT0, add_zero, sub_zero, mul_one] at h1
    exact h1
  · -- `T' s = (1+T)²` and `(1+T) 𝓕₀' = T'`
    have hd := congrArg (⇑(d⁄dX : Derivation E E⟦X⟧ E⟦X⟧)) hT1
    rw [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
      zero_add, PowerSeries.derivative_X] at hd
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one] at hd
    have hlog : d⁄dX (p2Q_calF E 0) * (1 + T) = d⁄dX T := by
      rw [hF, PowerSeries.derivative_subst hTs]
      have h2 := congrArg (PowerSeries.substAlgHom hTs)
        (PowerSeries.derivative_log_mul_one_add_X (A := E))
      rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X,
        PowerSeries.coe_substAlgHom] at h2
      linear_combination d⁄dX T * h2
    rw [p2Q_calB_eq_X_mul]
    refine mul_right_cancel₀ (pow_ne_zero 2 hune) ?_
    have h4 : d⁄dX T * s = (1 + T) ^ 2 := by
      refine mul_right_cancel₀ hune ?_
      linear_combination d⁄dX T * hsu + (1 + T) * hd - 2 * d⁄dX T * hT1
    linear_combination 2 * s * X * (1 + T) * hlog + 2 * X * (1 + T) * h4 -
      2 * (1 + T) * hT1 + (1 + T) * hsu

/-! ## The endpoint `y = 1` -/

/-- **The endpoint `y = 1`** (audit I.40, second clause; App. I l.329-331). At `y = 1` the map
`ξ = (1 - y) t/(1+t)²` vanishes for every complex `t` (the paper excludes `t = -1`) and has no
local left inverse at `t = 0`; the corresponding power series is `0` and has no compositional
inverse, left or right, among the series without constant term. -/
theorem p2Q_endpoint_one :
    ((∀ t : ℂ, t ≠ -1 → (1 - 1) * t / (1 + t) ^ 2 = 0) ∧
      ¬ ∃ g : ℂ → ℂ, ∀ᶠ t in 𝓝 (0 : ℂ), g ((1 - 1) * t / (1 + t) ^ 2) = t) ∧
    ∀ (E : Type*) [Field E], p2Q_xi E (1 - 1) = 0 ∧
      ∀ ψ : E⟦X⟧, constantCoeff ψ = 0 →
        ((p2Q_xi E (1 - 1)).subst ψ : E⟦X⟧) ≠ X ∧ (ψ.subst (p2Q_xi E (1 - 1)) : E⟦X⟧) ≠ X := by
  refine ⟨⟨fun t _ ↦ by rw [sub_self, zero_mul, zero_div], ?_⟩, fun E _ ↦ ?_⟩
  · rintro ⟨g, hg⟩
    simp only [sub_self, zero_mul, zero_div] at hg
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g 0 = t := hg.filter_mono nhdsWithin_le_nhds
    have h0 : g 0 = 0 := hg.self_of_nhds
    obtain ⟨t, ht, hne⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hne (ht.symm.trans h0)
  · have h0 : p2Q_xi E (1 - 1) = 0 := by
      rw [p2Q_xi_eq, sub_self, map_zero, zero_mul]
    refine ⟨h0, fun ψ hψ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · rw [h0, ← PowerSeries.coe_substAlgHom (HasSubst.of_constantCoeff_zero' hψ),
        map_zero] at h
      exact X_ne_zero h.symm
    · rw [h0] at h
      have h1 := exAA_coeff_subst (0 : E⟦X⟧) ψ (map_zero _) 1 1 le_rfl
      have h2 : PowerSeries.coeff 1 (ψ.subst (0 : E⟦X⟧) : E⟦X⟧) = 1 := by
        rw [h, PowerSeries.coeff_one_X]
      rw [h2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, map_zero,
        PowerSeries.coeff_one] at h1
      simp at h1

/-! ## The zero-field curve -/

/-- The sum `𝓕(ξ, y) = Σ_n B_n(y) ξ^n/n` as a real function of two variables. -/
def p2Q_Freal (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n (p2Q_calF ℝ p.2) * p.1 ^ n

/-- The zero-field curve `S(y) = 𝓕(ξ₀(y), y)`, `ξ₀(y) = (1 - y)/4` (App. I l.561-562). -/
def p2Q_S (y : ℝ) : ℝ :=
  p2Q_Freal ((1 - y) / 4, y)

/-- **The chain rule along `ξ₀(y) = (1-y)/4`** (audit I.59; App. I l.561-568), for any function
`F(ξ, y)` of two variables that is differentiable at the point `(ξ₀(y), y)`:
`d/dy F(ξ₀(y), y) = ∂_y F - ¼ ∂_ξ F` at `ξ = ξ₀(y)`. Both partial derivatives exist there. -/
theorem p2Q_chain_rule (F : ℝ × ℝ → ℝ) (y : ℝ)
    (hF : DifferentiableAt ℝ F ((1 - y) / 4, y)) :
    DifferentiableAt ℝ (fun x : ℝ ↦ F ((1 - y) / 4, x)) y ∧
      DifferentiableAt ℝ (fun ξ : ℝ ↦ F (ξ, y)) ((1 - y) / 4) ∧
      HasDerivAt (fun x : ℝ ↦ F ((1 - x) / 4, x))
        (deriv (fun x : ℝ ↦ F ((1 - y) / 4, x)) y -
          1 / 4 * deriv (fun ξ : ℝ ↦ F (ξ, y)) ((1 - y) / 4)) y := by
  obtain ⟨F', hF'⟩ := hF
  have h1 : HasDerivAt (fun x : ℝ ↦ F ((1 - y) / 4, x)) (F' (0, 1)) y :=
    hF'.comp_hasDerivAt y ((hasDerivAt_const y ((1 - y) / 4)).prodMk (hasDerivAt_id y))
  have h2 : HasDerivAt (fun ξ : ℝ ↦ F (ξ, y)) (F' (1, 0)) ((1 - y) / 4) :=
    hF'.comp_hasDerivAt ((1 - y) / 4)
      ((hasDerivAt_id ((1 - y) / 4)).prodMk (hasDerivAt_const ((1 - y) / 4) y))
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 - x) / 4) (-1 / 4) y := by
    simpa using ((hasDerivAt_id y).const_sub 1).div_const 4
  have h4 : HasDerivAt (fun x : ℝ ↦ F ((1 - x) / 4, x)) (F' (-1 / 4, 1)) y :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ ((1 - x) / 4, x)) y hF'
      (h3.prodMk (hasDerivAt_id y))
  refine ⟨h1.differentiableAt, h2.differentiableAt, ?_⟩
  rw [h1.deriv, h2.deriv]
  have h5 : F' (-1 / 4, 1) = F' (0, 1) - 1 / 4 * F' (1, 0) := by
    have h6 : ((-1 / 4, 1) : ℝ × ℝ) = (0, 1) + (-1 / 4 : ℝ) • (1, 0) := by
      ext <;> simp
    rw [h6, map_add, map_smul, smul_eq_mul]
    ring
  rwa [h5] at h4

/-- **The derivative of the zero-field curve** (audit I.59; App. I l.563-568): `ξ₀' = -1/4`, and
at every `y` at which `𝓕(ξ, y)` is differentiable as a function of two variables at
`(ξ₀(y), y)` ("wherever the partial derivatives and the chain rule are valid"),
`S'(y) = (∂_y - ¼ ∂_ξ) 𝓕(ξ, y)` at `ξ = ξ₀(y)`; the two partial derivatives and `S'(y)` exist
there. -/
theorem p2Q_zero_field_chain (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) / 4) (-1 / 4) y ∧
      (DifferentiableAt ℝ p2Q_Freal ((1 - y) / 4, y) →
        DifferentiableAt ℝ (fun x : ℝ ↦ p2Q_Freal ((1 - y) / 4, x)) y ∧
          DifferentiableAt ℝ (fun ξ : ℝ ↦ p2Q_Freal (ξ, y)) ((1 - y) / 4) ∧
          HasDerivAt p2Q_S (deriv (fun x : ℝ ↦ p2Q_Freal ((1 - y) / 4, x)) y -
            1 / 4 * deriv (fun ξ : ℝ ↦ p2Q_Freal (ξ, y)) ((1 - y) / 4)) y) := by
  refine ⟨by simpa using ((hasDerivAt_id y).const_sub 1).div_const 4, fun h ↦ ?_⟩
  exact p2Q_chain_rule p2Q_Freal y h

/-- **The same identity for the partial sums of `𝓕`**, where the chain rule needs no
hypothesis: for `𝓕_N(ξ, y) = Σ_{n=1}^N B_n(y) ξ^n/n` and `ξ₀ = (1-y)/4`, in `ℚ[y]`,
`d/dy 𝓕_N(ξ₀, y) = Σ_{n=1}^N B_n'(y) ξ₀^n/n - ¼ Σ_{n=1}^N B_n(y) ξ₀^{n-1}`. -/
theorem p2Q_zero_field_truncated (N : ℕ) :
    Polynomial.derivative (∑ n ∈ Finset.Icc 1 N, Polynomial.C (1 / (n : ℚ)) *
        (exAE_B n).map (Int.castRingHom ℚ) *
          (Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X)) ^ n) =
      ∑ n ∈ Finset.Icc 1 N, Polynomial.C (1 / (n : ℚ)) *
        Polynomial.derivative ((exAE_B n).map (Int.castRingHom ℚ)) *
          (Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X)) ^ n -
      Polynomial.C (1 / 4 : ℚ) * ∑ n ∈ Finset.Icc 1 N, (exAE_B n).map (Int.castRingHom ℚ) *
        (Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X)) ^ (n - 1) := by
  rw [Polynomial.derivative_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : (Polynomial.C (1 / (n : ℚ)) : ℚ[X]) * (n : ℚ[X]) = 1 := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, one_div, inv_mul_cancel₀ hn0,
      Polynomial.C_1]
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_pow, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.C_eq_natCast]
  linear_combination (-((exAE_B n).map (Int.castRingHom ℚ)) * Polynomial.C (1 / 4 : ℚ) *
    (Polynomial.C (1 / 4 : ℚ) * (1 - Polynomial.X)) ^ (n - 1)) * hC

end

end Ising3D
