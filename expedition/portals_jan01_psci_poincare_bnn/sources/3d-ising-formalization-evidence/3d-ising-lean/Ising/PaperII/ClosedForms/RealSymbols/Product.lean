import Ising.PaperII.ClosedForms.RealSymbols.Criterion

/-!
# Stage NoGoG, part 4: symbols that are products of real linear factors

The logarithm turns products into sums: for polynomials `P_j` in the couplings with
`P_j(0, z) = 1`, `log ∏_j P_j = Σ_j log P_j` (`noGoG_log_prod`). Hence for a symbol
`P = ∏_j (1 - t a_j)` the torus mean of `log P` is the sum of the torus means of the
`log(1 - t a_j)` (`noGoG_torusMean_log_prod`).

`noGoG_PosProdType F`: `F = c + s Σ_i w_i ⟨log ∏_{j < d} (1 - t a_{ij})⟩` with `s` real,
`w_i ≥ 0` and all `a_{ij}` self-adjoint. The number `d` of factors is the same for all `i`;
this is no restriction, since `1 - t · 0 = 1` (`noGoG_lin_zero`) and `0` is self-adjoint, so
shorter products can be padded. The class coincides with `noGoG_PosLinType`
(`noGoG_posProdType_iff`), so the isotropic series is not of this form either
(`noGoG_iso_not_posProdType`, `noGoG_isoSq_not_posProdType`).
-/

set_option autoImplicit false

namespace Ising3D

/-- The linear symbol of `a = 0` is the constant polynomial `1`. -/
theorem noGoG_lin_zero (m : ℕ) : noGoG_lin (0 : onsager_Angle m) = 1 := by
  simp [noGoG_lin]

/-- The logarithm of the constant polynomial `1` is `0`. -/
theorem noGoG_log_one (n m : ℕ) :
    onsager_log (1 : MvPolynomial (Fin n) (onsager_Angle m)) = 0 := by
  have h1 : MvPowerSeries.constantCoeff (1 : onsager_Ser n m) = 1 := map_one _
  have h0 : MvPowerSeries.constantCoeff ((1 : onsager_Ser n m) - 1) = 0 := by
    rw [sub_self, map_zero]
  have h := cubAA_log_mul h1 h1
  rw [mul_one, left_eq_add] at h
  rw [onsager_log, MvPolynomial.coe_one, noGoB_log_subst_eq h0, h]

/-- `log(P Q) = log P + log Q` for polynomials in the couplings, with Laurent-polynomial
coefficients in the angles, that take the value `1` at zero coupling. -/
theorem noGoG_log_mul {n m : ℕ} {P Q : MvPolynomial (Fin n) (onsager_Angle m)}
    (hP : MvPolynomial.constantCoeff P = 1) (hQ : MvPolynomial.constantCoeff Q = 1) :
    onsager_log (P * Q) = onsager_log P + onsager_log Q := by
  have hP1 : MvPowerSeries.constantCoeff (P : onsager_Ser n m) = 1 := by
    rw [onsager_lg_constantCoeff_coe, hP]
  have hQ1 : MvPowerSeries.constantCoeff (Q : onsager_Ser n m) = 1 := by
    rw [onsager_lg_constantCoeff_coe, hQ]
  have e₁ : MvPowerSeries.constantCoeff ((P : onsager_Ser n m) - 1) = 0 := by
    rw [map_sub, map_one, hP1, sub_self]
  have e₂ : MvPowerSeries.constantCoeff ((Q : onsager_Ser n m) - 1) = 0 := by
    rw [map_sub, map_one, hQ1, sub_self]
  have e₁₂ : MvPowerSeries.constantCoeff
      ((P : onsager_Ser n m) * (Q : onsager_Ser n m) - 1) = 0 := by
    rw [map_sub, map_one, map_mul, hP1, hQ1, mul_one, sub_self]
  rw [onsager_log, onsager_log, onsager_log, MvPolynomial.coe_mul, noGoB_log_subst_eq e₁₂,
    noGoB_log_subst_eq e₁, noGoB_log_subst_eq e₂]
  exact cubAA_log_mul hP1 hQ1

/-- `log ∏_j P_j = Σ_j log P_j` for finitely many polynomials with `P_j(0, z) = 1`. -/
theorem noGoG_log_prod {n m : ℕ} {ι : Type*} (S : Finset ι)
    (P : ι → MvPolynomial (Fin n) (onsager_Angle m))
    (hP : ∀ j ∈ S, MvPolynomial.constantCoeff (P j) = 1) :
    onsager_log (∏ j ∈ S, P j) = ∑ j ∈ S, onsager_log (P j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, noGoG_log_one]
  | insert j S hj ih =>
    have h1 : MvPolynomial.constantCoeff (∏ i ∈ S, P i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      noGoG_log_mul (hP j (Finset.mem_insert_self j S)) h1,
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)]

/-- **The torus mean of the logarithm of a product of linear symbols** is the sum of the torus
means of the logarithms of the factors: `⟨log ∏_j (1 - t a_j)⟩ = Σ_j ⟨log(1 - t a_j)⟩`. No
hypothesis on the `a_j`. -/
theorem noGoG_torusMean_log_prod {m d : ℕ} (a : Fin d → onsager_Angle m) :
    onsager_torusMean (onsager_log (∏ j, noGoG_lin (a j))) =
      ∑ j, onsager_torusMean (onsager_log (noGoG_lin (a j))) := by
  rw [noGoG_log_prod _ _ fun j _ ↦ noGoG_constantCoeff_lin (a j),
    ← onsager_lg_torusMeanL_apply, map_sum]
  rfl

/-- **Products of real linear factors, weights of one sign.**
`F = c + s Σ_i w_i ⟨log ∏_{j < d} (1 - t a_{ij})⟩` with a real factor `s`, weights `w_i ≥ 0`
and self-adjoint Laurent polynomials `a_{ij}` in some number `m` of angles: every symbol is a
polynomial in `t` of degree at most `d` that splits into real linear factors on the torus.
Factors with `a_{ij} = 0` are equal to `1`, so products of different lengths are covered. -/
def noGoG_PosProdType (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k d : ℕ) (c : ℂ) (s : ℝ) (w : Fin k → ℝ) (a : Fin k → Fin d → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i j, noGoG_SelfAdjoint (a i j)) ∧
      F = MvPowerSeries.C c +
        ∑ i, ((s * w i : ℝ) : ℂ) •
          onsager_torusMean (onsager_log (∏ j, noGoG_lin (a i j)))

/-- A formula with products of real linear factors is a formula with real linear symbols: the
`k` products of `d` factors are replaced by the `k d` factors, each with the weight of its
product. -/
theorem noGoG_posProdType_posLinType {F : MvPowerSeries (Fin 1) ℂ}
    (hF : noGoG_PosProdType F) : noGoG_PosLinType F := by
  obtain ⟨m, k, d, c, s, w, a, hw, ha, rfl⟩ := hF
  refine ⟨m, k * d, c, s, fun q ↦ w (finProdFinEquiv.symm q).1,
    fun q ↦ a (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2,
    fun q ↦ hw _, fun q ↦ ha _ _, ?_⟩
  congr 1
  simp only [noGoG_torusMean_log_prod, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
  rw [Equiv.symm_apply_apply]

/-- A formula with real linear symbols is a formula with products of one factor. -/
theorem noGoG_posLinType_posProdType {F : MvPowerSeries (Fin 1) ℂ}
    (hF : noGoG_PosLinType F) : noGoG_PosProdType F := by
  obtain ⟨m, k, c, s, w, a, hw, ha, rfl⟩ := hF
  refine ⟨m, k, 1, c, s, w, fun i _ ↦ a i, hw, fun i _ ↦ ha i, ?_⟩
  simp only [Finset.univ_unique, Finset.prod_singleton]

/-- **The two classes coincide.** -/
theorem noGoG_posProdType_iff (F : MvPowerSeries (Fin 1) ℂ) :
    noGoG_PosProdType F ↔ noGoG_PosLinType F :=
  ⟨noGoG_posProdType_posLinType, noGoG_posLinType_posProdType⟩

/-- **The isotropic series has no formula with products of real linear factors and weights of
one sign**, in the variable `t = tanh² K`. -/
theorem noGoG_iso_not_posProdType : ¬ noGoG_PosProdType (noGoC_toFin isotropicSeries) :=
  fun h ↦ noGoG_iso_not_posLinType (noGoG_posProdType_posLinType h)

/-- The same in the variable `z = tanh K`, for the series `p(z²)`. -/
theorem noGoG_isoSq_not_posProdType :
    ¬ noGoG_PosProdType (onsager_sq (noGoC_toFin isotropicSeries)) :=
  fun h ↦ noGoG_isoSq_not_posLinType (noGoG_posProdType_posLinType h)

end Ising3D
