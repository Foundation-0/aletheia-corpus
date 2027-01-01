import Ising.PaperII.Cubic.FiniteGraphs.Definitions

/-!
# Formal exponential, logarithm and partial derivatives over a `ℚ`-algebra (stage AA)

Section 1 of `manuscript/cubic_ising_ams.tex`, tex 72-101. Over a commutative `ℚ`-algebra `R`,
for multivariate series with constant term `0` (`U ∈ 𝔪`):

* `cubAA_coeff_subst_eq_sum`: every coefficient of a substitution `g(U)` is a finite sum, and
  the explicit forms `cubAA_coeff_exp_subst`, `cubAA_coeff_log_subst` of
  `exp U = Σ U^k / k!` and `log (1 + U) = Σ_{k ≥ 1} (-1)^{k+1} U^k / k`;
* the identities `exp (U + V) = exp U exp V`, `log (P Q) = log P + log Q`,
  `log (exp u) = u` and `exp (log (1 + u)) = 1 + u` (`cubAA_exp_add`, `cubAA_log_mul`,
  `cubAA_log_exp`, `cubAA_exp_log`), generalising the `ℚ`-coefficient versions of
  `LogSubstMul.lean`;
* the formal partial derivative (Mathlib's `MvPowerSeries.pderiv`) on monomials
  (`cubAA_pderiv_monomial`), the chain rule `cubAA_pderiv_subst` and the logarithmic derivative
  `∂_i log P = P⁻¹ ∂_i P` (`cubAA_pderiv_log`);
* basic properties of the order `ord_{x_i}` (`cubAA_ordVar`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

variable {σ R : Type*} [CommRing R]

/-- For `U ∈ 𝔪` the power `U^k` has no monomial of total degree `|m| < k`: `[x^m] U^k = 0`. -/
theorem cubAA_fm_coeff_pow_eq_zero {U : MvPowerSeries σ R}
    (hU : MvPowerSeries.constantCoeff U = 0) {m : σ →₀ ℕ} {k : ℕ} (hk : m.degree < k) :
    MvPowerSeries.coeff m (U ^ k) = 0 :=
  MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 hk).trans_le
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k hU))

/-- Every coefficient of the substitution of `U ∈ 𝔪` into a one-variable series `g` is a finite
sum: `[x^m] g(U) = Σ_{k < N} [X^k] g · [x^m] U^k` as soon as `N > |m|`. -/
theorem cubAA_coeff_subst_eq_sum (g : PowerSeries R) {U : MvPowerSeries σ R}
    (hU : MvPowerSeries.constantCoeff U = 0) (m : σ →₀ ℕ) {N : ℕ} (hN : m.degree < N) :
    MvPowerSeries.coeff m (g.subst U) =
      ∑ k ∈ Finset.range N, coeff k g • MvPowerSeries.coeff m (U ^ k) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hU) g m]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hk (by rw [cubAA_fm_coeff_pow_eq_zero hU (by omega), smul_zero])

variable [Algebra ℚ R]

/-- The exponential `exp U = Σ_{k ≥ 0} U^k / k!` of `U ∈ 𝔪`, coefficientwise: only `k ≤ |m|`
contributes to `[x^m]` (tex 74-77). -/
theorem cubAA_coeff_exp_subst {U : MvPowerSeries σ R} (hU : MvPowerSeries.constantCoeff U = 0)
    (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m ((exp R).subst U) =
      ∑ k ∈ Finset.range (m.degree + 1),
        algebraMap ℚ R (1 / (k.factorial : ℚ)) * MvPowerSeries.coeff m (U ^ k) := by
  rw [cubAA_coeff_subst_eq_sum (exp R) hU m (Nat.lt_succ_self _)]
  simp only [coeff_exp, smul_eq_mul]

/-- The logarithm `log (1 + U) = Σ_{k ≥ 1} (-1)^{k+1} U^k / k` of `1 + U`, `U ∈ 𝔪`,
coefficientwise: only `1 ≤ k ≤ |m|` contributes to `[x^m]` (tex 74-78). -/
theorem cubAA_coeff_log_subst {U : MvPowerSeries σ R} (hU : MvPowerSeries.constantCoeff U = 0)
    (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m ((log R).subst U) =
      ∑ k ∈ Finset.Icc 1 m.degree,
        algebraMap ℚ R ((-1 : ℚ) ^ (k + 1) / k) * MvPowerSeries.coeff m (U ^ k) := by
  rw [cubAA_coeff_subst_eq_sum (log R) hU m (lt_add_one _), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (a := 0) (b := m.degree + 1) (by omega), zero_add,
    Finset.Ico_add_one_right_eq_Icc]
  simp only [coeff_log, smul_eq_mul, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
  simp only [hk0, ↓reduceIte]

/-- The exponential series over a `ℚ`-algebra is exponential: `exp (X₀ + X₁) = exp X₀ exp X₁`,
equivalently `binom(p + q, p) / (p + q)! = 1 / (p! q!)` on coefficients. -/
theorem cubAA_fm_isExponential_exp : IsExponential (exp R) := by
  rw [isExponential_iff]
  refine ⟨fun p q ↦ ?_, constantCoeff_exp⟩
  have h : ((p + q).choose p : ℚ) * p.factorial * q.factorial = (p + q).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
  have hne : ((p + q).choose p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  simp only [coeff_exp]
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
  congr 1
  rw [← h]
  field_simp

/-- `exp (U + V) = exp U · exp V` for `U, V ∈ 𝔪` over a `ℚ`-algebra (tex 92-93). -/
theorem cubAA_exp_add {U V : MvPowerSeries σ R} (hU : MvPowerSeries.constantCoeff U = 0)
    (hV : MvPowerSeries.constantCoeff V = 0) :
    (exp R).subst (U + V) = (exp R).subst U * (exp R).subst V := by
  have hab : MvPowerSeries.HasSubst ![U, V] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.mpr ⟨hU, hV⟩)
  have h := congrArg (MvPowerSeries.subst ![U, V])
    (cubAA_fm_isExponential_exp (R := R)).subst_add_eq_mul
  rw [MvPowerSeries.subst_mul hab] at h
  simp only [PowerSeries.subst] at h
  rw [MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (by simp)).const hab,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X 0).const hab,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X 1).const hab] at h
  simpa [PowerSeries.subst, MvPowerSeries.subst_add hab, MvPowerSeries.subst_X hab] using h

/-- `exp (log (1 + u)) = 1 + u` for `u ∈ 𝔪` over a `ℚ`-algebra (tex 93-96). -/
theorem cubAA_exp_log {u : MvPowerSeries σ R} (hu : MvPowerSeries.constantCoeff u = 0) :
    (exp R).subst ((log R).subst u) = 1 + u := by
  have h1 : HasSubst u := HasSubst.of_constantCoeff_zero hu
  rw [← subst_comp_subst_apply HasSubst.log h1, subst_exp_log, ← coe_substAlgHom h1, map_add,
    map_one, coe_substAlgHom, subst_X h1]

/-- `log (exp u) = u` for `u ∈ 𝔪` over a `ℚ`-algebra (tex 93-96); with the convention
`log P = log (1 + (P - 1))`. -/
theorem cubAA_log_exp {u : MvPowerSeries σ R} (hu : MvPowerSeries.constantCoeff u = 0) :
    (log R).subst ((exp R).subst u - 1) = u := by
  have h1 : HasSubst u := HasSubst.of_constantCoeff_zero hu
  have h2 : (exp R).subst u - 1 = (exp R - 1).subst u := by
    rw [← coe_substAlgHom h1, map_sub, map_one]
  rw [h2, ← subst_comp_subst_apply HasSubst.exp_sub_one h1, subst_log_exp_sub_one, subst_X h1]

/-- `log (P Q) = log P + log Q` for two series with constant term `1` over a `ℚ`-algebra
(tex 83-91); `log P` stands for `log (1 + (P - 1))`. -/
theorem cubAA_log_mul {P Q : MvPowerSeries σ R} (hP : MvPowerSeries.constantCoeff P = 1)
    (hQ : MvPowerSeries.constantCoeff Q = 1) :
    (log R).subst (P * Q - 1) = (log R).subst (P - 1) + (log R).subst (Q - 1) := by
  have hP1 : MvPowerSeries.constantCoeff (P - 1) = 0 := by simp [hP]
  have hQ1 : MvPowerSeries.constantCoeff (Q - 1) = 0 := by simp [hQ]
  have ha : MvPowerSeries.constantCoeff ((log R).subst (P - 1)) = 0 :=
    constantCoeff_subst_eq_zero hP1 _ constantCoeff_log
  have hb : MvPowerSeries.constantCoeff ((log R).subst (Q - 1)) = 0 :=
    constantCoeff_subst_eq_zero hQ1 _ constantCoeff_log
  have eP : (exp R).subst ((log R).subst (P - 1)) = P := by
    rw [cubAA_exp_log hP1, add_sub_cancel]
  have eQ : (exp R).subst ((log R).subst (Q - 1)) = Q := by
    rw [cubAA_exp_log hQ1, add_sub_cancel]
  conv_lhs => rw [← eP, ← eQ, ← cubAA_exp_add ha hb]
  exact cubAA_log_exp (by simp [ha, hb])

omit [Algebra ℚ R] in
/-- The formal partial derivative on monomials: `∂_{x_i} x^α = α_i x^{α - e_i}`, which is zero
when `α_i = 0` (tex 79-81). -/
theorem cubAA_pderiv_monomial (i : σ) (α : σ →₀ ℕ) :
    MvPowerSeries.pderiv i (MvPowerSeries.monomial α (1 : R)) =
      (α i : R) • MvPowerSeries.monomial (α - Finsupp.single i 1) (1 : R) := by
  classical
  ext n
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial]
  by_cases hα : α i = 0
  · have hne : n + Finsupp.single i 1 ≠ α := by
      intro h
      have := congrArg (fun d : σ →₀ ℕ ↦ d i) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hα] at this
      omega
    simp [hne, hα]
  · have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.2 (by omega)
    by_cases hn : n = α - Finsupp.single i 1
    · have hn' : n + Finsupp.single i 1 = α := by rw [hn, tsub_add_cancel_of_le hle]
      have hi : n i + 1 = α i := by
        rw [← hn', Finsupp.add_apply, Finsupp.single_eq_same]
      simp only [hn', ↓reduceIte, one_mul]
      subst hn
      simp only [↓reduceIte, mul_one]
      rw [← hi, Nat.cast_add, Nat.cast_one]
    · have hn' : n + Finsupp.single i 1 ≠ α := fun h ↦ hn (by rw [← h, add_tsub_cancel_right])
      simp [hn, hn']

omit [Algebra ℚ R] in
/-- The chain rule for a polynomial `p` substituted at `f ∈ 𝔪`: `∂_i p(f) = p'(f) · ∂_i f`. -/
theorem cubAA_fm_pderiv_subst_coe (p : Polynomial R) {f : MvPowerSeries σ R}
    (hf : MvPowerSeries.constantCoeff f = 0) (i : σ) :
    MvPowerSeries.pderiv i ((p : PowerSeries R).subst f) =
      (d⁄dX (p : PowerSeries R)).subst f * MvPowerSeries.pderiv i f := by
  have ha : HasSubst f := HasSubst.of_constantCoeff_zero hf
  rw [subst_coe ha, derivative_coe, subst_coe ha, Derivation.comp_aeval_eq, smul_eq_mul]

omit [Algebra ℚ R] in
/-- The chain rule for the substitution of `f ∈ 𝔪` into a one-variable series `g`:
`∂_i g(f) = g'(f) · ∂_i f`. -/
theorem cubAA_pderiv_subst (g : PowerSeries R) {f : MvPowerSeries σ R}
    (hf : MvPowerSeries.constantCoeff f = 0) (i : σ) :
    MvPowerSeries.pderiv i (g.subst f) = (d⁄dX g).subst f * MvPowerSeries.pderiv i f := by
  classical
  ext m
  have hdeg : (m + Finsupp.single i 1).degree < m.degree + 2 := by
    rw [map_add, Finsupp.degree_single]; omega
  have h1 : MvPowerSeries.coeff m (MvPowerSeries.pderiv i (g.subst f)) =
      MvPowerSeries.coeff m (MvPowerSeries.pderiv i
        (((trunc (m.degree + 2) g : Polynomial R) : PowerSeries R).subst f)) := by
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      cubAA_coeff_subst_eq_sum g hf _ hdeg, cubAA_coeff_subst_eq_sum _ hf _ hdeg]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coeff_coe_trunc_of_lt (Finset.mem_range.1 hk)]
  rw [h1, cubAA_fm_pderiv_subst_coe _ hf, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  congr 1
  have hab' : ab.1.degree < m.degree + 1 := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hab, map_add]; omega
  rw [cubAA_coeff_subst_eq_sum _ hf _ hab', cubAA_coeff_subst_eq_sum _ hf _ hab']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k + 1 < m.degree + 2 := by have := Finset.mem_range.1 hk; omega
  rw [coeff_derivative, coeff_derivative, coeff_coe_trunc_of_lt hk']

/-- The logarithmic derivative: `∂_i log P = P⁻¹ ∂_i P` for every series `P` with constant term
`1` over a `ℚ`-algebra (tex 81-83); `P⁻¹` is the inverse of the unit `P`. -/
theorem cubAA_pderiv_log {P : MvPowerSeries σ R} (hP : MvPowerSeries.constantCoeff P = 1)
    (i : σ) :
    MvPowerSeries.pderiv i ((log R).subst (P - 1)) =
      MvPowerSeries.invOfUnit P 1 * MvPowerSeries.pderiv i P := by
  have hP1 : MvPowerSeries.constantCoeff (P - 1) = 0 := by simp [hP]
  have h1 : HasSubst (P - 1) := HasSubst.of_constantCoeff_zero hP1
  have hinv : (d⁄dX (log R)).subst (P - 1) * P = 1 := by
    have h := congrArg (subst (P - 1)) (derivative_log_mul_one_add_X (A := R))
    rwa [← coe_substAlgHom h1, map_mul, map_add, map_one, coe_substAlgHom, subst_X h1,
      add_sub_cancel] at h
  have hPu : MvPowerSeries.constantCoeff P = ((1 : Rˣ) : R) := by rw [hP, Units.val_one]
  have hD : (d⁄dX (log R)).subst (P - 1) = MvPowerSeries.invOfUnit P 1 := by
    have h2 := MvPowerSeries.invOfUnit_mul P 1 hPu
    calc (d⁄dX (log R)).subst (P - 1)
        = MvPowerSeries.invOfUnit P 1 * P * (d⁄dX (log R)).subst (P - 1) := by
          rw [h2, one_mul]
      _ = MvPowerSeries.invOfUnit P 1 * ((d⁄dX (log R)).subst (P - 1) * P) := by ring
      _ = MvPowerSeries.invOfUnit P 1 := by rw [hinv, mul_one]
  rw [cubAA_pderiv_subst _ hP1, hD, map_sub, MvPowerSeries.pderiv_one, sub_zero]

omit [Algebra ℚ R] in
/-- `ord_{x_i} 0 = ∞`. -/
theorem cubAA_ordVar_zero (i : σ) : cubAA_ordVar i (0 : MvPowerSeries σ R) = ⊤ := by
  simp [cubAA_ordVar]

omit [Algebra ℚ R] in
/-- `ord_{x_i} f = ∞` only for `f = 0`. -/
theorem cubAA_ordVar_eq_top_iff (i : σ) (f : MvPowerSeries σ R) :
    cubAA_ordVar i f = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cubAA_ordVar_zero i⟩
  by_contra hf
  obtain ⟨m, hm⟩ : ∃ m, MvPowerSeries.coeff m f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (MvPowerSeries.ext fun m ↦ by rw [hc m, map_zero])
  have : cubAA_ordVar i f ≤ m i := sInf_le ⟨m, hm, rfl⟩
  rw [h, top_le_iff] at this
  exact ENat.natCast_ne_top _ this

omit [Algebra ℚ R] in
/-- A monomial `x^m` with nonzero coefficient has `x_i`-exponent at least `ord_{x_i} f`. -/
theorem cubAA_ordVar_le (i : σ) {f : MvPowerSeries σ R} {m : σ →₀ ℕ}
    (hm : MvPowerSeries.coeff m f ≠ 0) : cubAA_ordVar i f ≤ m i := by
  exact sInf_le ⟨m, hm, rfl⟩

omit [Algebra ℚ R] in
/-- For a nonzero series the order `ord_{x_i}` is attained: some monomial with nonzero
coefficient has `x_i`-exponent exactly `ord_{x_i} f`. -/
theorem cubAA_exists_coeff_ordVar (i : σ) {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    ∃ m : σ →₀ ℕ, MvPowerSeries.coeff m f ≠ 0 ∧ (m i : ℕ∞) = cubAA_ordVar i f := by
  obtain ⟨m, hm⟩ : ∃ m, MvPowerSeries.coeff m f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (MvPowerSeries.ext fun m ↦ by rw [hc m, map_zero])
  have hne : ((fun m : σ →₀ ℕ ↦ (m i : ℕ∞)) '' {m | MvPowerSeries.coeff m f ≠ 0}).Nonempty :=
    ⟨_, m, hm, rfl⟩
  obtain ⟨m', hm', heq⟩ := csInf_mem hne
  exact ⟨m', hm', heq⟩

end

end Ising3D
