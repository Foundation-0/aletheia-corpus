import Ising.Shared.Strips.Bonds.InversionEigen
import Ising.Shared.Analysis.PowerSeries.LogSubstMul
import Ising.Shared.Strips.Slices.SliceGraded

/-!
# The inversion relation for `log λ` of a per-bond strip, coefficient by coefficient

Taking logarithms in `λ · σ(λ) = ∏_b (1 - w_b²)` (`bondLam_mul_bondInvHom_bondLam`) gives
`log λ + σ(log λ) = Σ_{b ∈ 𝔅} log (1 - w_b²)`. The right-hand side only has the monomials
`w_b^{2m}`, with coefficient `-1/m`. Hence, for an exponent `μ` of even degree,
`([w^μ] log λ)(1/q) = -[w^μ] log λ + Σ_b [w^μ] log (1 - w_b²)`, and for the graded sums of
`SliceGraded.lean`

`(bondDirSum Ω (2m) K)(1/q) = -bondDirSum Ω (2m) K - #{b ∈ bonds Ω | dirDeg (w_b^{2m}) = K} / m`
(`inversionRat_bondDirSum`).
-/

open Finset

namespace Ising3D

/-! ### The formal logarithm over a `ℚ`-algebra -/

/-- `log (f g) = log f + log g` for multivariate power series with constant coefficient `1`
over a commutative `ℚ`-algebra (the version of `log_subst_mul` with coefficients in `K`): the
identity `log ((1 + X₀)(1 + X₁)) = log (1 + X₀) + log (1 + X₁)` over `ℚ`, specialised at
`X₀ = f - 1`, `X₁ = g - 1`. -/
theorem inversion_log_subst_mul {σ K : Type*} [CommRing K] [Algebra ℚ K]
    (f g : MvPowerSeries σ K) (hf : MvPowerSeries.constantCoeff f = 1)
    (hg : MvPowerSeries.constantCoeff g = 1) :
    (PowerSeries.log ℚ).subst (f * g - 1) =
      (PowerSeries.log ℚ).subst (f - 1) + (PowerSeries.log ℚ).subst (g - 1) := by
  have huniv := log_subst_mul (1 + MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
    (1 + MvPowerSeries.X 1) (by simp) (by simp)
  have hab : MvPowerSeries.HasSubst ![f - 1, g - 1] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (Fin.forall_fin_two.mpr ⟨by simp [hf], by simp [hg]⟩)
  have h := congrArg (MvPowerSeries.subst ![f - 1, g - 1]) huniv
  rw [MvPowerSeries.subst_add hab, add_sub_cancel_left, add_sub_cancel_left] at h
  simp only [PowerSeries.subst] at h
  rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hab] at h
  have e0 : MvPowerSeries.subst ![f - 1, g - 1] (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) =
      f - 1 := by
    rw [MvPowerSeries.subst_X hab]
    rfl
  have e1 : MvPowerSeries.subst ![f - 1, g - 1] (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) =
      g - 1 := by
    rw [MvPowerSeries.subst_X hab]
    rfl
  have e2 : MvPowerSeries.subst ![f - 1, g - 1]
      ((1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) - 1 : MvPowerSeries (Fin 2) ℚ) =
      f * g - 1 := by
    rw [← MvPowerSeries.coe_substAlgHom hab, map_sub, map_mul, map_add, map_add, map_one,
      MvPowerSeries.coe_substAlgHom, e0, e1]
    ring
  simpa [PowerSeries.subst, e0, e1, e2] using h

/-- `log` turns finite products of power series with constant coefficient `1` over a
commutative `ℚ`-algebra into sums. -/
theorem inversion_log_subst_prod {σ ι K : Type*} [CommRing K] [Algebra ℚ K] (s : Finset ι)
    (f : ι → MvPowerSeries σ K) (hf : ∀ i ∈ s, MvPowerSeries.constantCoeff (f i) = 1) :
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
      inversion_log_subst_mul _ _ (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### The series `log (1 - w_b²)` -/

/-- The series `log (1 - w_b²) = -Σ_{m ≥ 1} w_b^{2m} / m`. -/
noncomputable def bondInvLog (b : Bond) : BondSeries :=
  (PowerSeries.log ℚ).subst (-(MvPowerSeries.X b : BondSeries) ^ 2)

/-- The powers of `-w_b²` are monomials. -/
theorem neg_X_sq_pow_eq_monomial (b : Bond) (d : ℕ) :
    (-(MvPowerSeries.X b : BondSeries) ^ 2) ^ d =
      MvPowerSeries.monomial (Finsupp.single b (2 * d)) ((-1 : RatFunc ℚ) ^ d) := by
  classical
  rw [neg_pow, ← pow_mul, MvPowerSeries.X_pow_eq,
    show (-1 : BondSeries) ^ d = MvPowerSeries.C ((-1 : RatFunc ℚ) ^ d) by simp]
  ext ν
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  split_ifs <;> simp

/-- The coefficient of `w_b^{2m}` in `log (1 - w_b²)` is `-1/m` (also for `m = 0`, with the
convention `1/0 = 0`). -/
theorem coeff_bondInvLog_single (b : Bond) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single b (2 * m)) (bondInvLog b) =
      -(1 / (m : RatFunc ℚ)) := by
  classical
  have ha : PowerSeries.HasSubst (-(MvPowerSeries.X b : BondSeries) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [bondInvLog, PowerSeries.coeff_subst ha, finsum_eq_single _ m]
  · rw [neg_X_sq_pow_eq_monomial, MvPowerSeries.coeff_monomial_same, PowerSeries.coeff_log]
    by_cases hm : m = 0
    · simp [hm]
    · have hm' : (m : RatFunc ℚ) ≠ 0 := by exact_mod_cast hm
      simp only [hm, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.smul_def]
      push_cast
      field_simp
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]
      simp
  · intro d hd
    have hne : Finsupp.single b (2 * m) ≠ Finsupp.single b (2 * d) := fun h ↦
      hd (by have := Finsupp.single_injective b h; omega)
    rw [neg_X_sq_pow_eq_monomial, MvPowerSeries.coeff_monomial]
    simp only [hne, ↓reduceIte]
    exact smul_zero _

/-- `log (1 - w_b²)` has no other monomials than the `w_b^{2m}`. -/
theorem coeff_bondInvLog_of_ne (b : Bond) {μ : Bond →₀ ℕ}
    (h : ∀ m : ℕ, μ ≠ Finsupp.single b (2 * m)) :
    MvPowerSeries.coeff μ (bondInvLog b) = 0 := by
  classical
  have ha : PowerSeries.HasSubst (-(MvPowerSeries.X b : BondSeries) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [bondInvLog, PowerSeries.coeff_subst ha]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rw [neg_X_sq_pow_eq_monomial, MvPowerSeries.coeff_monomial]
  simp only [h d, ↓reduceIte]
  exact smul_zero _

/-- `dirDeg` of the exponent of `w_b^n`: `n` if `b` has direction `2`, and `0` otherwise. -/
theorem dirDeg_single (b : Bond) (n : ℕ) :
    dirDeg (Finsupp.single b n) = if b.2 = 2 then n else 0 := by
  rw [dirDeg, Finsupp.sum_single_index]
  split_ifs <;> rfl

/-- The sum of the coefficients of `log (1 - w_b²)` over the exponents of degree `2m` supported
in `𝔅 ∋ b` with `dirDeg μ = K`: only `w_b^{2m}` contributes. -/
theorem sum_filter_coeff_bondInvLog {𝔅 : Finset Bond} {b : Bond} (hb : b ∈ 𝔅) (m K : ℕ) :
    ∑ μ ∈ (𝔅.finsuppAntidiag (2 * m)).filter (fun μ ↦ dirDeg μ = K),
        MvPowerSeries.coeff μ (bondInvLog b) =
      if (if b.2 = 2 then 2 * m else 0) = K then -(1 / (m : RatFunc ℚ)) else 0 := by
  classical
  have hzero : ∀ μ ∈ (𝔅.finsuppAntidiag (2 * m)).filter (fun μ ↦ dirDeg μ = K),
      μ ≠ Finsupp.single b (2 * m) → MvPowerSeries.coeff μ (bondInvLog b) = 0 := by
    intro μ hμ hne
    refine coeff_bondInvLog_of_ne b fun d hd ↦ hne ?_
    have hdeg := degree_eq_of_mem_finsuppAntidiag (Finset.mem_filter.mp hμ).1
    rw [hd, Finsupp.degree_single] at hdeg
    rw [hd, hdeg]
  by_cases hK : (if b.2 = 2 then 2 * m else 0) = K
  · have hmem : Finsupp.single b (2 * m) ∈
        (𝔅.finsuppAntidiag (2 * m)).filter (fun μ ↦ dirDeg μ = K) := by
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, dirDeg_single]
      refine ⟨⟨?_, ?_⟩, hK⟩
      · rw [Finset.sum_eq_single_of_mem b hb fun c _ hc ↦ Finsupp.single_eq_of_ne hc,
          Finsupp.single_eq_same]
      · exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hb)
    rw [Finset.sum_eq_single_of_mem _ hmem hzero, coeff_bondInvLog_single,
      ite_eq_left_of_eq_true _ _ (eq_true hK)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hK)]
    refine Finset.sum_eq_zero fun μ hμ ↦ hzero μ hμ ?_
    rintro rfl
    rw [Finset.mem_filter, dirDeg_single] at hμ
    exact hK hμ.2

/-! ### The inversion relation for `log λ` -/

/-- **The inversion relation for `log λ`.** For a set `𝔅` of bonds of the cross-section `Ω`,
`log λ + σ(log λ) = Σ_{b ∈ 𝔅} log (1 - w_b²)`. -/
theorem bondLogLam_add_bondInvHom_bondLogLam (Ω : Finset Site) {𝔅 : Finset Bond}
    (h𝔅 : 𝔅 ⊆ bonds Ω) :
    bondLogLam Ω 𝔅 + bondInvHom (bondLogLam Ω 𝔅) = ∑ b ∈ 𝔅, bondInvLog b := by
  have h0 : MvPowerSeries.constantCoeff (bondLam Ω 𝔅 - 1) = 0 := by
    rw [map_sub, constantCoeff_bondLam, map_one, sub_self]
  rw [bondLogLam, bondInvHom_log_subst h0, map_sub, map_one,
    ← inversion_log_subst_mul _ _ (constantCoeff_bondLam Ω 𝔅)
      (constantCoeff_bondInvHom_bondLam Ω 𝔅),
    bondLam_mul_bondInvHom_bondLam Ω h𝔅, inversion_log_subst_prod _ _ (fun b _ ↦ by simp)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bondInvLog, sub_sub_cancel_left]

/-- The inversion relation for the coefficients of `log λ` at the exponents of even degree:
`([w^μ] log λ)(1/q) = -[w^μ] log λ + Σ_{b ∈ 𝔅} [w^μ] log (1 - w_b²)`. -/
theorem inversionRat_coeff_bondLogLam (Ω : Finset Site) {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    {μ : Bond →₀ ℕ} (hμ : Even μ.degree) :
    inversionRat (MvPowerSeries.coeff μ (bondLogLam Ω 𝔅)) =
      -MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) +
        ∑ b ∈ 𝔅, MvPowerSeries.coeff μ (bondInvLog b) := by
  have h := congrArg (MvPowerSeries.coeff μ) (bondLogLam_add_bondInvHom_bondLogLam Ω h𝔅)
  rw [map_add, coeff_bondInvHom, hμ.neg_one_pow, one_mul, map_sum] at h
  linear_combination h

/-- **The inversion relation for the graded sums.** For every cross-section `Ω`,
`(bondDirSum Ω (2m) K)(1/q) = -bondDirSum Ω (2m) K - c / m`, where `c` is the number of bonds
`b` of `Ω` with `dirDeg (w_b^{2m}) = K`. -/
theorem inversionRat_bondDirSum (Ω : Finset Site) (m K : ℕ) :
    inversionRat (bondDirSum Ω (2 * m) K) =
      -bondDirSum Ω (2 * m) K -
        (((bonds Ω).filter fun b ↦ (if b.2 = 2 then 2 * m else 0) = K).card : RatFunc ℚ) /
          m := by
  have hdeg : ∀ μ ∈ ((bonds Ω).finsuppAntidiag (2 * m)).filter (fun μ ↦ dirDeg μ = K),
      inversionRat (MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω))) =
        -MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω)) +
          ∑ b ∈ bonds Ω, MvPowerSeries.coeff μ (bondInvLog b) := fun μ hμ ↦
    inversionRat_coeff_bondLogLam Ω (Finset.Subset.refl _)
      ⟨m, by rw [degree_eq_of_mem_finsuppAntidiag (Finset.mem_filter.mp hμ).1, two_mul]⟩
  rw [bondDirSum, map_sum, Finset.sum_congr rfl hdeg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_comm,
    Finset.sum_congr rfl fun b hb ↦ sum_filter_coeff_bondInvLog hb m K, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

end Ising3D
