import Ising.Shared.Strips.Bonds.BondEigen

/-!
# The inversion automorphism `q ↦ 1/q`, `w ↦ -w` of the per-bond series

* `inversionRat` is the ring endomorphism `R(q) ↦ R(1/q)` of `ℚ(q)`; it is `reciprocal` as a
  ring homomorphism.
* `bondInvHom` is the ring endomorphism `σ` of `BondSeries = ℚ(q)⟦w⟧` that applies `q ↦ 1/q`
  to the coefficients and changes the sign of every bond variable:
  `[w^μ] σ f = (-1)^{|μ|} ([w^μ] f)(1/q)`.
* `bondInvHom_log_subst`: `σ` commutes with the formal logarithm.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### The substitution `q ↦ 1/q` on rational functions -/

/-- The ring endomorphism `R(q) ↦ R(1/q)` of `ℚ(q)`. -/
noncomputable def inversionRat : RatFunc ℚ →+* RatFunc ℚ :=
  exists_ringHom_reciprocal.choose

/-- `inversionRat` is `reciprocal`. -/
theorem inversionRat_apply (R : RatFunc ℚ) : inversionRat R = reciprocal R :=
  (exists_ringHom_reciprocal.choose_spec.1 R).symm

/-- `inversionRat q * q = 1`. -/
theorem inversionRat_X_mul_X : inversionRat RatFunc.X * RatFunc.X = 1 :=
  exists_ringHom_reciprocal.choose_spec.2

/-- `inversionRat` sends `q` to `1/q`. -/
theorem inversionRat_X : inversionRat RatFunc.X = (RatFunc.X : RatFunc ℚ)⁻¹ :=
  eq_inv_of_mul_eq_one_left inversionRat_X_mul_X

/-! ### The automorphism of the per-bond series -/

/-- The inversion `σ` of the per-bond series: `q ↦ 1/q` on the coefficients and `w_b ↦ -w_b`
for every bond `b`. -/
noncomputable def bondInvHom : BondSeries →+* BondSeries :=
  (MvPowerSeries.rescale fun _ : Bond ↦ (-1 : RatFunc ℚ)).comp (MvPowerSeries.map inversionRat)

/-- The coefficients of `σ f`: `[w^μ] σ f = (-1)^{|μ|} ([w^μ] f)(1/q)`. -/
theorem coeff_bondInvHom (f : BondSeries) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondInvHom f) =
      (-1) ^ μ.degree * inversionRat (MvPowerSeries.coeff μ f) := by
  rw [bondInvHom, RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map,
    Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- The constant coefficient of `σ f`. -/
theorem constantCoeff_bondInvHom (f : BondSeries) :
    MvPowerSeries.constantCoeff (bondInvHom f) =
      inversionRat (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bondInvHom]
  simp

/-- `σ` on constants. -/
theorem bondInvHom_C (c : RatFunc ℚ) :
    bondInvHom (MvPowerSeries.C c) = MvPowerSeries.C (inversionRat c) := by
  classical
  ext μ
  rw [coeff_bondInvHom, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
  by_cases h : μ = 0
  · simp [h]
  · simp [h]

/-- `σ` changes the sign of a bond variable. -/
theorem bondInvHom_X (b : Bond) :
    bondInvHom (MvPowerSeries.X b) = -MvPowerSeries.X b := by
  classical
  ext μ
  rw [coeff_bondInvHom, map_neg, MvPowerSeries.coeff_X]
  by_cases h : μ = Finsupp.single b 1
  · simp [h]
  · simp [h]

/-- `σ` on a multilinear monomial: `σ (∏_{b ∈ B} w_b) = (-1)^{|B|} ∏_{b ∈ B} w_b`. -/
theorem bondInvHom_bondMonomial (B : Finset Bond) :
    bondInvHom (bondMonomial B) = (-1) ^ B.card * bondMonomial B := by
  rw [bondMonomial, map_prod]
  simp only [bondInvHom_X]
  rw [Finset.prod_neg]

/-! ### Ring homomorphisms and substitution into a one-variable series -/

/-- A product with a factor `Z ^ (n + 1)`, `Z` without constant term, has no coefficient at the
exponents of degree at most `n`. -/
theorem coeff_mul_pow_eq_zero_of_degree_le {τ K : Type*} [CommRing K] {Z : MvPowerSeries τ K}
    (hZ : MvPowerSeries.constantCoeff Z = 0) (f : MvPowerSeries τ K) (n : ℕ) (μ : τ →₀ ℕ)
    (hμ : μ.degree ≤ n) : MvPowerSeries.coeff μ (f * Z ^ (n + 1)) = 0 := by
  classical
  induction n generalizing f μ with
  | zero =>
    have h0 : μ = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]
      omega
    rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, zero_add, pow_one, hZ,
      mul_zero]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h0 : p.1 = 0
    · rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hZ, zero_mul]
    · have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
      have h1 : p.1.degree ≠ 0 := fun h ↦ h0 ((Finsupp.degree_eq_zero_iff _).mp h)
      rw [ih f p.2 (by omega), mul_zero]

/-- A ring homomorphism `φ` between rings of multivariate power series commutes with the
substitution of `Y` into a power series `g` with rational coefficients, provided `Y` and `φ Y`
have no constant term: `φ (g(Y)) = g(φ Y)`. (The multivariate-target version of
`ringHom_log_subst`.) -/
theorem inversion_ringHom_subst {σ τ R K : Type*} [CommRing R] [Algebra ℚ R] [CommRing K]
    [Algebra ℚ K] (φ : MvPowerSeries σ R →+* MvPowerSeries τ K) {Y : MvPowerSeries σ R}
    (hY : MvPowerSeries.constantCoeff Y = 0) (hφ : MvPowerSeries.constantCoeff (φ Y) = 0)
    (g : PowerSeries ℚ) : φ (g.subst Y) = g.subst (φ Y) := by
  have ha : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hY
  have hb : PowerSeries.HasSubst (φ Y) := PowerSeries.HasSubst.of_constantCoeff_zero hφ
  ext μ
  have hg := PowerSeries.eq_shift_mul_X_pow_add_trunc (μ.degree + 1) g
  rw [hg, PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_pow ha,
    PowerSeries.subst_X ha, PowerSeries.subst_coe ha, PowerSeries.subst_add hb,
    PowerSeries.subst_mul hb, PowerSeries.subst_pow hb, PowerSeries.subst_X hb,
    PowerSeries.subst_coe hb, map_add, map_mul, map_pow,
    ← φ.toRatAlgHom_apply (Polynomial.aeval Y _), ← Polynomial.aeval_algHom_apply,
    φ.toRatAlgHom_apply, map_add, map_add,
    coeff_mul_pow_eq_zero_of_degree_le hφ _ _ _ le_rfl,
    coeff_mul_pow_eq_zero_of_degree_le hφ _ _ _ le_rfl]

/-- `σ` commutes with the formal logarithm (and with every substitution into a one-variable
series with rational coefficients). -/
theorem bondInvHom_log_subst {Y : BondSeries} (hY : MvPowerSeries.constantCoeff Y = 0)
    (g : PowerSeries ℚ) : bondInvHom (g.subst Y) = g.subst (bondInvHom Y) :=
  inversion_ringHom_subst bondInvHom hY
    (by rw [constantCoeff_bondInvHom, hY, map_zero]) g

end Ising3D
