import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Euler operators and logarithmic derivatives of Onsager-type integrands

The Euler operator `δ_j = t_j ∂/∂t_j` (`onsager_euler j`) is a `ℂ`-derivation of the ring of
power series in the couplings over any `ℂ`-algebra (here the Laurent polynomials in the angles).
It satisfies the chain rule `δ_j (f ∘ g) = (f' ∘ g) · δ_j g` for univariate `f` and `g(0) = 0`;
for `f = log(1 + X)`, whose derivative is `(1 + X)⁻¹`, this gives `P · δ_j(log P) = δ_j P` when
`P(0, z) = 1`. Hence `δ_j log P` is rational, rational series form a `ℂ`-vector space, and the
Euler operator commutes with the torus mean.
-/

open scoped PowerSeries

namespace Ising3D

/-- The Euler operator `δ_j = t_j ∂/∂t_j` multiplies the coefficient of `t^e` by `e_j`. -/
theorem onsager_lg_coeff_euler {n : ℕ} {R : Type*} [CommSemiring R] (j : Fin n)
    (F : MvPowerSeries (Fin n) R) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_euler j F) = (e j : R) * MvPowerSeries.coeff e F := by
  classical
  have h : ∏ i, ((e i : ℕ) : R) ^ (Finsupp.single j 1 i) = (e j : R) := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  show (∏ i, ((e i : ℕ) : R) ^ (Finsupp.single j 1 i)) * MvPowerSeries.coeff e F = _
  rw [h]

/-- Scalar multiplication by `c ∈ ℂ` acts coefficientwise on series over a `ℂ`-algebra. -/
theorem onsager_lg_coeff_smul {σ S : Type*} [CommRing S] [Algebra ℂ S] (c : ℂ)
    (f : MvPowerSeries σ S) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (c • f) = c • MvPowerSeries.coeff e f := rfl

/-- The Euler operator is additive: `δ_j (f + g) = δ_j f + δ_j g`. -/
theorem onsager_lg_euler_add {n : ℕ} {S : Type*} [CommRing S] (j : Fin n)
    (f g : MvPowerSeries (Fin n) S) :
    onsager_euler j (f + g) = onsager_euler j f + onsager_euler j g := by
  ext e
  simp only [onsager_lg_coeff_euler, map_add, mul_add]

/-- The Euler operator is `ℂ`-linear: `δ_j (c f) = c δ_j f`. -/
theorem onsager_lg_euler_smul {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S] (j : Fin n)
    (c : ℂ) (f : MvPowerSeries (Fin n) S) :
    onsager_euler j (c • f) = c • onsager_euler j f := by
  ext e
  rw [onsager_lg_coeff_smul, onsager_lg_coeff_euler, onsager_lg_coeff_euler,
    onsager_lg_coeff_smul, mul_smul_comm]

/-- The Euler operator kills the constant series `1`. -/
theorem onsager_lg_euler_one {n : ℕ} {S : Type*} [CommRing S] (j : Fin n) :
    onsager_euler j (1 : MvPowerSeries (Fin n) S) = 0 := by
  classical
  ext e
  rw [onsager_lg_coeff_euler, MvPowerSeries.coeff_one, map_zero]
  split_ifs with h
  · subst h; simp
  · simp

/-- Leibniz rule for the Euler operator: `δ_j (f g) = f δ_j g + (δ_j f) g`. -/
theorem onsager_lg_euler_mul {n : ℕ} {S : Type*} [CommRing S] (j : Fin n)
    (f g : MvPowerSeries (Fin n) S) :
    onsager_euler j (f * g) = f * onsager_euler j g + onsager_euler j f * g := by
  classical
  ext e
  rw [map_add, onsager_lg_coeff_euler, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [onsager_lg_coeff_euler, onsager_lg_coeff_euler, ← hp, Finsupp.add_apply, Nat.cast_add]
  ring

/-- The Euler operator `δ_j = t_j ∂/∂t_j` as a `ℂ`-derivation of the power series ring over a
`ℂ`-algebra `S`. -/
noncomputable def onsager_lg_der {n : ℕ} (S : Type*) [CommRing S] [Algebra ℂ S] (j : Fin n) :
    Derivation ℂ (MvPowerSeries (Fin n) S) (MvPowerSeries (Fin n) S) where
  toFun := onsager_euler j
  map_add' := onsager_lg_euler_add j
  map_smul' := onsager_lg_euler_smul j
  map_one_eq_zero' := onsager_lg_euler_one j
  leibniz' f g := by
    show onsager_euler j (f * g) = f * onsager_euler j g + g * onsager_euler j f
    rw [onsager_lg_euler_mul, mul_comm g]

/-- The derivation `onsager_lg_der S j` is the Euler operator `δ_j`. -/
theorem onsager_lg_der_apply {n : ℕ} (S : Type*) [CommRing S] [Algebra ℂ S] (j : Fin n)
    (F : MvPowerSeries (Fin n) S) : onsager_lg_der S j F = onsager_euler j F := rfl

/-- If `g(0) = 0` then `g^d` has no monomials of total degree `< d`. -/
theorem onsager_lg_coeff_pow_eq_zero {σ S : Type*} [CommRing S] {g : MvPowerSeries σ S}
    (hg : MvPowerSeries.constantCoeff g = 0) {d : ℕ} {a : σ →₀ ℕ} (h : a.degree < d) :
    MvPowerSeries.coeff a (g ^ d) = 0 :=
  MvPowerSeries.coeff_of_lt_order
    (lt_of_lt_of_le (by exact_mod_cast h)
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hg))

/-- For `g(0) = 0`, the coefficient of `t^a` in `f(g)` only depends on the coefficients of `f` in
degrees `≤ |a|`. -/
theorem onsager_lg_coeff_subst_congr {σ S : Type*} [CommRing S] [Algebra ℂ S]
    {g : MvPowerSeries σ S} (hg : MvPowerSeries.constantCoeff g = 0) {f₁ f₂ : ℂ⟦X⟧}
    {a : σ →₀ ℕ} (h : ∀ d ≤ a.degree, PowerSeries.coeff d f₁ = PowerSeries.coeff d f₂) :
    MvPowerSeries.coeff a (f₁.subst g) = MvPowerSeries.coeff a (f₂.subst g) := by
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg
  rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
  refine finsum_congr fun d => ?_
  by_cases hd : d ≤ a.degree
  · rw [h d hd]
  · rw [onsager_lg_coeff_pow_eq_zero hg (not_le.mp hd), smul_zero, smul_zero]

/-- **Chain rule** for the Euler operator: `δ_j (f ∘ g) = (f' ∘ g) · δ_j g` for a univariate series
`f` over `ℂ` and a series `g` with `g(0) = 0`. -/
theorem onsager_lg_euler_subst {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S] (j : Fin n)
    (f : ℂ⟦X⟧) {g : MvPowerSeries (Fin n) S} (hg : MvPowerSeries.constantCoeff g = 0) :
    onsager_euler j (f.subst g) =
      (PowerSeries.derivative f).subst g * onsager_euler j g := by
  classical
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg
  ext e
  set p : Polynomial ℂ := PowerSeries.trunc (e.degree + 2) f with hp
  have h1 : MvPowerSeries.coeff e (f.subst g) =
      MvPowerSeries.coeff e ((p : ℂ⟦X⟧).subst g) := by
    apply onsager_lg_coeff_subst_congr hg
    intro d hd
    rw [hp, PowerSeries.coeff_coe_trunc_of_lt (by omega)]
  have h2 : ∀ a ∈ Finset.HasAntidiagonal.antidiagonal e,
      MvPowerSeries.coeff a.1 ((PowerSeries.derivative f).subst g) =
        MvPowerSeries.coeff a.1 (((Polynomial.derivative p : Polynomial ℂ) : ℂ⟦X⟧).subst g) := by
    intro a ha
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    have hdeg : a.1.degree ≤ e.degree := by
      rw [← ha, map_add]
      omega
    apply onsager_lg_coeff_subst_congr hg
    intro d hd
    rw [hp, ← PowerSeries.trunc_derivative, PowerSeries.coeff_coe_trunc_of_lt (by omega)]
  have key : onsager_euler j ((p : ℂ⟦X⟧).subst g) =
      ((Polynomial.derivative p : Polynomial ℂ) : ℂ⟦X⟧).subst g * onsager_euler j g := by
    rw [PowerSeries.subst_coe hs, PowerSeries.subst_coe hs, ← onsager_lg_der_apply S,
      ← onsager_lg_der_apply S, Derivation.map_aeval, smul_eq_mul]
  rw [onsager_lg_coeff_euler, h1, ← onsager_lg_coeff_euler, key, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h2 a ha]


/-- The constant coefficient of a polynomial is that of the associated power series. -/
theorem onsager_lg_constantCoeff_coe {σ S : Type*} [CommRing S] (P : MvPolynomial σ S) :
    MvPowerSeries.constantCoeff (P : MvPowerSeries σ S) = MvPolynomial.constantCoeff P := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.constantCoeff_eq]

/-- Substituting into the constant series `1` gives `1`. -/
theorem onsager_lg_subst_one {τ S : Type*} [CommRing S] [Algebra ℂ S] {g : MvPowerSeries τ S}
    (hs : PowerSeries.HasSubst g) : (1 : ℂ⟦X⟧).subst g = 1 := by
  rw [← PowerSeries.coe_substAlgHom hs, map_one]

/-- **Logarithmic derivative.** For a polynomial `P` with `P(0, z) = 1`,
`P · δ_j (log P) = δ_j P`. -/
theorem onsager_lg_mul_euler_log {n m : ℕ} (j : Fin n)
    (P : MvPolynomial (Fin n) (onsager_Angle m)) (hP : MvPolynomial.constantCoeff P = 1) :
    (P : onsager_Ser n m) * onsager_euler j (onsager_log P) =
      onsager_euler j (P : onsager_Ser n m) := by
  set g : onsager_Ser n m := (P : onsager_Ser n m) - 1 with hg_def
  have hg : MvPowerSeries.constantCoeff g = 0 := by
    rw [hg_def, map_sub, map_one, onsager_lg_constantCoeff_coe, hP, sub_self]
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg
  have hmul : (PowerSeries.derivative (PowerSeries.log ℂ)).subst g * (1 + g) = 1 := by
    have h := congrArg (PowerSeries.subst g)
      (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
    rwa [PowerSeries.subst_mul hs, PowerSeries.subst_add hs, PowerSeries.subst_X hs,
      onsager_lg_subst_one hs] at h
  have hP' : (P : onsager_Ser n m) = 1 + g := by rw [hg_def]; ring
  have hEg : onsager_euler j g = onsager_euler j (P : onsager_Ser n m) := by
    show onsager_lg_der _ j ((P : onsager_Ser n m) - 1) = onsager_lg_der _ j (P : onsager_Ser n m)
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
  change (P : onsager_Ser n m) * onsager_euler j ((PowerSeries.log ℂ).subst g) = _
  rw [onsager_lg_euler_subst j _ hg, hEg]
  calc (P : onsager_Ser n m) * ((PowerSeries.derivative (PowerSeries.log ℂ)).subst g *
        onsager_euler j (P : onsager_Ser n m))
      = ((PowerSeries.derivative (PowerSeries.log ℂ)).subst g * (1 + g)) *
          onsager_euler j (P : onsager_Ser n m) := by rw [← hP']; ring
    _ = onsager_euler j (P : onsager_Ser n m) := by rw [hmul, one_mul]

/-- The Euler derivative of a polynomial is the polynomial `X_j ∂P/∂X_j`. -/
theorem onsager_lg_euler_coe {n : ℕ} {S : Type*} [CommRing S] (j : Fin n)
    (P : MvPolynomial (Fin n) S) :
    onsager_euler j (P : MvPowerSeries (Fin n) S) =
      ((MvPolynomial.X j * MvPolynomial.pderiv j P : MvPolynomial (Fin n) S) :
        MvPowerSeries (Fin n) S) := by
  classical
  ext e
  rw [onsager_lg_coeff_euler, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_X_mul']
  split_ifs with h
  · have h2 : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    have h1 : Finsupp.single j 1 ≤ e := Finsupp.single_le_iff.mpr h2
    rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le h1, Finsupp.tsub_apply,
      Finsupp.single_eq_same, mul_comm, Nat.cast_sub h2]
    simp
  · simp [Finsupp.notMem_support_iff.mp h]

/-- The zero series is rational (`A = 0`, `B = 1`). -/
theorem onsager_lg_isRat_zero {n m : ℕ} : onsager_IsRat (0 : onsager_Ser n m) :=
  ⟨0, 1, by simp, by simp⟩

/-- Rational series are closed under addition: `A₁/B₁ + A₂/B₂ = (A₁B₂ + B₁A₂)/(B₁B₂)`. -/
theorem onsager_lg_isRat_add {n m : ℕ} {g₁ g₂ : onsager_Ser n m} (h₁ : onsager_IsRat g₁)
    (h₂ : onsager_IsRat g₂) : onsager_IsRat (g₁ + g₂) := by
  obtain ⟨A₁, B₁, hB₁, h₁⟩ := h₁
  obtain ⟨A₂, B₂, hB₂, h₂⟩ := h₂
  refine ⟨A₁ * B₂ + B₁ * A₂, B₁ * B₂, by rw [map_mul, hB₁, hB₂, one_mul], ?_⟩
  rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
    ← h₁, ← h₂]
  ring

/-- Scalar multiplication by `c ∈ ℂ` is multiplication by the constant series `c`. -/
theorem onsager_lg_smul_eq_C_mul {σ S : Type*} [CommRing S] [Algebra ℂ S] (c : ℂ)
    (f : MvPowerSeries σ S) : c • f = MvPowerSeries.C (algebraMap ℂ S c) * f := by
  ext e
  rw [onsager_lg_coeff_smul, MvPowerSeries.coeff_C_mul, Algebra.smul_def]

/-- Rational series are closed under multiplication by complex scalars. -/
theorem onsager_lg_isRat_smul {n m : ℕ} (c : ℂ) {g : onsager_Ser n m} (h : onsager_IsRat g) :
    onsager_IsRat (c • g) := by
  obtain ⟨A, B, hB, h⟩ := h
  refine ⟨MvPolynomial.C (algebraMap ℂ (onsager_Angle m) c) * A, B, hB, ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, ← h, onsager_lg_smul_eq_C_mul]
  ring

/-- A finite sum of rational series is rational. -/
theorem onsager_lg_isRat_sum {n m k : ℕ} (g : Fin k → onsager_Ser n m)
    (h : ∀ i, onsager_IsRat (g i)) : onsager_IsRat (∑ i, g i) :=
  Finset.sum_induction _ onsager_IsRat (fun _ _ => onsager_lg_isRat_add) onsager_lg_isRat_zero
    (fun i _ => h i)

/-- For `P(0, z) = 1` the Euler derivative `δ_j log P = (X_j ∂P/∂X_j) / P` is rational. -/
theorem onsager_lg_isRat_euler_log {n m : ℕ} (j : Fin n)
    (P : MvPolynomial (Fin n) (onsager_Angle m)) (hP : MvPolynomial.constantCoeff P = 1) :
    onsager_IsRat (onsager_euler j (onsager_log P)) :=
  ⟨MvPolynomial.X j * MvPolynomial.pderiv j P, P, hP, by
    rw [onsager_lg_mul_euler_log j P hP, onsager_lg_euler_coe]⟩

/-- The coefficient of `t^e` in the torus mean is the constant angle term of the coefficient. -/
theorem onsager_lg_coeff_torusMean {n m : ℕ} (f : onsager_Ser n m) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_torusMean f) = (MvPowerSeries.coeff e f).coeff 0 := rfl

/-- The torus mean as a `ℂ`-linear map. -/
noncomputable def onsager_lg_torusMeanL (n m : ℕ) :
    onsager_Ser n m →ₗ[ℂ] MvPowerSeries (Fin n) ℂ where
  toFun := onsager_torusMean
  map_add' f g := by
    ext e
    rw [map_add, onsager_lg_coeff_torusMean, onsager_lg_coeff_torusMean,
      onsager_lg_coeff_torusMean, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c f := by
    ext e
    rw [RingHom.id_apply, MvPowerSeries.coeff_smul, onsager_lg_coeff_torusMean,
      onsager_lg_coeff_torusMean, onsager_lg_coeff_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul]

/-- The linear map `onsager_lg_torusMeanL` is the torus mean. -/
theorem onsager_lg_torusMeanL_apply {n m : ℕ} (f : onsager_Ser n m) :
    onsager_lg_torusMeanL n m f = onsager_torusMean f := rfl

/-- The Euler operator in the couplings commutes with the torus mean in the angles. -/
theorem onsager_lg_euler_torusMean {n m : ℕ} (j : Fin n) (f : onsager_Ser n m) :
    onsager_euler j (onsager_torusMean f) = onsager_torusMean (onsager_euler j f) := by
  ext e
  rw [onsager_lg_coeff_euler, onsager_lg_coeff_torusMean, onsager_lg_coeff_torusMean,
    onsager_lg_coeff_euler, AddMonoidAlgebra.coeff_natCast_mul]

/-- The Euler operator kills constants. -/
theorem onsager_lg_euler_C {n : ℕ} (j : Fin n) (c : ℂ) :
    onsager_euler j (MvPowerSeries.C c : MvPowerSeries (Fin n) ℂ) = 0 := by
  classical
  ext e
  rw [onsager_lg_coeff_euler, MvPowerSeries.coeff_C, map_zero]
  split_ifs with h
  · subst h; simp
  · simp

end Ising3D
