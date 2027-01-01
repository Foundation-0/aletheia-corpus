import Ising.PaperII.ClosedForms.Moments.Norm

/-!
# Stage ExAS (shared facts): `Ã` satisfies no algebraic differential equation in `y`

Two transfer lemmas for algebraic differential equations in `y` (`lowT_SatisfiesADEuOrd`: a
nonzero polynomial `P` with coefficients in `ℂ[σ, y]` vanishing on the jets `∂_y^a F`), valid
for ANY two-variable series, and their consequence for `Ã = exAR_Cgf`:

* `exAS_ADEuOrd_subst`: the parameter substitution `σ = g(ζ) = ζ/(1+ζ)²` preserves such
  equations (apply the ring homomorphism to the equation, clear the denominators
  `(1+ζ)^{2D}` of the coefficients);
* `exAS_ADEuOrd_one_sub_mul`: multiplication by `1 - ζ` (a constant for `∂/∂y`) preserves such
  equations (homogenise: the coefficient of a monomial of degree `w` is multiplied by
  `(1 - ζ)^{D - w}`);
* `exAS_Cgf_not_ADE`: the generating function `Ã` of the polynomials `C_n = (1 - y)^n B_n`
  satisfies no algebraic differential equation in `y` over `ℂ(σ, y)`: it is differentially
  transcendental in `y`. (This strengthens `exAS_Cgf_not_DFiniteIn`.)
* `exAS_Cgf_not_holonomic`: the companion array `(n, k) ↦ [y^k] C_n` is not holonomic.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Differential polynomials through their monomials -/

/-- Evaluation of a differential polynomial given by its monomials:
`(Σ_{m ∈ S} c_m Y^m)(J) = Σ_{m ∈ S} c_m Π_a J_a^{m_a}`. -/
theorem exAS_aeval_sum_monomial (J : ℕ → MvPowerSeries (Fin 2) ℂ) (S : Finset (ℕ →₀ ℕ))
    (c : (ℕ →₀ ℕ) → MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval J (∑ m ∈ S, MvPolynomial.monomial m (c m)) =
      ∑ m ∈ S, (c m : MvPowerSeries (Fin 2) ℂ) * m.prod fun a e ↦ J a ^ e := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, lowTX_algebraMap_coe]

/-- Evaluation of a differential polynomial as the sum over its support. -/
theorem exAS_aeval_eq_sum (J : ℕ → MvPowerSeries (Fin 2) ℂ)
    (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) :
    MvPolynomial.aeval J P =
      ∑ m ∈ P.support, (P.coeff m : MvPowerSeries (Fin 2) ℂ) * m.prod fun a e ↦ J a ^ e := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  exact exAS_aeval_sum_monomial J P.support fun m ↦ P.coeff m

/-- A sum of monomials with one nonzero coefficient is nonzero. -/
theorem exAS_sum_monomial_ne_zero (S : Finset (ℕ →₀ ℕ))
    (c : (ℕ →₀ ℕ) → MvPolynomial (Fin 2) ℂ) (m₀ : ℕ →₀ ℕ) (hm : m₀ ∈ S) (hc : c m₀ ≠ 0) :
    (∑ m ∈ S, MvPolynomial.monomial m (c m) : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) ≠ 0 := by
  classical
  intro h0
  have h := congrArg (fun p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ) ↦ p.coeff m₀) h0
  rw [MvPolynomial.coeff_sum] at h
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hm, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero] at h
  exact hc h

/-! ### The two transfers -/

/-- **Parameter substitution preserves algebraic differential equations in `y`.** If `F(σ, y)`
satisfies an algebraic differential equation in `y` over `ℂ(σ, y)`, then so does
`F(g(ζ), y)`, `g(ζ) = ζ/(1+ζ)²`. -/
theorem exAS_ADEuOrd_subst (F : MvPowerSeries (Fin 2) ℂ) (h : lowT_SatisfiesADEuOrd F) :
    lowT_SatisfiesADEuOrd (MvPowerSeries.subst exAS_sub F) := by
  classical
  obtain ⟨P, hP0, hP⟩ := h
  choose d hd using fun m : ℕ →₀ ℕ ↦ exAS_subst_poly (P.coeff m)
  have hex : ∀ m : ℕ →₀ ℕ, ∃ Pm : MvPolynomial (Fin 2) ℂ, m ∈ P.support →
      ((Pm : MvPowerSeries (Fin 2) ℂ) = (1 + MvPowerSeries.X 0) ^ (2 * P.support.sup d) *
        MvPowerSeries.subst exAS_sub (P.coeff m : MvPowerSeries (Fin 2) ℂ) ∧
        (P.coeff m ≠ 0 → Pm ≠ 0)) := by
    intro m
    by_cases hm : m ∈ P.support
    · obtain ⟨Pm, h1⟩ := hd m (P.support.sup d) (Finset.le_sup hm)
      exact ⟨Pm, fun _ ↦ h1⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose Q hQ using hex
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (Q m), ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.2 hP0
    exact exAS_sum_monomial_ne_zero _ _ m₀ hm₀
      ((hQ m₀ hm₀).2 (MvPolynomial.mem_support_iff.1 hm₀))
  · rw [exAS_aeval_sum_monomial]
    have key : ∀ m ∈ P.support, (Q m : MvPowerSeries (Fin 2) ℂ) * (m.prod fun a e ↦
        ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[a] (MvPowerSeries.subst exAS_sub F)) ^ e) =
        (1 + MvPowerSeries.X 0) ^ (2 * P.support.sup d) *
          MvPowerSeries.substAlgHom exAS_sub_hasSubst
            ((P.coeff m : MvPowerSeries (Fin 2) ℂ) * m.prod fun a e ↦
              ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[a] F) ^ e) := by
      intro m hm
      rw [(hQ m hm).1, map_mul, map_finsuppProd]
      simp only [map_pow, MvPowerSeries.substAlgHom_apply, exAS_subst_pderiv_iterate]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum, ← exAS_aeval_eq_sum, hP,
      map_zero, mul_zero]

/-- **Multiplication by `1 - ζ` preserves algebraic differential equations in `y`.** If `H`
satisfies an algebraic differential equation in `y` over `ℂ(ζ, y)`, then so does
`(1 - ζ) H`. -/
theorem exAS_ADEuOrd_one_sub_mul (H : MvPowerSeries (Fin 2) ℂ)
    (h : lowT_SatisfiesADEuOrd H) :
    lowT_SatisfiesADEuOrd ((1 - MvPowerSeries.X 0) * H) := by
  classical
  obtain ⟨P, hP0, hP⟩ := h
  have hwt : ∀ m ∈ P.support, (∑ a ∈ m.support, m a) ≤
      P.support.sup (fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) :=
    fun m hm ↦ Finset.le_sup (f := fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) hm
  have h1X : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℂ))) h0
    simp at h
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m ((1 - MvPolynomial.X 0) ^
    (P.support.sup (fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) - ∑ a ∈ m.support, m a) *
      P.coeff m), ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.2 hP0
    exact exAS_sum_monomial_ne_zero _ _ m₀ hm₀
      (mul_ne_zero (pow_ne_zero _ h1X) (MvPolynomial.mem_support_iff.1 hm₀))
  · rw [exAS_aeval_sum_monomial]
    have key : ∀ m ∈ P.support, (((1 - MvPolynomial.X 0) ^
        (P.support.sup (fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) - ∑ a ∈ m.support, m a) *
          P.coeff m : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) *
        (m.prod fun a e ↦ ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[a]
          ((1 - MvPowerSeries.X 0) * H)) ^ e) =
        (1 - MvPowerSeries.X 0) ^ P.support.sup (fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) *
          ((P.coeff m : MvPowerSeries (Fin 2) ℂ) * m.prod fun a e ↦
            ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[a] H) ^ e) := by
      intro m hm
      have hprod : (m.prod fun a e ↦ ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[a]
          ((1 - MvPowerSeries.X 0) * H)) ^ e) =
          (1 - MvPowerSeries.X 0) ^ (∑ a ∈ m.support, m a) *
            m.prod fun a e ↦ ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[a] H) ^ e := by
        simp only [exAS_pderiv_one_sub_mul_iterate, mul_pow]
        rw [Finsupp.prod_mul]
        congr 1
        rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      have hpow : (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^
          P.support.sup (fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) =
          (1 - MvPowerSeries.X 0) ^ (P.support.sup (fun m : ℕ →₀ ℕ ↦ ∑ a ∈ m.support, m a) -
            ∑ a ∈ m.support, m a) * (1 - MvPowerSeries.X 0) ^ (∑ a ∈ m.support, m a) := by
        rw [← pow_add, Nat.sub_add_cancel (hwt m hm)]
      rw [hprod, hpow, MvPolynomial.coe_mul, MvPolynomial.coe_pow, exAS_coe_sub,
        MvPolynomial.coe_one, MvPolynomial.coe_X]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← exAS_aeval_eq_sum, hP, mul_zero]

/-! ### The consequence for `Ã` -/

/-- **`Ã` satisfies no algebraic differential equation in `y`.** The generating function
`Ã(σ, y) = Σ_{n,k} [y^k] C_n σ^n y^k` of the polynomials `C_n = (1 - y)^n B_n` is differentially
transcendental in `y` over `ℂ(σ, y)`: no nonzero polynomial with coefficients in `ℂ[σ, y]`
vanishes on `Ã, ∂_y Ã, ∂_y² Ã, …`. Proof: such an equation would pass to
`(1 - ζ) Ã(ζ/(1+ζ)², y) = ζ - (1 + ζ) ρ(y, ζ)` (density-back), which has none
(`exAS_rho_not_ADE`). -/
theorem exAS_Cgf_not_ADE : ¬ lowT_SatisfiesADEuOrd exAR_Cgf := by
  intro h
  have h1 := exAS_ADEuOrd_one_sub_mul _ (exAS_ADEuOrd_subst _ h)
  rw [exAS_density_back] at h1
  exact exAS_G1_not_ADEuOrd h1

/-- **The companion array `[y^k] C_n` is not holonomic.** The generating function
`Ã = exAR_Cgf` of the array `(n, k) ↦ [y^k] C_n` is not holonomic in the sense of
`exAR_Holonomic`: it is not D-finite in `y`. -/
theorem exAS_Cgf_not_holonomic : ¬ exAR_Holonomic exAR_Cgf :=
  fun h ↦ exAS_Cgf_not_DFiniteIn (h 1)

end Ising3D
