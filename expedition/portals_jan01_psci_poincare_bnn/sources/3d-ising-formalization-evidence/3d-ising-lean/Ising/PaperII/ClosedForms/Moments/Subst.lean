import Ising.PaperII.ClosedForms.Moments.Holo
import Ising.Shared.LowTemperature.Expansion.NonHolonomicity

/-!
# Stage ExAS (shared facts): `Ã` is not D-finite in `y`

Consequences of the density-back identity `(1 - ζ) Ã(g(ζ), y) = G₁(ζ, y)`
(`exAS_density_back`, `g(ζ) = ζ/(1+ζ)²`) and of `exAS_rho_not_ADE` for linear differential
equations in `y` with polynomial coefficients (`exAR_DFiniteIn 1`):

* `exAS_subst_injective`: the substitution `F(σ, y) ↦ F(g(ζ), y)` is injective (its matrix on
  coefficients is triangular with unit diagonal);
* `exAS_subst_poly`: for a polynomial `p(σ, y)` and every `D` at least some `d`,
  `(1+ζ)^{2D} p(g(ζ), y)` is a polynomial in `ζ, y`, nonzero if `p ≠ 0` (clearing the
  denominators of `g`);
* `exAS_ADEuOrd_of_DFiniteIn`: a series that is D-finite in `y` satisfies an algebraic
  differential equation in `y` (bridge from `exAR_DFiniteIn 1` to `lowT_SatisfiesADEuOrd`);
* `exAS_G1_not_DFiniteIn`: `G₁ = ζ - (1 + ζ) ρ` is not D-finite in `y`;
* `exAS_Cgf_not_DFiniteIn`: the generating function `Ã = exAR_Cgf` of the polynomials
  `C_n = (1 - y)^n B_n` is not D-finite in `y` (the last step of Route A).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Injectivity of the substitution -/

/-- `[ζ^N] ξ^N = 1` for `ξ = ζ/(1+ζ)²`. -/
theorem exAS_xi_pow_coeff_self (N : ℕ) : PowerSeries.coeff N (exAO_xi ℂ ^ N) = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [exAO_coeff_xi_pow ℂ N N hN le_rfl]
    simp

/-- If `F(g(ζ), y) = 0` then `F = 0`. -/
theorem exAS_subst_eq_zero (F : MvPowerSeries (Fin 2) ℂ)
    (h : MvPowerSeries.subst exAS_sub F = 0) : F = 0 := by
  ext e
  rw [← lowTM_mono_eq e]
  generalize e 0 = N
  generalize e 1 = k
  rw [map_zero]
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hc := exAS_coeff_subst F N k
    rw [h, map_zero, Finset.sum_range_succ, exAS_xi_pow_coeff_self, mul_one,
      Finset.sum_eq_zero (fun n hn ↦ by rw [ih n (Finset.mem_range.1 hn), zero_mul]),
      zero_add] at hc
    exact hc.symm

/-- **The substitution `F(σ, y) ↦ F(g(ζ), y)` is injective.** -/
theorem exAS_subst_injective :
    Function.Injective fun F : MvPowerSeries (Fin 2) ℂ ↦ MvPowerSeries.subst exAS_sub F := by
  intro F G h
  have h0 : MvPowerSeries.subst exAS_sub (F - G) = 0 := by
    rw [MvPowerSeries.subst_sub exAS_sub_hasSubst]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (exAS_subst_eq_zero _ h0)

/-! ### Clearing denominators -/

/-- `(1+ζ)^{2D}` is not a zero divisor (it is a unit). -/
theorem exAS_one_add_pow_mul_eq_zero (D : ℕ) (H : MvPowerSeries (Fin 2) ℂ)
    (h : (1 + MvPowerSeries.X 0) ^ (2 * D) * H = 0) : H = 0 := by
  have hu : MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1 ^ D *
      (1 + MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^ (2 * D) = 1 := by
    rw [pow_mul, ← mul_pow, mul_comm, exAS_one_add_sq_mul_inv, one_pow]
  calc H = (MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1 ^ D *
        (1 + MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^ (2 * D)) * H := by
        rw [hu, one_mul]
    _ = MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1 ^ D *
        ((1 + MvPowerSeries.X 0) ^ (2 * D) * H) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- Clearing the denominators of `p(g(ζ), y)`, existence: for every polynomial `p` there is
`d` such that `(1+ζ)^{2D} p(g(ζ), y)` is a polynomial for every `D ≥ d`. -/
theorem exAS_subst_poly_aux (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : ℕ, ∀ D : ℕ, d ≤ D → ∃ P : MvPolynomial (Fin 2) ℂ,
      (P : MvPowerSeries (Fin 2) ℂ) =
        (1 + MvPowerSeries.X 0) ^ (2 * D) * MvPolynomial.aeval exAS_sub p := by
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun D _ ↦ ⟨(1 + MvPolynomial.X 0) ^ (2 * D) * MvPolynomial.C a, ?_⟩⟩
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_add, MvPolynomial.coe_one,
      MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨d1, h1⟩ := hp
    obtain ⟨d2, h2⟩ := hq
    refine ⟨max d1 d2, fun D hD ↦ ?_⟩
    obtain ⟨P1, hP1⟩ := h1 D (le_trans (le_max_left _ _) hD)
    obtain ⟨P2, hP2⟩ := h2 D (le_trans (le_max_right _ _) hD)
    exact ⟨P1 + P2, by rw [MvPolynomial.coe_add, hP1, hP2, map_add, mul_add]⟩
  | mul_X p i hp =>
    obtain ⟨d, h⟩ := hp
    rcases hi i with rfl | rfl
    · refine ⟨d + 1, fun D hD ↦ ?_⟩
      obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
      obtain ⟨P, hP⟩ := h E (by omega)
      refine ⟨P * MvPolynomial.X 0, ?_⟩
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, hP, map_mul, MvPolynomial.aeval_X,
        exAS_sub_zero]
      linear_combination (-((1 + MvPowerSeries.X 0) ^ (2 * E) *
        MvPolynomial.aeval exAS_sub p)) * exAS_g_mul
    · refine ⟨d, fun D hD ↦ ?_⟩
      obtain ⟨P, hP⟩ := h D hD
      refine ⟨P * MvPolynomial.X 1, ?_⟩
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, hP, map_mul, MvPolynomial.aeval_X,
        exAS_sub_one]
      ring

/-- **Clearing the denominators of `p(g(ζ), y)`.** For every polynomial `p(σ, y)` there is `d`
such that for every `D ≥ d` the series `(1+ζ)^{2D} p(g(ζ), y)` is a polynomial `P(ζ, y)`, and
`P ≠ 0` if `p ≠ 0`. -/
theorem exAS_subst_poly (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : ℕ, ∀ D : ℕ, d ≤ D → ∃ P : MvPolynomial (Fin 2) ℂ,
      (P : MvPowerSeries (Fin 2) ℂ) = (1 + MvPowerSeries.X 0) ^ (2 * D) *
        MvPowerSeries.subst exAS_sub (p : MvPowerSeries (Fin 2) ℂ) ∧ (p ≠ 0 → P ≠ 0) := by
  obtain ⟨d, hd⟩ := exAS_subst_poly_aux p
  refine ⟨d, fun D hD ↦ ?_⟩
  obtain ⟨P, hP⟩ := hd D hD
  rw [← MvPowerSeries.subst_coe] at hP
  refine ⟨P, hP, fun hp hP0 ↦ hp ?_⟩
  rw [hP0, MvPolynomial.coe_zero] at hP
  have h0 := exAS_subst_eq_zero _ (exAS_one_add_pow_mul_eq_zero D _ hP.symm)
  exact MvPolynomial.coe_eq_zero_iff.1 h0

/-! ### Linear differential equations in `y` -/

/-- A series that is D-finite in the variable `1` in the sense of `exAR_DFiniteIn` is D-finite
in the sense of the library notion `combR_DFiniteUOrd` (coefficients indexed by a finitely
supported function). -/
theorem exAS_DFiniteUOrd_of_DFiniteIn {F : MvPowerSeries (Fin 2) ℂ}
    (h : exAR_DFiniteIn 1 F) : combR_DFiniteUOrd F := by
  obtain ⟨r, p, hp, hF⟩ := h
  refine ⟨∑ j : Fin (r + 1), Finsupp.single (j : ℕ) (p j), fun h0 ↦ hp ?_, ?_⟩
  · funext j
    have h1 := DFunLike.congr_fun h0 (j : ℕ)
    rw [Finsupp.finsetSum_apply] at h1
    simp only [Finsupp.single_apply, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact h1
  · rw [← Finsupp.sum_finsetSum_index (fun a ↦ by rw [MvPolynomial.coe_zero, zero_mul])
      (fun a b₁ b₂ ↦ by rw [MvPolynomial.coe_add, add_mul])]
    rw [← hF]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.sum_single_index (by rw [MvPolynomial.coe_zero, zero_mul])]

/-- **D-finite in `y` implies differentially algebraic in `y`:** a linear differential
equation in `∂/∂y` with polynomial coefficients, not all zero, is an algebraic differential
equation in the sense of `lowT_SatisfiesADEuOrd`. -/
theorem exAS_ADEuOrd_of_DFiniteIn {F : MvPowerSeries (Fin 2) ℂ} (h : exAR_DFiniteIn 1 F) :
    lowT_SatisfiesADEuOrd F :=
  combR_lowTF_ADEuOrd_of_DFiniteUOrd (exAS_DFiniteUOrd_of_DFiniteIn h)

/-- **`G₁ = ζ - (1 + ζ) ρ` is not D-finite in `y`.** -/
theorem exAS_G1_not_DFiniteIn : ¬ exAR_DFiniteIn 1 exAS_G1 :=
  fun h ↦ exAS_G1_not_ADEuOrd (exAS_ADEuOrd_of_DFiniteIn h)

/-- `∂/∂y` commutes with multiplication by `1 - ζ`:
`∂_y^j [(1 - ζ) H] = (1 - ζ) ∂_y^j H`. -/
theorem exAS_pderiv_one_sub_mul_iterate (H : MvPowerSeries (Fin 2) ℂ) (j : ℕ) :
    (⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[j] ((1 - MvPowerSeries.X 0) * H) =
      (1 - MvPowerSeries.X 0) * (⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[j] H := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h0 : MvPowerSeries.pderiv (R := ℂ) 1
        (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) = 0 := by
      rw [map_sub, MvPowerSeries.pderiv_one,
        MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), sub_zero]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      h0, smul_zero, add_zero, smul_eq_mul]

/-- **`Ã` is not D-finite in `y`.** The generating function `Ã(σ, y) = Σ_{n,k} [y^k] C_n σ^n y^k`
of the polynomials `C_n = (1 - y)^n B_n` satisfies no linear differential equation in `∂/∂y`
with polynomial coefficients in `σ, y`, not all zero. Proof: substitute `σ = g(ζ) = ζ/(1+ζ)²`
(a ring homomorphism commuting with `∂/∂y`), clear the denominators `(1+ζ)^{2D}`, multiply by
`1 - ζ`; by density-back this is such an equation for `G₁ = ζ - (1 + ζ) ρ`, which has none. -/
theorem exAS_Cgf_not_DFiniteIn : ¬ exAR_DFiniteIn 1 exAR_Cgf := by
  rintro ⟨r, p, hp, hF⟩
  choose d hd using fun j : Fin (r + 1) ↦ exAS_subst_poly (p j)
  have hdD : ∀ j, d j ≤ Finset.univ.sup d := fun j ↦ Finset.le_sup (Finset.mem_univ j)
  choose P hP hPne using fun j ↦ hd j (Finset.univ.sup d) (hdD j)
  refine exAS_G1_not_DFiniteIn ⟨r, P, fun h0 ↦ hp ?_, ?_⟩
  · funext j
    by_contra hj
    exact hPne j hj (congrFun h0 j)
  · have key : ∀ j : Fin (r + 1), (P j : MvPowerSeries (Fin 2) ℂ) *
        (⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[(j : ℕ)] exAS_G1 =
        (1 + MvPowerSeries.X 0) ^ (2 * Finset.univ.sup d) * (1 - MvPowerSeries.X 0) *
          MvPowerSeries.substAlgHom exAS_sub_hasSubst ((p j : MvPowerSeries (Fin 2) ℂ) *
            (⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[(j : ℕ)] exAR_Cgf) := by
      intro j
      rw [hP j, ← exAS_density_back, exAS_pderiv_one_sub_mul_iterate,
        exAS_subst_pderiv_iterate, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.subst_mul exAS_sub_hasSubst]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ key j, ← Finset.mul_sum, ← map_sum, hF, map_zero,
      mul_zero]

end Ising3D
