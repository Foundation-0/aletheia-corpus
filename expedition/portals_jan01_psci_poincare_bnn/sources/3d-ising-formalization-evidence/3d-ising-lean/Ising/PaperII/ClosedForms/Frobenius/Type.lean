import Ising.PaperII.ClosedForms.Frobenius.Definitions
import Ising.PaperII.ClosedForms.Parameters.Generic
import Ising.PaperII.ClosedForms.ZeroField.Angles

/-!
# Stage NoGoC, part C-h: closure of the Onsager classes under sums and scalar multiples

Two closed forms of Onsager type may use different numbers `m`, `m'` of angles. To add them the
angles are put side by side: the exponents `ℤ^m` and `ℤ^{m'}` are embedded into `ℤ^{m + m'}`
(`Fin.castAdd`, `Fin.natAdd`), which changes neither the torus mean of the logarithm
(`noGoB_torusMean_log_mapDomain`), nor the constant coefficient, nor integrality of the
coefficients of the symbols.

* `noGoC_type_add`, `noGoC_type_smul`: `OnsagerType` is closed under sums and scalar multiples.
* `noGoC_int_add`, `noGoC_int_smul`: the same for `noGoC_OnsagerInt` (integer symbols).
* `noGoC_int_type`: integer symbols are a special case of `OnsagerType`.
-/

set_option autoImplicit false

namespace Ising3D

/-- **Integrality survives an injective change of angle exponents.** For an injective additive
map `ι : ℤ^m → ℤ^r` of exponents, the coefficient of `z^b` in a coefficient of `P(t, z^ι)` is
the coefficient of `z^d` in `P` when `b = ι d`, and `0` when `b` is not in the range of `ι`. -/
theorem noGoC_intSym_mapDomain {n m r : ℕ} (ι : (Fin m →₀ ℤ) →+ (Fin r →₀ ℤ))
    (hι : Function.Injective ι) {P : MvPolynomial (Fin n) (onsager_Angle m)}
    (hP : noGoC_IntSym P) :
    noGoC_IntSym (MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ ι) P) := by
  intro e b
  rw [MvPolynomial.coeff_map, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  by_cases hb : b ∈ Set.range ι
  · obtain ⟨d, rfl⟩ := hb
    rw [Finsupp.mapDomain_apply_of_injective hι]
    exact hP e d
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hb]
    exact ⟨0, by rw [Int.cast_zero]⟩

/-- **Two families of symbols over one set of angles.** Symbols `P i` in `m` angles and
`R j` in `r` angles (all with value `1` at zero couplings) are replaced by symbols `Q` in
`m + r` angles, the angles being put side by side: the constant coefficients are still `1`,
integer coefficients stay integer, and a linear combination of the torus means of the
logarithms of the `Q` is the sum of the two given linear combinations. -/
theorem noGoC_add_data {n m r k l : ℕ} (lam : Fin k → ℂ) (mu : Fin l → ℂ)
    (P : Fin k → MvPolynomial (Fin n) (onsager_Angle m))
    (R : Fin l → MvPolynomial (Fin n) (onsager_Angle r))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1)
    (hR : ∀ j, MvPolynomial.constantCoeff (R j) = 1) :
    ∃ (nu : Fin (k + l) → ℂ) (Q : Fin (k + l) → MvPolynomial (Fin n) (onsager_Angle (m + r))),
      (∀ i, MvPolynomial.constantCoeff (Q i) = 1) ∧
      ((∀ i, noGoC_IntSym (P i)) → (∀ j, noGoC_IntSym (R j)) → ∀ i, noGoC_IntSym (Q i)) ∧
      ∑ i, nu i • onsager_torusMean (onsager_log (Q i)) =
        ∑ i, lam i • onsager_torusMean (onsager_log (P i)) +
          ∑ j, mu j • onsager_torusMean (onsager_log (R j)) := by
  have h1 : Function.Injective (Finsupp.mapDomain.addMonoidHom (Fin.castAdd r) :
      (Fin m →₀ ℤ) →+ (Fin (m + r) →₀ ℤ)) :=
    Finsupp.mapDomain_injective (Fin.castAdd_injective _ _)
  have h2 : Function.Injective (Finsupp.mapDomain.addMonoidHom (Fin.natAdd m) :
      (Fin r →₀ ℤ) →+ (Fin (m + r) →₀ ℤ)) :=
    Finsupp.mapDomain_injective (Fin.natAdd_injective _ _)
  refine ⟨Fin.append lam mu, Fin.append
    (fun i ↦ MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ
      (Finsupp.mapDomain.addMonoidHom (Fin.castAdd r) :
        (Fin m →₀ ℤ) →+ (Fin (m + r) →₀ ℤ))) (P i))
    (fun j ↦ MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ
      (Finsupp.mapDomain.addMonoidHom (Fin.natAdd m) :
        (Fin r →₀ ℤ) →+ (Fin (m + r) →₀ ℤ))) (R j)), ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [Fin.append_left, MvPolynomial.constantCoeff_map, hP, map_one]
    · rw [Fin.append_right, MvPolynomial.constantCoeff_map, hR, map_one]
  · intro hPi hRi i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [Fin.append_left]
      exact noGoC_intSym_mapDomain _ h1 (hPi a)
    · rw [Fin.append_right]
      exact noGoC_intSym_mapDomain _ h2 (hRi b)
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.append_left, Fin.append_left, noGoB_torusMean_log_mapDomain _ h1 _ (hP i)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.append_right, Fin.append_right, noGoB_torusMean_log_mapDomain _ h2 _ (hR j)]

/-- Onsager type is closed under sums (the angles of the two formulas are put side by side). -/
theorem noGoC_type_add {n : ℕ} {F G : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F)
    (hG : OnsagerType G) : OnsagerType (F + G) := by
  obtain ⟨m, k, c, lam, P, hP, rfl⟩ := hF
  obtain ⟨r, l, d, mu, R, hR, rfl⟩ := hG
  obtain ⟨nu, Q, hQ, -, hsum⟩ := noGoC_add_data lam mu P R hP hR
  refine ⟨m + r, k + l, c + d, nu, Q, hQ, ?_⟩
  rw [hsum, map_add]
  abel

/-- Onsager type is closed under scalar multiples. -/
theorem noGoC_type_smul {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F) (μ : ℂ) :
    OnsagerType (μ • F) := by
  exact noGoA_type_smul hF μ

/-- Onsager type with integer symbols is closed under sums. -/
theorem noGoC_int_add {n : ℕ} {F G : MvPowerSeries (Fin n) ℂ} (hF : noGoC_OnsagerInt F)
    (hG : noGoC_OnsagerInt G) : noGoC_OnsagerInt (F + G) := by
  obtain ⟨m, k, c, lam, P, hP, hPi, rfl⟩ := hF
  obtain ⟨r, l, d, mu, R, hR, hRi, rfl⟩ := hG
  obtain ⟨nu, Q, hQ, hQi, hsum⟩ := noGoC_add_data lam mu P R hP hR
  refine ⟨m + r, k + l, c + d, nu, Q, hQ, hQi hPi hRi, ?_⟩
  rw [hsum, map_add]
  abel

/-- Onsager type with integer symbols is closed under scalar multiples. -/
theorem noGoC_int_smul {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : noGoC_OnsagerInt F)
    (μ : ℂ) : noGoC_OnsagerInt (μ • F) := by
  obtain ⟨m, k, c, lam, P, hP, hPi, rfl⟩ := hF
  refine ⟨m, k, μ * c, fun i ↦ μ * lam i, P, hP, hPi, ?_⟩
  rw [smul_add, Finset.smul_sum, MvPowerSeries.smul_eq_C_mul, ← map_mul]
  simp only [smul_smul]

/-- Integer symbols are a special case. -/
theorem noGoC_int_type {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : noGoC_OnsagerInt F) :
    OnsagerType F := by
  obtain ⟨m, k, c, lam, P, hP, -, rfl⟩ := hF
  exact ⟨m, k, c, lam, P, hP, rfl⟩

end Ising3D
