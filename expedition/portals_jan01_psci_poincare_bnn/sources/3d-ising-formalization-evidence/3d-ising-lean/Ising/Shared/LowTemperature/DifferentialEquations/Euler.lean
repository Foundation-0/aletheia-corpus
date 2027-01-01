import Ising.Shared.LowTemperature.DifferentialEquations.Bound

/-!
# The low-temperature obstruction: ordinary versus Euler derivative (`LT-EULER-ORDINARY`)

Write `D = ∂/∂u`, `δ = u ∂/∂u` and `y_a = u^a D^a G`. Then `y_{a+1} = δ y_a - a y_a`, so
`y_a = δ(δ - 1)⋯(δ - a + 1) G = Σ_{k ≤ a} s(a, k) δ^k G` with `s(a, k)` the coefficients of the
falling factorial `descPochhammer ℤ a` (`lowTD_aeval_phiX`, checked on the `u`-layers, where
`δ` acts as multiplication by `n`). The substitution `φ : y_a ↦ Σ_{k ≤ a} s(a, k) y_k` of the jet
variables is unitriangular, with left inverse `ψ` defined by the recursion
`ψ(y_a) = y_a - Σ_{k < a} s(a, k) ψ(y_k)` (`lowTD_psi_phi`), hence injective.

Given a relation `P(G, DG, D²G, …) = 0` with `P ≠ 0`, the rescaled polynomial
`P̃ = Σ_v c_v u^{W - wt v} y^v` (`wt v = Σ_i i v_i`, `W = max wt`) is non-zero and vanishes on the
`y_a` (`lowTD_rescale`), so `φ(P̃) ≠ 0` vanishes on the `δ^k G`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The coefficient ring `ℂ[q, u]` of the differential polynomials. -/
local notation "Kqu" => MvPolynomial (Fin 2) ℂ

/-- `u ∂_u (u^a H) = a u^a H + u^{a+1} ∂_u H`. -/
theorem lowTD_X_mul_pderiv_pow_mul (a : ℕ) (H : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (MvPowerSeries.X 1 ^ a * H) =
      (a : MvPowerSeries (Fin 2) ℂ) * (MvPowerSeries.X 1 ^ a * H) +
        MvPowerSeries.X 1 ^ (a + 1) * MvPowerSeries.pderiv 1 H := by
  rw [Derivation.leibniz, MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_self, smul_eq_mul,
    smul_eq_mul]
  rcases a with _ | a
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- `y_a = u^a ∂_u^a G` satisfies `y_{a+1} = δ y_a - a y_a`. -/
theorem lowTD_ordJet_succ (a : ℕ) (G : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 ^ (a + 1) * (⇑(MvPowerSeries.pderiv 1))^[a + 1] G =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1
          (MvPowerSeries.X 1 ^ a * (⇑(MvPowerSeries.pderiv 1))^[a] G) -
        (a : MvPowerSeries (Fin 2) ℂ) *
          (MvPowerSeries.X 1 ^ a * (⇑(MvPowerSeries.pderiv 1))^[a] G) := by
  rw [lowTD_X_mul_pderiv_pow_mul, Function.iterate_succ_apply']
  ring

/-- Layers of a natural multiple. -/
theorem lowTD_uLayer_natCast_mul (n a : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    uLayer n ((a : MvPowerSeries (Fin 2) ℂ) * F) = (a : ℂ⟦X⟧) * uLayer n F := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Layers of an integer multiple. -/
theorem lowTD_uLayer_intCast_mul (n : ℕ) (c : ℤ) (F : MvPowerSeries (Fin 2) ℂ) :
    uLayer n ((c : MvPowerSeries (Fin 2) ℂ) * F) = (c : ℂ⟦X⟧) * uLayer n F := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

/-- The layers of `u^a ∂_u^a G`: `[uⁿ] (u^a ∂_u^a G) = n(n-1)⋯(n-a+1) [uⁿ] G`. -/
theorem lowTD_uLayer_ordJet (a n : ℕ) (G : MvPowerSeries (Fin 2) ℂ) :
    uLayer n (MvPowerSeries.X 1 ^ a * (⇑(MvPowerSeries.pderiv 1))^[a] G) =
      (((descPochhammer ℤ a).eval (n : ℤ) : ℤ) : ℂ⟦X⟧) * uLayer n G := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [lowTD_ordJet_succ, map_sub, uLayer_X_mul_pderiv_one, lowTD_uLayer_natCast_mul, ih,
      descPochhammer_succ_eval]
    push_cast
    ring

/-- The substitution `φ(y_a) = Σ_{k ≤ a} s(a, k) y_k`, `s(a, k) = [T^k] T(T-1)⋯(T-a+1)`. -/
noncomputable def lowTD_phiX (a : ℕ) : MvPolynomial ℕ Kqu :=
  ∑ k ∈ Finset.range (a + 1),
    (((descPochhammer ℤ a).coeff k : ℤ) : MvPolynomial ℕ Kqu) * MvPolynomial.X k

/-- `u^a ∂_u^a G = Σ_{k ≤ a} s(a, k) δ^k G`. -/
theorem lowTD_aeval_phiX (a : ℕ) (G : MvPowerSeries (Fin 2) ℂ) :
    MvPolynomial.aeval (fun k ↦ mixedJet G k 0) (lowTD_phiX a) =
      MvPowerSeries.X 1 ^ a * (⇑(MvPowerSeries.pderiv 1))^[a] G := by
  refine uLayer_ext fun n ↦ ?_
  rw [lowTD_uLayer_ordJet, lowTD_phiX, map_sum, map_sum]
  simp only [map_mul, map_intCast, MvPolynomial.aeval_X, lowTD_uLayer_intCast_mul,
    uLayer_mixedJet, iterDeriv, Function.iterate_zero, id]
  rw [Polynomial.eval_eq_sum_range, descPochhammer_natDegree]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The left inverse of `φ`: `ψ(y_a) = y_a - Σ_{k < a} s(a, k) ψ(y_k)`. -/
noncomputable def lowTD_psiX : ℕ → MvPolynomial ℕ Kqu
  | a => MvPolynomial.X a - ∑ k : Fin a,
      (((descPochhammer ℤ a).coeff k : ℤ) : MvPolynomial ℕ Kqu) * lowTD_psiX k
termination_by a => a
decreasing_by exact k.isLt

/-- `ψ(φ(y_a)) = y_a`. -/
theorem lowTD_psi_phi (a : ℕ) :
    MvPolynomial.aeval lowTD_psiX (lowTD_phiX a) = MvPolynomial.X a := by
  have hlead : (descPochhammer ℤ a).coeff a = 1 := by
    have h := (monic_descPochhammer ℤ a).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at h
  rw [lowTD_phiX, map_sum, Finset.sum_range_succ, hlead]
  simp only [map_mul, map_intCast, MvPolynomial.aeval_X, Int.cast_one, one_mul]
  conv_rhs => rw [show MvPolynomial.X a = (MvPolynomial.X a - ∑ k : Fin a,
      (((descPochhammer ℤ a).coeff k : ℤ) : MvPolynomial ℕ Kqu) * lowTD_psiX k) +
      ∑ k : Fin a, (((descPochhammer ℤ a).coeff k : ℤ) : MvPolynomial ℕ Kqu) * lowTD_psiX k by
    ring]
  rw [← lowTD_psiX, Fin.sum_univ_eq_sum_range
    (fun k ↦ (((descPochhammer ℤ a).coeff k : ℤ) : MvPolynomial ℕ Kqu) * lowTD_psiX k) a]
  ring

/-- The substitution `φ` is injective. -/
theorem lowTD_phi_injective :
    Function.Injective (MvPolynomial.aeval (R := Kqu) lowTD_phiX) := by
  have h : (MvPolynomial.aeval (R := Kqu) lowTD_psiX).comp (MvPolynomial.aeval lowTD_phiX) =
      AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, lowTD_psi_phi, AlgHom.id_apply]
  intro Q Q' hQ
  have := congrArg (MvPolynomial.aeval (R := Kqu) lowTD_psiX) hQ
  rwa [← AlgHom.comp_apply, h, ← AlgHom.comp_apply, h, AlgHom.id_apply, AlgHom.id_apply] at this

/-- `u` as a polynomial coefficient maps to the series `u`. -/
theorem lowTD_algebraMap_X_one :
    algebraMap Kqu (MvPowerSeries (Fin 2) ℂ) (MvPolynomial.X 1) = MvPowerSeries.X 1 := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id,
    RingHom.id_apply, MvPolynomial.coe_X]

/-- **Rescaling.** If `P(D⁰G, D¹G, …) = 0` with `P ≠ 0`, then some `P̃ ≠ 0` vanishes on the
`u^a D^a G`: `P̃ = Σ_v c_v u^{W - wt v} y^v` with `wt v = Σ_i i v_i` and `W = max_v wt v`, so that
`P̃(u^• D^• G) = u^W P(D^• G)`. -/
theorem lowTD_rescale (G : MvPowerSeries (Fin 2) ℂ) (P : MvPolynomial ℕ Kqu) (hP : P ≠ 0)
    (hPx : MvPolynomial.aeval (fun a ↦ (⇑(MvPowerSeries.pderiv 1))^[a] G) P = 0) :
    ∃ Q : MvPolynomial ℕ Kqu, Q ≠ 0 ∧ MvPolynomial.aeval
      (fun a ↦ MvPowerSeries.X 1 ^ a * (⇑(MvPowerSeries.pderiv 1))^[a] G) Q = 0 := by
  classical
  set D : ℕ → MvPowerSeries (Fin 2) ℂ := fun a ↦ (⇑(MvPowerSeries.pderiv 1))^[a] G
  set wt : (ℕ →₀ ℕ) → ℕ := fun v ↦ v.sum fun i k ↦ i * k
  set W := P.support.sup wt
  refine ⟨∑ v ∈ P.support, MvPolynomial.monomial v (P.coeff v * MvPolynomial.X 1 ^ (W - wt v)),
    ?_, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := MvPolynomial.support_nonempty.mpr hP
    intro h0
    have hc := congrArg (fun p : MvPolynomial ℕ Kqu ↦ p.coeff v₀) h0
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [hv])
        (fun h ↦ absurd hv₀ h), MvPolynomial.coeff_monomial] at hc
    simp only [↓reduceIte] at hc
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hv₀)
      (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)) (hc.trans (by simp))
  · have hterm : ∀ v ∈ P.support, MvPolynomial.aeval
        (fun a ↦ MvPowerSeries.X 1 ^ a * D a)
        (MvPolynomial.monomial v (P.coeff v * MvPolynomial.X 1 ^ (W - wt v))) =
        MvPowerSeries.X 1 ^ W * MvPolynomial.aeval D (MvPolynomial.monomial v (P.coeff v)) := by
      intro v hv
      have hwt : wt v ≤ W := Finset.le_sup (f := wt) hv
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_mul, map_pow,
        lowTD_algebraMap_X_one]
      have hprod : (v.prod fun i k ↦ (MvPowerSeries.X 1 ^ i * D i) ^ k) =
          MvPowerSeries.X 1 ^ wt v * v.prod fun i k ↦ D i ^ k := by
        simp only [Finsupp.prod, wt, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
          Finset.prod_pow_eq_pow_sum]
      rw [hprod, show W = (W - wt v) + wt v by omega, pow_add]
      simp only [Nat.add_sub_cancel]
      ring
    rw [map_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← P.as_sum]
    rw [show MvPolynomial.aeval D P = 0 from hPx, mul_zero]

/-- **Derivative conventions.** A relation among the `∂_u^a G` gives one among the `δ^a G`. -/
theorem lowTD_ADEu_of_ADEuOrd (G : MvPowerSeries (Fin 2) ℂ) (h : lowT_SatisfiesADEuOrd G) :
    lowT_SatisfiesADEu G := by
  obtain ⟨P, hP, hPx⟩ := h
  obtain ⟨Q, hQ, hQx⟩ := lowTD_rescale G P hP hPx
  refine ⟨MvPolynomial.aeval lowTD_phiX Q, fun h0 ↦ hQ (lowTD_phi_injective (by rw [h0,
    map_zero])), ?_⟩
  rw [MvPolynomial.comp_aeval_apply]
  simp only [lowTD_aeval_phiX]
  exact hQx

end Ising3D
