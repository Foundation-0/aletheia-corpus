import Ising.Shared.Arithmetic.MeromorphicFunctions.DifferentialAlgebra
import Ising.Shared.Pressure.LeeYang.LeeYangCoeff
import Ising.Shared.Isotropic.Partition.PartitionSeries

/-!
# Closed forms by logarithms of algebraic functions (stage NoGoB, part B1)

A power series `F ∈ ℂ⟦t⟧` is *algebraic-logarithmic* (`noGoB_AlgLog F`) if
`F = a + Σ_i λ_i log A_i` for finitely many complex numbers `λ_i`, an algebraic series `a` and
algebraic series `A_i` with `A_i(0) = 1` (algebraic over `ℂ[t]`, equivalently over `ℂ(t)`; `log`
is the formal logarithm `PowerSeries.logOf`). The class contains the constants plus combinations
of logarithms of algebraic series (`a` a constant) and the algebraic series (no logarithm).

* `noGoB_isAlgebraic_derivative_of_algLog`: the derivative of such an `F` is algebraic,
  `F' = a' + Σ_i λ_i A_i' / A_i`.
* `noGoB_isDFinite_exp_sum_log`: `exp(Σ_i λ_i log A_i)` is D-finite; it solves `y' = h y` with
  the algebraic coefficient `h = Σ_i λ_i A_i' / A_i`, so all its derivatives lie in a
  finite-dimensional space over `ℂ(t)` (`artMer_isDFinite_of_derivative_eq_mul`).
  `noGoB_isDFinite_exp_algLog` is the same for the whole class, after removing the constant
  term.
* Since the exponentials `e^{p}`, `G = e^{F}` and `𝒵 = e^{P}` of the isotropic zero-field model
  are not D-finite (`modTwo_ising_not_isDFinite_closed`), none of the series `p(t)`
  (`t = tanh² K`), `F(z) = p(z²)` and `P(z) = log 2 - (3/2) log(1 - z²) + F(z)` (`z = tanh K`) is
  algebraic-logarithmic, their derivatives are not algebraic, and they are not algebraic
  (`noGoB_not_algLog_p`, `noGoB_not_algLog_F`, `noGoB_not_algLog_P` and the companions
  `noGoB_derivative_p_not_isAlgebraic`, …).

The pressure series `onsager_isoPressureSeries` of the general no-go theorem is identified with
`P` in `NoGoBIsoSeries.lean`; the statements for it are in `NoGoBMain.lean`.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## The class of algebraic-logarithmic series -/

/-- **Algebraic-logarithmic closed form.** `F = a + Σ_i λ_i log A_i` with `a` and the `A_i`
algebraic over `ℂ[t]`, `A_i(0) = 1`, and complex numbers `λ_i`. -/
def noGoB_AlgLog (F : ℂ⟦X⟧) : Prop :=
  ∃ (k : ℕ) (a : ℂ⟦X⟧) (lam : Fin k → ℂ) (A : Fin k → ℂ⟦X⟧),
    IsAlgebraic ℂ[X] a ∧ (∀ i, PowerSeries.constantCoeff (A i) = 1) ∧
      (∀ i, IsAlgebraic ℂ[X] (A i)) ∧ F = a + ∑ i, lam i • PowerSeries.logOf (A i)

/-- A constant series is algebraic over `ℂ[t]`. -/
theorem noGoB_isAlgebraic_C (c : ℂ) : IsAlgebraic ℂ[X] (PowerSeries.C c : ℂ⟦X⟧) := by
  have h : (PowerSeries.C c : ℂ⟦X⟧) = algebraMap ℂ[X] ℂ⟦X⟧ (Polynomial.C c) := by
    rw [artMer_algebraMap_eq_coe, Polynomial.coe_C]
  rw [h]
  exact isAlgebraic_algebraMap _

/-- A complex multiple of an algebraic series is algebraic. -/
theorem noGoB_isAlgebraic_smul {x : ℂ⟦X⟧} (hx : IsAlgebraic ℂ[X] x) (c : ℂ) :
    IsAlgebraic ℂ[X] (c • x) := by
  rw [PowerSeries.smul_eq_C_mul]
  exact (noGoB_isAlgebraic_C c).mul hx

/-- A finite sum of algebraic series is algebraic. -/
theorem noGoB_isAlgebraic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧)
    (hf : ∀ i ∈ s, IsAlgebraic ℂ[X] (f i)) : IsAlgebraic ℂ[X] (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsAlgebraic ℂ[X]) (fun _ _ ha hb ↦ ha.add hb) isAlgebraic_zero hf

/-- An algebraic series is algebraic-logarithmic (no logarithm). -/
theorem noGoB_algLog_of_isAlgebraic {F : ℂ⟦X⟧} (h : IsAlgebraic ℂ[X] F) : noGoB_AlgLog F :=
  ⟨0, F, Fin.elim0, Fin.elim0, h, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- A constant plus a combination of logarithms of algebraic series with constant term `1` is
algebraic-logarithmic. -/
theorem noGoB_algLog_of_logs {k : ℕ} (c : ℂ) (lam : Fin k → ℂ) (A : Fin k → ℂ⟦X⟧)
    (hA0 : ∀ i, PowerSeries.constantCoeff (A i) = 1) (hA : ∀ i, IsAlgebraic ℂ[X] (A i)) :
    noGoB_AlgLog (PowerSeries.C c + ∑ i, lam i • PowerSeries.logOf (A i)) :=
  ⟨k, PowerSeries.C c, lam, A, noGoB_isAlgebraic_C c, hA0, hA, rfl⟩

/-- Adding an algebraic series to an algebraic-logarithmic series gives an
algebraic-logarithmic series. -/
theorem noGoB_algLog_add_isAlgebraic {F : ℂ⟦X⟧} (hF : noGoB_AlgLog F) {a : ℂ⟦X⟧}
    (ha : IsAlgebraic ℂ[X] a) : noGoB_AlgLog (F + a) := by
  obtain ⟨k, a₀, lam, A, ha₀, hA0, hA, rfl⟩ := hF
  exact ⟨k, a₀ + a, lam, A, ha₀.add ha, hA0, hA, by ring⟩

/-! ## Derivatives and exponentials -/

/-- The logarithmic derivative `(log A)' = A'/A` of an algebraic series `A` with `A(0) = 1` is
algebraic. -/
theorem noGoB_isAlgebraic_derivative_logOf (A : ℂ⟦X⟧) (hA0 : PowerSeries.constantCoeff A = 1)
    (hA : IsAlgebraic ℂ[X] A) : IsAlgebraic ℂ[X] (d⁄dX (PowerSeries.logOf A)) := by
  have hne : A ≠ 0 := fun h ↦ by simp [h] at hA0
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) hA ?_
  rw [mul_comm, derivative_logOf_mul_self A hA0]
  exact artMer_isAlgebraic_derivative A hA

/-- **The derivative of an algebraic-logarithmic series is algebraic**:
`(a + Σ_i λ_i log A_i)' = a' + Σ_i λ_i A_i'/A_i`. -/
theorem noGoB_isAlgebraic_derivative_of_algLog {F : ℂ⟦X⟧} (h : noGoB_AlgLog F) :
    IsAlgebraic ℂ[X] (d⁄dX F) := by
  obtain ⟨k, a, lam, A, ha, hA0, hA, rfl⟩ := h
  rw [map_add, map_sum]
  refine (artMer_isAlgebraic_derivative a ha).add (noGoB_isAlgebraic_sum _ _ fun i _ ↦ ?_)
  rw [Derivation.map_smul]
  exact noGoB_isAlgebraic_smul (noGoB_isAlgebraic_derivative_logOf (A i) (hA0 i) (hA i)) _

/-- If `F(0) = 0` and `F'` is algebraic, then `e^F` is D-finite: it solves `y' = F' y`. -/
theorem noGoB_isDFinite_exp_of_isAlgebraic_derivative (F : ℂ⟦X⟧)
    (hF0 : PowerSeries.constantCoeff F = 0) (hF : IsAlgebraic ℂ[X] (d⁄dX F)) :
    IsDFinite ((PowerSeries.exp ℂ).subst F) := by
  have hs : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF0
  refine artMer_isDFinite_of_derivative_eq_mul (d⁄dX F) _ hF ?_
  rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp, mul_comm]

/-- The constant term of a combination of logarithms of series with constant term `1` is `0`. -/
theorem noGoB_constantCoeff_sum_log {k : ℕ} (lam : Fin k → ℂ) (A : Fin k → ℂ⟦X⟧)
    (hA0 : ∀ i, PowerSeries.constantCoeff (A i) = 1) :
    PowerSeries.constantCoeff (∑ i, lam i • PowerSeries.logOf (A i)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf (hA0 i),
    smul_zero]

/-- **(B1) The exponential of a combination of logarithms of algebraic series is D-finite.**
For `A_1, …, A_k ∈ ℂ⟦t⟧` algebraic over `ℂ[t]` with `A_i(0) = 1` and `λ_i ∈ ℂ`, the series
`exp(Σ_i λ_i log A_i)` (the formal `Π_i A_i^{λ_i}`) satisfies a nonzero linear differential
equation with polynomial coefficients. -/
theorem noGoB_isDFinite_exp_sum_log {k : ℕ} (lam : Fin k → ℂ) (A : Fin k → ℂ⟦X⟧)
    (hA0 : ∀ i, PowerSeries.constantCoeff (A i) = 1) (hA : ∀ i, IsAlgebraic ℂ[X] (A i)) :
    IsDFinite ((PowerSeries.exp ℂ).subst (∑ i, lam i • PowerSeries.logOf (A i))) := by
  refine noGoB_isDFinite_exp_of_isAlgebraic_derivative _
    (noGoB_constantCoeff_sum_log lam A hA0) ?_
  have h := noGoB_isAlgebraic_derivative_of_algLog (noGoB_algLog_of_logs 0 lam A hA0 hA)
  rwa [map_zero, zero_add] at h

/-- **The exponential of an algebraic-logarithmic series is D-finite**, once the constant term
is removed: `exp(F - F(0))` is D-finite for `F = a + Σ_i λ_i log A_i`. -/
theorem noGoB_isDFinite_exp_algLog {F : ℂ⟦X⟧} (h : noGoB_AlgLog F) :
    IsDFinite ((PowerSeries.exp ℂ).subst (F - PowerSeries.C (PowerSeries.constantCoeff F))) := by
  refine noGoB_isDFinite_exp_of_isAlgebraic_derivative _ (by simp) ?_
  rw [map_sub, PowerSeries.derivative_C, sub_zero]
  exact noGoB_isAlgebraic_derivative_of_algLog h

/-- A complex multiple of a D-finite series is D-finite. -/
theorem noGoB_isDFinite_C_mul (c : ℂ) {y : ℂ⟦X⟧} (hy : IsDFinite y) :
    IsDFinite (PowerSeries.C c * y) :=
  hasseObs_isDFinite_mul (artMer_isDFinite_of_isAlgebraic _ (noGoB_isAlgebraic_C c)) hy

/-! ## The isotropic zero-field model -/

/-- The formal exponential commutes with the extension of coefficients from `ℚ` to `ℂ`. -/
theorem noGoB_exp_subst_map {f : ℚ⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) :
    ((PowerSeries.exp ℂ).subst (PowerSeries.map (algebraMap ℚ ℂ) f) : ℂ⟦X⟧) =
      PowerSeries.map (algebraMap ℚ ℂ) ((PowerSeries.exp ℚ).subst f) := by
  rw [← PowerSeries.map_exp (algebraMap ℚ ℂ)]
  exact (PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hf)
    (PowerSeries.exp ℚ)).symm

/-- The series `e^{p}` (in `t = tanh² K`) is not D-finite, in the form `exp(p)` with the formal
exponential over `ℂ`. -/
theorem noGoB_exp_p_not_isDFinite :
    ¬ IsDFinite ((PowerSeries.exp ℂ).subst
      (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) := by
  obtain ⟨E, -, hE, hnot, -, -⟩ := modTwo_ising_not_isDFinite_closed
  have hmap : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.map (Int.castRingHom ℚ) E) =
      PowerSeries.map (Int.castRingHom ℂ) E := by
    ext n
    simp
  rw [noGoB_exp_subst_map constantCoeff_isotropicSeries, hE, hmap]
  exact hnot

/-- The derivative `p'` of the isotropic series `p(t)`, `t = tanh² K`, is not algebraic. -/
theorem noGoB_derivative_p_not_isAlgebraic :
    ¬ IsAlgebraic ℂ[X] (d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) := fun h ↦
  noGoB_exp_p_not_isDFinite (noGoB_isDFinite_exp_of_isAlgebraic_derivative _
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries, map_zero]) h)

/-- **No closed form by logarithms of algebraic functions for `p`.** The isotropic reduced
pressure series `p(t)`, `t = tanh² K`, is not of the form `a + Σ_i λ_i log A_i` with `a` and the
`A_i` algebraic. -/
theorem noGoB_not_algLog_p :
    ¬ noGoB_AlgLog (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := fun h ↦
  noGoB_derivative_p_not_isAlgebraic (noGoB_isAlgebraic_derivative_of_algLog h)

/-- The series `p(t)`, `t = tanh² K`, is not algebraic over `ℂ(t)`. -/
theorem noGoB_p_not_isAlgebraic :
    ¬ IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := fun h ↦
  noGoB_not_algLog_p (noGoB_algLog_of_isAlgebraic h)

/-- **No closed form by logarithms of algebraic functions for `F`.** The reduced free energy
`F(z) = p(z²)`, `z = tanh K`, is not algebraic-logarithmic: its derivative `H` is not algebraic
(`artMer_not_algebraic`, from `G' = H G` and the non-D-finiteness of `G = e^F`). -/
theorem noGoB_not_algLog_F : ¬ noGoB_AlgLog artMerF := fun h ↦
  artMer_not_algebraic.2.1 (noGoB_isAlgebraic_derivative_of_algLog h)

/-- The constant term of the pressure series is `P(0) = log 2`. -/
theorem noGoB_constantCoeff_P : PowerSeries.constantCoeff artMerP = (Real.log 2 : ℂ) := by
  have h := congrArg (PowerSeries.constantCoeff (R := ℂ)) artMer_map_PQ
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, combQI_constantCoeff_PQ, map_zero, map_sub,
    PowerSeries.constantCoeff_C] at h
  exact (sub_eq_zero.mp h.symm)

/-- If the pressure series `P` were algebraic-logarithmic, the partition function per site
`𝒵 = e^P = e^{log 2} · exp(P - log 2)` would be D-finite. -/
theorem noGoB_isDFinite_Z_of_algLog_P (h : noGoB_AlgLog artMerP) : IsDFinite combQI_Z := by
  have h1 := noGoB_isDFinite_exp_algLog h
  rw [noGoB_constantCoeff_P] at h1
  rw [combQI_Z_eq_exp]
  exact noGoB_isDFinite_C_mul _ h1

/-- The partition function per site `𝒵 = e^P` is not D-finite (Theorem `thm:nonhol` for the
named series `combQI_Z`). -/
theorem noGoB_Z_not_isDFinite : ¬ IsDFinite combQI_Z := by
  obtain ⟨E, -, hE, -, -, hZ⟩ := modTwo_ising_not_isDFinite_closed
  rw [← artMer_G_eq E hE] at hZ
  exact hZ combQI_Z combQI_Z_sq

/-- **No closed form by logarithms of algebraic functions for the pressure.** The pressure
series `P(z) = log 2 - (3/2) log(1 - z²) + F(z)` of the isotropic zero-field model, `z = tanh K`,
is not of the form `a + Σ_i λ_i log A_i` with `a` and the `A_i` algebraic: otherwise the
partition function per site `𝒵 = e^P` would be D-finite. -/
theorem noGoB_not_algLog_P : ¬ noGoB_AlgLog artMerP := fun h ↦
  noGoB_Z_not_isDFinite (noGoB_isDFinite_Z_of_algLog_P h)

/-- The pressure series `P(z)` is not algebraic over `ℂ(z)`. -/
theorem noGoB_P_not_isAlgebraic : ¬ IsAlgebraic ℂ[X] artMerP := fun h ↦
  noGoB_not_algLog_P (noGoB_algLog_of_isAlgebraic h)

/-- The derivative of the pressure `P(z) = log 2 - (3/2) log(1 - z²) + F(z)` is not algebraic:
it is `3z/(1 - z²) + H` with `H = F'` not algebraic. -/
theorem noGoB_derivative_P_not_isAlgebraic : ¬ IsAlgebraic ℂ[X] (d⁄dX artMerP) := by
  intro h
  have h0 : d⁄dX artMerP = d⁄dX (artMerP - PowerSeries.C (Real.log 2 : ℂ)) := by
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  rw [h0, artMer_derivative_P] at h
  have h1 := h.sub artMer_isAlgebraic_three_X_geomEven
  rw [add_sub_cancel_left] at h1
  exact artMer_not_algebraic.2.1 h1

/-- **The general principle.** A series `F` whose exponential `exp(F - F(0))` is not D-finite
is not algebraic-logarithmic. -/
theorem noGoB_not_algLog_of_not_isDFinite_exp {F : ℂ⟦X⟧}
    (h : ¬ IsDFinite ((PowerSeries.exp ℂ).subst
      (F - PowerSeries.C (PowerSeries.constantCoeff F)))) : ¬ noGoB_AlgLog F := fun hF ↦
  h (noGoB_isDFinite_exp_algLog hF)

end

end Ising3D
