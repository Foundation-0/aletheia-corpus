import Ising.PaperII.ClosedForms.ZeroField.Jensen
import Ising.PaperII.ClosedForms.ZeroField.Monomial
import Ising.PaperII.ClosedForms.ZeroField.IsoSeries

/-!
# The isotropic zero-field line: exclusions from the non-holonomic partition function

Leaf file of stage NoGoB.

The general no-go theorem `ising3D_general_nogo` leaves one case open: an Onsager-type closed
form for the isotropic zero-field pressure `ψ(t) = log 2 - (3/2) log(1 - t²) + p(t²)`,
`t = tanh K` (`onsager_isoPressureSeries`). Excluding it outright is equivalent in difficulty to
the open non-D-finiteness of `p`. What IS proved is that the exponentials `e^{p}`, `G = e^{F}`
and the partition function per site `𝒵 = e^{ψ}` are not D-finite
(`modTwo_ising_not_isDFinite_closed`). This file collects every exclusion that this gives.

* **(B1)** `noGoB_isDFinite_exp_sum_log` (`NoGoBAlgLog.lean`): `exp(Σ_i λ_i log A_i)` is D-finite
  for algebraic `A_i`. Hence `ψ`, `p` and `F` are not algebraic-logarithmic
  (`noGoB_not_algLog_isoPressure`, `noGoB_not_algLog_p`, `noGoB_not_algLog_F`): no closed form
  `a + Σ_i λ_i log A_i` with `a` and the `A_i` algebraic functions.
* **(B2)** `noGoB_jensen` (`NoGoBJensen.lean`): for one coupling and ONE angle the torus mean of
  `log P` is `log b` with `b` algebraic (formal Jensen formula).
* **(B3)** `noGoB_algLog_of_singleIntegrals`: an Onsager-type formula in one coupling in which
  every integrand `P_i` depends on the `m` angles through one monomial `z^{v_i}`
  (`noGoB_OneMonomial`; in particular if `P_i` involves at most one angle variable) is a finite
  combination of SINGLE integrals of logarithms of polynomials; it is algebraic-logarithmic, and
  its exponential is D-finite (`noGoB_isDFinite_exp_singleIntegrals`). Consequently the isotropic
  zero-field pressure has no such formula (`noGoB_iso_not_singleIntegrals`,
  `noGoB_iso_not_oneAngleEach`), in particular none with a single angle `m = 1`
  (`noGoB_iso_not_oneAngle`), and neither has the reduced series `p`
  (`noGoB_p_not_singleIntegrals`).
* `noGoB_main` assembles the stage.

What remains open on this line: Onsager-type formulas for the isotropic zero-field pressure in
which some integrand has two independent angle exponents (`m ≥ 2`, genuinely multiple
integrals, as in Onsager's solution of the square lattice, which has `m = 2`).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## (B1) for the pressure series of the general no-go theorem -/

/-- **No closed form by logarithms of algebraic functions for the isotropic zero-field
pressure.** The series `ψ(t) = log 2 - (3/2) log(1 - t²) + p(t²)`, `t = tanh K`
(`onsager_isoPressureSeries`, with its coupling variable renamed), is not of the form
`a + Σ_i λ_i log A_i` with `a` and the `A_i` algebraic over `ℂ(t)`, `A_i(0) = 1`. -/
theorem noGoB_not_algLog_isoPressure :
    ¬ noGoB_AlgLog (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) := by
  rw [noGoB_iso_rename]
  exact noGoB_not_algLog_P

/-- The isotropic zero-field pressure series is not a constant plus a combination of logarithms
of algebraic series: the explicit form of `noGoB_not_algLog_isoPressure`. -/
theorem noGoB_iso_ne_sum_log {k : ℕ} (c : ℂ) (lam : Fin k → ℂ) (A : Fin k → ℂ⟦X⟧)
    (hA0 : ∀ i, PowerSeries.constantCoeff (A i) = 1) (hA : ∀ i, IsAlgebraic ℂ[X] (A i)) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries ≠
      PowerSeries.C c + ∑ i, lam i • PowerSeries.logOf (A i) := fun h ↦
  noGoB_not_algLog_isoPressure (h ▸ noGoB_algLog_of_logs c lam A hA0 hA)

/-- The isotropic zero-field pressure series is not algebraic over `ℂ(t)`. -/
theorem noGoB_isoPressure_not_isAlgebraic :
    ¬ IsAlgebraic ℂ[X]
      (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) := fun h ↦
  noGoB_not_algLog_isoPressure (noGoB_algLog_of_isAlgebraic h)

/-! ## (B3) Single integrals -/

/-- **Jensen formula for an integrand that depends on the angles through one monomial.** If `P`
(one coupling, `m` angles, `P(0, z) = 1`) depends on the angles through one monomial `z^v`, the
torus mean of `log P` is `log b` with `b ∈ 1 + tℂ⟦t⟧` algebraic over `ℂ[t]`. -/
theorem noGoB_torusMean_log_eq_logOf {m : ℕ} (P : MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (h : noGoB_OneMonomial P) :
    ∃ b : ℂ⟦X⟧, PowerSeries.constantCoeff b = 1 ∧ IsAlgebraic ℂ[X] b ∧
      MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (onsager_torusMean (onsager_log P)) =
        PowerSeries.logOf b := by
  obtain ⟨Q, hQ, hPQ⟩ := noGoB_reduce_oneMonomial P hP h
  obtain ⟨b, hb0, hb, hbQ⟩ := noGoB_jensen Q hQ
  exact ⟨b, hb0, hb, by rw [hPQ, hbQ]⟩

/-- **A combination of single integrals is algebraic-logarithmic.** Let
`F = c + Σ_i λ_i ⟨log P_i⟩` be an Onsager-type formula in one coupling with `m` angles in which
every `P_i` depends on the angles through one monomial. Then `F = c + Σ_i λ_i log b_i` with
algebraic `b_i`. -/
theorem noGoB_algLog_of_singleIntegrals {m k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) (h : ∀ i, noGoB_OneMonomial (P i)) :
    noGoB_AlgLog (MvPowerSeries.rename (fun _ : Fin 1 ↦ ())
      (MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)))) := by
  choose b hb0 hb hbP using fun i ↦ noGoB_torusMean_log_eq_logOf (P i) (hP i) (h i)
  have h2 : MvPowerSeries.rename (fun _ : Fin 1 ↦ ())
      (MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) =
      PowerSeries.C c + ∑ i, lam i • PowerSeries.logOf (b i) := by
    rw [map_add, MvPowerSeries.rename_C, map_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, hbP i]
  rw [h2]
  exact noGoB_algLog_of_logs c lam b hb0 hb

/-- **The exponential of a combination of single integrals is D-finite.** For an Onsager-type
formula `F = c + Σ_i λ_i ⟨log P_i⟩` in one coupling in which every `P_i` depends on the angles
through one monomial, `exp(F - c)` satisfies a nonzero linear differential equation with
polynomial coefficients. -/
theorem noGoB_isDFinite_exp_singleIntegrals {m k : ℕ} (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) (h : ∀ i, noGoB_OneMonomial (P i)) :
    IsDFinite ((PowerSeries.exp ℂ).subst (MvPowerSeries.rename (fun _ : Fin 1 ↦ ())
      (∑ i, lam i • onsager_torusMean (onsager_log (P i))))) := by
  choose b hb0 hb hbP using fun i ↦ noGoB_torusMean_log_eq_logOf (P i) (hP i) (h i)
  have h2 : MvPowerSeries.rename (fun _ : Fin 1 ↦ ())
      (∑ i, lam i • onsager_torusMean (onsager_log (P i))) =
      ∑ i, lam i • PowerSeries.logOf (b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hbP i]
  rw [h2]
  exact noGoB_isDFinite_exp_sum_log lam b hb0 hb

/-- **(B3) No formula by single integrals for the isotropic zero-field pressure.** The pressure
series `ψ(t) = log 2 - (3/2) log(1 - t²) + p(t²)`, `t = tanh K`, is not a constant plus a
finite `ℂ`-linear combination of torus means `(2π)^{-m} ∫ log P_i(t, e^{iθ}) dθ` in which every
`P_i` (polynomial in `t` with Laurent-polynomial coefficients in the `m` angles, `P_i(0, z) = 1`)
depends on the angles through one monomial. The data `(m, k, c, λ, P)` are those of
`OnsagerType`. -/
theorem noGoB_iso_not_singleIntegrals {m k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) (h : ∀ i, noGoB_OneMonomial (P i)) :
    onsager_isoPressureSeries ≠
      MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) := fun heq ↦
  noGoB_not_algLog_isoPressure (heq ▸ noGoB_algLog_of_singleIntegrals c lam P hP h)

/-- **(B3) No Onsager-type formula in which each integrand involves at most one angle.** The
isotropic zero-field pressure series is not a constant plus a combination of torus means of
`log P_i` in which every `P_i` involves at most one of the `m` angle variables (the torus mean
over the other angles is trivial). -/
theorem noGoB_iso_not_oneAngleEach {m k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1)
    (h1 : ∀ i, ∀ l l' : Fin m,
      noGoB_Involves (P i) l → noGoB_Involves (P i) l' → l = l') :
    onsager_isoPressureSeries ≠
      MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) :=
  noGoB_iso_not_singleIntegrals c lam P hP fun i ↦ noGoB_oneMonomial_of_involves (P i) (h1 i)

/-- **(B3) No Onsager-type formula with a single angle for the isotropic zero-field pressure.**
The case `m = 1` of the definition of `OnsagerType` is excluded for
`onsager_isoPressureSeries`. -/
theorem noGoB_iso_not_oneAngle {k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle 1))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) :
    onsager_isoPressureSeries ≠
      MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) :=
  noGoB_iso_not_oneAngleEach c lam P hP fun _ l l' _ _ ↦ Subsingleton.elim l l'

/-- No Onsager-type formula without angles (`m = 0`: a combination of logarithms of
polynomials in `t`) for the isotropic zero-field pressure. -/
theorem noGoB_iso_not_zeroAngles {k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle 0))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) :
    onsager_isoPressureSeries ≠
      MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) :=
  noGoB_iso_not_oneAngleEach c lam P hP fun _ l ↦ l.elim0

/-- **No formula by single integrals for the reduced series `p`.** The isotropic reduced
pressure series `p`, as a series in the single coupling `t_0 = tanh² K` (`onsager_gl_isoFin`),
is not a constant plus a combination of torus means of logarithms in which every integrand
depends on the angles through one monomial. -/
theorem noGoB_p_not_singleIntegrals {m k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) (h : ∀ i, noGoB_OneMonomial (P i)) :
    onsager_gl_isoFin ≠
      MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) := by
  intro heq
  have h2 := noGoB_algLog_of_singleIntegrals c lam P hP h
  rw [← heq, onsager_gl_rename_isoFin] at h2
  exact noGoB_not_algLog_p h2

/-- The form of `noGoB_iso_not_singleIntegrals` that mirrors the definition of `OnsagerType`:
there are no data `(m, k, c, λ, P)` as in `OnsagerType onsager_isoPressureSeries` in which every
`P_i` depends on the angles through one monomial. -/
theorem noGoB_iso_no_singleIntegral_onsagerType :
    ¬ ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
        (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m)),
      (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧ (∀ i, noGoB_OneMonomial (P i)) ∧
        onsager_isoPressureSeries =
          MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) := by
  rintro ⟨m, k, c, lam, P, hP, h, heq⟩
  exact noGoB_iso_not_singleIntegrals c lam P hP h heq

/-- Formulas of the excluded kind are of Onsager type: the data of
`noGoB_iso_no_singleIntegral_onsagerType` are data of `OnsagerType` with one more condition, so
the theorem excludes a subclass of the Onsager-type closed forms. -/
theorem noGoB_onsagerType_of_data {n m k : ℕ} (c : ℂ) (lam : Fin k → ℂ)
    (P : Fin k → MvPolynomial (Fin n) (onsager_Angle m))
    (hP : ∀ i, MvPolynomial.constantCoeff (P i) = 1) :
    OnsagerType (MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) :=
  ⟨m, k, c, lam, P, hP, rfl⟩

/-! ## The stage theorem -/

/-- **Stage NoGoB: the exclusions that the non-holonomicity of the partition function gives on
the isotropic zero-field line.**

1. The exponential of a combination of logarithms of algebraic series is D-finite.
2. Formal Jensen formula: for one coupling and one angle, the torus mean of `log P` is `log b`
   with `b` algebraic.
3. The pressure series `ψ` (in `t = tanh K`), the reduced series `p` (in `t = tanh² K`) and
   `F(z) = p(z²)` are not algebraic-logarithmic: no closed form `a + Σ_i λ_i log A_i` with `a`
   and the `A_i` algebraic functions.
4. The pressure series `ψ` has no Onsager-type formula in which every integrand depends on the
   angles through one monomial (no formula by single integrals).
5. In particular `ψ` has no Onsager-type formula in which every integrand involves at most one
   angle variable, and none with `m = 1` angle.
6. The reduced series `p` has no formula by single integrals either.

The case left open on this line is an Onsager-type formula for `ψ` (or `p`) in which some
integrand has two independent angle exponents. -/
theorem noGoB_main :
    (∀ (k : ℕ) (lam : Fin k → ℂ) (A : Fin k → ℂ⟦X⟧),
      (∀ i, PowerSeries.constantCoeff (A i) = 1) → (∀ i, IsAlgebraic ℂ[X] (A i)) →
        IsDFinite ((PowerSeries.exp ℂ).subst (∑ i, lam i • PowerSeries.logOf (A i)))) ∧
    (∀ P : MvPolynomial (Fin 1) (onsager_Angle 1), MvPolynomial.constantCoeff P = 1 →
      ∃ b : ℂ⟦X⟧, PowerSeries.constantCoeff b = 1 ∧ IsAlgebraic ℂ[X] b ∧
        MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (onsager_torusMean (onsager_log P)) =
          PowerSeries.logOf b) ∧
    (¬ noGoB_AlgLog (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
      ¬ noGoB_AlgLog (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
      ¬ noGoB_AlgLog artMerF) ∧
    (∀ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
      (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m)),
      (∀ i, MvPolynomial.constantCoeff (P i) = 1) → (∀ i, noGoB_OneMonomial (P i)) →
        onsager_isoPressureSeries ≠
          MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) ∧
    ((∀ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
      (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m)),
      (∀ i, MvPolynomial.constantCoeff (P i) = 1) →
      (∀ i, ∀ l l' : Fin m, noGoB_Involves (P i) l → noGoB_Involves (P i) l' → l = l') →
        onsager_isoPressureSeries ≠
          MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) ∧
      ∀ (k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
        (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle 1)),
        (∀ i, MvPolynomial.constantCoeff (P i) = 1) →
          onsager_isoPressureSeries ≠
            MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) ∧
    (∀ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
      (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m)),
      (∀ i, MvPolynomial.constantCoeff (P i) = 1) → (∀ i, noGoB_OneMonomial (P i)) →
        onsager_gl_isoFin ≠
          MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) :=
  ⟨fun _ lam A hA0 hA ↦ noGoB_isDFinite_exp_sum_log lam A hA0 hA, noGoB_jensen,
    ⟨noGoB_not_algLog_isoPressure, noGoB_not_algLog_p, noGoB_not_algLog_F⟩,
    fun _ _ c lam P hP h ↦ noGoB_iso_not_singleIntegrals c lam P hP h,
    ⟨fun _ _ c lam P hP h1 ↦ noGoB_iso_not_oneAngleEach c lam P hP h1,
      fun _ c lam P hP ↦ noGoB_iso_not_oneAngle c lam P hP⟩,
    fun _ _ c lam P hP h ↦ noGoB_p_not_singleIntegrals c lam P hP h⟩

end

end Ising3D
