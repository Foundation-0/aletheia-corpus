import Ising.Shared.ClosedForms.Onsager.Bridge
import Ising.Shared.ClosedForms.Onsager.Closure
import Ising.Shared.ClosedForms.Onsager.ToADE

/-!
# The no-go theorem, stage A1: the generic criterion in one variable

A closed form of Onsager type in ONE coupling is D-finite. For `F : MvPowerSeries (Fin 1) ℂ`,

* `noGoA_isDFinite_of_type`: `OnsagerType F` implies that the power series `F(t)` in one
  variable (`MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F`) is D-finite (`IsDFinite`);
* `noGoA_satisfiesADE_of_type`: hence it satisfies an algebraic differential equation
  (`SatisfiesADE`);
* `noGoA_isDFinite_of_type_sq`, `noGoA_satisfiesADE_of_type_sq`: the same conclusions for `F` if
  only `F(t²)` (`onsager_sq F`) is of Onsager type.

The contrapositive is the criterion used by the later stages. A power series `G ∈ ℂ⟦t⟧` is
turned into a series in the single coupling `t_0` by `noGoA_ofPS` (the two passages are inverse
to each other: `noGoA_rename_ofPS`, `noGoA_ofPS_rename`), and

* `noGoA_not_type_of_not_isDFinite`, `noGoA_not_type_sq_of_not_isDFinite`: a series that is not
  D-finite is not of Onsager type, in the variable `t` or in the variable `s` with `t = s²`;
* `noGoA_not_type_of_not_ADE`, `noGoA_not_type_sq_of_not_ADE`: the same for a series that
  satisfies no algebraic differential equation;
* `noGoA_not_type_dressed`, `noGoA_not_type_sq_dressed`: the same after adding a constant and a
  multiple of the logarithm of a polynomial in the coupling (an elementary part), because these
  operations do not change the property of being of Onsager type
  (`noGoA_type_add_C_iff`, `noGoA_type_add_log_iff`, `noGoA_type_smul_iff`).

The proofs combine the bridge `onsager_eulerAnnihilated_of_type` (an Onsager-type series is
annihilated by a nonzero linear differential operator in Euler form), the parity transfer
`onsager_eulerAnnihilated_of_sq` and the Stirling rewriting
`onsager_isDFinite_of_eulerAnnihilated`.
-/

set_option autoImplicit false

open scoped PowerSeries

namespace Ising3D

/-! ## One variable: `ℂ⟦t⟧` and series in the single coupling of `Fin 1` -/

/-- A power series `G ∈ ℂ⟦t⟧` in one variable, viewed as a series in the single coupling `t_0`
of `Fin 1` (the type on which `OnsagerType` is defined): `[t_0^N] noGoA_ofPS G = [t^N] G`. -/
noncomputable def noGoA_ofPS (G : ℂ⟦X⟧) : MvPowerSeries (Fin 1) ℂ :=
  MvPowerSeries.rename (fun _ : Unit ↦ (0 : Fin 1)) G

/-- Passing from `ℂ⟦t⟧` to the single coupling of `Fin 1` and back is the identity. -/
theorem noGoA_rename_ofPS (G : ℂ⟦X⟧) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (noGoA_ofPS G) = G := by
  rw [noGoA_ofPS, MvPowerSeries.rename_rename]
  exact MvPowerSeries.rename_id_apply G

/-- Passing from the single coupling of `Fin 1` to `ℂ⟦t⟧` and back is the identity. -/
theorem noGoA_ofPS_rename (F : MvPowerSeries (Fin 1) ℂ) :
    noGoA_ofPS (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) = F := by
  let e : Fin 1 ↪ Unit := ⟨fun _ ↦ (), fun a b _ ↦ Subsingleton.elim a b⟩
  exact MvPowerSeries.rename_injective e (noGoA_rename_ofPS _)

/-- The coefficients of `noGoA_ofPS G`: `[t_0^N] noGoA_ofPS G = [t^N] G`. -/
theorem noGoA_coeff_ofPS (G : ℂ⟦X⟧) (N : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 N) (noGoA_ofPS G) = PowerSeries.coeff N G := by
  rw [← onsager_ade_coeff_rename, noGoA_rename_ofPS]

/-- Renaming commutes with the squaring substitution: the power series attached to `F(t_0²)`
is `G(t²)`, `G` the power series attached to `F` (`PowerSeries.expand 2`). -/
theorem noGoA_rename_sq (F : MvPowerSeries (Fin 1) ℂ) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (onsager_sq F) =
      PowerSeries.expand 2 two_ne_zero (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) := by
  ext N
  rw [onsager_ade_coeff_rename, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left k two_pos, onsager_ade_coeff_rename,
      show (Finsupp.single (0 : Fin 1) (2 * k)) = 2 • Finsupp.single 0 k by
        rw [Finsupp.smul_single, smul_eq_mul], onsager_coeff_sq_two_smul]
  · refine onsager_coeff_sq_of_odd F _ 0 ?_
    rw [Finsupp.single_eq_same]
    exact Nat.not_even_iff_odd.mp fun he ↦ h (even_iff_two_dvd.mp he)

/-- The squaring substitution on the series attached to `G ∈ ℂ⟦t⟧` gives the series attached
to `G(t²)`. -/
theorem noGoA_sq_ofPS (G : ℂ⟦X⟧) :
    onsager_sq (noGoA_ofPS G) = noGoA_ofPS (PowerSeries.expand 2 two_ne_zero G) := by
  rw [← noGoA_ofPS_rename (onsager_sq (noGoA_ofPS G)), noGoA_rename_sq, noGoA_rename_ofPS]

/-- A substitution of the couplings commutes with substitution into a power series in one
variable: `(φ ∘ g)(a) = φ ∘ (g(a))` for `g(0) = 0`. -/
theorem noGoA_subst_psSubst {σ τ : Type*} {a : σ → MvPowerSeries τ ℂ}
    (ha : MvPowerSeries.HasSubst a) (φ : ℂ⟦X⟧) {g : MvPowerSeries σ ℂ}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.subst a (φ.subst g) = φ.subst (MvPowerSeries.subst a g) := by
  have hg' : MvPowerSeries.HasSubst (fun _ : Unit ↦ g) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hg
  rw [PowerSeries.subst, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hg' ha]

/-- Renaming the variables commutes with substitution into a power series in one variable. -/
theorem noGoA_rename_psSubst {σ τ : Type*} (f : σ → τ) [Filter.TendstoCofinite f] (φ : ℂ⟦X⟧)
    {g : MvPowerSeries σ ℂ} (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.rename f (φ.subst g) = φ.subst (MvPowerSeries.rename f g) := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
    noGoA_subst_psSubst (MvPowerSeries.HasSubst.X_comp f) φ hg]

/-- `noGoA_ofPS` commutes with substitution into a power series in one variable. -/
theorem noGoA_ofPS_psSubst (φ : ℂ⟦X⟧) {g : ℂ⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    noGoA_ofPS (φ.subst g) = φ.subst (noGoA_ofPS g) :=
  noGoA_rename_psSubst _ φ hg

/-- `noGoA_ofPS` maps constants to constants. -/
theorem noGoA_ofPS_C (c : ℂ) : noGoA_ofPS (PowerSeries.C c) = MvPowerSeries.C c :=
  MvPowerSeries.rename_C _ c

/-- `noGoA_ofPS` maps the variable `t` to the coupling `t_0`. -/
theorem noGoA_ofPS_X : noGoA_ofPS PowerSeries.X = MvPowerSeries.X 0 :=
  MvPowerSeries.rename_X _ ()

/-! ## Onsager type implies D-finite -/

/-- **Onsager type implies D-finite (one variable).** If a series `F` in one coupling is of
Onsager type, then the power series `F(t)` is annihilated by a nonzero linear differential
operator with polynomial coefficients. -/
theorem noGoA_isDFinite_of_type {F : MvPowerSeries (Fin 1) ℂ} (h : OnsagerType F) :
    IsDFinite (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) :=
  onsager_isDFinite_of_eulerAnnihilated (onsager_eulerAnnihilated_of_type one_pos h)

/-- **Onsager type implies an algebraic differential equation (one variable).** -/
theorem noGoA_satisfiesADE_of_type {F : MvPowerSeries (Fin 1) ℂ} (h : OnsagerType F) :
    SatisfiesADE (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) :=
  onsager_ade_satisfiesADE_of_isDFinite (noGoA_isDFinite_of_type h)

/-- **The squaring substitution.** If `F(t²)` is of Onsager type in `t`, then `F` is
D-finite. -/
theorem noGoA_isDFinite_of_type_sq {F : MvPowerSeries (Fin 1) ℂ}
    (h : OnsagerType (onsager_sq F)) :
    IsDFinite (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) :=
  onsager_isDFinite_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type one_pos h))

/-- If `F(t²)` is of Onsager type in `t`, then `F` satisfies an algebraic differential
equation. -/
theorem noGoA_satisfiesADE_of_type_sq {F : MvPowerSeries (Fin 1) ℂ}
    (h : OnsagerType (onsager_sq F)) :
    SatisfiesADE (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) F) :=
  onsager_ade_satisfiesADE_of_isDFinite (noGoA_isDFinite_of_type_sq h)

/-! ## Elementary parts do not matter -/

/-- Adding a constant does not change the property of being of Onsager type. -/
theorem noGoA_type_add_C_iff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) (c : ℂ) :
    OnsagerType (F + MvPowerSeries.C c) ↔ OnsagerType F := by
  refine ⟨fun h ↦ ?_, fun h ↦ onsager_type_add_C h c⟩
  have h1 := onsager_type_add_C h (-c)
  rwa [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero] at h1

/-- Adding a multiple of the logarithm of a polynomial `Q` in the couplings with `Q(0) = 1`
does not change the property of being of Onsager type. -/
theorem noGoA_type_add_log_iff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) (μ : ℂ) :
    OnsagerType (F + μ • (PowerSeries.log ℂ).subst ((Q : MvPowerSeries (Fin n) ℂ) - 1)) ↔
      OnsagerType F := by
  refine ⟨fun h ↦ ?_, fun h ↦ onsager_type_add_log h Q hQ μ⟩
  have h1 := onsager_type_add_log h Q hQ (-μ)
  rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h1

/-- A scalar multiple of a series of Onsager type is of Onsager type. -/
theorem noGoA_type_smul {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (h : OnsagerType F) (a : ℂ) :
    OnsagerType (a • F) := by
  obtain ⟨m, k, c, lam, P, hP, rfl⟩ := h
  refine ⟨m, k, a * c, fun i ↦ a * lam i, P, hP, ?_⟩
  rw [smul_add, Finset.smul_sum, MvPowerSeries.smul_eq_C_mul, ← map_mul]
  simp only [smul_smul]

/-- Multiplying by a nonzero scalar does not change the property of being of Onsager type. -/
theorem noGoA_type_smul_iff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) {a : ℂ} (ha : a ≠ 0) :
    OnsagerType (a • F) ↔ OnsagerType F := by
  refine ⟨fun h ↦ ?_, fun h ↦ noGoA_type_smul h a⟩
  have h1 := noGoA_type_smul h a⁻¹
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1

/-! ## The criterion -/

/-- **Criterion.** A power series in one variable that is not D-finite is not of Onsager
type. -/
theorem noGoA_not_type_of_not_isDFinite {G : ℂ⟦X⟧} (h : ¬ IsDFinite G) :
    ¬ OnsagerType (noGoA_ofPS G) := fun hT ↦ by
  have h1 := noGoA_isDFinite_of_type hT
  rw [noGoA_rename_ofPS] at h1
  exact h h1

/-- **Criterion, squared variable.** If `G` is not D-finite, then `G(s²)` is not of Onsager
type as a series in `s`. -/
theorem noGoA_not_type_sq_of_not_isDFinite {G : ℂ⟦X⟧} (h : ¬ IsDFinite G) :
    ¬ OnsagerType (onsager_sq (noGoA_ofPS G)) := fun hT ↦ by
  have h1 := noGoA_isDFinite_of_type_sq hT
  rw [noGoA_rename_ofPS] at h1
  exact h h1

/-- **Criterion, differentially algebraic form.** A power series in one variable that
satisfies no algebraic differential equation is not of Onsager type. -/
theorem noGoA_not_type_of_not_ADE {G : ℂ⟦X⟧} (h : ¬ SatisfiesADE G) :
    ¬ OnsagerType (noGoA_ofPS G) :=
  noGoA_not_type_of_not_isDFinite fun hD ↦ h (onsager_ade_satisfiesADE_of_isDFinite hD)

/-- If `G` satisfies no algebraic differential equation, then `G(s²)` is not of Onsager type as
a series in `s`. -/
theorem noGoA_not_type_sq_of_not_ADE {G : ℂ⟦X⟧} (h : ¬ SatisfiesADE G) :
    ¬ OnsagerType (onsager_sq (noGoA_ofPS G)) :=
  noGoA_not_type_sq_of_not_isDFinite fun hD ↦ h (onsager_ade_satisfiesADE_of_isDFinite hD)

/-- **Criterion with an elementary part.** If `G` is not D-finite, then
`c + μ log Q(t) + G(t)` is not of Onsager type, for every constant `c`, every `μ ∈ ℂ` and every
polynomial `Q` in the coupling with `Q(0) = 1`. -/
theorem noGoA_not_type_dressed {G : ℂ⟦X⟧} (h : ¬ IsDFinite G) (c μ : ℂ)
    (Q : MvPolynomial (Fin 1) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) :
    ¬ OnsagerType (noGoA_ofPS G + MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst ((Q : MvPowerSeries (Fin 1) ℂ) - 1)) := by
  rw [noGoA_type_add_log_iff _ Q hQ, noGoA_type_add_C_iff]
  exact noGoA_not_type_of_not_isDFinite h

/-- **Criterion with an elementary part, squared variable.** If `G` is not D-finite, then
`c + μ log Q(s) + G(s²)` is not of Onsager type as a series in `s`. -/
theorem noGoA_not_type_sq_dressed {G : ℂ⟦X⟧} (h : ¬ IsDFinite G) (c μ : ℂ)
    (Q : MvPolynomial (Fin 1) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) :
    ¬ OnsagerType (onsager_sq (noGoA_ofPS G) + MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst ((Q : MvPowerSeries (Fin 1) ℂ) - 1)) := by
  rw [noGoA_type_add_log_iff _ Q hQ, noGoA_type_add_C_iff]
  exact noGoA_not_type_sq_of_not_isDFinite h

/-- **The elementary part of a high-temperature pressure does not matter.** For a series `F`
in one coupling `s` and constants `c, μ`, the series `c + μ ln(1 - s²) + F` is of Onsager type
if and only if `F` is. -/
theorem noGoA_type_add_elem_iff (F : MvPowerSeries (Fin 1) ℂ) (c μ : ℂ) :
    OnsagerType (MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
      F) ↔ OnsagerType F := by
  have hQ : MvPolynomial.constantCoeff (1 - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℂ) = 1 := by
    simp
  have hcoe : ((1 - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℂ) : MvPowerSeries (Fin 1) ℂ) - 1 =
      -(MvPowerSeries.X 0) ^ 2 := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one, map_pow,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    ring
  have h1 := noGoA_type_add_log_iff (F + MvPowerSeries.C c) _ hQ μ
  rw [hcoe, noGoA_type_add_C_iff] at h1
  rw [← h1]
  refine iff_of_eq (congrArg OnsagerType ?_)
  abel

/-- **Criterion for a pressure in the variable `s`, `t = s²`.** If `G` is not D-finite, then
`c + μ ln(1 - s²) + G(s²)` is not of Onsager type as a series in `s`, for all constants `c` and
`μ`. (A high-temperature pressure in `s = tanh K` has this shape, with `G` its reduced part in
`t = tanh² K`.) -/
theorem noGoA_not_type_sq_log {G : ℂ⟦X⟧} (h : ¬ IsDFinite G) (c μ : ℂ) :
    ¬ OnsagerType (MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
      onsager_sq (noGoA_ofPS G)) := by
  rw [noGoA_type_add_elem_iff]
  exact noGoA_not_type_sq_of_not_isDFinite h

end Ising3D
