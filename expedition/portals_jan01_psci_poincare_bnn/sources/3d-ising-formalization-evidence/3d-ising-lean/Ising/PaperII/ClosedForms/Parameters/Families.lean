import Ising.PaperII.ClosedForms.Parameters.Generic
import Ising.Shared.ClosedForms.Criteria.GeneralNoGo
import Ising.Shared.Lattice.Series.HtFreeEnergySymm
import Ising.Shared.Consequences.DifferentialEquations.RatioNoADE
import Ising.Shared.Consequences.DifferentialEquations.ExpNoADE
import Ising.Shared.Anisotropic.Domain.Partition
import Ising.Shared.LowTemperature.Expansion.Corollary
import Ising.Shared.MagneticField.Isotropic.Observables
import Ising.Shared.MagneticField.Planar.Main

/-!
# The no-go theorem, stage A4: families obtained by tying parameters

The general no-go theorem lists three couplings and a field, three couplings, two couplings
with `K_1 = K_2`, and one coupling and a field. This file adds the families that follow from
the closure of `OnsagerType` under monomial substitutions (`onsager_type_subst`) or from
theorems already in the library.

* **Low temperature or high field, couplings tied.** Every way of identifying couplings in the
  reduced pressure `f(μ, q_0, q_1, q_2)` of the general model which can be continued to the
  isotropic model in a field gives a series that is not of Onsager type
  (`noGoA_genFld_tied`). In particular two couplings and a field, for each of the three ways
  of choosing the equal pair (`noGoA_genFld_twoCouplings_not_onsagerType`).
* **High temperature, two couplings.** The pressure series is invariant under permutations of
  the three couplings (`noGoA_rename_pressureSeries`), so its restriction to each of the planes
  `K_1 = K_2`, `K_0 = K_1`, `K_0 = K_2`, with either numbering of the two remaining couplings,
  is not of Onsager type (`noGoA_pressure_tied`, `noGoA_pressure_planes_not_onsagerType`).
* **High temperature, the planes `tanh K_2 = c tanh K_1`.** For every `c ∈ ℂ` whose square is a
  positive rational number, `ψ(t_0, t_1, c t_1)` is not of Onsager type in `(t_0, t_1)`
  (`noGoA_pressure_ratioPlane_not_onsagerType`, from `transverseRatio_no_ADE`); `c = 1` is the
  plane `K_1 = K_2`.
* **Exponential observables with two couplings.** The bulk unit `e^{F(q, u)}` and the
  partition function per site `𝒵(q, u) = 2 e^{F} (1 - q)^{-1/2} (1 - u)^{-1}` of the
  high-temperature family `K_1 = K_2` (`noGoA_anisoBulkUnit_not_onsagerType`,
  `noGoA_anisoPartition_not_onsagerType`), and the normalised partition function per site
  `e^{f(q, u)}` at low temperature (`noGoA_lowTPartition_not_onsagerType`), are not of Onsager
  type.

Not covered by this file: the isotropic zero-field line at high temperature (all three
`tanh K_d` equal), where a formula of Onsager type would make `p` D-finite, which is open; rays
`t_1 = t_2 = c t_0` with `c` algebraic (the isotropic line is `c = 1`, the one-dimensional
chain is `c = 0`); planes `tanh K_2 = c tanh K_1` with `c²` not a positive rational (`c = 0`
is the square lattice, which has Onsager's closed form); and the isotropic low-temperature
line `q = u` at zero field.
-/

set_option autoImplicit false

open scoped PowerSeries

namespace Ising3D

open MvPowerSeries

/-! ## Low temperature or high field: tied couplings -/

/-- **Tied couplings in a field.** Let `σ` identify some of the four variables
`(μ, q_0, q_1, q_2) = (e^{-2h}, e^{-4K_0}, e^{-4K_1}, e^{-4K_2})` of the general model, in such a
way that a further identification `τ` leads to the isotropic model in a field
(`τ ∘ σ = ![0, 1, 1, 1]`: the field variable stays separate from the couplings). Then the
reduced pressure `f(x_{σ 0}, x_{σ 1}, x_{σ 2}, x_{σ 3})` is not of Onsager type. -/
theorem noGoA_genFld_tied {n : ℕ} (σ : Fin 4 → Fin n) (τ : Fin n → Fin 2)
    (h : τ ∘ σ = ![0, 1, 1, 1]) :
    ¬ OnsagerType (subst (fun j ↦ (X (σ j) : MvPowerSeries (Fin n) ℂ))
      (map (algebraMap ℚ ℂ) genFld_freeEnergy)) := by
  intro hT
  have h1 := onsager_type_subst τ (fun _ ↦ (1 : ℂ)) hT
  simp only [one_smul] at h1
  have e1 : (fun j ↦ (X (σ j) : MvPowerSeries (Fin n) ℂ)) = X ∘ σ := rfl
  have e2 : (fun j ↦ (X (τ j) : MvPowerSeries (Fin 2) ℂ)) = X ∘ τ := rfl
  rw [e1, e2, ← rename_eq_subst, ← rename_eq_subst, rename_rename, rename_eq_subst, h] at h1
  apply isoFld_not_onsagerType
  rw [← genFld_subst_diag]
  simp only [one_smul]
  exact h1

/-- **Two couplings and a field.** The reduced pressure of the model with two of the three
couplings equal and a magnetic field is not of Onsager type in the three variables
`(e^{-2h}, e^{-4K}, e^{-4K'})`: for `K_1 = K_2` (`f(μ, q, u, u)`), for `K_0 = K_1`
(`f(μ, q, q, u)`) and for `K_0 = K_2` (`f(μ, q, u, q)`). -/
theorem noGoA_genFld_twoCouplings_not_onsagerType :
    ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 2, 2] j) : MvPowerSeries (Fin 3) ℂ))
        (map (algebraMap ℚ ℂ) genFld_freeEnergy)) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 1, 2] j) : MvPowerSeries (Fin 3) ℂ))
        (map (algebraMap ℚ ℂ) genFld_freeEnergy)) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 2, 1] j) : MvPowerSeries (Fin 3) ℂ))
        (map (algebraMap ℚ ℂ) genFld_freeEnergy)) := by
  refine ⟨noGoA_genFld_tied _ ![0, 1, 1] ?_, noGoA_genFld_tied _ ![0, 1, 1] ?_,
    noGoA_genFld_tied _ ![0, 1, 1] ?_⟩ <;>
  · funext j
    fin_cases j <;> rfl

/-! ## High temperature: symmetry of the pressure series and the three planes -/

/-- Renaming the couplings commutes with the squaring substitution. -/
theorem noGoA_rename_sq_comm {n n' : ℕ} (g : Fin n → Fin n') (F : MvPowerSeries (Fin n) ℂ) :
    rename g (onsager_sq F) = onsager_sq (rename g F) := by
  have hsq : HasSubst (fun i : Fin n ↦ (X i : MvPowerSeries (Fin n) ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have hsq' : HasSubst (fun i : Fin n' ↦ (X i : MvPowerSeries (Fin n') ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have hg : HasSubst ((X : Fin n' → MvPowerSeries (Fin n') ℂ) ∘ g) := HasSubst.X_comp g
  rw [onsager_sq, onsager_sq, rename_eq_subst, rename_eq_subst,
    subst_comp_subst_apply hsq hg, subst_comp_subst_apply hg hsq']
  congr 1
  funext i
  rw [subst_pow hg, subst_X hg, Function.comp_apply, subst_X hsq']

/-- **Symmetry.** The pressure series `ψ(t_0, t_1, t_2)` is invariant under every permutation
of the three couplings. -/
theorem noGoA_rename_pressureSeries (π : Equiv.Perm (Fin 3)) :
    rename π onsager_pressureSeries = onsager_pressureSeries := by
  have hlog : ∀ d : Fin 3, rename π ((PowerSeries.log ℂ).subst
      (-(X d : MvPowerSeries (Fin 3) ℂ) ^ 2)) =
      (PowerSeries.log ℂ).subst (-(X (π d) : MvPowerSeries (Fin 3) ℂ) ^ 2) := fun d ↦ by
    rw [noGoA_rename_psSubst _ _ (by simp), map_neg, map_pow, rename_X]
  rw [onsager_pressureSeries, map_add, map_sub, rename_C, map_smul, map_sum,
    noGoA_rename_sq_comm, rename_map, isSymm₃_htFreeEnergy π]
  simp only [hlog]
  rw [Equiv.sum_comp π fun d ↦ (PowerSeries.log ℂ).subst
    (-(X d : MvPowerSeries (Fin 3) ℂ) ^ 2)]

/-- **Tied couplings at high temperature.** If the identification `τ` of the three couplings
with two becomes, after a permutation `π` of the three couplings and a renumbering `ρ` of the
two, the identification `K_1 = K_2`, then `ψ(t_{τ 0}, t_{τ 1}, t_{τ 2})` is not of Onsager
type. -/
theorem noGoA_pressure_tied (τ : Fin 3 → Fin 2) (π : Equiv.Perm (Fin 3)) (ρ : Fin 2 → Fin 2)
    (h : ρ ∘ τ ∘ π = ![0, 1, 1]) :
    ¬ OnsagerType (subst (fun j ↦ (X (τ j) : MvPowerSeries (Fin 2) ℂ))
      onsager_pressureSeries) := by
  intro hT
  have h1 := onsager_type_subst ρ (fun _ ↦ (1 : ℂ)) hT
  simp only [one_smul] at h1
  have e1 : (fun j ↦ (X (τ j) : MvPowerSeries (Fin 2) ℂ)) = X ∘ τ := rfl
  have e2 : (fun j ↦ (X (ρ j) : MvPowerSeries (Fin 2) ℂ)) = X ∘ ρ := rfl
  rw [e1, e2, ← rename_eq_subst, ← rename_eq_subst, ← noGoA_rename_pressureSeries π,
    rename_rename, rename_rename, rename_eq_subst, Function.comp_assoc, h] at h1
  exact isingPressure_not_onsagerType_plane h1

/-- **The three planes.** The pressure series restricted to the plane `K_0 = K_1`
(`ψ(t_0, t_0, t_1)`), to the plane `K_0 = K_2` (`ψ(t_0, t_1, t_0)`) and to the plane
`K_1 = K_2` with the two couplings numbered in the other order (`ψ(t_1, t_0, t_0)`) is not of
Onsager type in the two remaining couplings. -/
theorem noGoA_pressure_planes_not_onsagerType :
    ¬ OnsagerType (subst (fun j ↦ (X (![0, 0, 1] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 0] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![1, 0, 0] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) := by
  refine ⟨noGoA_pressure_tied _ (Equiv.swap 0 2) ![1, 0] ?_,
    noGoA_pressure_tied _ (Equiv.swap 0 1) ![1, 0] ?_,
    noGoA_pressure_tied _ (Equiv.refl _) ![1, 0] ?_⟩ <;>
  · funext j
    fin_cases j <;> rfl

/-! ## High temperature: the planes `tanh K_2 = c tanh K_1` -/

/-- The squared plane germ: `F^ρ(t_0², t_1²) = f(t_0², t_1², c² t_1²)` for `c² = ρ`. -/
theorem noGoA_sq_transverseRatio (ρ : ℚ) (c : ℂ) (hc : c ^ 2 = (ρ : ℂ)) :
    onsager_sq (map (algebraMap ℚ ℂ) (transverseRatio ρ)) =
      subst (fun i ↦ ((![1, 1, c] : Fin 3 → ℂ) i •
        (X ((![0, 1, 1] : Fin 3 → Fin 2) i) : MvPowerSeries (Fin 2) ℂ)) ^ 2) htFreeEnergy := by
  have hsq : HasSubst (fun i : Fin 2 ↦ (X i : MvPowerSeries (Fin 2) ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  rw [onsager_sq, onsager_gl_subst_map hsq, transverseRatio,
    subst_comp_subst_apply (hasSubst_transverseRatio ρ) hsq]
  congr 1
  funext i
  fin_cases i
  · simp [subst_X hsq]
  · simp [subst_X hsq]
  · have h1 : (C ρ * X 1 : MvPowerSeries (Fin 2) ℚ) = ρ • X 1 := (smul_eq_C_mul _ _).symm
    have h2 : subst (fun i : Fin 2 ↦ (X i : MvPowerSeries (Fin 2) ℂ) ^ 2)
        (ρ • (X 1 : MvPowerSeries (Fin 2) ℚ)) =
        ρ • subst (fun i : Fin 2 ↦ (X i : MvPowerSeries (Fin 2) ℂ) ^ 2)
          (X 1 : MvPowerSeries (Fin 2) ℚ) := subst_smul hsq ρ _
    simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.isValue]
    rw [h1, h2, subst_X hsq, smul_pow, hc, Rat.cast_smul_eq_qsmul]

/-- **The planes `tanh K_2 = c tanh K_1`.** For every `c ∈ ℂ` whose square is a positive
rational number `ρ`, the pressure series restricted to the plane `t_2 = c t_1`,
`ψ(t_0, t_1, c t_1)` as a series in the two couplings `t_0, t_1`, is not of Onsager type. The
case `c = 1` is the plane `K_1 = K_2`. -/
theorem noGoA_pressure_ratioPlane_not_onsagerType (c : ℂ) (ρ : ℚ) (hρ : 0 < ρ)
    (hc : c ^ 2 = (ρ : ℂ)) :
    ¬ OnsagerType (subst (![X 0, X 1, c • X 1] : Fin 3 → MvPowerSeries (Fin 2) ℂ)
      onsager_pressureSeries) := by
  intro h
  have hsub : (![X 0, X 1, c • X 1] : Fin 3 → MvPowerSeries (Fin 2) ℂ) =
      fun j ↦ (![1, 1, c] : Fin 3 → ℂ) j •
        (X ((![0, 1, 1] : Fin 3 → Fin 2) j) : MvPowerSeries (Fin 2) ℂ) := by
    funext j
    fin_cases j <;> simp
  rw [hsub] at h
  have h1 := onsager_gl_type_reduce (![0, 1, 1] : Fin 3 → Fin 2) ![1, 1, c] h
  rw [← noGoA_sq_transverseRatio ρ c hc] at h1
  exact transverseRatio_no_ADE ρ hρ (onsager_satisfiesADE₂_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) h1)))

/-- **Rational ratios.** For every nonzero rational number `r`, the pressure series restricted
to the plane `tanh K_2 = r tanh K_1` is not of Onsager type in the two remaining couplings. -/
theorem noGoA_pressure_ratPlane_not_onsagerType (r : ℚ) (hr : r ≠ 0) :
    ¬ OnsagerType (subst (![X 0, X 1, (r : ℂ) • X 1] : Fin 3 → MvPowerSeries (Fin 2) ℂ)
      onsager_pressureSeries) :=
  noGoA_pressure_ratioPlane_not_onsagerType (r : ℂ) (r ^ 2) (by positivity) (by push_cast; rfl)

/-! ## Criteria in two variables and exponential observables -/

/-- **Criterion in two variables.** A series `G(q, u)` that satisfies no algebraic differential
equation over `ℂ(q, u)` (in the jets `δ_u^a ∂_q^b G`) is not of Onsager type, in the variables
`(q, u)` or in their square roots. -/
theorem noGoA_not_type_of_not_ADE₂ {G : MvPowerSeries (Fin 2) ℂ} (h : ¬ SatisfiesADE₂ G) :
    ¬ OnsagerType G ∧ ¬ OnsagerType (onsager_sq G) :=
  ⟨fun hT ↦ h (onsager_satisfiesADE₂_of_eulerAnnihilated
      (onsager_eulerAnnihilated_of_type (by norm_num) hT)),
    fun hT ↦ h (onsager_satisfiesADE₂_of_eulerAnnihilated
      (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) hT)))⟩

/-- **Criterion in two variables, one derivative.** A series `G(q, u)` that satisfies no
algebraic differential equation in `u` alone over `ℂ(q, u)` is not of Onsager type, in the
variables `(q, u)` or in their square roots. -/
theorem noGoA_not_type_of_not_ADEu {G : MvPowerSeries (Fin 2) ℂ}
    (h : ¬ lowT_SatisfiesADEu G) : ¬ OnsagerType G ∧ ¬ OnsagerType (onsager_sq G) :=
  ⟨fun hT ↦ h (lowTO_ADEu_of_ode (onsager_ode_of_type hT 1)),
    fun hT ↦ h (lowTO_ADEu_of_ode (onsager_ode_of_sq 1 (onsager_ode_of_type hT 1)))⟩

/-- **The bulk unit with two couplings.** For the high-temperature family `K_1 = K_2`, the
bulk unit `e^{F(q, u)}`, `F(q, u) = f(q, u, u)`, is not of Onsager type in
`(q, u) = (tanh² K_0, tanh² K_⊥)`, nor in `(tanh K_0, tanh K_⊥)`. -/
theorem noGoA_anisoBulkUnit_not_onsagerType :
    ¬ OnsagerType ((PowerSeries.exp ℂ).subst (map (algebraMap ℚ ℂ) equalTransverse)) ∧
      ¬ OnsagerType
        (onsager_sq ((PowerSeries.exp ℂ).subst (map (algebraMap ℚ ℂ) equalTransverse))) :=
  noGoA_not_type_of_not_ADE₂ exp_equalTransverse_no_ADE

/-- **The partition function per site with two couplings.** For the high-temperature family
`K_1 = K_2`, the partition function per site
`𝒵(q, u) = e^{𝒫} = 2 e^{F} (1 - q)^{-1/2} (1 - u)^{-1}` (`comb_anisoPartition`) is not of
Onsager type in `(tanh² K_0, tanh² K_⊥)`, nor in `(tanh K_0, tanh K_⊥)`. -/
theorem noGoA_anisoPartition_not_onsagerType :
    ¬ OnsagerType comb_anisoPartition ∧ ¬ OnsagerType (onsager_sq comb_anisoPartition) :=
  noGoA_not_type_of_not_ADE₂ comb_anisoPartition_no_ADE

/-- **The partition function per site at low temperature.** The normalised partition function
per site `e^{f(q, u)}` of the plus-boundary model with `K_y = K_z` is not of Onsager type in
`(e^{-4K_x}, e^{-4K_⊥})`, nor in `(e^{-2K_x}, e^{-2K_⊥})`. -/
theorem noGoA_lowTPartition_not_onsagerType :
    ¬ OnsagerType (map (algebraMap ℚ ℂ) lowTC_partition) ∧
      ¬ OnsagerType (onsager_sq (map (algebraMap ℚ ℂ) lowTC_partition)) :=
  noGoA_not_type_of_not_ADEu lowTC_partition_not_ADEu

end Ising3D
