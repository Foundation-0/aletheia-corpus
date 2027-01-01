import Ising.PaperII.ClosedForms.Parameters.Generic
import Ising.Shared.ClosedForms.Onsager.Isotropic
import Ising.Shared.Isotropic.Partition.PartitionSeries
import Ising.Shared.Theta.CharacteristicTwo.Final

/-!
# The no-go theorem, stage A2: observables of the isotropic zero-field model

The isotropic zero-field model has the single coupling `K`; `z = tanh K`, `t = z²`. Its pressure
series is `ψ(z) = ln 2 - (3/2) ln(1 - z²) + F(z)` with `F(z) = p(z²)`
(`onsager_isoPressureSeries`, `noGoA_isoPressure_eq`). Whether `ψ` (equivalently `F`, or `p`) is
of Onsager type is the one case that the general no-go theorem leaves open: it would make `p`
D-finite. The library proves that three EXPONENTIAL observables are not D-finite
(`modTwo_ising_not_isDFinite_closed`, Theorem `thm:nonhol` of the combined manuscript). By the
criterion of stage A1 they are therefore not of Onsager type, without any hypothesis:

* `noGoA_isoExpP = e^{p(t)}`, in the variable `t = tanh² K` (`noGoA_isoExpP_not_onsagerType`);
* `noGoA_isoBulkUnit = G(z) = e^{F(z)} = e^{p(z²)}`, the bulk unit, in the variable `z = tanh K`
  (`noGoA_isoBulkUnit_not_onsagerType`);
* `noGoA_isoPartition = 𝒵(z) = e^{ψ(z)} = 2 (1 - z²)^{-3/2} G(z)`, the partition function per
  site (`noGoA_isoPartition_not_onsagerType`), and every other solution of
  `𝒵² (1 - z²)³ = 4 G²` (`noGoA_isoPartition_branch_not_onsagerType`).

Each observable is a series in the single coupling of `Fin 1`, obtained by `noGoA_ofPS` from the
library's power series (`combQI_Z`, `artMerG`, and the series of the root theorem
`exp_isotropicSeries_not_isDFinite`). The bridges to the definitions of the Onsager files:

* `noGoA_rename_isoPressure`: the power series attached to `onsager_isoPressureSeries` is the
  pressure `P = artMerP` of the partition-function files;
* `noGoA_isoPartition_eq_exp`: `𝒵 = 2 exp(ψ - ln 2)`, the exponential of the isotropic pressure
  series (`e^{ln 2} = 2`);
* `noGoA_isoBulkUnit_eq_exp`, `noGoA_isoExpP_eq_exp`: `G = exp(F)` with `F = p(t_0²)`, and
  `e^{p} = exp(p)` with `p = onsager_gl_isoFin`;
* `noGoA_isoBulkUnit_eq_sq`: `G(z) = (e^{p})(z²)`;
* `noGoA_isoPartition_sq_eq`: `𝒵² (1 - z²)³ = 4 G²`.

These statements do not decide whether `ψ` itself is of Onsager type: the exponential of a
D-finite series need not be D-finite. The open case is recorded in three equivalent or
stronger forms (`noGoA_isoPressure_type_iff`, `noGoA_iso_open_case`): `ψ(z)`, its reduced part
`F(z) = p(z²)`, and `p(t)`; each of them being of Onsager type would make `p` D-finite.
-/

set_option autoImplicit false

open scoped PowerSeries

namespace Ising3D

/-! ## The three observables -/

/-- The series `e^{p(t)}`, `p` the isotropic reduced high-temperature pressure series in
`t = tanh² K`, as a series in the single coupling `t_0 = t`. -/
noncomputable def noGoA_isoExpP : MvPowerSeries (Fin 1) ℂ :=
  noGoA_ofPS (PowerSeries.map (algebraMap ℚ ℂ) ((PowerSeries.exp ℚ).subst isotropicSeries))

/-- The bulk unit `G(z) = e^{F(z)} = e^{p(z²)}` of the isotropic zero-field model, as a series in
the single coupling `t_0 = z = tanh K`. -/
noncomputable def noGoA_isoBulkUnit : MvPowerSeries (Fin 1) ℂ := noGoA_ofPS artMerG

/-- The partition function per site `𝒵(z) = e^{P(z)} = 2 (1 - z²)^{-3/2} G(z)` of the isotropic
zero-field model, as a series in the single coupling `t_0 = z = tanh K`. -/
noncomputable def noGoA_isoPartition : MvPowerSeries (Fin 1) ℂ := noGoA_ofPS combQI_Z

/-! ## Non-D-finiteness (module-level form of the root theorems) -/

/-- **Theorem `thm:nonhol`.** The series `e^{p(t)}`, the bulk unit `G(z)` and every `𝒵` with
`𝒵² (1 - z²)³ = 4 G²` are not D-finite. (The root file states this as
`exp_isotropicSeries_not_isDFinite` and `ising_partition_not_isDFinite`; the source is
`modTwo_ising_not_isDFinite_closed`.) -/
theorem noGoA_iso_not_isDFinite :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ)
        ((PowerSeries.exp ℚ).subst isotropicSeries)) ∧
      ¬ IsDFinite artMerG ∧
      ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 = 4 * artMerG ^ 2 → ¬ IsDFinite Zs := by
  obtain ⟨E, -, hE, hnot, hG, hZ⟩ := modTwo_ising_not_isDFinite_closed
  rw [← artMer_G_eq E hE] at hG hZ
  refine ⟨?_, hG, hZ⟩
  have hmap : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.map (Int.castRingHom ℚ) E) =
      PowerSeries.map (Int.castRingHom ℂ) E := by
    ext n
    simp
  rw [hE, hmap]
  exact hnot

/-! ## Bridges to the library definitions -/

/-- The complexified isotropic series has no constant term. -/
theorem noGoA_constantCoeff_map_iso :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries, map_zero]

/-- The power series attached to `noGoA_isoExpP` is the series of the root theorem
`exp_isotropicSeries_not_isDFinite`. -/
theorem noGoA_rename_isoExpP :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) noGoA_isoExpP =
      PowerSeries.map (algebraMap ℚ ℂ) ((PowerSeries.exp ℚ).subst isotropicSeries) :=
  noGoA_rename_ofPS _

/-- The power series attached to `noGoA_isoBulkUnit` is the bulk unit `G = artMerG`. -/
theorem noGoA_rename_isoBulkUnit :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) noGoA_isoBulkUnit = artMerG :=
  noGoA_rename_ofPS _

/-- The power series attached to `noGoA_isoPartition` is the partition function per site
`𝒵 = combQI_Z`. -/
theorem noGoA_rename_isoPartition :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) noGoA_isoPartition = combQI_Z :=
  noGoA_rename_ofPS _

/-- **The isotropic pressure series.** `ψ(z) = ln 2 - (3/2) ln(1 - z²) + p(z²)`. -/
theorem noGoA_isoPressure_eq :
    onsager_isoPressureSeries = MvPowerSeries.C (Real.log 2 : ℂ) -
      (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
        (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
      onsager_sq onsager_gl_isoFin := by
  rw [onsager_isoPressureSeries, onsager_gl_subst_pressure (fun d ↦ by simp),
    onsager_gl_sq_isoFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- The elementary part of the pressure over `ℂ`: `Σ_{n ≥ 2 even} (3/n) zⁿ = -(3/2) ln(1 - z²)`.
-/
theorem noGoA_elemPart_eq :
    (PowerSeries.mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) =
      -((3 / 2 : ℂ) • (PowerSeries.log ℂ).subst (-(PowerSeries.X : ℂ⟦X⟧) ^ 2)) := by
  have hs : PowerSeries.HasSubst (-(PowerSeries.X : ℚ⟦X⟧) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog : PowerSeries.map (algebraMap ℚ ℂ)
      ((PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ 2)) =
      (PowerSeries.log ℂ).subst (-(PowerSeries.X : ℂ⟦X⟧) ^ 2) := by
    have h1 : PowerSeries.map (algebraMap ℚ ℂ)
        ((PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ 2)) =
        (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.log ℚ)).subst
          (PowerSeries.map (algebraMap ℚ ℂ) (-(PowerSeries.X : ℚ⟦X⟧) ^ 2)) :=
      PowerSeries.map_subst hs (PowerSeries.log ℚ)
    rw [h1, PowerSeries.map_log, map_neg, map_pow, PowerSeries.map_X]
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) artIndep_two_mul_LQ
  rw [PowerSeries.smul_eq_C_mul, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_C,
    artIndep_map_LQ, hlog] at h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
  rw [map_neg, PowerSeries.coeff_smul, smul_eq_mul]
  have e2 : (algebraMap ℚ ℂ) 2 = 2 := by norm_num
  have e3 : (algebraMap ℚ ℂ) ((-3 : ℤ) : ℚ) = -3 := by norm_num
  rw [e2, e3] at hn
  linear_combination (1 / 2 : ℂ) * hn

/-- **Bridge for the pressure.** The power series attached to the isotropic pressure series of
the Onsager files is the pressure `P = ln 2 - (3/2) ln(1 - z²) + F` of the partition-function
files. -/
theorem noGoA_rename_isoPressure :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries = artMerP := by
  rw [noGoA_isoPressure_eq, map_add, map_sub, MvPowerSeries.rename_C, map_smul,
    noGoA_rename_psSubst _ _ (by simp), noGoA_rename_sq, onsager_gl_rename_isoFin,
    ← PowerSeries.map_expand, map_neg, map_pow, MvPowerSeries.rename_X, artMerP,
    noGoA_elemPart_eq, artMerF, sub_eq_add_neg]
  rfl

/-- **`G(z) = (e^{p})(z²)`**: the bulk unit is the squaring substitution of `e^{p(t)}`. -/
theorem noGoA_isoBulkUnit_eq_sq : noGoA_isoBulkUnit = onsager_sq noGoA_isoExpP := by
  rw [noGoA_isoExpP, noGoA_sq_ofPS, ← PowerSeries.map_expand]
  rfl

/-- **`e^{p} = exp(p)`** in the single coupling: the formal exponential of the isotropic series
`p = onsager_gl_isoFin`. -/
theorem noGoA_isoExpP_eq_exp :
    noGoA_isoExpP = (PowerSeries.exp ℂ).subst onsager_gl_isoFin := by
  have hs : PowerSeries.HasSubst isotropicSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries
  have h1 : PowerSeries.map (algebraMap ℚ ℂ) ((PowerSeries.exp ℚ).subst isotropicSeries) =
      (PowerSeries.exp ℂ).subst (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
    rw [← PowerSeries.map_exp (algebraMap ℚ ℂ)]
    exact PowerSeries.map_subst hs (PowerSeries.exp ℚ)
  rw [noGoA_isoExpP, h1, noGoA_ofPS_psSubst _ noGoA_constantCoeff_map_iso,
    ← onsager_gl_rename_isoFin, noGoA_ofPS_rename]

/-- **`G = exp(F)`** in the single coupling, `F(z) = p(z²)`. -/
theorem noGoA_isoBulkUnit_eq_exp :
    noGoA_isoBulkUnit = (PowerSeries.exp ℂ).subst (onsager_sq onsager_gl_isoFin) := by
  have hsq : MvPowerSeries.HasSubst
      (fun i : Fin 1 ↦ (MvPowerSeries.X i : MvPowerSeries (Fin 1) ℂ) ^ 2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have h0 : MvPowerSeries.constantCoeff onsager_gl_isoFin = 0 := by
    rw [← MvPowerSeries.constantCoeff_rename (fun _ : Fin 1 ↦ ()), onsager_gl_rename_isoFin]
    exact noGoA_constantCoeff_map_iso
  rw [noGoA_isoBulkUnit_eq_sq, noGoA_isoExpP_eq_exp, onsager_sq,
    noGoA_subst_psSubst hsq _ h0]
  rfl

/-- **`𝒵 = e^{ψ}`**: the partition function per site is `2 exp(ψ - ln 2)`, where `ψ` is the
isotropic pressure series `onsager_isoPressureSeries` (with `ψ(0) = ln 2` and `e^{ln 2} = 2`;
the formal exponential needs a series without constant term). -/
theorem noGoA_isoPartition_eq_exp :
    noGoA_isoPartition = MvPowerSeries.C (2 : ℂ) *
      (PowerSeries.exp ℂ).subst
        (onsager_isoPressureSeries - MvPowerSeries.C (Real.log 2 : ℂ)) := by
  have h2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have h0 : PowerSeries.constantCoeff (artMerP - PowerSeries.C (Real.log 2 : ℂ)) = 0 := by
    rw [← artMer_map_PQ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, combQI_constantCoeff_PQ, map_zero]
  have h1 : noGoA_ofPS (artMerP - PowerSeries.C (Real.log 2 : ℂ)) =
      onsager_isoPressureSeries - MvPowerSeries.C (Real.log 2 : ℂ) := by
    rw [← noGoA_ofPS_rename onsager_isoPressureSeries, noGoA_rename_isoPressure,
      ← noGoA_ofPS_C]
    exact map_sub _ _ _
  rw [noGoA_isoPartition, combQI_Z_eq_exp, h2, ← h1, ← noGoA_ofPS_psSubst _ h0, ← noGoA_ofPS_C]
  exact map_mul _ _ _

/-- **`𝒵² (1 - z²)³ = 4 G²`** in the single coupling. -/
theorem noGoA_isoPartition_sq_eq :
    noGoA_isoPartition ^ 2 * (1 - MvPowerSeries.X 0 ^ 2) ^ 3 = 4 * noGoA_isoBulkUnit ^ 2 := by
  have h := congrArg noGoA_ofPS combQI_Z_sq
  rw [← noGoA_ofPS_X]
  simp only [noGoA_ofPS, map_mul, map_pow, map_sub, map_one, map_ofNat] at h ⊢
  exact h

/-! ## The exclusions -/

/-- **`e^{p}` is not of Onsager type.** The series `e^{p(t)}`, `t = tanh² K`, of the isotropic
zero-field model is not a constant plus a finite `ℂ`-linear combination of torus means of
logarithms of polynomials. -/
theorem noGoA_isoExpP_not_onsagerType : ¬ OnsagerType noGoA_isoExpP :=
  noGoA_not_type_of_not_isDFinite noGoA_iso_not_isDFinite.1

/-- **The bulk unit is not of Onsager type.** The series `G(z) = e^{F(z)}`, `z = tanh K`, of the
isotropic zero-field model is not of Onsager type. -/
theorem noGoA_isoBulkUnit_not_onsagerType : ¬ OnsagerType noGoA_isoBulkUnit :=
  noGoA_not_type_of_not_isDFinite noGoA_iso_not_isDFinite.2.1

/-- **Every branch of the partition function.** No power series `𝒵` with
`𝒵² (1 - z²)³ = 4 G²` is of Onsager type. -/
theorem noGoA_isoPartition_branch_not_onsagerType (Zs : ℂ⟦X⟧)
    (hZs : Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 = 4 * artMerG ^ 2) :
    ¬ OnsagerType (noGoA_ofPS Zs) :=
  noGoA_not_type_of_not_isDFinite (noGoA_iso_not_isDFinite.2.2 Zs hZs)

/-- **The partition function per site is not of Onsager type.** The series
`𝒵(z) = e^{ψ(z)} = 2 (1 - z²)^{-3/2} G(z)`, `z = tanh K`, of the isotropic zero-field model is
not of Onsager type. -/
theorem noGoA_isoPartition_not_onsagerType : ¬ OnsagerType noGoA_isoPartition :=
  noGoA_isoPartition_branch_not_onsagerType combQI_Z combQI_Z_sq

/-- **The exponential observables of the isotropic zero-field model.** The partition function
per site `𝒵 = 2 exp(ψ - ln 2)`, the bulk unit `G = exp(p(z²))` and `e^{p} = exp(p)` are not of
Onsager type. -/
theorem noGoA_iso_observables :
    ¬ OnsagerType (MvPowerSeries.C (2 : ℂ) * (PowerSeries.exp ℂ).subst
        (onsager_isoPressureSeries - MvPowerSeries.C (Real.log 2 : ℂ))) ∧
      ¬ OnsagerType ((PowerSeries.exp ℂ).subst (onsager_sq onsager_gl_isoFin)) ∧
      ¬ OnsagerType ((PowerSeries.exp ℂ).subst onsager_gl_isoFin) := by
  rw [← noGoA_isoPartition_eq_exp, ← noGoA_isoBulkUnit_eq_exp, ← noGoA_isoExpP_eq_exp]
  exact ⟨noGoA_isoPartition_not_onsagerType, noGoA_isoBulkUnit_not_onsagerType,
    noGoA_isoExpP_not_onsagerType⟩

/-! ## The case that stays open -/

/-- **The elementary part does not matter.** The isotropic pressure series
`ψ(z) = ln 2 - (3/2) ln(1 - z²) + F(z)` is of Onsager type if and only if its reduced part
`F(z) = p(z²)` is. -/
theorem noGoA_isoPressure_type_iff :
    OnsagerType onsager_isoPressureSeries ↔ OnsagerType (onsager_sq onsager_gl_isoFin) := by
  rw [noGoA_isoPressure_eq, sub_eq_add_neg, ← neg_smul]
  exact noGoA_type_add_elem_iff _ _ _

/-- **The open case, in its three forms.** If the isotropic zero-field pressure `ψ(z)`
(`z = tanh K`), or its reduced part `F(z) = p(z²)`, or the series `p(t)` (`t = tanh² K`) is of
Onsager type, then `p` is D-finite. Whether `p` is D-finite is open, so none of the three is
excluded here; the exponentials of all three are (`noGoA_iso_observables`). -/
theorem noGoA_iso_open_case :
    (OnsagerType onsager_isoPressureSeries →
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) ∧
      (OnsagerType (onsager_sq onsager_gl_isoFin) →
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) ∧
      (OnsagerType onsager_gl_isoFin →
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) := by
  refine ⟨onsager_isDFinite_of_isoType, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := noGoA_isDFinite_of_type_sq h
    rwa [onsager_gl_rename_isoFin] at h1
  · have h1 := noGoA_isDFinite_of_type h
    rwa [onsager_gl_rename_isoFin] at h1

end Ising3D
