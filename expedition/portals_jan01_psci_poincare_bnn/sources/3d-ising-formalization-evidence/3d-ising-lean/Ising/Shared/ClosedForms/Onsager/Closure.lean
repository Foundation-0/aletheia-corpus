import Ising.Shared.ClosedForms.Onsager.ClosureSubst

/-!
# Onsager-type closed forms: closure properties

The class `OnsagerType` is stable under monomial substitutions `t_j ↦ c_j t_{σ j}` of the
couplings (renaming and identifying couplings, restriction to a ray), under adding a constant
and under adding a multiple of the logarithm of a polynomial in the couplings alone (such a
polynomial does not depend on the angles, so its torus mean is itself).
-/

namespace Ising3D

/-- **Monomial substitution.** If `F` is of Onsager type then so is `F(c_0 t_{σ 0}, …)`, for any
map `σ` of the coupling indices and any scalars `c_j`. -/
theorem onsager_type_subst {n n' : ℕ} (σ : Fin n → Fin n') (c : Fin n → ℂ)
    {F : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F) :
    OnsagerType (MvPowerSeries.subst
      (fun j ↦ c j • (MvPowerSeries.X (σ j) : MvPowerSeries (Fin n') ℂ)) F) := by
  obtain ⟨m, k, c₀, lam, P, hP, rfl⟩ := hF
  set a : Fin n → MvPowerSeries (Fin n') ℂ := fun j ↦ c j • MvPowerSeries.X (σ j) with ha_def
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
    simp [ha_def]
  set q : Fin n → MvPolynomial (Fin n') (onsager_Angle m) := fun j ↦
    MvPolynomial.C (algebraMap ℂ (onsager_Angle m) (c j)) * MvPolynomial.X (σ j) with hq_def
  have hq : ∀ j, MvPolynomial.constantCoeff (q j) = 0 := fun j ↦ by simp [hq_def]
  have hmap : (fun j ↦ MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) (a j)) =
      fun j ↦ (q j : onsager_Ser n' m) := funext fun j ↦ onsager_cl_map_smul_X σ c j
  refine ⟨m, k, c₀, lam, fun i ↦ MvPolynomial.aeval q (P i),
    fun i ↦ onsager_cl_constantCoeff_aeval q hq (hP i), ?_⟩
  rw [← MvPowerSeries.coe_substAlgHom ha, map_add, map_sum, MvPowerSeries.coe_substAlgHom ha,
    MvPowerSeries.subst_C]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [MvPowerSeries.subst_smul ha, onsager_cl_torusMean_subst ha, hmap,
    onsager_cl_subst_log q hq (hP i)]

/-- **Adding a logarithm.** If `F` is of Onsager type, `Q` is a polynomial in the couplings with
`Q(0) = 1` and `μ ∈ ℂ`, then `F + μ log Q` is of Onsager type. -/
theorem onsager_type_add_log {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F)
    (Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) (μ : ℂ) :
    OnsagerType (F + μ • (PowerSeries.log ℂ).subst ((Q : MvPowerSeries (Fin n) ℂ) - 1)) := by
  obtain ⟨m, k, c₀, lam, P, hP, rfl⟩ := hF
  refine ⟨m, k + 1, c₀, Fin.cons μ lam,
    Fin.cons (MvPolynomial.map (algebraMap ℂ (onsager_Angle m)) Q) P, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Fin.cons_zero, MvPolynomial.constantCoeff_map, hQ, map_one]
    · simp [hP i]
  · rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, onsager_cl_torusMean_log_map Q hQ]
    simp only [Fin.cons_succ]
    abel

/-- **Adding a constant.** If `F` is of Onsager type then so is `F + c`. -/
theorem onsager_type_add_C {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F) (c : ℂ) :
    OnsagerType (F + MvPowerSeries.C c) := by
  obtain ⟨m, k, c₀, lam, P, hP, rfl⟩ := hF
  exact ⟨m, k, c₀ + c, lam, P, hP, by rw [map_add]; abel⟩

end Ising3D
