import Ising.Shared.ClosedForms.Onsager.LogEuler

/-!
# Onsager-type closed forms: substitution lemmas

Lemmas behind the closure properties of `OnsagerType`. A substitution `t_j ↦ a_j(t')` by series
with complex coefficients commutes with the torus mean, provided the integrand is substituted
with the same series (constant in the angles); a substitution of polynomials without constant
term commutes with the logarithm and preserves the normalisation `P(0, z) = 1`; and for a
polynomial `Q` in the couplings alone the torus mean of `log Q` is `log Q`.
-/

open scoped PowerSeries

namespace Ising3D

/-- A substitution `t_j ↦ a_j(t')` by series with complex coefficients commutes with the torus
mean: substituting into `⟨f⟩` is the torus mean of the substitution of the same series (with
constant angle coefficients) into `f`. -/
theorem onsager_cl_torusMean_subst {n n' m : ℕ} {a : Fin n → MvPowerSeries (Fin n') ℂ}
    (ha : MvPowerSeries.HasSubst a) (f : onsager_Ser n m) :
    MvPowerSeries.subst a (onsager_torusMean f) =
      onsager_torusMean (MvPowerSeries.subst
        (fun j ↦ MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) (a j)) f) := by
  have ha' : MvPowerSeries.HasSubst
      (fun j ↦ MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) (a j)) := ha.map _
  let φ : onsager_Angle m →+ ℂ :=
    (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hφ : ∀ x : onsager_Angle m, φ x = x.coeff 0 := fun _ ↦ rfl
  ext e
  rw [onsager_lg_coeff_torusMean, MvPowerSeries.coeff_subst ha', MvPowerSeries.coeff_subst ha,
    ← hφ, AddMonoidHom.map_finsum φ (MvPowerSeries.coeff_subst_finite ha' f e)]
  refine finsum_congr fun d ↦ ?_
  rw [hφ, onsager_lg_coeff_torusMean]
  have hprod : (d.prod fun s k ↦
      (MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) (a s)) ^ k) =
      MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) (d.prod fun s k ↦ (a s) ^ k) := by
    simp only [← map_pow, ← map_finsuppProd]
  rw [hprod, MvPowerSeries.coeff_map, smul_eq_mul, smul_eq_mul,
    mul_comm (MvPowerSeries.coeff d f), ← Algebra.smul_def,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- Evaluating a polynomial at polynomials, viewed as power series, is the power series of the
composite polynomial. -/
theorem onsager_cl_aeval_coe {σ τ S : Type*} [CommRing S] (q : σ → MvPolynomial τ S)
    (P : MvPolynomial σ S) :
    MvPolynomial.aeval (fun j ↦ (q j : MvPowerSeries τ S)) P =
      ((MvPolynomial.aeval q P : MvPolynomial τ S) : MvPowerSeries τ S) := by
  induction P using MvPolynomial.induction_on with
  | C s => simp [MvPowerSeries.algebraMap_apply]
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

/-- Substituting polynomials `q_j` without constant term into `P - 1` gives `P(q) - 1`. -/
theorem onsager_cl_subst_coe_sub_one {n n' : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    (q : Fin n → MvPolynomial (Fin n') S) (hq : ∀ j, MvPolynomial.constantCoeff (q j) = 0)
    (P : MvPolynomial (Fin n) S) :
    MvPowerSeries.subst (fun j ↦ (q j : MvPowerSeries (Fin n') S))
        ((P : MvPowerSeries (Fin n) S) - 1) =
      ((MvPolynomial.aeval q P : MvPolynomial (Fin n') S) : MvPowerSeries (Fin n') S) - 1 := by
  have hb : MvPowerSeries.HasSubst (fun j ↦ (q j : MvPowerSeries (Fin n') S)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [onsager_lg_constantCoeff_coe, hq j]
  rw [MvPowerSeries.subst_sub hb, MvPowerSeries.subst_coe, ← MvPowerSeries.coe_substAlgHom hb,
    map_one, onsager_cl_aeval_coe]

/-- Substituting polynomials without constant term preserves the normalisation `P(0) = 1`. -/
theorem onsager_cl_constantCoeff_aeval {n n' : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    (q : Fin n → MvPolynomial (Fin n') S) (hq : ∀ j, MvPolynomial.constantCoeff (q j) = 0)
    {P : MvPolynomial (Fin n) S} (hP : MvPolynomial.constantCoeff P = 1) :
    MvPolynomial.constantCoeff (MvPolynomial.aeval q P) = 1 := by
  have hb : MvPowerSeries.HasSubst (fun j ↦ (q j : MvPowerSeries (Fin n') S)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [onsager_lg_constantCoeff_coe, hq j]
  have h := MvPowerSeries.constantCoeff_subst_eq_zero (R := S) hb
    (fun j ↦ by rw [onsager_lg_constantCoeff_coe, hq j])
    (f := (P : MvPowerSeries (Fin n) S) - 1)
    (by rw [map_sub, map_one, onsager_lg_constantCoeff_coe, hP, sub_self])
  rw [onsager_cl_subst_coe_sub_one (S := S) q hq P, map_sub, map_one,
    onsager_lg_constantCoeff_coe, sub_eq_zero] at h
  exact h

/-- Substitution of polynomials `q_j` without constant term commutes with the logarithm:
`(log P)(q) = log (P(q))` for `P(0) = 1`. -/
theorem onsager_cl_subst_log {n n' m : ℕ} (q : Fin n → MvPolynomial (Fin n') (onsager_Angle m))
    (hq : ∀ j, MvPolynomial.constantCoeff (q j) = 0)
    {P : MvPolynomial (Fin n) (onsager_Angle m)} (hP : MvPolynomial.constantCoeff P = 1) :
    MvPowerSeries.subst (fun j ↦ (q j : onsager_Ser n' m)) (onsager_log P) =
      onsager_log (MvPolynomial.aeval q P) := by
  have hb : MvPowerSeries.HasSubst (fun j ↦ (q j : onsager_Ser n' m)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [onsager_lg_constantCoeff_coe, hq j]
  have hP1 : PowerSeries.HasSubst ((P : onsager_Ser n m) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by rw [map_sub, map_one, onsager_lg_constantCoeff_coe, hP, sub_self])
  unfold onsager_log
  rw [PowerSeries.subst_def, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hP1.const hb]
  congr 1
  funext _
  exact onsager_cl_subst_coe_sub_one q hq P


/-- The monomial substitute `c_j t_{σ j}`, with constant angle coefficient, is the power series
of the polynomial `c_j X_{σ j}`. -/
theorem onsager_cl_map_smul_X {n n' m : ℕ} (σ : Fin n → Fin n') (c : Fin n → ℂ) (j : Fin n) :
    MvPowerSeries.map (algebraMap ℂ (onsager_Angle m))
        (c j • (MvPowerSeries.X (σ j) : MvPowerSeries (Fin n') ℂ)) =
      ((MvPolynomial.C (algebraMap ℂ (onsager_Angle m) (c j)) * MvPolynomial.X (σ j) :
        MvPolynomial (Fin n') (onsager_Angle m)) : onsager_Ser n' m) := by
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X,
    MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X]

/-- Embedding the coefficients `ℂ → ℂ[z^{±1}]` commutes with viewing a polynomial as a series. -/
theorem onsager_cl_coe_map {n m : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    ((MvPolynomial.map (algebraMap ℂ (onsager_Angle m)) Q :
        MvPolynomial (Fin n) (onsager_Angle m)) : onsager_Ser n m) =
      MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) (Q : MvPowerSeries (Fin n) ℂ) := by
  ext e
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map,
    MvPolynomial.coeff_coe]

/-- A complex constant, viewed as a Laurent polynomial, has itself as constant term. -/
theorem onsager_cl_coeff_algebraMap {m : ℕ} (x : ℂ) :
    (algebraMap ℂ (onsager_Angle m) x).coeff 0 = x := by
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single]

/-- For a polynomial `Q` in the couplings alone with `Q(0) = 1`, the torus mean of `log Q` is
`log Q` itself. -/
theorem onsager_cl_torusMean_log_map {n m : ℕ} (Q : MvPolynomial (Fin n) ℂ)
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    onsager_torusMean (onsager_log (MvPolynomial.map (algebraMap ℂ (onsager_Angle m)) Q)) =
      (PowerSeries.log ℂ).subst ((Q : MvPowerSeries (Fin n) ℂ) - 1) := by
  set b : MvPowerSeries (Fin n) ℂ := (Q : MvPowerSeries (Fin n) ℂ) - 1 with hb_def
  have hb : MvPowerSeries.constantCoeff b = 0 := by
    rw [hb_def, map_sub, map_one, onsager_lg_constantCoeff_coe, hQ, sub_self]
  have hbs : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero hb
  have hbs' : PowerSeries.HasSubst (MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (by rw [MvPowerSeries.constantCoeff_map, hb, map_zero])
  have hlog : onsager_log (MvPolynomial.map (algebraMap ℂ (onsager_Angle m)) Q) =
      (PowerSeries.log ℂ).subst (MvPowerSeries.map (algebraMap ℂ (onsager_Angle m)) b) := by
    unfold onsager_log
    rw [onsager_cl_coe_map, hb_def, map_sub, map_one]
  let φ : onsager_Angle m →+ ℂ :=
    (Finsupp.applyAddHom 0).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hφ : ∀ x : onsager_Angle m, φ x = x.coeff 0 := fun _ ↦ rfl
  rw [hlog]
  ext e
  rw [onsager_lg_coeff_torusMean, PowerSeries.coeff_subst hbs', PowerSeries.coeff_subst hbs,
    ← hφ, AddMonoidHom.map_finsum φ (PowerSeries.coeff_subst_finite hbs' _ e)]
  refine finsum_congr fun d ↦ ?_
  rw [hφ, ← map_pow, MvPowerSeries.coeff_map, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    onsager_cl_coeff_algebraMap]

end Ising3D
