/- Reading edition
Establishes local differentiable representatives for conjugated theta coordinates, proves
surjectivity of the uniformizing map, and constructs complex uniformization data for an
abelian variety.
-/

import P.AdditionalResults.P.ProjectiveTorusTorsionDensity
import P.AdditionalResults.C.ComplexPointEvaluationUnderBaseChange
import P.AdditionalResults.L.LatticeBasesAndIntegralBilinearForms
import P.AdditionalResults.L.LatticeTransportAndThetaTranslation
import P.AdditionalResults.H.HolomorphicLiftsFromAlgebraicRatios
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.P.PeriodicQuotientsAndHermitianKernels
import P.AdditionalResults.C.CommonDenominatorsForPulledBackSections
import P.AdditionalResults.T.ThetaLevelStructuresUnderConjugation
import P.AdditionalResults.S.SymplecticBasisForAlternatingLattices
import P.AdditionalResults.U.UniformizationAndLatticeConsequences
import P.AdditionalResults.P.PointBaseChangeAndTorsionLifting
import P.AdditionalResults.C.ComplexAndTorsionUniformizationData

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
  {j' : V (Fin g') →+ KernelTestBounds B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {π' : RatCharSpace (Fin g') →+ Hypotheses.GeometricPoint2 B}

theorem ExplicitRepresentation.holomorphic (h : ExplicitRepresentation A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → LayeredIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', GaloisMapsTo j σ a a' →
      remaining_condition Ω a' = z → ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, hNNeZero7, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.exists_differential_equiv_rat
  obtain ⟨Λ, l1, hLambdaSpec⟩ := exists_level_four_parametrization sg
  obtain ⟨hCoordEq26, m, m0, hRemaining2⟩ := h.ker
  have hMulInv : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hNNeZero7), one_mulVec]
  have hInvMul : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hNNeZero7), one_mulVec]
  have hSurj : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, hMulInv]⟩
  let S := Hypotheses.CoordinateFamily.map A (σ : ℂ →+* ℂ) (comp_embedding_eq_of_fixes hσ)
  let S' := Hypotheses.CoordinateFamily.map A (σ.symm : ℂ →+* ℂ)
    (comp_embedding_eq_of_fixes (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).schemeHom = Hypotheses.specMap2 (σ : ℂ →+* ℂ) ≫ y.schemeHom := fun _ => rfl
  have hS' : ∀ y, (S' y).schemeHom = Hypotheses.specMap2 (σ.symm : ℂ →+* ℂ) ≫ y.schemeHom := fun _ => rfl
  have hSInv : ∀ y, S (S' y) = y := fun y => Hypotheses.CoordinateFamily.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have hThetaScalar : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ scaledTranslatedThetaChar 4 Ω a = c • thetaLevel 4 Ω (P a) := fun a =>
    ⟨_, ex_ne_zero2 _, hP ▸ sg.shifted_eq_exp_smul 4 a⟩
  have hMulVecDiff : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) hNNeZero7).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ remaining_condition Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, periodMap_smul, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q hQZero2 hQ using fun i k : LayeredIndex (Fin g) 4 => normalized_exponential_section_data hu (is_lattice_map_linear_equiv A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (hRemaining2 l hl)))
    (y := fun z => ![thetaLevel 4 Ω (N⁻¹ *ᵥ z) i, thetaLevel 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 hLambdaSpec.diff _).comp (hMulVecDiff _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := exists_continuous_theta_multiplier sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (hMulVecDiff _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + remaining_condition Ω (m • l) from by
        rw [mulVec_add, ← hInvMul (remaining_condition Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact hQZero2 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => Hypotheses.ev (u x).schemeHom U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have hDiffZero := (hu.holomorphic U 0).1
  have hDiffComp := analyticOnNhd_of_differentiableOn2 hDiffZero (differentiableOn_pi.2 fun i => (hu.holomorphic U (t i)).2)
  have hEvalDiff : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).schemeHom ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (hDiffComp x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).schemeHom ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (hEvalDiff C).continuousOn.isOpen_inter_preimage hDiffZero isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (hDiffComp 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (hDiffZero.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (hStep63 : _ = _) => by simp [a1, hStep63]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := exists_local_holomorphic_lift (addition_law_map_complex_aut (level_four_addition_law sg) σ) G (standardLattice2 g)
    (fun z => (hSurj (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (hSInv _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := hThetaScalar a
      obtain ⟨c', hcSpec, hc'⟩ := hThetaScalar b
      rw [← l1, ← hP, map_sub, ← hLambdaSpec.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => hCoordEq26 (Hypotheses.map_injective_of_field _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v hvClosure => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := hLambdaSpec.closure_subset2 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := hThetaScalar a
            refine (CellAssignment.eval_smul_of_isHomogeneous2 (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, CellAssignment.eval_smul_of_isHomogeneous2 r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hvClosure
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := hThetaScalar a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (hMulVecDiff N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((hMulInv x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (Pi.ringHom ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (hEvalDiff _).comp (hMulVecDiff N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := hThetaScalar a
      have m1 : (u (N *ᵥ z)).schemeHom = Hypotheses.specMap2 (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ remaining_condition Ω a)).schemeHom := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := ComplexPointBaseChange.eval_commutes_with_ring_hom (σ : ℂ →+* ℂ) (u (N *ᵥ remaining_condition Ω a)).schemeHom U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [hInvMul]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, hInvMul, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact Hypotheses.CoordinateFamily.ext e1

theorem ExplicitRepresentation.conjugate_compatible (h : ExplicitRepresentation A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.degreeClosure2 Ω j σ (conjugateMap A hσ) := fun x => (h.holomorphic hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((IntegralBilinearForms.conjugate_iff_map_point_eq hσ).2 c)⟩

theorem ExplicitRepresentation.jet_block_map_eq_top (h : ExplicitRepresentation A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, hNNeZero7, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit hNNeZero7), one_mulVec]⟩

theorem exists_complex_uniformization (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (h : Hypotheses.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ KernelTestBounds A e), ExplicitRepresentation A Ω j := by
  subst h
  obtain ⟨c⟩ := exists_uniformization_coordinates K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K AlgNumbers))
  have k := exponential_kernel_is_lattice _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := exists_posDef_integral_on_kernel hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, hCoordEq26, hRemaining2, -⟩ := J.exists_normalized_periods_of_riemann_form k h1 h2
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  rw [← hP] at hCoordEq26 hRemaining2
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨hCoordEq26, m, m0, hRemaining2⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end diagonalEqualizer.stepFiber

end
