/- Reading edition
Combines relation and numerical bounds to obtain a projection witness bounded by the
level-99 expression in the size parameter and field degree.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.C.ComplexDescentAndTraceBounds
import P.Heights.B.BoundedTraceEndomorphismGenerators
import P.Heights.I.IntegralMatricesInPeriodCoordinates
import P.Heights.E.EndomorphismProjectionOntoSubspace
set_option autoImplicit false

open TorsionPoints2 in
theorem CanonicalHeights2.P.EndomorphismProjection.exists_bounded_endomorphism_proj (sharedConsequence2 : kernelBoundTransfer) (minimalSpanBound : MinimalSubspaceSpanBound) (consequence_of_common_and_shared : SiegelProjectionStatement) (num : TorsionPoints2.NumericalBounds) {h R : ℕ} {k : Siegel2.ThetaAndLieBounds.ComplexSubfield} {W : Siegel2.CoordinateFamily h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (valuation_condition_algebraic_iff : TorsionPoints2.Over k W) : ∃ N ≤ TorsionPoints2.scale2 99 R (Module.finrank ℚ k),
      TorsionPoints2.Proj (TorsionPoints2.Hom (.ofComplexStructure (-Siegel2.hcLe2 W)) (.ofComplexStructure (-Siegel2.hcLe2 W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, toMatrix3⟩ := sharedConsequence2 h R k W sc fd valuation_condition_algebraic_iff
  obtain ⟨witness, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : intMatrixCast4 ℝ (1 : Siegel2.MatrixFamily h ℤ) * -Siegel2.hcLe2 W = -Siegel2.hcLe2 W * intMatrixCast4 ℝ (1 : Siegel2.MatrixFamily h ℤ) := by
    rw [TorsionPoints2.P.CentralizerTraceProjections.intMatrixCast_one2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (consequence_of_common_and_shared (Siegel2.SymplecticIndex h) h R _ _ (-Siegel2.hcLe2 W) witness hR
    ((consequence_of_common_and_shared (Siegel2.SymplecticIndex h) h R 0 W _ witness hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ valuation_condition_algebraic_iff.1).1 γ) red.1).2 ⟨red, minimalSpanBound h R _ _ 𝔥 witness hR adm toMatrix3⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ witness (by omega) (by omega) (num.1 9 16 17 R _ _ witness (by omega) (by omega) le_rfl)), pr⟩

open CanonicalHeights2.P.PeriodEndomorphisms CanonicalHeights2.P.EndomorphismProjection Matrix Module in
theorem CanonicalHeights2.P.torsion_bound_of_projection_inputs (level_four_theta_of_hermitian_lifts : CanonicalHeights2.ThetaGaloisLawOnTorsion) (sharedConsequence2 : TorsionPoints2.kernelBoundTransfer) (minimalSpanBound : TorsionPoints2.MinimalSubspaceSpanBound) (consequence_of_common_and_shared : TorsionPoints2.SiegelProjectionStatement) (adj : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy) (nm : TorsionPoints2.NumericalBounds) : CanonicalHeights2.BoundedScaledProjectionModuloSubspace := by
  intro h e W c ε θ hWSpec k fd lv U hU
  have s : W ∈ Siegel2.siegelProof h := hWSpec.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, TorsionPoints2.Proj (TorsionPoints2.Hom (.ofComplexStructure (-Siegel2.hcLe2 W)) (.ofComplexStructure (-Siegel2.hcLe2 W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := exists_bounded_endomorphism_proj sharedConsequence2 minimalSpanBound consequence_of_common_and_shared nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (overHomOfComp hWSpec k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (level_four_theta_of_hermitian_lifts _ e W c ε θ hWSpec k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (ack_mul_pow_ack_le_pow_ack_succ 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (Siegel2.SymplecticIndex h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = Siegel2.periodGraphQuotient W *ᵥ fun i => (v i : ℂ) :=
    ⟨(Siegel2.periodGraphQuotient W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => period_matrix_real_injective s ((ho a).symm.trans (q.trans (ho b)))
  have pointData := TorsionPoints2.P.BoundedGeneratorsAndForms.neg_symplectic_form_compatible s
  obtain ⟨y, hySpec, H⟩ := exists_endo_kill_complex_subspace (TorsionPoints2.P.CentralizerTraceProjections.mem_end_iff_commute (.ofComplexStructure (-Siegel2.hcLe2 W))) pointData.2.1.1 pointData.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ pointData).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, CanonicalHeights2.P.PeriodEndomorphisms.splitting_map, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (TorsionPoints2.P.SymplecticLift.period_mul_complex_structure s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (period_eq_matrix_mulVec W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [realPeriodCoords, Transcendence.K.localShiftPoint]) hU
  have hb := (TorsionPoints2.P.CentralizerTraceProjections.mem_end_iff_commute _ _).1 hySpec
  obtain ⟨M, hM⟩ := exists_complex_matrix_of_commute (TorsionPoints2.P.SymplecticLift.period_mul_complex_structure s) (period_matrix_real_injective s) period_matrix_mul_inclusion hb
  have pd := ((Siegel2.complex_structure_properties _).1 W s).2.2.1
  have toMatrix3 := joint_consequence_of_inputs s hb hM fun x => (normalize_to_quadric pd (gram_pullback_eq_symplectic_product s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, integralMatrixAction y, M, pr.1, hN, ⟨M, toMatrix3⟩, integral_matrix_preserves_lattice y, toMatrix3.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
