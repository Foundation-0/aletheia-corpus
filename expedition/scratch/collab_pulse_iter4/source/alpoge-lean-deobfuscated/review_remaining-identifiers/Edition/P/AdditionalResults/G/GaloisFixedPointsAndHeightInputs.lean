/- Reading edition
Shows that automorphisms fixing an extension of the ground field fix lifted rational
points and combines analytic and algebraic inputs for canonical heights.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy
import P.Heights.P.PeriodSurjectivityAndProjectiveDescent
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry CanonicalHeights2 CanonicalHeights2.P.PeriodsAndProjectiveDescent
theorem CanonicalHeights2.P.PeriodsAndProjectiveDescent.smul_up_eq_self {K : Ground2} (A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K) {k : GroundField} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : CanonicalHeights2.RationalPoints A) : toAbsoluteGaloisGroup l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((toAbsoluteGaloisGroup l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Hypotheses.galois_comp_algebra_map]
  exact Hypotheses.CoordinateFamily.ext ((reassoc_of% e) (Hypotheses.CoordinateFamily.schemeHom (A := mollify A) (i := RingHom.id K) P))
theorem CanonicalHeights2.P.embed2 (projective_chart_result_of_embedding : CanonicalHeights2.EmbeddingCoordinateProperties) (projective_equivariance_of_torsion : CanonicalHeights2.ClosureAndGaloisTransferFromTorsion) (projective_coordinates_of_three_term : CanonicalHeights2.ThetaCoordinateModelProperties) (preserves_pairing_of_additivity : CanonicalHeights2.GaloisCompatibleHomCoordinates) (ind : CanonicalHeights2.InducedHomFamilyExists) (mon : CanonicalHeights2.CanonicalHeightBoundForInducedHom) (can : CanonicalHeights2.EmbeddingCanonicalHeightAgreement) : CanonicalHeights2.RationalImageAndCanonicalHeightBound := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨hBoundedDef, hScalarsFormula, hAdNeg, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.jet_block_map_eq_top P
    obtain ⟨b, v⟩ := exists_real_period_pair s.hFinMod.sg.2 (N.mulVec z)
    exact (hBoundedDef N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨y1Point, y2, hEmbedRel, -⟩ := (projective_chart_result_of_embedding K A m c).2.2 s.y s.emb.projective_chart_result_of_embedding
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.hFinMod.sg.thetaTorsion_ne_zero (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (projective_coordinates_of_three_term _ _ _ _ _ _ s.hFinMod T x τ ρ p).2.1
  refine perm_apply_eq_of_fixes_torsion (x0 _) fun γ => ?_
  have := (projective_equivariance_of_torsion _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (toAbsoluteGaloisGroup s.le γ)) (fun a => ⟨y1Point a, x0 _⟩) y2 hScalarsFormula (hEmbedRel (toAbsoluteGaloisGroup s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.exists_model_with_given_periods.jet_block_map_eq_top _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (toAbsoluteGaloisGroup s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.exists_model_with_given_periods.jet_block_map_eq_top a o
    have e' : toAbsoluteGaloisGroup s.le γ • s.π a = s.π a' := e.symm
    show NonzeroScalarProportional (x (F ψ (toAbsoluteGaloisGroup s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', hAdNeg, hAdNeg]
    exact chain_of_normal γ.toRingEquiv (d _) (preserves_pairing_of_additivity K A m c s ψ h γ a a' e') (d _)) (up A P)
  change NonzeroScalarProportional (x (F ψ (toAbsoluteGaloisGroup s.le γ • up A P))) _ at this
  rw [smul_up_eq_self] at this
  exact this
