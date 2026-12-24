/- Reading edition
Shows block restriction preserves linear approach for unipotent block matrices, gives a
conjugation difference identity, and combines many hypotheses to prove transport preserves
Lie domain dimension.
-/

import P.MixedShimura.T.TranslationInvariantSizeAndSpecialHulls
import P.MixedShimura.B.BlockSumsAndTransportGroupoid
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.G
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints (complexEquality L tripleNormLimit AffineThetaData integralSymplecticBlock hInitialBound3 ValuationFieldModels extendedForm BlockMatrix matrixCentralizer realPeriodCoords hMem8 intToComplex3 integerLattice4 congr_iff_limMatrix_eq congruent_iff_map_eq theta_datum compatibleLift_iff_transport IsAsymptoticallyDivisible HasBoundedDenominator4 topRightBlock bottomRightBlock standard_J_symplecticForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u : ℕ → MatrixFamily (g + r) ℤ}
variable {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L₀ 𝔲 : Sub r}

theorem blockRestrict_ratCast_unipotent (c : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) :
    reindexedSubmatrix (ratMatrixToComplex (toSubmodule2 c a v S)) = GaloisActionOnDomainPoints.GeometricPointStabilizers (J (Fin g) ℤ) c (ratMatrixToComplex a) (ratMatrixToComplex v) (ratMatrixToComplex S) := by
  have : reindexedSubmatrix (toSubmodule2 c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [toSubmodule2, matrixBlock, blockRestrict_reindex]
  refine (congrArg ratMatrixToComplex this).trans ?_
  rw [GaloisActionOnDomainPoints.GeometricPointStabilizers, ← ratCast_J_eq]
  ext (i | i | i) (j | j | j) <;> simp [ratMatrixToComplex, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem isLinearApproach_of_blockRestrict {X : ℕ → MatrixFamily (g + r) ℂ} (h : HasBoundedDenominator4 fun K => reindexedSubmatrix (X K)) : HasBoundedDenominator4 X := by
  have := h.scaleChain (fun i _ => (e3 g r).symm i) fun _ j => (e3 g r).symm j
  simp only [reindexedSubmatrix, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem isLinearApproach_unipotent (c : ℚ) {a : ℕ → MatrixFamily g ℚ} {v : ℕ → IsPowerProductForm g r ℚ} {S : ℕ → ReducedFourVertexData r ℚ} (h1 : HasBoundedDenominator4 fun K => ratMatrixToComplex (a K))
    (h2 : HasBoundedDenominator4 fun K => ratMatrixToComplex (v K)) (h3 : HasBoundedDenominator4 fun K => ratMatrixToComplex (S K)) : HasBoundedDenominator4 fun K => ratMatrixToComplex (toSubmodule2 c (a K) (v K) (S K)) := by
  have := (GaloisActionOnDomainPoints.blockMatrix_boundedDenom h1 h2 (h2.T.mul (GaloisActionOnDomainPoints.boundedDenom_intMatrixCast fun _ => J (Fin g) ℤ)).neg2 h3).add
    (isLinearApproach_const (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine isLinearApproach_of_blockRestrict ((congrArg HasBoundedDenominator4 (funext fun K => ?_)).mpr this)
  rw [blockRestrict_ratCast_unipotent, GaloisActionOnDomainPoints.GeometricPointStabilizers]
  generalize -((ratMatrixToComplex (v K))ᵀ * hMem8 (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [hInitialBound3, ratMatrixToComplex, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem conj_sub_decomp {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem cellsFromWires (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hUniformization7 : LocalUniformization) (minLie : MinimalLieDomainProperties) (hDoubleG : ThetaAndLieBounds.PeriodMatrixStructure) (hGaloisTransport : GaloisTransportOfLieDomains) (m1 : LieBlockAlgebraStatement) (hRouting4 : JacobiGroupLiftStatement) (hHeightBound41 : MixedCoordinateStatement) (hF : RelativeScaledBasisBound)
    (b1 : hBOne) (m : GaloisThetaTransport2 σ T T' u) (s : IsCompatibleSplitPresentation 𝔲 T B L₀) : ∃ β B', IsLowFixingSymplectic β ∧ tau2 (rationalSymplecticAction β T') = tau2 T' ∧ IsCompatibleSplitPresentation 𝔲 (rationalSymplecticAction β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ ApproximateIntertwining (fun K => ratMatrixToComplex β * hMem8 (u K)) (castBlockCommutatorPreimage (mk true (Siegel2.partner (tau2 T)) B L₀))
        (castBlockCommutatorPreimage (mk true (Siegel2.partner (tau2 T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound, hGrowth, hGrowthAux, hConstructionAux, h12⟩ := GaloisActionOnDomainPoints.cellsFromWires (theta_datum l1 m.pure.src)
    (theta_datum l1 m.pure.tgt) (theta_property_of_scaled_basis_bound hF m.pure.src) (theta_property_of_scaled_basis_bound hF m.pure.tgt) (matches_on_torsion_of_matrix_compatibility b1 m) ((hHeightBound41 g r).1 _ m.src).2.1
    ((hHeightBound41 g r).1 _ m.tgt).2.1 (by rw [GaloisActionOnDomainPoints.realCast_J]; exact ((l1 g).1 _ m.pure.src).2.2.1) GaloisActionOnDomainPoints.intToRat_J.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((hUniformization7 g).2.2.2.2 _ m.pure.src).1.2.2
      generalize hcLe2 (tau2 T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, GaloisActionOnDomainPoints.ratCastMatrix_mul _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, hTargetAux⟩ := symplectic_block_action_coordinates routing_lower_bound hHeightBound41 m.tgt (one_mem _) b₀ h1
  rw [((routing_lower_bound g).2.2.1 _).1] at a2
  rw [rat_matrix_to_complex_one, Matrix.one_mul] at a3 hTargetAux
  have t' : IsSplitGadget (Siegel2.partner (tau2 T')) B' L₀ := ⟨((hUniformization7 g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (commutes_of_partner_lie hUniformization7 m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', isLowFixingSymplectic_lift hRouting4 b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, hTargetAux.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [ofReal_matrix_injective (a3.trans (show _ = local_rules (lowerUnit T' + realMatrix b₀) by ext; simp [local_rules, realMatrix, ratMatrixToComplex]))]; exact hDepthExpLower
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (mem_toSubmodule_mk_iff m1 s.1).1 hA
  obtain ⟨a', p1, p2, hLiftAux⟩ := translationSize_of_commutators hUniformization7 minLie hDoubleG hGaloisTransport m.pure a ha
  obtain ⟨x', k, hLiftedX, hScalarCondition, hLiftRelation⟩ := h12 x hx
  have c1 := fun K => unipotent_mul_lie_block hRouting4 (b K) (c K) t (t'.1 _ (mem_of_mem_derived_lie (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, jacobiBlockMatrix 1 (b K) (c K) * jacobiBlockMatrix 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((hRouting4 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((hRouting4 g r).1 ℚ).2.1]; simp [scaledBoxBudget]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), ratMatrixToComplex (-X) = -ratMatrixToComplex X := fun X => by ext; simp [ratMatrixToComplex]
  have hCoordBounds : ∀ {b : ℕ → IsPowerProductForm g r ℚ} {c : ℕ → ReducedFourVertexData r ℚ}, (HasBoundedDenominator4 fun K => ratMatrixToComplex (b K)) → (HasBoundedDenominator4 fun K => ratMatrixToComplex (c K)) →
      HasBoundedDenominator4 fun K => ratMatrixToComplex (jacobiBlockMatrix 1 (b K) (c K)) := fun p q => isLinearApproach_of_blockRestrict (by simp only [blockRestrict_ratCast_lift]; exact GaloisActionOnDomainPoints.affineBlock_boundedDenom (isLinearApproach_const 1) p q)
  have hProductBound := ((hCoordBounds hGrowth hGrowthAux).mul (isLinearApproach_unipotent t p2 hScalarCondition (S := fun K => (k K : ℚ) • S)
    (by simp only [ratCast_smul3, Rat.cast_intCast]; exact (isLinearApproach_const S).smul_int k))).mul
      (hCoordBounds (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact hGrowth.neg2) (by simp only [n1]; exact hGrowthAux.neg2))
  simp only [← rat_matrix_to_complex_mul, c1] at hProductBound
  simp only [mul_assoc, c2, mul_one] at hProductBound
  have hPointwiseAux := fun K => t'.2.2.1 _ (mem_of_mem_derived_lie (p1 K)) _ (hAuxBound K).1
  refine ⟨_, fun K => (mem_toSubmodule_mk_iff m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (hLiftedX K) (hPointwiseAux K)) (B'.smul_mem t (hAuxBound K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (hAuxBound K).1 _ (hLiftedX K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (hAuxBound K).1 _ (hPointwiseAux K))))
      (L₀.smul_mem _ (hAuxBound K).2), rfl⟩, hProductBound, ?_⟩
  have hMatrixDiffBound : IsAsymptoticallyDivisible fun K => ratMatrixToComplex (jacobiBlockMatrix 1 b₀ c₀) * hMem8 (u K) - ratMatrixToComplex (jacobiBlockMatrix 1 (b K) (c K)) * reindex (e3 g r) (e3 g r) (hMem8 (d K)) :=
    block_of_blockRestrict (hConstructionAux.congr fun K _ => (blockRestrict_mul_sub_mul _ _ _ _).trans (by
      rw [blockRestrict_ratCast_lift, blockRestrict_ratCast_lift, blockRestrict_reindex, rat_matrix_to_complex_one]; rfl))
  have E2 : IsAsymptoticallyDivisible fun K => reindex (e3 g r) (e3 g r) (hMem8 (d K)) * ratMatrixToComplex (toSubmodule2 t a x S) -
      ratMatrixToComplex (toSubmodule2 t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (e3 g r) (e3 g r) (hMem8 (d K)) :=
    block_of_blockRestrict ((hLiftRelation t (ratMatrixToComplex a) (fun K => ratMatrixToComplex (a' K)) (ratMatrixToComplex S) (by simp only [← upperBlock_eq_toBlocks11]; exact hLiftAux)).congr fun K _ =>
      (blockRestrict_mul_sub_mul _ _ _ _).trans (by rw [blockRestrict_ratCast_unipotent, blockRestrict_ratCast_unipotent, blockRestrict_reindex, ratCast_smul3, Rat.cast_intCast]; rfl))
  refine (((hMatrixDiffBound.mul (isLinearApproach_const (toSubmodule2 t a x S))).sub2 (hProductBound.mul_of_divisible hMatrixDiffBound)).add ((hCoordBounds hGrowth hGrowthAux).mul_of_divisible E2)).congr fun K _ => ?_
  have := congrArg ratMatrixToComplex (c1 K)
  rw [rat_matrix_to_complex_mul, rat_matrix_to_complex_mul] at this
  exact conj_sub_decomp this
theorem transport_preserves_dim_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hUniformization7 : LocalUniformization) (minLie : MinimalLieDomainProperties) (hTransport9 : LieDomainTransportByIsomorphism) (g1 : NormalizedThetaGaloisExistence) (hDoubleG : ThetaAndLieBounds.PeriodMatrixStructure) (hGaloisTransport : GaloisTransportOfLieDomains) (m1 : LieBlockAlgebraStatement)
    (hRouting4 : JacobiGroupLiftStatement) (hHeightBound41 : MixedCoordinateStatement) (hSymplecticInput : ComplexStructureEquivariance) (hSlotBound7 : MumfordTateAlgebraStatement) (hTransferRow : ConjugationTransportStatement) (hAdmissible43 : UnipotentDecompositionStatement) (hF : RelativeScaledBasisBound) (b1 : hBOne) (ga : GaloisTransportExistence) (g2 : GaloisTransportUnique)
    (hMainInput3 : GaloisTransportGroupoid) : TransportPreservesDimension := by
  intro g r
  have main : ∀ σ (T T' : CoordinateFamily (g + r)) u (𝔲 : Sub r), GaloisThetaTransport2 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      hFinMod (specialHull 𝔲 T') T' ≤ hFinMod (specialHull 𝔲 T) T ∧ (hFinMod (specialHull 𝔲 T) T ≤ hFinMod (specialHull 𝔲 T') T' →
        ApproximateIntertwining (fun K => hMem8 (u K)) (castBlockCommutatorPreimage (specialHull 𝔲 T)) (castBlockCommutatorPreimage (specialHull 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, IsLowFixingSymplectic α → X ∈ siegelBlockMatrices g r → rationalSymplecticAction α X ∈ siegelBlockMatrices g r ∧ hFinMod (specialHull 𝔲 (rationalSymplecticAction α X)) (rationalSymplecticAction α X) = hFinMod (specialHull 𝔲 X) X ∧
        (∀ A ∈ castBlockCommutatorPreimage (specialHull 𝔲 X), α * A * α⁻¹ ∈ castBlockCommutatorPreimage (specialHull 𝔲 (rationalSymplecticAction α X))) ∧
        ∀ A ∈ castBlockCommutatorPreimage (specialHull 𝔲 (rationalSymplecticAction α X)), α⁻¹ * A * α ∈ castBlockCommutatorPreimage (specialHull 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := hTransferRow g r α p
      have a := ((hSymplecticInput g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((hSlotBound7 g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((hTransferRow g r _ c0).2.2.2 _ (specialHull 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (inv_mul_and_mul_inv p).2, one_mul, mul_assoc, (inv_mul_and_mul_inv p).2, mul_one]).2.1 A h
        (((hSlotBound7 g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (hAdmissible43 g r T m.src).1
    have pα := isLowFixingSymplectic_lift hRouting4 b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, hBetaAux, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := exists_split_presentation_of_mem_partner hUniformization7 m1 hSlotBound7 hAdmissible43 a1 hu w
    obtain ⟨γ, B', hGamma, t1, s', t2, hGammaAux⟩ := cellsFromWires l1 routing_lower_bound hUniformization7 minLie hDoubleG hGaloisTransport m1 hRouting4 hHeightBound41 hF b1 m₁ s
    obtain ⟨-, c2, -, hBetaTarget⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, hGammaTarget⟩ := mv hGamma m₁.tgt
    obtain ⟨f1, f2⟩ := mk_le_iff3 hUniformization7 m1 hSlotBound7 hAdmissible43 d1 s'
    have hSourceAux := (mk_le_iff3 hUniformization7 m1 hSlotBound7 hAdmissible43 a1 s).2
    have hSdEq := (congrArg sd t1).trans (hGaloisTransport g σ _ _ _ m₁.pure).1
    have hSpanFinrankLe : hFinMod (specialHull 𝔲 _) (rationalSymplecticAction γ (rationalSymplecticAction β T')) ≤ hFinMod _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at hSourceAux hGammaAux
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← eq_split_of_dimension_le routing_lower_bound hUniformization7 hTransport9 m1 hRouting4 hHeightBound41 hSlotBound7 hTransferRow hAdmissible43 d1 hu s' (by omega)] at hGammaAux
    exact translationSize_of_conj (inv_mul_and_mul_inv pα).1 (inv_mul_and_mul_inv pβ).1 (bounded_of_shared_interval hBetaAux) (translationSize_of_conj (α := 1) (α' := 1) (one_mul 1) (inv_mul_and_mul_inv hGamma).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [rat_matrix_to_complex_one, intToComplex3]⟩⟩) hGammaAux (fun A h => by simpa using h) hGammaTarget) a3 hBetaTarget
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((hMainInput3 g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, maps_integer_steps_of_approx_intertwining m.action_entry_compatible hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end MixedShimura2.G
