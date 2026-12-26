/- Reading edition
Provides explicitly bounded rank embeddings and translate counting bounds, showing at most
(B+2)^k congruence translates meet a bounded region, and assembles these inputs into
larger effective statements.
-/

import P.SpecialPoints.K.KillingMatrixAndReductionCoverBounds
import P.PureShimura.P.PolynomialBoundsAndCongruenceTransport
import P.PureShimura.L.LieCentralizerSlicesAndGaloisTransport

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces PureShimura2.LinearGroup.EffectiveHeightBounds4
open Transfer4 (Lower2)
open W (reindexRat CoordinateRankEmbedding)
open scaleFactor5.SpecialPointStructure (basisChange_iff_entrywise)
variable {D : Datum2}
theorem explicit_rank_embedding {levelBound6 : ℕ} (hLevelInput4 : PureShimuraBounds2.ScaleAtLeast65536 levelBound6) {S : Scheme2} (sz : PureShimuraBounds2.Setup6.SizeAtMost2 D levelBound6) (exceptionRateNNReal : PureShimuraBounds2.EffectiveStabilizerBounds.boundedCoordinateWitness S D D.n levelBound6) (c : SubdataAndModularForms.hasBoundedRepresentationData D) :
    ∃ w r z, ∃ Δ ≤ PureShimuraBounds2.A 9 levelBound6, CoordinateRankEmbedding D 3 w (r := r) z Δ := by
  have := PureShimuraBounds2.Setup6.killing_det_le_ack hLevelInput4 sz
  obtain ⟨_, _, _, _, h⟩ := exceptionRateNNReal
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((killingMatrix2 D.L ℤ).det.natAbs + 3) 3 c.cut.chartData2.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) realMatrix_one).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevelInput4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevelInput4 | apply PureShimuraBounds2.Setup6.segmentProfile hLevelInput4 | apply PureShimuraBounds2.Setup6.scale2 hLevelInput4 | apply PureShimuraBounds2.Setup6.toPoint2 hLevelInput4, e⟩
theorem translate_counting_assembly (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (htPos2 : frameTransportUnderBasisChange) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.coordinateStabilizerBound S := by
  intro fr D levelBound6 cr hDist7 exceptionRateNNReal
  have hLevelInput4 := hDist7.hundred_le_lam
  have := hDist7.sz.1
  have : levelBound6 ≤ levelBound6 := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := explicit_rank_embedding hLevelInput4 hDist7.sz exceptionRateNNReal cr
  obtain ⟨c, PP, re, -, smul_of_isIntegral, -⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.reduce2 hDist7.red
  obtain ⟨c1, _, hc1Spec⟩ := hDist7.main3
  obtain ⟨c2, _, el⟩ := hDist7.uniform_point_stabilizer_bound
  obtain ⟨constC, _, fx⟩ : ∃ c ≤ PureShimuraBounds2.A 9 levelBound6, PureShimuraBounds2.EffectiveStabilizerBounds.parametricStabilizerWitness D.n 1 c := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevelInput4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevelInput4 | apply PureShimuraBounds2.Setup6.segmentProfile hLevelInput4 | apply PureShimuraBounds2.Setup6.scale2 hLevelInput4 | apply PureShimuraBounds2.Setup6.toPoint2 hLevelInput4, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.exists_killing_entry_bound hLevelInput4 hDist7.sz
  obtain ⟨Y, hY, hYPoly⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (levelBound6 * T ^ 2 + D.n + 2) ^ c1) ∧ PolynomiallyBounded Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow⟩
  have : Y 2 ≤ PureShimuraBounds2.A 9 levelBound6 := by rw [hY]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevelInput4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevelInput4 | apply PureShimuraBounds2.Setup6.segmentProfile hLevelInput4 | apply PureShimuraBounds2.Setup6.scale2 hLevelInput4 | apply PureShimuraBounds2.Setup6.toPoint2 hLevelInput4
  obtain ⟨e, hEventual, he⟩ := PureShimuraBounds2.Setup6.exists_shifted_power_bound_of_poly (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ constC)
    (by repeat' first | exact hYPoly | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow)
  refine ⟨e, hEventual.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevelInput4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevelInput4 | apply PureShimuraBounds2.Setup6.segmentProfile hLevelInput4 | apply PureShimuraBounds2.Setup6.scale2 hLevelInput4 | apply PureShimuraBounds2.Setup6.toPoint2 hLevelInput4), fun y U B M o de realMatrix M0 hM0Spec => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ
  refine projector_det_of_translate cn haStep lv map_arithmeticAction2 hγ (overflow_le_bucket_capacity D U y o).2.2.2.1 ?_
  replace o := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1
  replace de := PrimeFiltrationFamily.projection_level_map_aut g de
  replace realMatrix : PureShimura2.E.IsConjugateAtLevel D (U.map (castMap2 γ).mulVecLin) := realMatrix.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : hgZero2 ℚ γ *ᵥ hgZero2 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
    rw [← lie_center_map_aut g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, harm.monoElt (cast_matrix_intertwines_ad g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [lie_center_map_aut g]
  generalize U.map (castMap2 γ).mulVecLin = U at o de realMatrix
  generalize act2 γ y = y at o hr
  obtain ⟨G, g1, g2, hGSpec⟩ := gen overflow_le_bucket_capacity o realMatrix
  obtain ⟨t, x, m, p, n, b⟩ := hc1Spec U y _ _ G o (HeightBoundedSubspaces.mono (smul_of_isIntegral P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, hDeltaSpec, sampleDegrees, -, hPeriod⟩ := (el x m.1 t _ (ad_mulVec_centralizer_eq_zero p)).2 (HeightBoundedSubspaces.rowSchedule b fun i => HeightBoundedSubspaces.rowSchedule (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := sampleDegrees.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨hDeltaSpec, sampleDegrees, reindex_fixed_of_kernel_fixed (fun b => (hPeriod b).2) (ad_mulVec_centralizer_eq_zero p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ fixedSubspace (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [fixedSubspace, sub_mulVec, sub_eq_zero]) (hPeriod b)
  obtain ⟨l1, hLProperty⟩ := leftLeaf overflow_le_bucket_capacity energyBounds ((energyBounds D U y o).1 x m).1 p (compatible_of_admissible (d2 0).1) z fun b q => hGSpec _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [leftKer, ← l1, ← hLProperty] at k
  rw [Fin.sum_univ_one] at d1
  refine mono17 (htPos2 D w r _ Δ M _ y x _ E M0 hM0Spec (overflow_le_bucket_capacity D U y o).2.2.2.1 ⟨m.1, realSpan_le_realSpan_iff.2 (centralizer_symm le_rfl) m.2⟩
    (mono17 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces PureShimura2.LinearGroup.EffectiveHeightBounds4 PureShimura2.LinearGroup.CoordinateAgreement
open Siegel2 (intMatrixToReal2)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 count2)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : Datum2}
theorem explicit_translate_set_bound {levelBound6 : ℕ} (hLevelInput4 : PureShimuraBounds2.ScaleAtLeast65536 levelBound6) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (_ : D.n ≤ levelBound6)
    (scaleChain : ∃ c ≤ levelBound6, PureShimuraBounds2.Setup6.ProjectionAndSpanExponent D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ levelBound6) (c : ℝ) : ∃ k ≤ PureShimuraBounds2.A 20 levelBound6, ∀ P P', PureShimuraBounds2.EffectiveStabilizerBounds.B.reductionChartWitness D P c levelBound6 → PureShimuraBounds2.EffectiveStabilizerBounds.B.reductionChartWitness D P' c levelBound6 →
    PureShimuraBounds2.EffectiveStabilizerBounds.B.reductionChartPairWitness D P P' c Cb → PureShimuraBounds2.EffectiveStabilizerBounds.B.reductionChartPairWitness D P' P' c Cb → ∀ y U (B : ℕ), D.IntegralChangeOfBasis P c y → D.IsMinimalLie U y → D.PrimePowerOrbitLocalSpec U B →
    ∃ S : Finset (Vec2 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.subspaceSlice (D.lieCenter U) y, ∀ γ ∈ D.level2 3, LinearGroup.RationalSlTwoFrame D (D.lieCenter U) t x →
      |bounded_generated_field_properties D t t| ≤ B → D.IntegralChangeOfBasis P' c (act2 γ x) → act2 γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := scaleChain
  have : levelBound6 ≤ levelBound6 := le_rfl
  obtain ⟨k, kl, hk⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound ((2 * (C levelBound6 * (((C levelBound6 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevelInput4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevelInput4 | apply PureShimuraBounds2.Setup6.segmentProfile hLevelInput4 | apply PureShimuraBounds2.Setup6.scale2 hLevelInput4 | apply PureShimuraBounds2.Setup6.toPoint2 hLevelInput4), fun P P' h1 h2 h3 h4 y U B r hFlatY d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, hySpec, -⟩ := overflow_le_bucket_capacity D U y hFlatY.1
  obtain ⟨s, v, hVCondition, -⟩ := h1 U y B r hFlatY.1 d
  obtain ⟨N, nb, hDist7⟩ := (ha (D.lieCenter U) _ ((ha U _ s).2 ⊥ (show (⊥ : RationalSubspace D.n) ≤ _ from bot_le)).2).1 y hySpec
  obtain ⟨S, S1, hSProp⟩ := count2 (levelBound6 * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : Vec2 D.n ℝ) => ∃ V t, D.TorsionMatrixCompatibility V p ∧ D.IsCellProjection V N (of fun i j => d (0, i, j)) ∧
      LinearGroup.RationalSlTwoFrame D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - intMatrixToReal2 (of fun i j => d (2, i, j)) *ᵥ y ∈ project2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, hCond, hSpec⟩ ⟨V', t', b1, b2, first_index_card_le_two_pow_T, hCondPrime, hSpecPrime⟩
    obtain rfl := le_antisymm (le_of_basis_mem a2 a1 fun _ => (b2.2 _).1) (le_of_basis_mem b2 b1 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective D.mem
      (by rw [ad_cast_int, ad_cast_int, hCond, hCondPrime] : ad D.L ℚ (matrixCentralizer t) = ad D.L ℚ (matrixCentralizer t'))) i)
    refine frame_point_unique energyBounds b1 ⟨a1.1, ((project2 V).smul_mem_iff (projection_zero_of_neg_eigenvector hVCondition).ne').1 ?_⟩ a3 first_index_card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem hSpec hSpecPrime)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g ((energyBounds D _ y hySpec).1 x m).1).1
  obtain ⟨-, v', hVPrimeCondition, b1⟩ := h2 _ _ N r' o' (PrimeFiltrationFamily.projection_level_map_aut g hDist7)
  have p' := sl_two_frame_map g pi
  have b2 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (fiberPerm (ad_mulVec_centralizer_eq_zero p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← killing_eq_trace_ad_mul, ← bounded_generated_field_properties, killing_form_invariant_aut g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have first_index_card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, transpose_mul, mul_assoc, twisted_killing_transpose_conj g, ← mul_assoc, transpose_mul_killingForm_comm hVCondition (hConv2 hFlatY m).1, ← mul_assoc]
    refine congrArg (· * _) (matrix_ext_of_dot_mul_vec fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, PrimeFiltrationFamily.twisted_killing_pairing_eq, PrimeFiltrationFamily.twisted_killing_pairing_eq, PrimeFiltrationFamily.involution_eq_on_centralizer (overflow_le_bucket_capacity D _ y hySpec).2.2.2.1 m.2
      (realSpan_le_realSpan_iff.2 (centralizer_symm le_rfl) (weight_polynomial_matrix_bound hVCondition b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact hAux12 hVCondition hFlatY.1)
  refine hSProp (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hVPrimeCondition, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1 i j).trans (Nat.cast_le.2 (by omega)), (slotOf (b2 i j)).trans (Nat.cast_le.2 (by omega)),
      (slotOf (first_index_card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := auxNode hFlatY.1 (weight_polynomial_matrix_bound hVCondition (y - u)) fun z k => (two_pow_mono hVCondition _ k).trans (mul_eq_zero_of_right _ ((killing_symm _ _).trans
      (((exists_iterated_contraction D).2 y hFlatY.1.1).2.2 U ((minLie D U y).2 hFlatY).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, hStep16 hVCondition hFlatY.1 hu] at e
    change (B : ℝ) • intMatrixToReal2 γ.1 *ᵥ x - intMatrixToReal2 (γ.1 * v) *ᵥ y ∈ _
    rw [intMatrixToReal_mul3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem explicit_counting_assembly (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (c1 : PointMorphisms) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (bracket_coroot_sum : SelfCorrespondencePreservesLeafSpace)
    (exists_iterated_contraction : BoundedSymplecticDiagonalization) (hIgnore : Transfer4) (pc : hasSizeBound) (reduction_main2 : ChartVariationExists) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.schemeStabilizerBound S := by
  classical
  intro D levelBound6 hDist7
  have hLevelInput4 := hDist7.hundred_le_lam
  obtain ⟨c, PP, re, _, smul_of_isIntegral, Cb, hCbBound, bs⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.reduce2 hDist7.red
  obtain ⟨K, _, hKBound⟩ := explicit_translate_set_bound hLevelInput4 lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 exists_iterated_contraction hDist7.sz.1 hDist7.scaleChain hCbBound c
  obtain ⟨e, el, he⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLevelInput4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLevelInput4 | apply PureShimuraBounds2.Setup6.segmentProfile hLevelInput4 | apply PureShimuraBounds2.Setup6.scale2 hLevelInput4 | apply PureShimuraBounds2.Setup6.toPoint2 hLevelInput4), fun y k₀ U t x B hk hFlatY de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have hActionCondition := (map_arithmeticAction2 D D _ U y ((lv D 3).2 γ g) hFlatY.1).2.2.2.2 hFlatY
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at hActionCondition
  choose! Q countable4 hQ using fun P' (h' : P' ∈ PP) => hKBound P P' (smul_of_isIntegral P hP) (smul_of_isIntegral P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr hActionCondition (PrimeFiltrationFamily.projection_level_map_aut g de)
  obtain ⟨k₁, i₁, d₁⟩ := (zilber_pink_of_orthogonal_to_both D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (zilber_pink_of_orthogonal_to_both D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, hvSpec, hvBound, -⟩ := exists_galois_lift_on_slice overflow_le_bucket_capacity minLie c2 m0 c1 height_bound_of_offdiag bracket_coroot_sum m hFlatY h
    obtain ⟨t', p, q⟩ := galois_transport_preserves_norm m0 hIgnore pc reduction_main2 mv (k D v' v hvSpec.symm U U hvBound).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (PrimeFiltrationFamily.arithmetic_action_mem_domain g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (lie_center_map_aut g ▸ (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g (overflow_le_bucket_capacity D U y hFlatY.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (lie_center_map_aut g ▸ sl_two_frame_map g p) (by rwa [killing_form_invariant_aut g, q]) r⟩, _, PrimeFiltrationFamily.arithmeticAction_mul_apply β γ x' ▸
        ((m0 D (correspondenceOfDatum _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (countable4 P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => dvd_sub_mulVec lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 c2 m0 c1 height_bound_of_offdiag bracket_coroot_sum m m' hFlatY h⟩
end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
