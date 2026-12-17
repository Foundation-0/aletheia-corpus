/- Reading edition
Combines logarithmic parameter estimates, explicit relations between coordinate systems
under rational basis changes, and representative coordinate choices to assemble the
top-level statement from the listed analytic and algebraic inputs.
-/

import P.PureShimura.S.StagedSchedulePropertyImplications
set_option autoImplicit false
noncomputable section

namespace PureShimura2.ModelValuationsAndHeights.T
open Matrix PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.K
open W (reindexRat AdmissibleExtension isIrreducibleDatum IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc CoordinateRankEmbedding ExponentVector RationalImageAndCanonicalHeightBound crossIntegralityBound GaussianRayAgreement)
open SubdataAndModularForms (CutOutInWeight2)
open SubdataAndModularForms.J (mem_coefficientSpace_iff2)
variable {D₀ : Datum2} {y₀ : Vec2 D₀.n ℝ} {t₀ : Fin 2 → SquareMatrix D₀.n ℚ} {n w₀ C₀ : ℕ} {S : Scheme2}

theorem log_mul_le_of_le_pow {N q a b ν L e : ℕ} (hPos13 : 0 < N) (q0 : 0 < q) (a0 : 0 < a) (hNuPos8 : 0 < ν) (h : ν ≤ ((q * N * a) ^ 2 * b) ^ e)
    (l : Real.log N ≤ L) : Real.log ((q * N * a : ℕ) * ν) ≤ (q + L + a + (2 * (q + L + a) + b) * e : ℕ) := by
  have k : ∀ m : ℕ, (m : ℝ) ≤ Real.exp 1 ^ m := fun m => by
    rw [Real.exp_one_pow]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have k1_2 : ((q * N * a : ℕ) : ℝ) ≤ Real.exp 1 ^ (q + L + a) := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (k q) ((Real.le_exp_of_log_le l).trans_eq (Real.exp_one_pow L).symm) N.cast_nonneg
      (by positivity)) (k a) a.cast_nonneg (by positivity)
  rw [Real.log_le_iff_le_exp (by positivity), ← Real.exp_one_pow, pow_add, pow_mul, pow_add _ (2 * _), mul_comm 2, pow_mul]
  refine mul_le_mul k1_2 ((Nat.cast_le.2 h).trans ?_) ν.cast_nonneg (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) k1_2 2) (k b) b.cast_nonneg
    (by positivity)) e

theorem exists_constant_bound_of_steps (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (monoElt : ModelChartReductionBridge) (hZero5 : RationalImageAndCanonicalHeightBound S) (hk : crossIntegralityBound) (aeval_mul_of_eigen : ModularFunctionBounds.nonvanishingAtTranslate) (saturation5 : ModularFunctionBounds.ExistsBoundedModularForm) (cut : CutOutInWeight2 D₀ y₀ t₀) (project2 : ExistsBoundedProductRelation t₀ n w₀)
    (hRelation3 : BoundedRelationPrimeExtension t₀ n w₀ S C₀) : ∃ C, C₀ ≤ C ∧ ∀ s, ReducedFourVertexData C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : Datum2) p q, firstCoordsSubmodule t₀ n D ι (s 0) t M → TaggedIndex w₀ S C₀ D t M (s 0) w z → firstCoordsSubmodule t₀ n D' ι' (s 0) t' M' →
      TaggedIndex w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → isIrreducibleDatum E → E.n = D.n → AdmissibleExtension D' E p 1 (s 1) →
      (∀ radius17 y, ExponentVector E p t' radius17 → On2 D' t' (s 11) y → On2 E radius17 (s 12) (reindexRat p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', ReducedFourVertexData C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic (s' 5) d ∧ ∀ η, E.EquivariantBasisChanges D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.IsHolomorphicAtIdentity j ∧
            ExplicitAbc D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (reindexRat (η * p) y)) z' := by
  obtain ⟨c₁, hk⟩ := hk n
  obtain ⟨c₂, _, -, aeval_mul_of_eigen⟩ := aeval_mul_of_eigen D₀ y₀ t₀ cut n
  obtain ⟨c₃, saturation5⟩ := saturation5 n
  obtain ⟨C₁, project2⟩ := project2
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by omega, ?_⟩
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 hECondition en bp up q0 lq
  obtain ⟨-, down2, hLevelAux2, -, -, -, hComponent12, ln⟩ := a
  obtain ⟨hRangeAux4, hComm, hWitnessBound2, ex', hMNonneg4, -, hLogBound19, -⟩ := a'
  have := Q.mulVec_mulVec_cancel2 0 1
  have := Q.mulVec_mulVec_cancel2 1 2
  have := Q.mulVec_mulVec_cancel2 2 3
  have := Q.mulVec_mulVec_cancel2 3 4
  have := Q.mulVec_mulVec_cancel2 4 5
  have := Q.mulVec_mulVec_cancel2 5 6
  have := Q.mulVec_mulVec_cancel2 6 7
  have := Q.mulVec_mulVec_cancel2 7 12
  have := Q.mulVec_mulVec_cancel2 12 18
  have := Q.mulVec_mulVec_cancel2 18 21
  have := Q.mulVec_mulVec_cancel2 21 23
  have := Q.mulVec_mulVec_cancel2 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨radius17, hScaleVarSpec⟩ := ModularFunctionBounds.GaloisTransferData.exists_commuting_lifts D' E p 1 (s 1) t' hRangeAux4 hECondition bp fun i => (ex' i).2
  have hScaleVarBound : firstCoordsSubmodule t₀ n E (p * ι') (s 1) radius17 3 := ⟨hECondition, en.trans_le down2, growthBound_mono2 (scalar_embedding_comp hRangeAux4 hWitnessBound2 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (hScaleVarSpec i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (hScaleVarSpec i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨gens, hEvenRename, extAux, -, hGens, hQuadraticStep⟩ := hRelation3 E _ _ _ _ hScaleVarBound
  obtain ⟨hE, ⟨hEData, lE, LE⟩, pE⟩ := hQuadraticStep _ (Q.shift2 1).down2 le_rfl
  obtain ⟨hLevel18, ⟨β, lam, logDisc⟩, -⟩ := g.2.2 _ (Q.shift2 1).down2 (show s 0 ≤ s 1 by omega)
  obtain ⟨shiftData, -, hShiftSpec⟩ := g'.2.2 s Q.down2 le_rfl
  obtain ⟨k, hIgnore, v, degree, binaryEncode, hV⟩ : SizeAtMost2 E radius17 3 (s 13) (s 3) fun y => HasBoundedRepresentative (s 23) (extAux y) := pE 12
  change CoordinateRankEmbedding E 3 gens extAux (s 2) at hE
  change CoordinateRankEmbedding D M w z (s 2) at hLevel18
  obtain ⟨A, iA, hFormNeZero⟩ := aeval_mul_of_eigen E _ _ radius17 hECondition hScaleVarBound.2.1 hScaleVarBound.2.2.1 hScaleVarBound.2.2.2.1 (E.level2 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨mem_coefficientSpace_iff2.2 degree, binaryEncode⟩
  replace iA : SubdataAndModularForms.neatCompatibleMonoid E (s 4) A := ⟨iA.1, iA.2.1, ModularFunctionBounds.GaloisTransferData.denomBound_mono iA.2.2 (Q.p 3 4 (by omega))⟩
  have hLevelAux := bp.2.2.2.2.1
  have hNatAbsCastLe := hLevelAux2.2.2.2.2.1
  have bp' : AdmissibleExtension D' E (A * p) (s 4) (s 4) := growthBound_mono2 (scalar_embedding_comp hECondition bp (scalar_embedding_of_basis_change iA.1 iA.2.2 hLevelAux)) (by omega) (by omega)
  obtain ⟨q', j₁, hQPrimeSpec, hDerivationBound, hj, hDerivationSpec, coordForm, it⟩ := saturation5 E D' (A * p) (s 4) hScaleVarBound.2.1 hECondition hRangeAux4 bp'
    (hWitnessBound2.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace hDerivationBound := hDerivationBound.trans (Q.p 4 5 (by omega))
  have hDimDivEq : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [hDimDivEq] at coordForm it
  generalize D.n / D'.n = e at e0 le coordForm it ⊢
  obtain ⟨-, -, -, hEPos, hELe⟩ := hE.pos
  obtain ⟨-, -, -, w0, hWeightLe⟩ := hLevel18.pos
  obtain ⟨-, -, -, hShiftPos, hShiftLe⟩ := shiftData.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have hEMulGensLe := Q.m 2 3 (a := e) (b := gens) (by omega) (by omega)
  have hMMulTripleQPos : 0 < M' * (3 * q') := by positivity
  have y' := hWitnessBound2.2.2.2.1 _ cut.chartData2.2.2.2
  have sz : SizeAtMost2 D' t' (3 * q') (s 11) (s 4) fun y => HasBoundedRepresentative (s 23) (j₁ y ^ gens • extAux (reindexRat (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, coordForm 3 k v degree, ⟨_, y', mul_ne_zero (pow_ne_zero _ (hDerivationSpec _ y')) (by
      rwa [reindexRat_mul, ← reindexRat_mul p])⟩, fun y o nz => uniform_basis_bound_smul (hV _ (by
        rw [reindexRat_mul]
        exact (up radius17 y hScaleVarSpec o).modularAction iA hLevelAux (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (hDerivationSpec y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, hRhoSpec, hTracePolyBounds, hMulLe17⟩ := project2 _ (Q.mono31 Q (fun _ => le_rfl) 6 17).down2 D' ι' t' (M' * (3 * q')) ⟨hRangeAux4, hComm,
    growthBound_mono2 hWitnessBound2 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', hMMulTripleQPos, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * gens) w' hEvenRename r' (fun y => j₁ y ^ gens • extAux (reindexRat (A * p) y)) z' M' _ (mul_pos e0 hEPos) g'.1
    (show _ ≤ s 6 by omega) (fun i => homogeneous_of_dvd_level (coordForm 3 gens _ (hE.coordForm i)) (dvd_mul_left _ _)) shiftData (dvd_mul_right _ _)
    (fun f => it 3 gens hEvenRename extAux _ _ w' f hE hMMulTripleQPos) (((sz.imp_of_const (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).conj2 monoElt
      ((hShiftSpec 11).imp_of_const (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).imp_of_const dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, uniformBasisDegreeBound_mono h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change IsBoundedAlgebraic (s 24) d₁ at hTracePolyBounds
  simp only [smul_smul] at hMulLe17
  obtain ⟨scaleA, hScaleAPos, hScaleABound, dA⟩ := ModularFunctionBounds.GaloisTransferData.denomBound_inv iA.1 hLevelAux iA.2.2
  replace hScaleABound := hScaleABound.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', hRhoPrimePow⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) hEPos
  obtain ⟨c', -⟩ := height_bound_of_offdiag D'
  obtain ⟨hOffdiagBound, -⟩ := height_bound_of_offdiag E
  refine ⟨gens, hEPos, by omega, fun N s' Q' hPos13 l1 routing_lower_bound => ?_⟩
  have hQMulNMulScalePos : 0 < q * N * scaleA := by positivity
  obtain ⟨ν, hNuPos8, hNuBound, co⟩ := hZero5 D E r hEvenRename M 3 w gens z extAux _ _ hQMulNMulScalePos hLevel18 hE g.2.1 hGens
  obtain ⟨d₂, hDegreeSpec, hGramBound, T1⟩ := hk D E r hEvenRename M 3 w gens z extAux (s 2) β hEData lam lE (s 18) _ ν down2 (by omega) (by omega)
    (hNatAbsCastLe.trans (Int.ofNat_le.2 (by omega))) (hLevelAux.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) hQMulNMulScalePos hNuPos8 hLevel18 hE
    (log_balanced_count_mono logDisc (Q.p 2 5 (by omega)) le_rfl) (log_balanced_count_mono LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.mulVec_mulVec_cancel2 0 1
  have := Q'.mulVec_mulVec_cancel2 1 2
  have := Q'.mulVec_mulVec_cancel2 2 3
  have := Q'.mulVec_mulVec_cancel2 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * scaleA : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have k1_2 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le hNatAbsCastLe)
    have hNatLe := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le hLevelAux)
    generalize (killingMatrix2 D.L ℤ).det.natAbs = a at hNuBound k1_2
    generalize (killingMatrix2 E.L ℤ).det.natAbs = b at hNuBound hNatLe
    have b1 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have b2 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have first_index_card_le_two_pow_T := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have hProductEstimate := log_mul_le_of_le_pow (b := a * b * (M * 3)) (e := D.n ^ 2) hPos13 q0 hScaleAPos hNuPos8 (hNuBound.trans_eq (by simp only [mul_assoc])) routing_lower_bound
    generalize a * b * (M * 3) = c at b2 hProductEstimate
    generalize D.n ^ 2 = f at first_index_card_le_two_pow_T hProductEstimate
    have hMulFBound := Q'.m 1 2 (a := 2 * (q + s' 0 + scaleA) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + scaleA) + c) * f = u at hMulFBound hProductEstimate
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hQMulNMulScalePos) (Nat.one_le_cast.2 hNuPos8))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl hProductEstimate) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + scaleA + u) + 2) (by omega))
  have hScaleLe24 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace hTracePolyBounds := W.CramerKernelSpan.mono hTracePolyBounds hScaleLe24
  replace hGramBound := W.CramerKernelSpan.mono hGramBound lb
  have hWeightedSumLe : ((w' + e * gens : ℕ) : ℝ) * s' 3 + (gens + w : ℕ) * s' 3 ≤ s' 5 := by
    have b1 := Q'.m 3 4 (a := w' + e * gens) (b := s' 3) (by omega) (by omega)
    have b2 := Q'.m 3 4 (a := gens + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add b1 b2).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ hDegreeSpec) (pow_ne_zero _ hRhoSpec), W.CramerKernelSpan.mono (W.CramerKernelSpan.mul (W.CramerKernelSpan.pow hGramBound _) (W.CramerKernelSpan.pow hTracePolyBounds _)) hWeightedSumLe,
    fun η hEtaSpec10 hEtaBound20 => ?_⟩
  have i' := mul_of_self hEtaSpec10 (ModularFunctionBounds.GaloisTransferData.basisChange_inv iA.1)
  have d' := den_mul_dvd_mul (mul_pos q0 hPos13) hScaleAPos hEtaBound20 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have hScaledPowerComparison := explicit_relation_smul (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ gens) (show ExplicitAbc D'.X _ d₂ gens w
    (fun y => j (reindexRat (A * p) y) • z (reindexRat (η * A⁻¹) (reindexRat (A * p) y))) fun y => extAux (reindexRat (A * p) y) from
      ⟨fun i => section_bound_comp_mapsTo (T1.1 i) bp'.2.2.2.1, fun i => section_bound_comp_mapsTo (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, hRhoPrimePow, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, reindexRat (η * A⁻¹) (reindexRat (A * p) y) = reindexRat (η * p) y := fun y => by
    rw [← reindexRat_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.logT.isUnit_det_of_basisChange iA.1)]
  simp only [smul_smul, e1] at hScaledPowerComparison
  rw [show gens * (e * w) = w * (e * gens) by ring]
  exact ⟨_, (holomorphicAtIdentitySubalgebra D').mul_mem ((holomorphicAtIdentitySubalgebra D').smul_mem ((holomorphicAtIdentitySubalgebra D').pow_mem hj w) ρ') (holomorphic_comp_equivariant_map L.cayley_param_bijection L.lie_domain_chart_structure c' hOffdiagBound
    (L.realMatrix_mul_ad_eq_ad_mul ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    explicit_relation_mono (explicit_relation_trans (explicit_relation_mono hScaledPowerComparison lb) (explicit_relation_mono hMulLe17 hScaleLe24) hGramBound hTracePolyBounds hEPos w0 hShiftPos (mul_pos e0 hEPos)) hWeightedSumLe⟩

theorem representativeOrZero (cut : CutOutInWeight2 D₀ y₀ t₀) (hRelation3 : BoundedRelationPrimeExtension t₀ n w₀ S C₀) (D : Datum2) (M : ℕ) : ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), ∀ ι X, isIrreducibleDatum D →
    D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι₀ t w, firstCoordsSubmodule t₀ n D ι₀ (X + n) t M ∧ TaggedIndex w₀ S C₀ D t M (X + n) w z := by
  classical
  have ad : ∀ ι X, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι t, firstCoordsSubmodule t₀ n D ι (X + n) t M :=
    fun ι X a b c d e f => let ⟨t, x⟩ := ModularFunctionBounds.GaloisTransferData.exists_commuting_lifts D₀ D ι X X t₀ cut.chartData2.1 a c fun i => (cut.inv i).2.2.1
      ⟨ι, t, a, b, growthBound_mono2 c le_self_add le_self_add, x, d, e, f.trans le_self_add, le_add_self⟩
  by_cases h : ∃ X ι t, firstCoordsSubmodule t₀ n D ι X t M
  · obtain ⟨ι₀, t, a⟩ := Nat.find_spec h
    obtain ⟨w, r, z, g⟩ := hRelation3 D ι₀ _ t M a
    exact ⟨r, z, fun ι X a1 a2 a3 hMulLeftLe hMulEqOne4 hGrowth10 => have l := Nat.find_min' h (ad ι X a1 a2 a3 hMulLeftLe hMulEqOne4 hGrowth10)
      ⟨ι₀, t, w, a.mono l, g.1, g.2.1, fun s q l' => g.2.2 s q (l.trans l')⟩⟩
  · exact ⟨0, 0, fun ι X a1 a2 a3 hMulLeftLe hMulEqOne4 hGrowth10 => (h ⟨_, ad ι X a1 a2 a3 hMulLeftLe hMulEqOne4 hGrowth10⟩).elim⟩

theorem top (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : uniformFromCore := by
  rintro S monoElt em isFormula_set_eq zp hZpProp hZero5 la ch hk re fa aeval_mul_of_eigen saturation5 D₀ ⟨y₀, t₀, cr⟩ n
  classical
  have cut : CutOutInWeight2 D₀ y₀ t₀ := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  obtain ⟨w₀, w0, zp⟩ := exists_weight_of_uniform_basis zp cr n
  have isFormula_set_eq := singular_selection_of_vanishing (n := n) monoElt isFormula_set_eq cut
  have em := uniformWeight_of_sectionSpan em cut w0 zp
  have project2 := productRelation_of_hypotheses monoElt re zp em (mask_assignment_of_selection monoElt zp isFormula_set_eq)
  obtain ⟨C₀, hRelation3⟩ := exists_bound_of_step_hypotheses monoElt hZpProp cut.chartData2.2.1 zp isFormula_set_eq em project2 (balancedWord_of_basisChange monoElt la (mask_assignment_of_selection monoElt zp isFormula_set_eq))
  obtain ⟨C₁, hC1Pos, exists_constant_bound_of_steps⟩ := exists_constant_bound_of_steps height_bound_of_offdiag monoElt hZero5 hk aeval_mul_of_eigen saturation5 cut project2 hRelation3
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₂, fa⟩ := fa n
  choose r z hz using representativeOrZero cut hRelation3
  obtain ⟨c, hc⟩ := iterated_tower_polynomial_bound (C₁ + c₁ + c₂ + n) n 31
  refine ⟨c, r, z, fun D ι X M hMProp down2 hLevelAux2 M0 hM0Prop hComponent12 => ?_⟩
  obtain ⟨s, Q, s0, hSeq⟩ : ∃ s, ReducedFourVertexData (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', ReducedFourVertexData (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨iteratedBound4 _ (X + n), iterated_tower_rapid, rfl, fun L l =>
    ⟨_, (iterated_tower_rapid (Y := X + n + ⌈L⌉₊)).shift2 24, iterated_tower_rapid.upperTail le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (iterated_tower_rapid.mulVec_mulVec_cancel2 0 24))), hc X L l⟩⟩
  have := Q.mulVec_mulVec_cancel2 0 1
  have := Q.mulVec_mulVec_cancel2 1 2
  have := Q.mulVec_mulVec_cancel2 2 3
  have := Q.mulVec_mulVec_cancel2 3 4
  have := Q.mulVec_mulVec_cancel2 4 11
  have := Q.mulVec_mulVec_cancel2 11 17
  have := Q.mulVec_mulVec_cancel2 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, hScaleLe24⟩ := hSeq 0 le_rfl
    have := Q'.mulVec_mulVec_cancel2 0 7
    rw [add_zero] at hScaleLe24
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast hScaleLe24)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X hMProp down2 hLevelAux2 M0 hM0Prop hComponent12
  rw [s0] at a g
  obtain ⟨hLevel18, ⟨β, lam, logDisc⟩, -⟩ := g.2.2 s Q.down2 le_rfl
  refine ⟨⟨w, coordinateRankEmbedding_mono hLevel18 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' hRangeAux4 hWitnessBound2 hMNonneg4 hPrimeData hLogBound19 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) down2 (by omega) hLevel18 β lam (s 17) (Nat.cast_nonneg _)
      (log_balanced_count_mono logDisc (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have hLogNonneg : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, routing_lower_bound, hScaleLe24⟩ := hSeq _ hLogNonneg
    exact ⟨σ, 𝔇, β, h, gaussianRayAgreement_mono h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl routing_lower_bound) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans hScaleLe24), h2⟩
  by_cases hInvol : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.CramerKernelSpan.mono W.CramerKernelSpan.one2 (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (hInvol (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X hRangeAux4 (hInvol.trans down2) hWitnessBound2 hMNonneg4 hPrimeData hLogBound19
  rw [s0] at a' g'
  obtain ⟨-, -, -, hWeightPos, lw⟩ := hLevel18.pos
  obtain ⟨-, -, -, hShiftPos2, lw'⟩ := (g'.2.2 s Q.down2 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X down2 hMProp hRangeAux4 hWitnessBound2.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos hInvol (Nat.pos_of_ne_zero fun z => hRangeAux4.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have hPowerBound := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => exists_constant_bound_of_steps s Q.down2 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (growthBound_mono2 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun radius17 y x ⟨l', b1, b2, first_index_card_le_two_pow_T⟩ =>
      On2.mono ((f2 p hp).2.2.2.1 t' radius17 _ l' y x b1 b2 first_index_card_le_two_pow_T) hPowerBound) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have hFactorDvdProd := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp hFactorDvdProd
  have b1 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have b2 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 hShiftPos2, mul_pos p0 (mul_pos e0 hWeightPos), b2.trans (by omega), fun N hPos13 => ?_⟩
  obtain ⟨s', Q', l1, routing_lower_bound, hScaleLe24⟩ := hSeq _ (Real.log_natCast_nonneg N)
  choose! d d0 hDist7 hd using fun p hp => hm p hp N s' Q'.down2 hPos13 l1 routing_lower_bound
  have := Q'.mulVec_mulVec_cancel2 0 5
  have := Q'.mulVec_mulVec_cancel2 5 6
  have hT : ∀ T ⊆ 𝓓, IsBoundedAlgebraic (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.CramerKernelSpan.mono (W.CramerKernelSpan.abelianProd T d _ fun p m => hDist7 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.CramerKernelSpan.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have hMuMulScaleLe : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) hScaleLe24
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.CramerKernelSpan.mono (W.CramerKernelSpan.pow zp μ) hMuMulScaleLe, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, hEtaSpec10, rfl, hEtaBound20⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := hFactorDvdProd p hp
  refine (hd p hp η hEtaSpec10 hEtaBound20).imp fun j T => ⟨T.1, ?_⟩
  have T1 := explicit_relation_mul_bounded T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have hIgnore := Nat.le_mul_of_pos_left k (m0 p hp)
  have hMulLe17 := explicit_relation_mul_bounded (pow_scale T1 (Nat.pos_of_mul_pos_left p0)) (W.CramerKernelSpan.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hIgnore]) hMuMulScaleLe)
  rwa [← pow_add, Nat.sub_add_cancel hIgnore, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at hMulLe17

end PureShimura2.ModelValuationsAndHeights.T
