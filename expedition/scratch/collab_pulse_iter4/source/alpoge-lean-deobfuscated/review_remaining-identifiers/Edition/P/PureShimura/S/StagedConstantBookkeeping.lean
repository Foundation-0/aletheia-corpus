/- Reading edition
Names the constants produced by each staged hypothesis and tracks their Ackermann-level
bounds, combining them into an overall bound for the scheme-level statement.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.T.TopLevelHeightReductionArgument

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.T
open Matrix PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.K
open W (reindexRat realSquareMatrix AdmissibleExtension isIrreducibleDatum IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc CoordinateRankEmbedding HolomorphicGrowth SubFamily ExponentVector hasBoundedDenominator boundedIntegralGeneratorData logBalancedWordCount)
open SubdataAndModularForms (HasCompatibleGaloisLift Span neatCompatibleMonoid)
open ModularFunctionBounds.GaloisTransferData (denomBound_mono denomBound_mul mono27)
open W.BoundedIntegralClosure (bounded_integrality_closure)
section
variable (D₀ : Datum2) (y₀ : Vec2 D₀.n ℝ) (t₀ : Fin 2 → SquareMatrix D₀.n ℚ) (n w₀ : ℕ)
def heightBasisConst := PureShimuraBounds2.Setup6.witnessRelation fun h : ModularFunctionBounds.boundedHeightBasis ∧ SubdataAndModularForms.CoordStepRel D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n
def sectionSpanConst (c : ℕ) := PureShimuraBounds2.Setup6.witnessRelation (fun h : SubdataAndModularForms.boundedSectionSpan ∧ 0 < w₀ ∧ SubdataAndModularForms.CutOutInWeight2 D₀ y₀ t₀ => h.1 w₀ h.2.1 D₀ y₀ t₀ h.2.2 n) c ()
def pointVanishingConst (c : ℕ) := PureShimuraBounds2.Setup6.witnessRelation (fun h : SubdataAndModularForms.boundedPointVanishingCriterion ∧ SubdataAndModularForms.CutOutInWeight2 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def weightBasisConst (c : ℕ) := PureShimuraBounds2.Setup6.witnessRelation (fun h : ModularFunctionBounds.nonvanishingAtTranslate ∧ SubdataAndModularForms.CutOutInWeight2 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def lamPowerConst := PureShimuraBounds2.Setup6.rowSchedule fun h : W.existsGoodWronskianScalar => h n
def frobeniusPrimeConst := PureShimuraBounds2.Setup6.rowSchedule fun h : heightBound24 => h n
def hypothesisAtLevel := PureShimuraBounds2.Setup6.rowSchedule fun h : W.crossIntegralityBound => h n
def adicLiftConst := PureShimuraBounds2.Setup6.rowSchedule fun h : SubdataAndModularForms.embeddingFactorizationBound => h n
def weightBasisRepConst := PureShimuraBounds2.Setup6.rowSchedule fun h : ModularFunctionBounds.ExistsBoundedModularForm => h n
variable {D₀}
def zilberPinkConst := PureShimuraBounds2.Setup6.rowSchedule fun h : ZilberPinkHolds2 t₀ n w₀ => h
def singularSelectionConst := PureShimuraBounds2.Setup6.rowSchedule fun h : ExistsSubvarietyCover t₀ n => h
def limitExtensionConst := PureShimuraBounds2.Setup6.rowSchedule fun h : ExistsUniformWeight t₀ n w₀ => h
def maskAssignmentConst := PureShimuraBounds2.Setup6.rowSchedule fun h : ExistsBoundedBasisChange t₀ n w₀ => h
def uniformModelConst := PureShimuraBounds2.Setup6.rowSchedule fun h : ExistsBoundedProductRelation t₀ n w₀ => h
def placementSizeConst := PureShimuraBounds2.Setup6.rowSchedule fun h : BalancedWordHypothesis t₀ n w₀ => h
end
theorem exists_iterated_poly_bound {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) {C a : ℕ} (p : C + 6 ≤ maxBound3) (q : a ≤ maxBound3) (k : ℕ) : ∃ c ≤ PureShimuraBounds2.A (2 * k + 3) maxBound3, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (iteratedBound4 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, show _ ≤ PureShimuraBounds2.A 3 maxBound3 from by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, fun X L l => le_trans (by
      rw [iteratedBound4]; push_cast; linarith [Nat.ceil_lt_add_one l]) (succ_mul_add_pow_le_pow (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, u₀, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), PureShimuraBounds2.Setup6.segmentProfile (j := 2 * k + 3 + 1) hSpecial5 (PureShimuraBounds2.Setup6.ad hSpecial5 (PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide)) u₀) (PureShimuraBounds2.Setup6.standardProductBasis p), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (nat_add_one_le_pow t 7) (zero_le_one.trans u)
    rw [iteratedBound4, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end PureShimura2.ModelValuationsAndHeights.T
namespace PureShimura2.ModelValuationsAndHeights.T
open Matrix PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.K
open W (reindexRat AdmissibleExtension isIrreducibleDatum IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc CoordinateRankEmbedding HolomorphicGrowth ExponentVector logBalancedWordCount scaledOrbitSet Int IsNondegenerate2 uniformDimensionWitnessBound existsGoodWronskianScalar domainComplexDimension)
open SubdataAndModularForms (CoordStepRel CutOutInWeight2)
open SubdataAndModularForms.J (mem_coefficientSpace_iff2 mem_coeff_space_inf_level grading_rep)
variable {D₀ : Datum2} {y₀ : Vec2 D₀.n ℝ} {t₀ : Fin 2 → SquareMatrix D₀.n ℚ} {n w₀ : ℕ}
theorem zilber_pink_const_of_basis {maxBound3 : ℕ} (h : ∃ c ≤ maxBound3, heightBasisConst D₀ y₀ t₀ n c w₀) : ∃ c ≤ maxBound3, zilberPinkConst t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun D ι X t M ⟨a1, a2, a3, hMulLeftLe, m0, base_ad_cube_mul_vec, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 hMulLeftLe M w B m0 base_ad_cube_mul_vec d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, mem_coefficientSpace_iff2.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    uniformBasisDegreeBound_mono (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem selection_const_of_vanishing {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) (monoElt : ModelChartReductionBridge) (_ : n ≤ maxBound3) (h : ∃ c ≤ maxBound3, pointVanishingConst D₀ y₀ t₀ n c) : ∃ c ≤ PureShimuraBounds2.A 5 maxBound3, singularSelectionConst t₀ n c := by
  obtain ⟨c, _, -, h⟩ := h
  refine ⟨c + n ^ 2, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, fun s q D ι t M ⟨a1, a2, a3, hMulLeftLe, m0, _, l, _⟩ P ⟨k, hIgnore, v, f, nz, p⟩ => ⟨{y | On2 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j hJ g fg z => eq_zero_of_eventually_zero_convex monoElt fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 hMulLeftLe _ _ _ (s 2) _
      (grading_rep L.canonical_heights_holds3 m0) ?_ (mem_coeff_space_inf_level (homogeneous_mul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.mulVec_mulVec_cancel2 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem limit_const_of_span {maxBound3 : ℕ} (h : ∃ c ≤ maxBound3, sectionSpanConst D₀ y₀ t₀ n w₀ c) (zp : ZilberPinkHolds2 t₀ n w₀) : ∃ c ≤ maxBound3, limitExtensionConst t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, hMulLeftLe, m0, base_ad_cube_mul_vec, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 hMulLeftLe M m0 base_ad_cube_mul_vec
  have e' : ∀ r (z : Vec2 D.n ℝ → Fin r → ℂ), IntegralBasisChange D M w z → CoordinateRankEmbedding D M w z (s 1) := fun r z b =>
    coordinateRankEmbedding_mono (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem mask_const_of_components {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) (monoElt : ModelChartReductionBridge) (zp : ∃ c ≤ maxBound3, zilberPinkConst t₀ n w₀ c) (isFormula_set_eq : ∃ c ≤ maxBound3, singularSelectionConst t₀ n c) : ∃ c ≤ PureShimuraBounds2.A 5 maxBound3, maskAssignmentConst t₀ n w₀ c := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C, _, isFormula_set_eq⟩ := isFormula_set_eq
  refine ⟨c + C, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, fun s q D ι t M a w P d l nz p => ?_⟩
  have hComponent12 := a.2.2.2.2.2.2.1
  have := q.mulVec_mulVec_cancel2 0 1
  have := q.mulVec_mulVec_cancel2 1 2
  have := q.mulVec_mulVec_cancel2 2 3
  have := q.mulVec_mulVec_cancel2 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := isFormula_set_eq _ (q.shift2 3).down2 D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.conj2 monoElt z).imp_of_const dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, uniformBasisDegreeBound_mono ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem uniform_model_const_of_components {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) (monoElt : ModelChartReductionBridge) (h : ∃ c ≤ maxBound3, PureShimuraBounds2.EffectiveStabilizerBounds.dimensionWitness n c) (zp : ZilberPinkHolds2 t₀ n w₀) (em : ∃ c ≤ maxBound3, limitExtensionConst t₀ n w₀ c)
    (jacobianDiscrProduct : ∃ c ≤ maxBound3, maskAssignmentConst t₀ n w₀ c) : ∃ c ≤ PureShimuraBounds2.A 5 maxBound3, uniformModelConst t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, em⟩ := em
  obtain ⟨C', _, jacobianDiscrProduct⟩ := jacobianDiscrProduct
  refine ⟨c + C + C', by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, fun s q D ι t M a k k' m m' A b M' Δ hTraceLifting d l fa hKCondition hKPrimeCondition ia p => ?_⟩
  have hComponent12 := a.2.2.2.2.2.2.1
  have := q.mulVec_mulVec_cancel2 0 1
  have := q.mulVec_mulVec_cancel2 1 6
  obtain ⟨w, saturation5, -, e⟩ := em s q.down2 D ι t M a
  obtain ⟨r, z, hRZSpec, -⟩ := zp.choose_spec D ι _ t M a w 0 saturation5
  obtain ⟨r', u, S, bu, isFormula_set_eq, hp⟩ := jacobianDiscrProduct s q.down2 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (exists_nonvanishing_section2 hKCondition hKPrimeCondition k) p
  obtain ⟨d, ρ, d0, hz, slotDegree⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z hRZSpec) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) hTraceLifting
    hKCondition.pos.2.2.2.1 (by omega) (holomorphic_growth_mono isFormula_set_eq (q.p 1 3 (by omega))) fa (fun i => homogeneous_of_dvd_level (hKCondition.coordForm i) hKPrimeCondition) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), hKCondition.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (exists_independent_coordinate_subset monoElt hKCondition)
    (fun _ => coordinateRankEmbedding_ne_zero hKCondition) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.CramerKernelSpan.mono hz this, explicit_relation_mono slotDegree this⟩
theorem placement_const_of_components {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) (monoElt : ModelChartReductionBridge) (h : ∃ c ≤ maxBound3, lamPowerConst n c) (jacobianDiscrProduct : ∃ c ≤ maxBound3, maskAssignmentConst t₀ n w₀ c) : ∃ c ≤ PureShimuraBounds2.A 5 maxBound3, placementSizeConst t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, jacobianDiscrProduct⟩ := jacobianDiscrProduct
  refine ⟨c + C, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (monoElt D).1
  have down2 : domainComplexDimension D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.mulVec_mulVec_cancel2 0 6
  obtain ⟨r', u, S, bu, isFormula_set_eq, hp⟩ := jacobianDiscrProduct s q.down2 D ι t M a (w * (w * (domainComplexDimension D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact exists_nonvanishing_section2 e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) isFormula_set_eq
    bu.1 bu.iff hp
  exact ⟨β, lam, log_balanced_count_mono h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem scheme_bound_of_component_consts {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) {S : Scheme2} (monoElt : ModelChartReductionBridge) (xs2 : SubdataAndModularForms.thetaFrameFromSpanningSections S) (b₀ : SubdataAndModularForms.HasNonscalarAdjointCommutant D₀) (zp : ∃ c ≤ maxBound3, zilberPinkConst t₀ n w₀ c) {C₁ : ℕ} (_ : C₁ ≤ maxBound3)
    (isFormula_set_eq : singularSelectionConst t₀ n C₁) (em : ∃ c ≤ maxBound3, limitExtensionConst t₀ n w₀ c) (project2 : ∃ c ≤ maxBound3, uniformModelConst t₀ n w₀ c) (lm : ∃ c ≤ maxBound3, placementSizeConst t₀ n w₀ c) :
    ∃ C ≤ PureShimuraBounds2.A 5 maxBound3, C₁ ≤ C ∧ BoundedRelationPrimeExtension t₀ n w₀ S C := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C₂, _, em⟩ := em
  obtain ⟨C₃, _, project2⟩ := project2
  obtain ⟨C₄, _, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, by omega, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, ReducedFourVertexData (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, ReducedFourVertexData (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨iteratedBound4 _ Y, iterated_tower_rapid, rfl, fun _ => ReducedFourVertexData.upperTail⟩
  have hComponent12 := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.down2 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have hMData := e m z b
  have w0 := hMData.pos.2.2.2.1
  have := hMData.pos.2.2.2.2
  have := q.mulVec_mulVec_cancel2 0 1
  have := q.mulVec_mulVec_cancel2 1 2
  have := q.mulVec_mulVec_cancel2 2 3
  have := q.mulVec_mulVec_cancel2 2 4
  have := q.mulVec_mulVec_cancel2 4 7
  have k2 := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : SizeAtMost2 D t M (r 7) (r 2) fun y => HasBoundedRepresentative (r 8) (z y) := p.imp_of_const dvd_rfl le_rfl k2 fun y m h =>
    uniformBasisDegreeBound_mono (h (coordinateRankEmbedding_ne_zero hMData m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, ReducedFourVertexData (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → SizeAtMost2 D t M (s 0) (r 2) fun y => HasBoundedRepresentative (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.mulVec_mulVec_cancel2 0 1
    have := q'.mulVec_mulVec_cancel2 1 7
    have := q'.mulVec_mulVec_cancel2 7 8
    have := q'.mulVec_mulVec_cancel2 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have hMPrimeData := e m' z' b'
    have := hMPrimeData.pos.2.2.2.2
    replace p' : SizeAtMost2 D t M (s 7) (r 2) fun y => HasBoundedRepresentative (s 8) (z' y) := p'.imp_of_const dvd_rfl le_rfl k2 fun y m h =>
      uniformBasisDegreeBound_mono (h (coordinateRankEmbedding_ne_zero hMPrimeData m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, slotDegree⟩ := project2 _ (q.mono31 q' g 2 2).down2 D ι t M a2 w w m m' z z' M _ w0 d (show _ ≤ r 2 by omega) hMData.coordForm hMPrimeData dvd_rfl
      (fun f => hMData.int M w f a.2.2.2.2.1) ((p.conj2 monoElt (p'.imp_of_const dvd_rfl (g 7) le_rfl fun _ _ => id)).imp_of_const dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨uniformBasisDegreeBound_mono h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.imp_of_const dvd_rfl (by omega) le_rfl fun y m h => uniformBasisDegreeBound_mono (uniform_basis_bound_of_smul (uniform_basis_bound_of_explicit (B := s 9) slotDegree δ0 w0 (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := isFormula_set_eq _ (q.shift2 2).down2 D ι t M a2 _ (p.imp_of_const dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, xs2 D M w m z _ A _ (SubdataAndModularForms.J.hundred_le_lam b₀ a.2.2.1) hMData b.2 (holomorphic_growth_mono h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, SizeAtMost2 D t M (s i) (s 2) fun y => HasBoundedRepresentative (s (i + 10)) (z y) := fun i => (key _ (q'.shift2 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.mulVec_mulVec_cancel2 0 (i + 1))]))).imp_of_const dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := coordinateRankEmbedding_mono hMData (ge s q' l 1)
  have := q'.mulVec_mulVec_cancel2 0 1
  exact ⟨e1, lm _ (q'.mono31 q' (fun _ => le_rfl) 1 10).down2 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩
end PureShimura2.ModelValuationsAndHeights.T
namespace PureShimura2.ModelValuationsAndHeights.T
open Matrix PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.K
open W (reindexRat AdmissibleExtension isIrreducibleDatum IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc CoordinateRankEmbedding ExponentVector RationalImageAndCanonicalHeightBound crossIntegralityBound GaussianRayAgreement)
open SubdataAndModularForms (CutOutInWeight2)
open SubdataAndModularForms.J (mem_coefficientSpace_iff2)
variable {D₀ : Datum2} {y₀ : Vec2 D₀.n ℝ} {t₀ : Fin 2 → SquareMatrix D₀.n ℚ} {n w₀ C₀ : ℕ} {S : Scheme2}
theorem exists_rescaled_relation_of_hypotheses {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (monoElt : ModelChartReductionBridge) (hZero5 : RationalImageAndCanonicalHeightBound S) (hk : ∃ c ≤ maxBound3, hypothesisAtLevel n c) (aeval_mul_of_eigen : ∃ c ≤ maxBound3, weightBasisConst D₀ y₀ t₀ n c)
    (saturation5 : ∃ c ≤ maxBound3, weightBasisRepConst n c) (cut : CutOutInWeight2 D₀ y₀ t₀) (project2 : ∃ c ≤ maxBound3, uniformModelConst t₀ n w₀ c) (_ : C₀ ≤ maxBound3) (hRelation3 : BoundedRelationPrimeExtension t₀ n w₀ S C₀) : ∃ C ≤ PureShimuraBounds2.A 5 maxBound3, C₀ ≤ C ∧ ∀ s, ReducedFourVertexData C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : Datum2) p q, firstCoordsSubmodule t₀ n D ι (s 0) t M → TaggedIndex w₀ S C₀ D t M (s 0) w z → firstCoordsSubmodule t₀ n D' ι' (s 0) t' M' →
      TaggedIndex w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → isIrreducibleDatum E → E.n = D.n → AdmissibleExtension D' E p 1 (s 1) →
      (∀ radius17 y, ExponentVector E p t' radius17 → On2 D' t' (s 11) y → On2 E radius17 (s 12) (reindexRat p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', ReducedFourVertexData C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic (s' 5) d ∧ ∀ η, E.EquivariantBasisChanges D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.IsHolomorphicAtIdentity j ∧
            ExplicitAbc D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (reindexRat (η * p) y)) z' := by
  obtain ⟨c₁, x₁, hk⟩ := hk
  obtain ⟨c₂, x₂, -, aeval_mul_of_eigen⟩ := aeval_mul_of_eigen
  obtain ⟨c₃, x₃, saturation5⟩ := saturation5
  obtain ⟨C₁, x₄, project2⟩ := project2
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5, by omega, ?_⟩
  clear x₁ x₂ x₃ x₄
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
  obtain ⟨ν, hNuPos, hNuBound, co⟩ := hZero5 D E r hEvenRename M 3 w gens z extAux _ _ hQMulNMulScalePos hLevel18 hE g.2.1 hGens
  obtain ⟨d₂, hDegreeSpec, hGramBound, T1⟩ := hk D E r hEvenRename M 3 w gens z extAux (s 2) β hEData lam lE (s 18) _ ν down2 (by omega) (by omega)
    (hNatAbsCastLe.trans (Int.ofNat_le.2 (by omega))) (hLevelAux.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) hQMulNMulScalePos hNuPos hLevel18 hE
    (log_balanced_count_mono logDisc (Q.p 2 5 (by omega)) le_rfl) (log_balanced_count_mono LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.mulVec_mulVec_cancel2 0 1
  have := Q'.mulVec_mulVec_cancel2 1 2
  have := Q'.mulVec_mulVec_cancel2 2 3
  have := Q'.mulVec_mulVec_cancel2 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * scaleA : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have hNatAbsLe := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le hNatAbsCastLe)
    have k2 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le hLevelAux)
    generalize (killingMatrix2 D.L ℤ).det.natAbs = a at hNuBound hNatAbsLe
    generalize (killingMatrix2 E.L ℤ).det.natAbs = b at hNuBound k2
    have b1 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have b2 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have first_index_card_le_two_pow_T := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have hProductEstimate := log_mul_le_of_le_pow (b := a * b * (M * 3)) (e := D.n ^ 2) hPos13 q0 hScaleAPos hNuPos (hNuBound.trans_eq (by simp only [mul_assoc])) routing_lower_bound
    generalize a * b * (M * 3) = c at b2 hProductEstimate
    generalize D.n ^ 2 = f at first_index_card_le_two_pow_T hProductEstimate
    have hMulFBound := Q'.m 1 2 (a := 2 * (q + s' 0 + scaleA) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + scaleA) + c) * f = u at hMulFBound hProductEstimate
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hQMulNMulScalePos) (Nat.one_le_cast.2 hNuPos))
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
theorem uniform_data_of_inductive_hypotheses {maxBound3 : ℕ} (hSpecial5 : PureShimuraBounds2.ScaleAtLeast65536 maxBound3) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (monoElt : ModelChartReductionBridge) (xs2 : SubdataAndModularForms.thetaFrameFromSpanningSections S) (hZero5 : RationalImageAndCanonicalHeightBound S) (cut : CutOutInWeight2 D₀ y₀ t₀) (ln : n ≤ maxBound3) (d₀ : D₀.n ≤ n)
    (zp : ∃ c ≤ maxBound3, heightBasisConst D₀ y₀ t₀ n c w₀) (em : ∃ c ≤ maxBound3, sectionSpanConst D₀ y₀ t₀ n w₀ c) (isFormula_set_eq : ∃ c ≤ maxBound3, pointVanishingConst D₀ y₀ t₀ n c)
    (aeval_mul_of_eigen : ∃ c ≤ maxBound3, weightBasisConst D₀ y₀ t₀ n c) (la : ∃ c ≤ maxBound3, lamPowerConst n c) (ch : ∃ c ≤ maxBound3, frobeniusPrimeConst n c) (hk : ∃ c ≤ maxBound3, hypothesisAtLevel n c)
    (re : ∃ c ≤ maxBound3, PureShimuraBounds2.EffectiveStabilizerBounds.dimensionWitness n c) (fa : ∃ c ≤ maxBound3, adicLiftConst n c) (saturation5 : ∃ c ≤ maxBound3, weightBasisRepConst n c) : PureShimuraBounds2.EffectiveStabilizerBounds.uniformAuxiliaryCoordinateData S D₀ n (PureShimuraBounds2.A 99 maxBound3) := by
  classical
  replace zp := zilber_pink_const_of_basis zp
  have hBaseStatement : ZilberPinkHolds2 t₀ n w₀ := zp.imp fun _ h => h.2
  replace isFormula_set_eq := selection_const_of_vanishing hSpecial5 monoElt ln isFormula_set_eq
  replace em := limit_const_of_span em hBaseStatement
  have jacobianDiscrProduct := PureShimuraBounds2.Setup6.flipFirstBlock (i := 10) (mask_const_of_components (PureShimuraBounds2.Setup6.hundred_le_lam hSpecial5) monoElt (PureShimuraBounds2.Setup6.relativeMass zp) isFormula_set_eq)
  have project2 := PureShimuraBounds2.Setup6.flipFirstBlock (i := 15) (uniform_model_const_of_components (PureShimuraBounds2.Setup6.hundred_le_lam hSpecial5) monoElt (PureShimuraBounds2.Setup6.relativeMass re) hBaseStatement (PureShimuraBounds2.Setup6.relativeMass em) jacobianDiscrProduct)
  obtain ⟨baseWitness, xs, isFormula_set_eq⟩ := isFormula_set_eq
  obtain ⟨C₀, x₀, hLeftBlock, hRelation3⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 20) (scheme_bound_of_component_consts (PureShimuraBounds2.Setup6.hundred_le_lam hSpecial5) monoElt xs2 cut.chartData2.2.1 (PureShimuraBounds2.Setup6.relativeMass zp) (PureShimuraBounds2.Setup6.up xs) isFormula_set_eq (PureShimuraBounds2.Setup6.relativeMass em) project2
    (PureShimuraBounds2.Setup6.flipFirstBlock (placement_const_of_components (PureShimuraBounds2.Setup6.hundred_le_lam hSpecial5) monoElt (PureShimuraBounds2.Setup6.relativeMass la) jacobianDiscrProduct)))
  obtain ⟨C₁, x₁, hRightBlock, hRightBlockBound⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 25) (exists_rescaled_relation_of_hypotheses (PureShimuraBounds2.Setup6.hundred_le_lam hSpecial5) height_bound_of_offdiag monoElt hZero5 (PureShimuraBounds2.Setup6.relativeMass hk) (PureShimuraBounds2.Setup6.relativeMass aeval_mul_of_eigen) (PureShimuraBounds2.Setup6.relativeMass saturation5) cut (PureShimuraBounds2.Setup6.ignoreExtra project2) x₀ hRelation3)
  obtain ⟨c₁, x₂, ch⟩ := ch
  obtain ⟨c₂, x₃, fa⟩ := fa
  choose r z hz using representativeOrZero cut hRelation3
  obtain ⟨c, hCPos, hc⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 99) (exists_iterated_poly_bound (C := C₁ + c₁ + c₂ + n) (PureShimuraBounds2.Setup6.hundred_le_lam (j := 30) hSpecial5) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecial5 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecial5 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecial5 | apply PureShimuraBounds2.Setup6.scale2 hSpecial5 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecial5) (PureShimuraBounds2.Setup6.standardProductBasis ln) 31)
  refine ⟨c, hCPos, r, z, fun D ι X M hRange down2 hLevelAux2 M0 hLevelCondition hComponent12 => ?_, fun Q₀ => ?_⟩
  swap
  · obtain ⟨ι₀, t, w, a, g⟩ := hz D₀ 3 1 _ cut.chartData2.1 d₀ growthBound_one three_pos dvd_rfl le_add_self
    have q := iterated_tower_rapid (C := C₁ + c₁ + c₂ + n) (Y := PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 3 + n + Q₀)
    have l := hc (PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 3) Q₀ Q₀.cast_nonneg
    rw [Nat.ceil_natCast] at l
    replace l : iteratedBound4 (C₁ + c₁ + c₂ + n) (PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 3 + n + Q₀) 31 ≤ (PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + Q₀ + 5) ^ c := Nat.cast_le.1 (l.trans_eq (by push_cast; ring))
    have s0 : iteratedBound4 (C₁ + c₁ + c₂ + n) (PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 3 + n + Q₀) 0 = PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 3 + n + Q₀ := rfl
    generalize iteratedBound4 (C₁ + c₁ + c₂ + n) (PureShimuraBounds2.EffectiveStabilizerBounds.proj2 D₀ + 3 + n + Q₀) = s at q l s0
    have := q.mulVec_mulVec_cancel2 0 2
    have := q.mulVec_mulVec_cancel2 4 14
    have := q.mulVec_mulVec_cancel2 14 31
    obtain ⟨k, hIgnore, v, f, nz, p⟩ := (g.2.2 s q.down2 (le_self_add.trans s0.ge)).2.2 4
    obtain ⟨Ξ, h1, h2⟩ := isFormula_set_eq _ (q.shift2 2).down2 D₀ ι₀ t 3 (a.mono ((le_self_add.trans s0.ge).trans (show s 0 ≤ s 2 by omega)))
      (fun y => W.SubFamily D₀ (s 4) y ∧ HasBoundedRepresentative (s 14) (z D₀ 3 y)) ⟨k, hIgnore, v, f, nz, fun y o n => ⟨o.choose_spec.2.2, p y o n⟩⟩
    exact ⟨Ξ, holomorphic_growth_mono h1 (show Q₀ ≤ s 2 by omega), fun y m => ⟨ModularFunctionBounds.GaloisTransferData.mono27 (h2 y m).2.1 (by omega),
      uniformBasisDegreeBound_mono (h2 y m).2.2 (Nat.cast_le.2 (by omega))⟩⟩
  clear xs x₀ x₁ x₂ x₃ hCPos ln
  obtain ⟨s, Q, s0, hundred_le_lam⟩ : ∃ s, ReducedFourVertexData (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', ReducedFourVertexData (C₁ + c₁ + c₂ + n) s' ∧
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
    obtain ⟨s', Q', l1, -, hScaleLe24⟩ := hundred_le_lam 0 le_rfl
    have := Q'.mulVec_mulVec_cancel2 0 7
    rw [add_zero] at hScaleLe24
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast hScaleLe24)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X hRange down2 hLevelAux2 M0 hLevelCondition hComponent12
  rw [s0] at a g
  obtain ⟨hLevel18, ⟨β, lam, logDisc⟩, -⟩ := g.2.2 s Q.down2 le_rfl
  refine ⟨⟨w, coordinateRankEmbedding_mono hLevel18 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' hRangeAux4 hWitnessBound2 hMNonneg4 hPrimeData hLogBound19 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) down2 (by omega) hLevel18 β lam (s 17) (Nat.cast_nonneg _)
      (log_balanced_count_mono logDisc (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have relativeMass : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, routing_lower_bound, hScaleLe24⟩ := hundred_le_lam _ relativeMass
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
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X down2 hRange hRangeAux4 hWitnessBound2.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos hInvol (Nat.pos_of_ne_zero fun z => hRangeAux4.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have hPowerBound := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => hRightBlockBound s Q.down2 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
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
  obtain ⟨s', Q', l1, routing_lower_bound, hScaleLe24⟩ := hundred_le_lam _ (Real.log_natCast_nonneg N)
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
