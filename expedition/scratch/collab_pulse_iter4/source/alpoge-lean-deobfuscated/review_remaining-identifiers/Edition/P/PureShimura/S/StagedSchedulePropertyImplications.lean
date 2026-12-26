/- Reading edition
Defines staged properties over growing schedules for chart data and proves implications
between them, deriving later stages from basis, vanishing-criterion and section-span
hypotheses.
-/

import P.PureShimura.R.RapidTowersAndExplicitRelations
set_option autoImplicit false
noncomputable section

namespace PureShimura2.ModelValuationsAndHeights.T
open Matrix PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.K
open W (reindexRat AdmissibleExtension isIrreducibleDatum IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc CoordinateRankEmbedding HolomorphicGrowth ExponentVector logBalancedWordCount scaledOrbitSet Int IsNondegenerate2 uniformDimensionWitnessBound existsGoodWronskianScalar domainComplexDimension)
open SubdataAndModularForms (CoordStepRel CutOutInWeight2)
open SubdataAndModularForms.J (mem_coefficientSpace_iff2 mem_coeff_space_inf_level grading_rep)
variable {D₀ : Datum2} {y₀ : Vec2 D₀.n ℝ} (t₀ : Fin 2 → SquareMatrix D₀.n ℚ) (n w₀ : ℕ)

def firstCoordsSubmodule (D : Datum2) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → SquareMatrix D.n ℚ) (M : ℕ) : Prop :=
  isIrreducibleDatum D ∧ D.n ≤ n ∧ AdmissibleExtension D₀ D ι X X ∧ ExponentVector D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def ForAllPeriodSetups (P : (ℕ → ℕ) → ∀ D : Datum2, (Fin 2 → SquareMatrix D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, ReducedFourVertexData C s → ∀ D ι t M, firstCoordsSubmodule t₀ n D ι (s 0) t M → P s D t M
def ZilberPinkHolds2 : Prop := ∃ c : ℕ, ∀ D ι X t M, firstCoordsSubmodule t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), IntegralBasisChange D M w z ∧
  SizeAtMost2 D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → HasBoundedRepresentative ((X + M + w + B + 2) ^ c : ℕ) (z y)
def ExistsSubvarietyCover : Prop := ForAllPeriodSetups t₀ n fun s D t M => ∀ P, SizeAtMost2 D t M (s 2) (s 0) P → ∃ S, HolomorphicGrowth D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def ExistsUniformWeight : Prop := ForAllPeriodSetups t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : Vec2 D.n ℝ → Fin r → ℂ), IntegralBasisChange D M w z → CoordinateRankEmbedding D M w z (s 1)
def ExistsBoundedBasisChange : Prop := ForAllPeriodSetups t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.IsAutomorphicForm M w f ∧ f y ≠ 0) →
  SizeAtMost2 D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : Vec2 D.n ℝ → Fin r → ℂ) (S : _), IntegralBasisChange D M w u ∧ HolomorphicGrowth D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ HasBoundedRepresentative (s 6) (u y)
def ExistsBoundedProductRelation : Prop := ForAllPeriodSetups t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : Vec2 D.n ℝ → Fin m → ℂ) (b : Vec2 D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.IsAutomorphicForm M k (a · i)) → CoordinateRankEmbedding D M' k' b Δ → M' ∣ M →
  (∀ f, D.IsAutomorphicForm M (k * k') f → Int D.X Set.univ k' f a) → SizeAtMost2 D t M (s 5) (s 1) (fun y => HasBoundedRepresentative (s 6) (a y) ∧ HasBoundedRepresentative (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ IsBoundedAlgebraic (s 7) d ∧ ExplicitAbc D.X (s 7) d k' k (fun y => ρ • a y) b
def BalancedWordHypothesis : Prop := ForAllPeriodSetups t₀ n fun s D t M => ∀ w r (z : Vec2 D.n ℝ → Fin r → ℂ), w₀ ∣ w → CoordinateRankEmbedding D M w z (s 0) →
  SizeAtMost2 D t M (s 5) (s 1) (fun y => HasBoundedRepresentative (s 6) (z y)) → ∃ β lam, logBalancedWordCount D M w z β lam (s 3) (s 7)
def TaggedIndex (S : Scheme2) (C : ℕ) (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : Vec2 D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ scaledOrbitSet D M w ((S.C D).θ M) z ∧ ∀ s, ReducedFourVertexData C s → Y ≤ s 0 → CoordinateRankEmbedding D M w z (s 1) ∧
    (∃ β lam, logBalancedWordCount D M w z β lam (s 4) (s 17)) ∧ ∀ i, SizeAtMost2 D t M (s i) (s 2) fun y => HasBoundedRepresentative (s (i + 10)) (z y)
def BoundedRelationPrimeExtension (S : Scheme2) (C : ℕ) : Prop := ∀ D ι Y t M, firstCoordsSubmodule t₀ n D ι Y t M → ∃ (w r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), TaggedIndex w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem firstCoordsSubmodule.mono {D ι X X' t M} (h : firstCoordsSubmodule t₀ n D ι X t M) (l : X ≤ X') : firstCoordsSubmodule t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, growthBound_mono2 c l l, d, e, f, g.trans l, i.trans l⟩
theorem exists_weight_of_uniform_basis (h : ModularFunctionBounds.boundedHeightBasis) (c : CoordStepRel D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ ZilberPinkHolds2 t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, hMulLeftLe, m0, base_ad_cube_mul_vec, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 hMulLeftLe M w B m0 base_ad_cube_mul_vec d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, mem_coefficientSpace_iff2.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    uniformBasisDegreeBound_mono (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem singular_selection_of_vanishing (monoElt : ModelChartReductionBridge) (h : SubdataAndModularForms.boundedPointVanishingCriterion) (c : CutOutInWeight2 D₀ y₀ t₀) : ExistsSubvarietyCover t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, hMulLeftLe, m0, _, l, _⟩ P ⟨k, hkSpec, v, f, nz, p⟩ => ⟨{y | On2 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j hJ g fg z => eq_zero_of_eventually_zero_convex monoElt fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 hMulLeftLe _ _ _ (s 2) _
      (grading_rep L.canonical_heights_holds3 m0) ?_ (mem_coeff_space_inf_level (homogeneous_mul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.mulVec_mulVec_cancel2 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem uniformWeight_of_sectionSpan (h : SubdataAndModularForms.boundedSectionSpan) (c : CutOutInWeight2 D₀ y₀ t₀) (p : 0 < w₀) (zp : ZilberPinkHolds2 t₀ n w₀) : ExistsUniformWeight t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, hMulLeftLe, m0, base_ad_cube_mul_vec, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 hMulLeftLe M m0 base_ad_cube_mul_vec
  have e' : ∀ r (z : Vec2 D.n ℝ → Fin r → ℂ), IntegralBasisChange D M w z → CoordinateRankEmbedding D M w z (s 1) := fun r z b =>
    coordinateRankEmbedding_mono (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem mask_assignment_of_selection (monoElt : ModelChartReductionBridge) (zp : ZilberPinkHolds2 t₀ n w₀) (isFormula_set_eq : ExistsSubvarietyCover t₀ n) : ExistsBoundedBasisChange t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, isFormula_set_eq⟩ := isFormula_set_eq
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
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
theorem exists_nonvanishing_section2 {D : Datum2} {r M M' w Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (e : CoordinateRankEmbedding D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.IsAutomorphicForm M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (coordinateRankEmbedding_ne_zero e m)).elim fun i n =>
  ⟨_, homogeneous_pow3 (homogeneous_of_dvd_level (e.coordForm i) d) k, pow_ne_zero k n⟩
theorem productRelation_of_hypotheses (monoElt : ModelChartReductionBridge) (h : uniformDimensionWitnessBound) (zp : ZilberPinkHolds2 t₀ n w₀) (em : ExistsUniformWeight t₀ n w₀) (jacobianDiscrProduct : ExistsBoundedBasisChange t₀ n w₀) : ExistsBoundedProductRelation t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', jacobianDiscrProduct⟩ := jacobianDiscrProduct
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ hDeltaSpec d l fa hFaSpec hFaExtra ia p => ?_⟩
  have hComponent12 := a.2.2.2.2.2.2.1
  have := q.mulVec_mulVec_cancel2 0 1
  have := q.mulVec_mulVec_cancel2 1 6
  obtain ⟨w, hWSpec, -, e⟩ := em s q.down2 D ι t M a
  obtain ⟨r, z, hRZSpec, -⟩ := zp.choose_spec D ι _ t M a w 0 hWSpec
  obtain ⟨r', u, S, bu, isFormula_set_eq, hp⟩ := jacobianDiscrProduct s q.down2 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (exists_nonvanishing_section2 hFaSpec hFaExtra k) p
  obtain ⟨d, ρ, d0, hz, slotDegree⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z hRZSpec) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) hDeltaSpec
    hFaSpec.pos.2.2.2.1 (by omega) (holomorphic_growth_mono isFormula_set_eq (q.p 1 3 (by omega))) fa (fun i => homogeneous_of_dvd_level (hFaSpec.coordForm i) hFaExtra) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), hFaSpec.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (exists_independent_coordinate_subset monoElt hFaSpec)
    (fun _ => coordinateRankEmbedding_ne_zero hFaSpec) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.CramerKernelSpan.mono hz this, explicit_relation_mono slotDegree this⟩
theorem balancedWord_of_basisChange (monoElt : ModelChartReductionBridge) (h : existsGoodWronskianScalar) (jacobianDiscrProduct : ExistsBoundedBasisChange t₀ n w₀) : BalancedWordHypothesis t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, jacobianDiscrProduct⟩ := jacobianDiscrProduct
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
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
theorem exists_bound_of_step_hypotheses {S : Scheme2} (monoElt : ModelChartReductionBridge) (xs2 : SubdataAndModularForms.thetaFrameFromSpanningSections S) (hSpecial5 : SubdataAndModularForms.HasNonscalarAdjointCommutant D₀) (zp : ZilberPinkHolds2 t₀ n w₀) (isFormula_set_eq : ExistsSubvarietyCover t₀ n) (em : ExistsUniformWeight t₀ n w₀)
    (project2 : ExistsBoundedProductRelation t₀ n w₀) (lm : BalancedWordHypothesis t₀ n w₀) : ∃ C, BoundedRelationPrimeExtension t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, isFormula_set_eq⟩ := isFormula_set_eq
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, project2⟩ := project2
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, ReducedFourVertexData (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, ReducedFourVertexData (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨iteratedBound4 _ Y, iterated_tower_rapid, rfl, fun _ => ReducedFourVertexData.upperTail⟩
  have hComponent12 := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.down2 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have hMData := e m z b
  have hPosPart := hMData.pos.2.2.2.1
  have := hMData.pos.2.2.2.2
  have := q.mulVec_mulVec_cancel2 0 1
  have := q.mulVec_mulVec_cancel2 1 2
  have := q.mulVec_mulVec_cancel2 2 3
  have := q.mulVec_mulVec_cancel2 2 4
  have := q.mulVec_mulVec_cancel2 4 7
  have hQP := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : SizeAtMost2 D t M (r 7) (r 2) fun y => HasBoundedRepresentative (r 8) (z y) := p.imp_of_const dvd_rfl le_rfl hQP fun y m h =>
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
    replace p' : SizeAtMost2 D t M (s 7) (r 2) fun y => HasBoundedRepresentative (s 8) (z' y) := p'.imp_of_const dvd_rfl le_rfl hQP fun y m h =>
      uniformBasisDegreeBound_mono (h (coordinateRankEmbedding_ne_zero hMPrimeData m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, slotDegree⟩ := project2 _ (q.mono31 q' g 2 2).down2 D ι t M a2 w w m m' z z' M _ hPosPart d (show _ ≤ r 2 by omega) hMData.coordForm hMPrimeData dvd_rfl
      (fun f => hMData.int M w f a.2.2.2.2.1) ((p.conj2 monoElt (p'.imp_of_const dvd_rfl (g 7) le_rfl fun _ _ => id)).imp_of_const dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨uniformBasisDegreeBound_mono h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.imp_of_const dvd_rfl (by omega) le_rfl fun y m h => uniformBasisDegreeBound_mono (uniform_basis_bound_of_smul (uniform_basis_bound_of_explicit (B := s 9) slotDegree δ0 hPosPart (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := isFormula_set_eq _ (q.shift2 2).down2 D ι t M a2 _ (p.imp_of_const dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, xs2 D M w m z _ A _ (SubdataAndModularForms.J.hundred_le_lam hSpecial5 a.2.2.1) hMData b.2 (holomorphic_growth_mono h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, SizeAtMost2 D t M (s i) (s 2) fun y => HasBoundedRepresentative (s (i + 10)) (z y) := fun i => (key _ (q'.shift2 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.mulVec_mulVec_cancel2 0 (i + 1))]))).imp_of_const dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := coordinateRankEmbedding_mono hMData (ge s q' l 1)
  have := q'.mulVec_mulVec_cancel2 0 1
  exact ⟨e1, lm _ (q'.mono31 q' (fun _ => le_rfl) 1 10).down2 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end PureShimura2.ModelValuationsAndHeights.T
