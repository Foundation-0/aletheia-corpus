/- Reading edition
Defines compatibility between local charts and theta families under Galois conjugation,
proves proportionality is an equivalence, extracts congruence elements, and combines
hypotheses to obtain chart compatibility and genus transfer.
-/

import P.PureShimura.T.TranslatedFormVectorRelations
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5
open Matrix Complex Filter Topology ProjectionAlgebra KillingDualReconstruction
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix finite_coord_valuations_below_one arithmeticAction_mul_apply arithmeticAction_one_apply arithmeticAction_mem_of_terms integral_automorph_props)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
open EntrywiseAnalyticAt (domainActionMatrix)
open Siegel2 (NonzeroScalarProportional)
open ModularDescentOfCorrespondences (jetCorrespondence_congr jetCorrespondence_smul proportional_theta_at_correspondence slash_eq_of_congruence)
def ChartThetaCompatibility : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D), ∃ (C : D.ThetaFamilyData) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ ExpansionTermIndex M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.GaloisCompatibleData σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.IsComponentwiseRelated c (w 3) (C.θ 3) (C.θ 3)
namespace ChartAssembly
variable {D : Datum2} {K : LocalAlgebraicChart D} {Y : depth4 D} {N w : ℕ} {x y : Vec2 D.n ℝ} {c d : HasBoundedDuplicationModel D} {f g : ComplexFunction2 D} {ζ : ℂ} {e : SquareMatrix D.n ℝ}
  {u v : ℕ → SquareMatrix D.n ℤ} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws) (it : ChartAnalyticityLaws) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (c2 : F.hTwoLeC) (un : PolyGrowthCongruentIsUnipotent) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer)
theorem first_index_card_le_two_pow_T (Y : depth4 D) : ExpansionTermIndex 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem proportional_symm9 {κ : Type} {a b : κ → ℂ} : NonzeroScalarProportional a b → NonzeroScalarProportional b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem proportional_trans8 {κ : Type} {a b c : κ → ℂ} : NonzeroScalarProportional a b → NonzeroScalarProportional b c → NonzeroScalarProportional a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include hBlockEnd
include it in
theorem move (ignoreExtra : ContinuationAlongContractible) (hDistLe6 : TraceBallsContractibleAndCovering) (j : K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3)) (T : ParameterFiberPair c.σ (K.IsComponentwiseRelated · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → ComplexFunction2 D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.polynomialGrowthFunctions ∧ TaggedMatrixRank D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y = x ∧ K.IsComponentwiseRelated d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, b1, -, hBlockEnd2, -, -, i⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := ignoreExtra D K _ _ _ (first_index_card_le_two_pow_T Y) b _ D.X ι n F' ModularDescentOfCorrespondences.nhdsWithin_self (hDistLe6 D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', hSpec64, -, hBlockEndA, -, -, hIndexA⟩ := (hBlockEnd D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [hSpec64, a1, b1], hBlockEndA.trans a2, fun l => (hIndexA _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, hSpec64⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (hBlockEnd D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, b1]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => jetCorrespondence_congr hBlockEnd ((d3 _ _ _).1 (hSpec64 l))
    ((it D _).2.2 _ _ ModularDescentOfCorrespondences.nhdsWithin_self isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ Transport4.holomorphic hBlockEnd (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((Transport4.huSpec3 hBlockEnd (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem exists_congruence_of_proportional (a : K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : NonzeroScalarProportional (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.level2 3, c.y' = act2 δ x :=
  (first_index_card_le_two_pow_T Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (proportional_trans8 b (proportional_symm9 (proportional_theta_at_correspondence hBlockEnd a)))
include cn c2
include un in
theorem target_matches (he : IsCompactFactorProjection D e) (a : K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.IsComponentwiseRelated d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (e3 : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, b1, b2, -, hDistBound⟩ := un D K _ _ _ (first_index_card_le_two_pow_T Y) e c d _ he a e1 e3 b
  obtain rfl := linear_combination_not_torsion c2 b1 c.ok.1 (b2.symm.trans e2)
  exact jetCorrespondence_congr hBlockEnd ((hDistBound j f g).1 h) (fun x m => by rw [scaleFactor5.K.intSlash_eq_realSlash_cast, L.cast_integral_matrix_one, scaleFactor5.K.slash_one_apply cn m]) fun _ _ => rfl
include it haStep
theorem jet_row_reconstruction_of_inputs (hPos13 : 0 < N) (hThreeDvd2 : 3 ∣ N) (h : CombinedMaskIndex K Y ζ d v) {A γ β} (m : γ ∈ D.level2 3) (m' : β ∈ D.level2 3) (a : ShiftedBasisRel K Y d N 1 1 A 1)
    (b : ShiftedBasisRel K Y d N 1 γ A β) : queryKey (ZMod N) (v N) * queryKey (ZMod N) γ.1 = queryKey (ZMod N) β.1 * queryKey (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.hIgnore N hPos13 hThreeDvd2
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := indicator2 cn hPos13 hThreeDvd2 (one_mem _) (a.r hBlockEnd it haStep hPos13 hThreeDvd2 (one_mem _) (one_mem _) (p2.one2 cn hBlockEnd hPos13 hThreeDvd2 (isUnit_of_isAutomorphism (h.wr N hPos13).1) p1))
  obtain ⟨β', hBetaMem, hBetaSpec⟩ := l γ m
  rw [hBetaSpec.1, sector_and_auxiliary_inputs cn c2 hPos13 hThreeDvd2 m' hBetaMem d.ok.1 (b.det cn hBlockEnd it haStep hPos13 hThreeDvd2 m) (b.r hBlockEnd it haStep hPos13 hThreeDvd2 m' hBetaMem hBetaSpec.2 _ d.ok.1)]
include finiteIndex
theorem exists_mask_index_congr_one2 (el : SpecialPointStructure2) (hLift45 : discLiftingCriterion) (hk : LevelTransport) (mk : extendLie) (he : IsCompactFactorProjection D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : HasBoundedDuplicationModel D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → ParameterFiberPair c.σ (K.IsComponentwiseRelated · (Y.w 3) (Y.η 3) (Y.η 3)) → TaggedIndex K Y (N₀ * M) c → ∃ u, CombinedMaskIndex K Y ζ c u ∧ sameValueAt M (u M) 1 := by
  obtain ⟨N₀, hPos13, H⟩ := mk D e he
  refine ⟨N₀, hPos13, fun M c M0 hMLarge z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (first_index_card_le_two_pow_T Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', TaggedMatrixRank D (Y.w N) f → D.IsAutomorphicForm N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.level2 3, ∀ β,
      ν N (castMap2 γ) = castMap2 β → K.J c (Y.w N) (EntrywiseAnalyticAt.certificateBoxes D γ (Y.w N) f) (EntrywiseAnalyticAt.certificateBoxes D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, ModularDescentOfCorrespondences.slash_rat_cast_eq, ModularDescentOfCorrespondences.slash_rat_cast_eq] at this
  have hShiftInvariant : ∀ N, 0 < N → 3 ∣ N → ∀ A B, ShiftedBasisRel K Y c N A 1 B 1 → ∀ γ ∈ D.level2 3, ∀ β ∈ D.level2 3, ν N (castMap2 γ) = castMap2 β → ShiftedBasisRel K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => jetCorrespondence_congr hBlockEnd (nu N a b _ _ (ModularDescentOfCorrespondences.growthRate cn haStep finiteIndex a (coordForm haStep a b (one_mem _) A l) m).2
      (coordForm haStep a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [slash_mulVec_translateVec cn m q, one_mul]) fun x q => by rw [slash_mulVec_translateVec cn m' q, one_mul]
  obtain ⟨u, u1, hLeMul3, hUSpec⟩ := H M ν M0 hMLarge t fun γ m => by
    have a := mul_pos hPos13 M0
    have b := hMLarge.mul_left N₀
    obtain ⟨τ, hTauSpec, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.level2 3, ShiftedBasisRel K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      jetCorrespondence_congr hBlockEnd (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, b1, b2⟩ := (t.int _ a b γ m).1
    have := sector_and_auxiliary_inputs cn c2 a b m b1 c.ok.1 ((q γ m).det cn hBlockEnd it haStep a b m)
      ((q γ m).r hBlockEnd it haStep a b m b1 (hShiftInvariant _ a b _ _ (q 1 (one_mem _)) γ m β b1 b2) _ c.ok.1)
    exact ⟨β * γ⁻¹, mem_congruenceSubgroup_of (mul_mem b1 (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, b2]⟩
  have wr : ∀ N, 0 < N → IsGoodSection (queryKey (ZMod N) (u N)) := fun N a => fixing_mod_iff.2 ⟨(hUSpec N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((sameValueAt_iff_reduce_eq.1 k).trans (map_one _)))), (hUSpec N a).1⟩
  refine ⟨u, ⟨z, G.1, sameValueAt_iff_reduce_eq.2 ((sameValueAt_iff_reduce_eq.1 (hLeMul3 3 M M0 hMLarge)).trans (dropUnit hMLarge (sameValueAt_iff_reduce_eq.1 u1))), hLeMul3, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.level2 3, ∀ β, ν N (castMap2 γ) = castMap2 β → queryKey (ZMod N) (u N) * queryKey (ZMod N) γ.1 = queryKey (ZMod N) β.1 * queryKey (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact sameValueAt_iff_reduce_eq.1 ((hUSpec N a).2.2 γ m β b i)
  have hAtZero3 := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.IsAutomorphicForm N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (hLift45 D K _ _ _ (first_index_card_le_two_pow_T Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (ModularDescentOfCorrespondences.growthRate cn haStep finiteIndex a (hAtZero3 i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have hGammaMem := roundedWeight_le_scaled b m
    obtain ⟨β, b1, b2⟩ := (t.int N a b γ hGammaMem).1
    have := eqOn_of_eventuallyEq it p.1 (((haStep D).2.2 γ _ _ (isAut_of_mem_congruence m)).1 p.1) c.ok.1 ((Ab.j_left_iff_eventuallyEq K hBlockEnd q).1 (jetCorrespondence_congr hBlockEnd (nu N a b _ _ p (hAtZero3 i) q γ hGammaMem β b2)
      (fun _ _ => rfl) fun x r => slash_eq_of_congruence cn (hAtZero3 i) (mem_congruenceSubgroup_of b1 ((isUnit_of_isAutomorphism (wr N a).1).mul_right_cancel (by
        rw [← cg γ hGammaMem β b2, congr_one_of_mem_congruence m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_of_mem_congruence m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := eventually_injective_of_uniform_limit a b f1
  have p : ShiftedBasisRel K Y c N A 1 1 1 := fun l => jetCorrespondence_congr hBlockEnd (f2 l) (fun x q => by rw [translateVec_eq_of_mem_level cn a b (one_mem _) q, hA x q])
    fun x q => by rw [translateVec_eq_of_mem_level cn a b (one_mem _) q, one_mulVec]
  have q := hShiftInvariant N a b _ _ ((p.hDetOne2 cn hBlockEnd it haStep a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, hDeltaEq⟩ := (t.int N a b β m).2
  have r : queryKey (ZMod N) (δ * β).1 = queryKey (ZMod N) β.1 := by rw [Units.val_mul, map_mul, congr_one_of_mem_congruence g2, one_mul]
  have m' := mul_mem (roundedWeight_le_scaled b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ hDeltaEq, fun l => jetCorrespondence_congr hBlockEnd (q γ g1 _ m' hDeltaEq l) (fun _ _ => rfl) fun x hx => by rw [translateVec_eq_of_congr_mod cn a b m' m r hx]⟩

include hcLe2 un
theorem chart_theta_compatibility_holds (overflow_le_bucket_capacity : F.SpecialLieStructure) (rowSchedule : RationalProjection2.spanCondition) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (ignoreExtra : ContinuationAlongContractible) (hDistLe6 : TraceBallsContractibleAndCovering) (nm : GaloisEquivThetaRatios) (powAct : AlgebraicFieldOfDefinition) (hLift45 : discLiftingCriterion)
    (hk : LevelTransport) (mk : extendLie) : ChartThetaCompatibility := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, hEProp, -⟩ := hIdempotentExists D
  obtain ⟨N₁, ι, _, γ, n1, hGammaMemN, hGammaSpec⟩ := exists_level_separating_family overflow_le_bucket_capacity rowSchedule hIdempotentExists flip_conjugate_holds D
  choose N₀ n0 X using fun ζ => exists_mask_index_congr_one2 (K := K) (Y := Y) (ζ := ζ) cn hBlockEnd it haStep c2 finiteIndex el hLift45 hk mk he
  choose! ξ hXiAux8 hTransport16 using powAct D K Y
  obtain ⟨baseParam, hScalarNe, hIntegralPoly⟩ := exists_scalar_mul_integral_poly (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [hXiAux8 _ (mul_pos (n0 0) three_pos), (hEProp _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = baseParam) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ baseParam = baseParam ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨baseParam, fun _ => rfl, fun _ => ⟨hScalarNe, fun σ k => ⟨k, h ▸ hIntegralPoly σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := exists_scalar_mul_integral_poly {baseParam, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [hScalarNe, hXiAux8 _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ hZetaSpec12 hFix21 using hz
  obtain rfl := hZetaSpec12 3 rfl
  have tt : ∀ {σ N}, ParameterFiberPair σ (TaggedIndex K Y N) → ParameterFiberPair σ (K.IsComponentwiseRelated · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have hExistsMask : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ CombinedMaskIndex K Y (ζ 3) c u ∧ sameValueAt M (u M) 1 ∧
      NonzeroScalarProportional (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := hTransport16 _ (mul_pos (n0 0) a) σ ((hFix21 M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, hLeMul3⟩ := X 0 M c a b (map_zero _) (fun i j => hIntegralPoly _ ((hFix21 M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have hAtZero3 := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((hFix21 M a).2 _ s).1 }, hLeMul3, proportional_symm9 (proportional_trans8 ⟨t, t0, rfl⟩ (proportional_theta_at_correspondence hBlockEnd (θ' := fun x => t • Y.η M x)
      fun i => jetCorrespondence_congr hBlockEnd (p 1 (one_mem _) i) (fun x q => slash_eq_of_congruence cn (hAtZero3 i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (slash_eq_of_congruence cn (hAtZero3 i) (one_mem _) q)))⟩
  have hMaskCompare : ∀ {c d u v} M, 0 < M → 3 ∣ M → CombinedMaskIndex K Y (ζ 3) c u → CombinedMaskIndex K Y (ζ 3) d v → ∀ A (β : ι → IntGL D.n), ShiftedBasisRel K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.level2 3 ∧ UniformPowerComparison K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ ShiftedBasisRel K Y d _ 1 (γ i) A (β i)) → sameValueAt M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      sameValueAt_iff_reduce_eq.2 (((sameValueAt_iff_reduce_eq.1 (p.co M _ a' (dvd_mul_left _ _))).trans (sameValueAt_iff_reduce_eq.1 (hGammaSpec M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        jet_row_reconstruction_of_inputs cn hBlockEnd it haStep c2 a' (b.mul_left _) q (hGammaMemN i) (s i).1 r (s i).2.2⟩))).trans (sameValueAt_iff_reduce_eq.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have hMaskExists : ∀ {c u} N, 0 < N → 3 ∣ N → CombinedMaskIndex K Y (ζ 3) c u → ∃ A, ∃ β : ι → IntGL D.n, ShiftedBasisRel K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.level2 3 ∧ UniformPowerComparison K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.hIgnore N a b
    choose β hβ using fun i => l _ (hGammaMemN i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.one2 cn hBlockEnd a b (isUnit_of_isAutomorphism (p.wr N a).1) k.1, hβ⟩
  have hMaskRefl : ∀ {c u}, c.σ = .refl ℂ → CombinedMaskIndex K Y (ζ 3) c u → ∃ δ ∈ D.level2 3, c.y' = act2 δ c.y ∧ ∀ N, 0 < N → sameValueAt N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := exists_congruence_of_proportional hBlockEnd p.eta_compat c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, e3, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn hcLe2 hBlockEnd it haStep el c d1 c.ok.1
        fun _ _ => sameValueAt_iff_reduce_eq.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := hMaskExists _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => target_matches (f := f) (g := g) cn hBlockEnd c2 un he q.eta_compat p.eta_compat (s.trans e1.symm) e2.symm (d2.trans e3.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact sameValueAt_iff_reduce_eq.2 ((sameValueAt_iff_reduce_eq.1 (p.co N _ a' (dvd_mul_left _ _))).trans (dropUnit (dvd_mul_left _ _) (sameValueAt_iff_reduce_eq.1
        (hMaskCompare _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have hMaskSame : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → CombinedMaskIndex K Y (ζ 3) c u → CombinedMaskIndex K Y (ζ 3) d v → sameValueAt M (v M) (u M) →
      NonzeroScalarProportional (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size⟩ := p.inv2 cn hBlockEnd it haStep
    obtain ⟨j, hFirstCond, hSum8, hStep53, hFixed53⟩ := scaled_second_constant_le_aux.mul hBlockEnd q (t.trans one_le_second_constant.symm)
    obtain ⟨δ, d1, d2, d3⟩ := hMaskRefl (by rw [hFirstCond, one_le_I_two, s]; exact c.σ.symm_trans_self) hFixed53
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, mem_congruenceSubgroup_of d1 (by
      rw [← sameValueAt_iff_reduce_eq.1 (d3 M a), map_mul, sameValueAt_iff_reduce_eq.1 k, mul_eq_one_comm.1 (second_cubic_bound_le_block_size M a)]), by rw [← hStep53, d2, hSum8, alpha_add_three_le_two_pow_I_two]⟩
  choose! 𝒯 hTSpec11 using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ CombinedMaskIndex K Y (ζ 3) c u,
    fun M a b => ⟨(hTSpec11 M a b).1, (hFix21 M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (fixing_mod_iff.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, hStep16, transpose_mul_killingForm_comm, -⟩ := hExistsMask M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, hStep16⟩, transpose_mul_killingForm_comm⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, hStep16, transpose_mul_killingForm_comm, hMaskEq⟩ := hExistsMask M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, proportional_trans8 hMaskEq (hMaskSame M a b p1.symm p2.symm hStep16 q (sameValueAt_iff_reduce_eq.2 ((sameValueAt_iff_reduce_eq.1 k).trans (sameValueAt_iff_reduce_eq.1 transpose_mul_killingForm_comm).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact hMaskRefl s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := hExistsMask 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn hcLe2 hBlockEnd it haStep el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size⟩ := p.inv2 cn hBlockEnd it haStep
    exact ⟨v, ⟨d, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux⟩, fun N a => sameValueAt_iff_reduce_eq.2 (by rw [map_mul, map_one, second_cubic_bound_le_block_size N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul hBlockEnd q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := hMaskExists M a b p
    obtain ⟨A, β, r, t⟩ := hMaskExists _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn hBlockEnd it haStep a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.level2 3)
    obtain ⟨d, d1, d2, d3, hMove⟩ := move hBlockEnd it ignoreExtra hDistLe6 p.eta_compat (tt (hTransport16 _ (mul_pos (n0 0) three_pos) _ (hIntegralPoly _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : SquareMatrix _ ℂ) *ᵥ shiftedBasisValues Y M 1 x) l) fun l x => ((1 : SquareMatrix _ ℂ) *ᵥ shiftedBasisValues Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ shiftedBasisValues Y M 1 x) l) fun l x => (A *ᵥ shiftedBasisValues Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (coordForm haStep a b o 1 l).1, (ModularDescentOfCorrespondences.growthRate cn haStep finiteIndex a (coordForm haStep a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (coordForm haStep a' b' o 1 l).1, (ModularDescentOfCorrespondences.growthRate cn haStep finiteIndex a' (coordForm haStep a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (coordForm haStep a' b' (hGammaMemN i) 1 l).1, (ModularDescentOfCorrespondences.growthRate cn haStep finiteIndex a' (coordForm haStep a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, hStep16, -⟩ := hExistsMask 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := exists_congruence_of_proportional hBlockEnd d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact proportional_theta_at_correspondence hBlockEnd hStep16.eta_compat)
    obtain ⟨n, hIsupMax, sampleDegrees, hPeriod, hPeriodAlt⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn hcLe2 hBlockEnd it haStep el c e1 c₁.ok.2.1
      fun _ _ => sameValueAt_iff_reduce_eq.2 rfl
    obtain ⟨j, hFirstCond, hSum8, hStep53, hFixed53⟩ := hStep16.mul hBlockEnd hPeriodAlt sampleDegrees
    replace hFirstCond : j.σ = c.σ := by rw [hFirstCond, hIsupMax, p1]; rfl
    replace hStep53 : d.y' = j.y' := e2.trans (hStep53.trans hPeriod).symm
    have k := fun {f g} => target_matches (f := f) (g := g) cn hBlockEnd c2 un he hFixed53.eta_compat d3 (d1.trans hFirstCond.symm) (d2.trans (hSum8.trans p2).symm) hStep53
      (Y.bs _ a' b').1
    have q := sameValueAt_iff_reduce_eq.1 (hMaskCompare M a b p hFixed53 A β (fun l => k (hMove (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (hMove (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, hFirstCond, hSum8.trans p2, rfl, hFixed53⟩, sameValueAt_iff_reduce_eq.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, one_le_I_two, alpha_add_three_le_two_pow_I_two, rfl, one_le_second_constant⟩ scaled_second_constant_le_aux
    obtain ⟨s, s0, s1⟩ := hMaskSame M a b (one_le_I_two.trans hFirstCond.symm) (alpha_add_three_le_two_pow_I_two.trans (hSum8.trans p2).symm) hFixed53 one_le_second_constant (sameValueAt_iff_reduce_eq.2 ((sameValueAt_iff_reduce_eq.1 scaled_second_constant_le_aux).trans q))
    have := proportional_theta_at_correspondence hBlockEnd (θ := fun x => (1 : SquareMatrix _ ℂ) *ᵥ shiftedBasisValues Y M 1 x) (θ' := fun x => A₀ *ᵥ shiftedBasisValues Y M 1 x) fun l => hMove (.inl l)
    simp only [one_mulVec, translateVec_eq_of_mem_level cn a b (one_mem _) d.ok.1, translateVec_eq_of_mem_level cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, hStep53] at this
    exact proportional_trans8 (proportional_symm9 this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.eta_compat⟩
omit cn hcLe2 hBlockEnd it haStep c2 un finiteIndex in
theorem canon2 (ch : LocalChartsExist) (h : ChartThetaCompatibility) : GenusTransferExists := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end ChartAssembly
end PureShimura2.scaleFactor5
