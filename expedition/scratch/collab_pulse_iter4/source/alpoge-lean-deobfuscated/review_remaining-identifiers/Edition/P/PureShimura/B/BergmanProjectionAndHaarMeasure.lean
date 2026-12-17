/- Reading edition
Establishes continuity, measurability, and ball-uniform bounds for the automorphy factor,
pulls back a left-invariant measure to the domain group, and proves the Bergman projection
property.
-/

import P.PureShimura.A.AutomorphyCocycleMeasurableSelection
import P.PureShimura.H.HolomorphicAveragingUnderGroupIntegrals
import P.PureShimura.G.GramFactorContinuityAndBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HolomorphicDomainCharts
open Matrix Complex Metric Filter Topology MeasureTheory
open W (FrameworkConditions norm2)
open SubdataAndModularForms (domainSeparation realScaledPeriod HasPairedFlagTransfer ModelDimensionFormula QuadraticFieldExtensionBound NumericalBounds RankStatement liftStatement TwistedTorsionFiberOfHeightBounds FiberDegreeConstancy hasGraphSizeBound isInvariantGroupMeasure)
open EntrywiseAnalyticAt (blockMinGram tensor2 ProjectiveThetaImageInvariance)
variable {D : Datum2} {gp : QuadraticFieldExtensionBound}

theorem coeff_monomial_sum_of_not_mem : D.co D.y₀ D.y₀ = 0 := by
  have := L.coord_cayley_eq_residue D.mem (L.zero_mem_and_eq D.mem).1
  rw [← (L.zero_mem_and_eq D.mem).2] at this
  rw [this]; ext i; simp [Lie.residue_partition_sum_mem, Lie.monoElt, permutationTags]
theorem sq_le_mul_self {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem continuous_automorphy_det : Continuous fun p : SquareMatrix D.n ℝ × Vec2 D.n ℂ => (D.bracket2 D.y₀ * p.1.map ofReal * D.e2 p.2 * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (EntrywiseAnalyticAt.P.e2_mulVec_basepoint.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def toMatrix4 (gp : QuadraticFieldExtensionBound) (D : Datum2) (g : integralSubmonoid gp D) : hasGraphSizeBound D.n := g.1
theorem exists_haar [MeasurableSpace (integralSubmonoid gp D)] [BorelSpace (integralSubmonoid gp D)] {ν} (h : isInvariantGroupMeasure D ν) : ∃ μ : Measure (integralSubmonoid gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (toMatrix4 gp D) ∧ μ.map (toMatrix4 gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := toMatrix4 gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : hasGraphSizeBound D.n => ((g.1 * of a : SquareMatrix D.n ℝ) : hasGraphSizeBound D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : SubFamily (integralSubmonoid gp D) D.X e d} {l : Vec2 D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem intStep (cn : ProjectiveThetaImageInvariance) (hkLe3 : ModelDimensionFormula) (J : S.FiniteCoords (fun g x => realScaledPeriod D g x) fun x => blockMinGram D x) (hBase52 : S.y.1 = D.y₀) :
    ∀ g : integralSubmonoid gp D, realScaledPeriod D (g⁻¹).1 S.y = star (realScaledPeriod D g S.y) := fun g => by
  have hTensorOne : tensor2 D S.y = 1 := by simp [tensor2, hBase52, coeff_monomial_sum_of_not_mem, Datum2.e2, L.ad_zero]
  have a := ((hkLe3 D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (hZero5 g)
  have b := J.inv2 g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((hkLe3 D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, hTensorOne, EntrywiseAnalyticAt.P.matrixPointMap_one cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    EntrywiseAnalyticAt.P.matrixPointMap_one cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem measurable_action [MeasurableSpace (integralSubmonoid gp D)] (em : MeasurableEmbedding (toMatrix4 gp D)) :
    ∀ x : D.X, Measurable fun g : integralSubmonoid gp D => realScaledPeriod D (g⁻¹).1 x := fun x => by
  have hInvCoeffs : (fun (g : hasGraphSizeBound D.n) i j => (of g)⁻¹ i j) ∘ toMatrix4 gp D = fun g => toMatrix4 gp D g⁻¹ := rfl
  have m : Measurable fun g : integralSubmonoid gp D => toMatrix4 gp D g⁻¹ := by rw [← hInvCoeffs]; exact measurable_inv2.comp em.measurable
  have c : Continuous fun a : SquareMatrix D.n ℝ => realScaledPeriod D a x := (continuous_automorphy_det.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : hasGraphSizeBound D.n => realScaledPeriod D a x := c
  exact (c'.measurable.comp m :)
theorem continuous_smul_coord (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : integralSubmonoid gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.bounded_frobenius_prime_holds D).1 D.y₀ (hyPos D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem hBij (cn : ProjectiveThetaImageInvariance) (hq : ∀ x z, S.q x z = √(domainSeparation D x z)) :
    ∀ R, ∃ M, ∀ (s : integralSubmonoid gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖realScaledPeriod D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    continuous_automorphy_det.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem liftArgumentPerm (hkLe3 : ModelDimensionFormula) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (hBase52 : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : integralSubmonoid gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (hkLe3 D D.y₀ (hyPos D).2).2.2.2 (-a.arg)
  rw [← L.ad_smul, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, coord_injective2 ((b _ S.y.2).trans (by rw [hBase52, coeff_monomial_sum_of_not_mem, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (tr : HasPairedFlagTransfer) (hkLe3 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (nu : NumericalBounds) (cl : RankStatement) (ha : liftStatement) (ke : TwistedTorsionFiberOfHeightBounds) : FiberDegreeConstancy :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := toFamily2 tr hkLe3 gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨hZero5 (1 : integralSubmonoid gp D), mul_one _, one_mulVec _, (hyPos D).2⟩, fun v _ h => L.cellsFromWires ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := height_bound_of_offdiag D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (integralSubmonoid gp D) := borel _
  have : BorelSpace (integralSubmonoid gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := exists_haar (gp := gp) hν
  have c0 := S.coe_coeff_ne_zero
  have hBase52 : S.y.1 = D.y₀ := congrArg _ hy
  have hSmulY : ∀ g : integralSubmonoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, hBPos, hRLeBSq⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := exists_inv_sq_seq (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨hAdjPairs, hkAddTwo, hLower, hWeightedLe⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at hAdjPairs
  simp only [em.setIntegral_map, em.integral_map] at hkAddTwo hLower hWeightedLe
  rw [← hBase52] at hAdjPairs hkAddTwo hLower hWeightedLe
  obtain ⟨u, u1, hProj⟩ := J.proj (intStep cn hkLe3 J hBase52) (measurable_action em) (continuous_smul_coord hA) (hBij cn hq) (liftArgumentPerm hkLe3 hA hBase52) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos hBPos t0) hAdjPairs hkAddTwo hLower (le_trans (setIntegral_mono_set hAdjPairs.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => hRLeBSq.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((sq_le_mul_self t2 t0 hBPos).2 o))))) hWeightedLe) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (EntrywiseAnalyticAt.P.holomorphic_iff_chart ch).2 fun v hv => ?_, fun h hMem => ?_⟩
  · obtain ⟨r, hRPos, r1, K, K1, K2, hApprox⟩ := EntrywiseAnalyticAt.P.controlled_approx_of_same_point ch hv
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(domainSeparation D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (hApprox ha)⟩, fun _ => rfl⟩, ⟨hyPos D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T hRPos (fun g => (((EntrywiseAnalyticAt.P.holomorphic_iff_chart ch).1 (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (realScaledPeriod D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, hApprox ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v hRPos) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := hProj ⟨h, hMem⟩
  rw [← ex] at v1 v3
  clear u1 hProj hAdjPairs hkAddTwo hLower hWeightedLe
  refine ⟨(congrArg (norm2 D k U) (hSmulY ⟨h, hMem⟩)).ge.trans ((J.norm2 ⟨h, hMem⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, hMem⟩ : integralSubmonoid gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ hPhi => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * domainSeparation D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (sq_le_mul_self t2 t0 (by positivity)).1 (by rw [← hBase52, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.dist_base_chartInv_le_norm (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have hSmulEq := (S.inv2 (x := g • S.y) (by linarith)).2
    simp only [hSmulEq]
    rw [hSmulY, hBase52]
    exact hPhi g g.2 (by rw [← hSmulY]; exact lt _ (by nlinarith [S.c1, mul_pos hBPos t0]))
  rwa [S.basePoint17, hSmulY, hBase52] at this
end PureShimura2.HolomorphicDomainCharts
