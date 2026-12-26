/- Reading edition
Defines analytic chart covers with Pfaffian complexity bounds and an approximation closure
structure, then proves monotonicity of tower bounds and extensions of coordinate lists
along charts.
-/

import P.SpecialPoints.F.FramePullbacksAndOrbitRepresentatives
import P.SpecialPoints.A.ArithmeticActionAndCountingBounds
import P.SpecialPoints.E.ExponentialCoordinateExtension
import P.SpecialPoints.P.PeriodPointMatricesAndAnalyticDescent
import P.AdditionalResults.R.RealCoordinatesForComplexMatrices

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.C
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Complex Filter Topology PureShimuraBounds2 PureShimuraBounds2.HeightSizeComparisons PureShimuraBounds2.HeightSizeComparisons.FrameCountingBounds
open GrowthBounds (ComplexDegreeBound TowerZeroBound)
open GrowthBounds.GraphParametrization (complexDegreeBound_const complexDegreeBound_mono_degree complexDegreeBound_mono_list complexDegreeBound_add complexDegreeBound_mul complexDegreeBound_const_mul complexDegreeBound_sum complexDegreeBound_matrix_mul complexDegreeBound_det complexDegreeBound_adjugate exists_extension_with_inverse hasBoundedPartials_mono)
open PureShimuraBounds2.HeightSizeComparisons.AnalyticDiscComparisons (SubFamily firstStageValue digitIndex PointCountHypotheses)
open PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates (ExpansionTermIndex)

def HasBoundedAnalyticChart (D : Datum2) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : Vec2 D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → Vec2 D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' BoundedWittIndex a) ∧ (∀ z ∈ BoundedWittIndex a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ Siegel2.NonzeroScalarProportional (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (PfaffianCounting.hasGraphSizeBound J)) z c b, R ≤ b → ExpansionTermIndex L z b → TowerZeroBound L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    PfaffianCounting.HasBoundedPartials (A 6 b) L' ∧ TowerZeroBound L' (c + 7) (A 6 b) ∧ (∀ i, ComplexDegreeBound L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, ComplexDegreeBound L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure approxClosure {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 SubPred c c', C 𝔉 c → (∀ y, SubPred y → 𝔉 y) → c ≤ c' → C SubPred c'
theorem towerBound_mono_right {J : Type} [Fintype J] [DecidableEq J] {L : List (PfaffianCounting.hasGraphSizeBound J)} {c b b' : ℕ} (h : TowerZeroBound L c b) (l : b ≤ b') : TowerZeroBound L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : Datum2} {a b r q R Z M c₀ : ℕ} {O : Set (Vec2 D.n ℝ)} {ψ : Vec2 D.n ℝ → V r}
  {G : Vec2 D.n ℝ → scaleFactor7 D.n q} {G' : Vec2 D.n ℝ → scaleFactor7 q D.n} {S₀ : weights5 q} {S₁ : scaleFactor7 q D.n} {φ : V a → V r}

theorem exists_extended_list_coords_bounded (H : PointCountHypotheses) {J : Type} [Fintype J] [DecidableEq J] {L : List (PfaffianCounting.hasGraphSizeBound J)} {c : ℕ} (B : ScaleAtLeast65536 b) (n : D.n ≤ b)
    (no : PfaffianCounting.HasBoundedPartials (A 3 b) L) (hcAux7 : TowerZeroBound L c (A 3 b)) {P : (J → ℝ) → SquareMatrix D.n ℂ} {y : (J → ℝ) → Vec2 D.n ℝ} (w : ∀ i j, ComplexDegreeBound L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.bracket2 D.y₀ = P t ∧ SubFamily (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ PfaffianCounting.HasBoundedPartials (A 6 b) L' ∧ TowerZeroBound L' (c + 1) (A 6 b) ∧
      ∀ i, ComplexDegreeBound L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := AnalyticDiscComparisons.hermitianDomain2 H D
  have hPointProp := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (digitIndex (firstStageValue (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (hPointProp t).2
    rw [SubFamily.eq H ((d3 _).1 (hPointProp t)) (s t).2, ← k, K.hAnalytic2.2, (d1 v m).2.1]
  have hEntryAnalytic : ∀ i j, ComplexDegreeBound L (A 3 b) fun t => EntrywiseAnalyticAt.P.liftToGenericFiber (D.bracket2 D.y₀) (P t) i j := fun i j => complexDegreeBound_add (complexDegreeBound_mono_degree
    (complexDegreeBound_matrix_mul (complexDegreeBound_matrix_mul (P := fun _ => D.bracket2 D.y₀) (fun _ _ => complexDegreeBound_const 0 _) w) (Q := fun _ => D.bracket2 D.y₀) (fun _ _ => complexDegreeBound_const 0 _) i j) (by omega)) (complexDegreeBound_const _ _)
  have hCardMulLe : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := Setup6.segmentProfile B ((Fintype.card_fin _).trans_le (Setup6.standardProductBasis n)) le_rfl
  have hA3LeA4 : A 3 b ≤ A 4 b := Setup6.ack_iterate_mono_index (by decide)
  have hA4AddLe : A 4 b + A 4 b ≤ A 5 b := Setup6.ad B le_rfl le_rfl
  have hA5AddLe : 16 + A 5 b ≤ A 6 b := Setup6.ad B (Setup6.constantLift B (by decide)) le_rfl
  obtain ⟨L', l1, routing_lower_bound, hBound43, locUnif⟩ := exists_extension_with_inverse GrowthBounds.RegularZeroBounds.algebraic_extension_zero_bound GrowthBounds.RegularZeroBounds.complex_degree_closure_rules (B := A 6 b) (by omega) (by omega) (complexDegreeBound_mono_degree (complexDegreeBound_det hEntryAnalytic) hCardMulLe)
    (fun t => (hPointProp t).1) (hasBoundedPartials_mono no hA3LeA4) (towerBound_mono_right hcAux7 (by omega))
  refine ⟨L', l1, hasBoundedPartials_mono hBound43 (by omega), locUnif, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * digitIndex (firstStageValue (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact complexDegreeBound_sum _ fun p => complexDegreeBound_const_mul _ (complexDegreeBound_mono_degree (complexDegreeBound_mul routing_lower_bound (complexDegreeBound_mono_list l1 (complexDegreeBound_matrix_mul w (complexDegreeBound_adjugate hEntryAnalytic) p.1 p.2))) (by omega))
theorem graph_of_section_mul {y} {g : scaleFactor7 D.n q} (m : y ∈ D.X) (f : TriBits D S₀ S₁ y g) : SubFamily (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.bracket2 y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, EntrywiseAnalyticAt.P.digitCombo_idempotent m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : PointCountHypotheses) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (hCentral4 : growthEstimate2) (ignoreExtra : AnalyticLiftStatement) (un : HyperbolicityFromHeightBounds) (no : PositiveMonodromyDecomposition) (hbMem : HeightSizeComparisons.AdaptedValuationEstimates) (pow_bound_le_counting_bound : BoundedPolynomialForIntegrality)
  {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (hCubeMul : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : AdmissibleGrowthFunction ζ F) (g : ActionDatum D b)
include H ho hCentral4 ignoreExtra un no hbMem pow_bound_le_counting_bound M0 hCubeMul bs o g
section
variable (l : b ≤ R) (hDataZ : A 9 (F^[2] R) ≤ Z) (ac : IsBoundedArithmeticChart D M θ ζ b O ψ) (fr : Frame2 D M b O ψ G G' S₀ S₁)
include l hDataZ ac fr
theorem leadingCoefficientSpace (c : IsBoundedImmersion ζ R 1000 φ) (mp : Set.MapsTo φ (isChartPlace 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.level2 M, HasBoundedAnalyticChart D θ Z fun x => 𝔉 (act2 γ x)) ∧ ∀ x ∈ Support2 a, ∃ w ∈ O, 𝔉 w ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.two_mul_add_one_pow_sq_le_comp D
  have hAnalytic2 := c.1.hAnalytic2
  have hRBound : ScaleAtLeast65536 R := le_trans g.scaleChain.1 l
  have gp : ∀ k, ∀ x ∈ isChartPlace 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    hCentral4 s ζ F R o hRBound a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (hAnalytic2 x u) k) (c.1.algebraic_coord k)
  have hLeIter : R ≤ F^[2] R := ground_iterate_mono_count o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp hLeIter hDataZ
  obtain ⟨⟨hGainLe, -, m, hMProp, f, hfAnalytic, algebraic_coord, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ScaleAtLeast65536 S := le_trans hRBound hLeIter
  have hBLe13 := l.trans hLeIter
  have hScaleLe := g.scaleChain.2.1.trans hBLe13
  have hOneMem : (1 : V a) ∈ Support2 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (unit_region_subset_puncturedPolydisc (by norm_num) hOneMem)
  obtain ⟨γ, hγ, hGammaSpec⟩ := ac.controlled_approx_of_same_point y₀ u₀
  obtain ⟨y, T, p, hPSpec, e⟩ := ignoreExtra D M κ θ 𝒯 M0 hCubeMul bs s ζ b r O ψ a φ ac hAnalytic2 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (unit_region_subset_puncturedPolydisc (by norm_num) hOneMem)
    have := tensor_pow_add_le_exp (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (Setup6.scale2 B (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.segmentProfile B (j := 0) (Setup6.constantLift B (by decide)) le_rfl)) (Setup6.standardProductBasis hBLe13)) (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.standardProductBasis le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact hPSpec ▸ hGammaSpec.trans this
  obtain ⟨N, hNSpec, hT, gy⟩ := un D M (A 3 S) a y T (geometric_point_mono g (Setup6.standardProductBasis hBLe13)) (Setup6.standardProductBasis (hGainLe.trans hLeIter)) p n0
  rw [Setup6.A_comp_eq_add] at hNSpec hT gy
  have hψ : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ k, ψ (y z) k = f (hIdem4 z) (ι k) := fun z u k => (congrFun (e z (zilber_pink_main u)).2 k).trans (hι k _ (exp_two_pi_I_maps_to_chart u))
  have hMatrixBound : AsympMonotone (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => EntrywiseAnalyticAt.domainActionMatrix D (T j) :=
    frame_growth_of_period_map K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ e2_sub_one_cube_zero (hNSpec.2.2 j j j).2, integral_matrix_bound_mono (hT j).2 (Setup6.ack_iterate_mono_index (by decide))⟩)
      ⟨Setup6.standardProductBasis (hGainLe.trans hLeIter), Setup6.standardProductBasis hScaleLe, Setup6.standardProductBasis (fr.holomorphic.1.trans hBLe13)⟩ fun z u v =>
      tensor_pow_add_le_exp (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => im_add_one_nonneg u j) (Setup6.constantLift B (by decide))
        ((gy z u).trans (polynomial_norm_le_exp u v (Setup6.segmentProfile B (Setup6.ack_iterate_mono_index (by decide)) (Setup6.scale2 B (Setup6.constantLift B (by decide)) le_rfl)) (Setup6.ack_iterate_mono_index (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (zilber_pink_main u)).2 ▸
          le_exp_sum_of_mul_prod_norm_le u (gp k _ (exp_two_pi_mem_chart u)) (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (Setup6.standardProductBasis hLeIter)))
        (Setup6.scale2 B (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) le_rfl)) (Setup6.standardProductBasis hBLe13)) (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.ack_iterate_mono_index (by decide)))
  have fl : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, TriBits D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (zilber_pink_main u)).1).2
  obtain ⟨nWitness, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (geometric_point_mono g (Setup6.standardProductBasis hBLe13)) p (n0.trans (Nat.cast_le.2 (Setup6.ack_iterate_mono_index (by decide)))) hNSpec
    (fun j => (hT j).1) hMatrixBound fl
  obtain ⟨Γ, hGammaCard, hΓ⟩ := fr.hgZero2
  rw [Setup6.A_comp_eq_add] at hn
  obtain ⟨ι₀, h₀⟩ := ac.exceptionRateNNReal
  have hSLeZ : S ≤ Z := (Setup6.standardProductBasis le_rfl).trans hDataZ
  refine ⟨(· ∈ y '' BoundedWittIndex a), fun δ hδ => ?_, fun x u => ?_⟩
  · have hDeltaInv : IsAut2 D.L D.y₀ δ⁻¹ := (((PureShimura2.L.canonical_heights_holds3 D M).1 _).1 (inv_mem hδ)).1
    have hPOnSet := fun z (u : z ∈ BoundedWittIndex a) => p.2.1 (zilber_pink_main (mem_chart_domain u))
    refine ⟨a, (hGainLe.trans hLeIter).trans hSLeZ, fun z => act2 δ⁻¹ (y z), fun z i => f (hIdem4 z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (act2 δ⁻¹) k).trans (ArithmeticActionCounting.scaledBoxBudget δ x)⟩, fun z u => ⟨PrimeFiltrationFamily.arithmetic_action_mem_domain hDeltaInv (hPOnSet z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((hfAnalytic.1 _ (exp_two_pi_I_maps_to_chart (mem_chart_domain u))).comp (analytic_at_exp_two_pi_I z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb hcBound hcAux7 => ?_⟩
    · obtain ⟨χ, k1_2, k2⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ hDeltaInv)).2.1
      exact analytic_comp_of_period_map K p (zilber_pink_main (mem_chart_domain u)) (g := fun x => D.co D.y₀ (act2 δ⁻¹ x) i) ⟨χ, k1_2 _ ⟨_, hPOnSet z u, rfl⟩, eventually_mem_nhdsWithin.mono k2⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (zilber_pink_main (mem_chart_domain u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (hPOnSet z u) _ (PrimeFiltrationFamily.arithmetic_action_mem_domain hDeltaInv (hPOnSet z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (mem_chart_domain u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((preimage_basic_open_iff_ev_ne_zero (hAnalytic2 _ (exp_two_pi_I_maps_to_chart (mem_chart_domain u))).differentiableAt (im _ (exp_two_pi_I_maps_to_chart (mem_chart_domain u))) (φ (hIdem4 z))).and
        (nhdsWithin_le_nhds (isOpen_shiftedUpperHalfPlanes.mem_nhds (zilber_pink_main (mem_chart_domain u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, ArithmeticActionCounting.inj _ h, (e z (zilber_pink_main (mem_chart_domain u))).2]
    · have hLeB := hSLeZ.trans hb
      obtain ⟨L₁, l1, routing_lower_bound, hBound43, locUnif, hL1Spec⟩ := NormalizedModelCoordinates.exists_tower_extension_with_degree_bounds GrowthBounds.RegularZeroBounds.algebraic_extension_zero_bound GrowthBounds.RegularZeroBounds.galois_annihilator_height_bound GrowthBounds.RegularZeroBounds.complex_degree_closure_rules pow_bound_le_counting_bound hcBound (towerBound_mono_right hcAux7 (Setup6.standardProductBasis le_rfl))
        le_rfl (κ := killingMatrix2 D.L ℂ) (le_trans B hLeB) ((hMProp.trans hLeIter).trans hLeB) (hfAnalytic.mono (hLeIter.trans hLeB) subset_rfl)
        (fun i => (algebraic_coord i).mono (hLeIter.trans hLeB) subset_rfl fun _ _ => rfl) (NormalizedModelCoordinates.asymp_monotone_mono hMatrixBound (hDataZ.trans hb))
        (frame_scheme_of_exp_coordinates K p (fun z u => (e z u).1) fr hfAnalytic hψ (((Setup6.ad B (Setup6.ad B (Setup6.constantLift B (by decide)) (Setup6.standardProductBasis hLeIter)) (Setup6.standardProductBasis hBLe13)).trans hDataZ).trans hb))
        (PureShimura2.L.killing_det_ne_zero D.mem) fun i k => ((Place2.mv_polynomial_eval (u := fun z => ψ (y z)) (hGammaCard i k) fun t => Place2.of_eq_coordinate ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (hBLe13.trans hLeB))).congr fun z u => congrFun₂ (hΓ _ (e z (zilber_pink_main u)).1) i k
      obtain ⟨L', k1_2, k2, hLower, hWeightedLe⟩ := exists_extended_list_coords_bounded H (le_trans B hLeB) (hScaleLe.trans hLeB) routing_lower_bound hBound43 (P := fun t => EntrywiseAnalyticAt.domainActionMatrix D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => act2 δ⁻¹ (y (z t))) (fun i j => complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (P := fun _ => EntrywiseAnalyticAt.domainActionMatrix D δ⁻¹) (fun _ _ => complexDegreeBound_const 0 _)
          (complexDegreeBound_matrix_mul hL1Spec (Q := fun _ => S₁) fun _ _ => complexDegreeBound_const 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (mem_chart_domain (hcBound.mem_chart_domain t))).1], (graph_of_section_mul (hPOnSet _ (hcBound.mem_chart_domain t)) (fl _ (mem_chart_domain (hcBound.mem_chart_domain t)))).translateWitt
          (EntrywiseAnalyticAt.P.integral_automorph_props hDeltaInv).1 ((EntrywiseAnalyticAt.P.integral_automorph_props hDeltaInv).2.2 _ (hPOnSet _ (hcBound.mem_chart_domain t)))⟩
      exact ⟨L', fun u m => k1_2 u (l1 u m), k2, hLower, fun i => complexDegreeBound_mono_degree (complexDegreeBound_mono_list k1_2 (locUnif _)) (Setup6.ack_iterate_mono_index (by decide)), hWeightedLe⟩
  · obtain ⟨z, hz, rfl⟩ := exists_bounded_real_part_log u
    have hzMem : z ∈ BoundedWittIndex a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, hxPolar, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := hbMem D _ a N (geometric_point_mono g (Setup6.standardProductBasis hBLe13)) (rational_family_bound_mono hNSpec (Setup6.ack_iterate_mono_index (by decide))) nWitness (fun j => (z j).im) (fun j => (hz j).2) x hx hxPolar _ tr
    rw [Setup6.A_comp_eq_add] at this
    exact ⟨y z, (e z (zilber_pink_main (mem_chart_domain hzMem))).1, ⟨z, hzMem, rfl⟩, this, (e z (zilber_pink_main (mem_chart_domain hzMem))).2⟩

theorem chart2 {C} (cl : approxClosure C) (ce : ∀ 𝔉, HasBoundedAnalyticChart D θ Z 𝔉 → C 𝔉 c₀) (intCast_mulVec_eq : RestrictsWithDiagonal ζ R (Set.univ : Set (V r)) (HasConstantVanishingPattern ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.level2 M, C (fun x => 𝔉 (act2 γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.level2 M, 𝔉 (act2 γ x) ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) (act2 γ x) := by
  obtain ⟨N, hN, a, φ, c, intCast_mulVec_eq⟩ := intCast_mulVec_eq
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.level2 M, C (fun x => 𝔉 (act2 γ x)) c₀) ∧
      ∀ x ∈ Support2 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ Support2 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ isChartPlace 1000 (a i) := unit_region_subset_puncturedPolydisc (by norm_num) u
      exact (leadingCoefficientSpace H ho hCentral4 ignoreExtra un no hbMem pow_bound_le_counting_bound M0 hCubeMul bs o g l hDataZ ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := intCast_mulVec_eq (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.exceptionRateNNReal
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', hcNeZero, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero hcNeZero c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem embedInterval (ce : UnitDetCoveringMatrices) (sg : IntegralBasisChangeBound) (al : HasBoundedFrameCover D M θ ζ b) {C} (cc : approxClosure C) (hDataZ : integerLogHeight (hxPolar F) b ≤ Z) (hc : ∀ 𝔉, HasBoundedAnalyticChart D θ Z 𝔉 → C 𝔉 c₀) :
    C (LevelFunction D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, intCast_mulVec_eq, h⟩ := al
  have B := g.scaleChain.1
  have l : b ≤ F^[115 * b] b := ground_iterate_mono_count o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ integerLogHeight (hxPolar F) b := by
    have hDoubleLe : b + b ≤ hxPolar F b := ((Setup6.ad B (Setup6.standardProductBasis le_rfl) (Setup6.standardProductBasis le_rfl)).trans (o.inducedMap.le b)).trans (ground_iterate_mono_count o (j := 1) (k := 99) (by decide) b)
    have hOneLeB : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (Setup6.ack_iterate_mono_index (k := 9 + 9) (by decide)).trans (Setup6.A_comp_eq_add.ge.trans ((o.inducedMap.le _).trans (o.inducedMap.mono (o.inducedMap.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, PureShimuraBounds2.integerLogHeight]
    generalize hxPolar F b = t at hDoubleLe
    rw [hxPolar, ← Function.iterate_mul]
    exact ground_iterate_mono_count o (by omega) b
  have cl : ∀ r ≤ b, RestrictsWithDiagonal ζ (F^[115 * b] b) (Set.univ : Set (V r)) (HasConstantVanishingPattern ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (ground_iterate_mono_count o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans hDataZ
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.level2 M, C (fun x => 𝔉 (act2 γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.level2 M, 𝔉 (act2 γ x) ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) (act2 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    chart2 H ho hCentral4 ignoreExtra un no hbMem pow_bound_le_counting_bound M0 hCubeMul bs o g l ((Setup6.ack_iterate_mono_index (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have hLeIter : R ≤ F^[2] R := ground_iterate_mono_count o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' hLeIter
  have hBLe13 : b ≤ A 8 S := Setup6.standardProductBasis (l.trans hLeIter)
  have BoundedSpecializationLifts : ScaleAtLeast65536 (A 8 S) := le_trans B hBLe13
  have hScaleLe2 := g.scaleChain.2.1.trans hBLe13
  obtain ⟨Γ, hGammaCard2, G2⟩ := ThetaChartSetup.exists_finset_bounded_matrices D.n (AlgebraicHeight.scale2^[10] (A 2 (A 8 S)))
  have hCardLeZ : Γ.card ≤ Z := (hGammaCard2.trans (ArithmeticActionCounting.two_mul_add_one_pow_sq_le_comp ((Setup6.standardProductBasis hScaleLe2).trans (AlgebraicHeight.ground_le_iterated_scale 10 _)))).trans ((Function.iterate_add_apply AlgebraicHeight.scale2 2 10 _).ge.trans
    ((AlgebraicHeight.iterate_le_A_one_of_large (BoundedSpecializationLifts.trans (Setup6.standardProductBasis le_rfl)) (by decide)).trans ((Setup6.A_comp_eq_add.trans Setup6.A_comp_eq_add).le.trans ((Setup6.ack_iterate_mono_index (by decide)).trans L))))
  have hRLeZ : R ≤ Z := (Setup6.standardProductBasis hLeIter).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.level2 M)) (fun γ x => ∃ O, 𝔉 O (act2 γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans hRLeZ))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans hCardLeZ))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := intCast_mulVec_eq x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (ArithmeticActionCounting.small sg BoundedSpecializationLifts hScaleLe2 (integral_matrix_bound_mono p1 hBLe13) (((PureShimura2.L.canonical_heights_holds3 D M).1 _).1 hγ).1 (change_of_basis_antitone p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 hBLe13))) p'), hγ⟩⟩, _, p⟩
end
end ShimuraComponentBounds.C
