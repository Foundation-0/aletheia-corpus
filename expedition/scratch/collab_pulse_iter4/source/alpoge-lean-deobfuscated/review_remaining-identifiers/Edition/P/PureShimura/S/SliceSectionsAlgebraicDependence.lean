/- Reading edition
Shows slices are closed, bounds sections by powers of a coordinate norm, and constructs
monic polynomial relations satisfied by suitably normalized sections on slices in general
position.
-/

import P.PureShimura.F.FixedPointLeavesAndTwistedFixedSets
import P.PureShimura.H.HomogeneousRootGrowthBounds
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.L.LojasiewiczHeightComparisons
import P.PureShimura.T.TransportOfCuspDataByGroup
import P.PureShimura.M.MatrixExponentialProperties

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric PureShimura2.Z.logT PureShimura2.scaleFactor5.K
open PureShimura2.L (hgZero2 cayley_param_bijection lie_domain_chart_structure canonical_heights_holds3)
open PureShimura2.LinearGroup (roundedWeight_le_scaled arithmetic_action_inv_apply2)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mul_apply)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.scaleFactor5 (certificateBoxes)
open PureShimura2.W (CoordinateRankEmbedding)
open Siegel2.F (coordForm embed2 hSegment)
variable {D : Datum2} {M w r Δ k : ℕ} {x y : Vec2 D.n ℝ} {V : RationalSubspace D.n} {z : Vec2 D.n ℝ → Fin r → ℂ} {f F : Vec2 D.n ℝ → ℂ} {g : SquareMatrix D.n ℝ}
  {B : Set (Vec2 D.n ℝ)} {β β' γ : IntGL D.n}

theorem image_eq_of_mem_image_generalPosition (h : D.GeneralPosition2 B x) (g : γ ∈ D.level2 3) (b : β ∈ D.level2 3) (m : act2 γ x ∈ act2 β '' B) : act2 β '' B = act2 γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.arithmeticAction_mul_apply, h.2 _ (mul_mem (inv_mem b) g) (by rwa [arithmeticAction_mul_apply, ← e, arithmetic_action_inv_apply2])]
theorem slice_is_closed : IsClosed (D.subspaceSlice V y) := (cayley_param_bijection _ _ _ D.mem).2.2.2.1.inter
  ((project2 V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem ne_zero_of_mem2 (E : CoordinateRankEmbedding D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.exists_uniform_bound8 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem section_norm_le_coord_pow (E : CoordinateRankEmbedding D 3 w z Δ) (M0 : 0 < M) (h : D.IsAutomorphicForm M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (root_norm_le_of_monic_homogeneous a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (ne_zero_of_mem2 E m) (c y m)⟩
theorem compare_of_coordinate_dependence (hLocalFinite2 : PureShimura2.F.LocalFinitenessAndTranslateLifting) (h : D.TorsionMatrixCompatibility V y) (ge : D.GeneralPosition2 (D.subspaceSlice V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ orbitSet (D.level2 3) (D.subspaceSlice V y) → x' ∈ D.subspaceSlice V y := by
  have fin := ((hLocalFinite2 D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (cayley_param_bijection _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := slotDegree u h
  refine b (act2 γ '' D.subspaceSlice V y) ⟨⟨⟨γ, (((canonical_heights_holds3 D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ action_mem_domain2 u m.1⟩,
    c ▸ slice_is_closed, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((image_eq_of_mem_image_generalPosition ge (one_mem _) u (by rwa [EntrywiseAnalyticAt.P.arithmeticAction_one_apply])).trans (L.arithmeticAction_one_apply _)).le ⟨x', m, e.symm⟩
theorem exists_nonvanishing_invariant_section (red : AdaptedPolynomialBasis) (periodLinearMap : PureShimura2.F.FiniteTranslatesMeetingReducedSet) (generalPosition : PureShimura2.F.GeneralPositionDensity) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (h : D.TorsionMatrixCompatibility V y) :
    ∃ j, ∃ χ ∈ modularFormSet D (D.level2 3) j, (∃ x ∈ D.subspaceSlice V y, χ x ≠ 0) ∧ ∀ x ∈ D.subspaceSlice V y, χ x ≠ 0 → D.GeneralPosition2 (D.subspaceSlice V y) x := by
  obtain ⟨y₀, -, ge⟩ := generalPosition D V y _ h isOpen_univ ⟨y, trivial, self_mem_slice h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => periodLinearMap D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.level2 3, Y = act2 β '' D.subspaceSlice V y)
  obtain ⟨j, χ, a, b, e⟩ := exists_function_vanishing_on_union (inducedMap D (D.level2 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => orbitSet (D.level2 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ orbitSet (D.level2 3) (act2 β '' D.subspaceSlice V y ∩ act2 β' '' D.subspaceSlice V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((image_eq_of_mem_image_generalPosition ge (inv_mem v) u (by rw [e, arithmetic_action_inv_apply2]; exact s.1)).trans
        (image_eq_of_mem_image_generalPosition ge (inv_mem v) u' (by rw [e, arithmetic_action_inv_apply2]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := slotDegree u h
    obtain ⟨U', a', e'⟩ := slotDegree u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← PrimeFiltrationFamily.lie_domain_eq_of_admissible m.2, ← PrimeFiltrationFamily.lie_domain_eq_of_admissible m'.2, show D.subspaceSlice U x ∩ D.subspaceSlice U' x = D.subspaceSlice (U ⊓ U') x from Set.ext fun s => by
      simp only [Datum2.subspaceSlice, L.realSpan_inf, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact exists_separating_section hDistLe6 al three_pos dvd_rfl (L.compatible_inf ((energyBounds D _ _ a).1 x m).1 ((energyBounds D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.level2 3, act2 β x ∈ act2 β' '' D.subspaceSlice V y → act2 β' '' D.subspaceSlice V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (IntGL D.n)),
      D.translatesMeeting (D.subspaceSlice V y) {x | D.IntegralChangeOfBasis P c x} | ∃ β ∈ D.level2 3, Y = act2 β '' D.subspaceSlice V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((canonical_heights_holds3 D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : act2 β x ∈ act2 (β * γ⁻¹) '' D.subspaceSlice V y := ⟨_, s, by rw [arithmeticAction_mul_apply, arithmetic_action_inv_apply2]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (arithmetic_action_inv_apply2 β x).symm⟩
  have : act2 (γ * β⁻¹) '' (act2 β '' D.subspaceSlice V y) = act2 (γ * β⁻¹) '' (act2 (β * γ⁻¹) '' D.subspaceSlice V y) := congrArg _ e
  rwa [← L.arithmeticAction_mul_apply, ← L.arithmeticAction_mul_apply, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.arithmeticAction_one_apply] at this

theorem exists_norm_bound_of_dominant (cn : ProjectiveThetaImageInvariance) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily) (c : ThetaCoordinateChange D) (E : CoordinateRankEmbedding D 3 w z Δ) (M0 : 0 < M) (a : D.NilpotentConeData) (hZero5 : hasFamilySizeWithAdvice D g)
    (fx : ∀ j, g *ᵥ countable_algebraicClosure_rat (matrixCentralizer (a.N j)) = countable_algebraicClosure_rat (matrixCentralizer (a.N j))) {k' f'} (hK6 : 0 < k') (h' : D.IsAutomorphicForm M k' f') (lo : EntrywiseAnalyticAt.ActiveKeysBounded a k' f')
    (h : D.IsAutomorphicForm M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖certificateBoxes D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have hImageCompact := a.hCompact2.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => hZero5.2 x (a.hCompact2.2 m)
  obtain ⟨η, hEtaProp, O, -, hOProp, -, ext⟩ := guardedPhi D M a _ M0 hImageCompact kX
  obtain ⟨Θ, hAnalytic2, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (hImageCompact.image_of_continuousOn (((L.bounded_frobenius_prime_holds D).1 _ EntrywiseAnalyticAt.P.base_point_mem_domain).1.mono kX))
    ).exists_bound_of_continuousOn (hAnalytic2.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) hOProp))
  obtain ⟨C₂, h2⟩ := a.hCompact2.1.exists_bound_of_continuousOn (((EntrywiseAnalyticAt.P.continuousOn_of_holomorphic2 c (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn (g.map ofReal)).1).mono
    a.hCompact2.2).inv₀ fun x m => (spliceComm cn hZero5 (a.hCompact2.2 m)).1)
  obtain ⟨C₃, finiteness_branch_of_auxiliary_results, h3⟩ := section_norm_le_coord_pow E M0 (mul_comm k' w ▸ homogeneous_pow3 h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.hCompact2.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have hYApplied := EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift L.domain_automorphism_properties3 a fun j => I * t j
  have aG := Z.Lattice5.map_ofReal hZero5.1
  have cm : g.map ofReal * D.e2 (a.coordVal fun j => I * t j) = D.e2 (a.coordVal fun j => I * t j) * g.map ofReal := by
    have := Z.Lattice5.exp_conj_eq aG (mul_nonsing_inv _ aG.1) (a.coordVal fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.coordVal (fun j => I * t j) = a.coordVal fun j => I * t j by
      rw [Datum2.NilpotentConeData.coordVal, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = permutationTags (countable_algebraicClosure_rat (matrixCentralizer (a.N j))) from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer],
        ← L.complexify_mulVec2, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (EntrywiseAnalyticAt.Y.rational_action_mul L.domain_automorphism_properties3 m0 hYApplied tr aG).1 (Z.Lattice5.movesTo_map_ofReal hZero5 tr.1)
  have hMapComp := ((cn D).1 _ hYApplied _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 hMapComp
  rw [(spliceComm cn hZero5 m0).2] at hMapComp
  have e1 := e _ (hZero5.2 _ m0) (hOProp ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 hEtaProp).trans_le (im j))
    ((EntrywiseAnalyticAt.Y.rational_action_mul L.domain_automorphism_properties3 m0 aG (Z.Lattice5.movesTo_map_ofReal hZero5 m0) hYApplied).2 t1)
  have b1 := h1 (fun j => Siegel2.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.Lower.norm_ex_imag M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have first_index_card_le_two_pow_T := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have hNormPowLe2 : ‖D.idx5 (D.e2 (a.coordVal fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ hK6.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at first_index_card_le_two_pow_T
    rw [mul_pow]
    exact first_index_card_le_two_pow_T.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) hK6.ne')) (by positivity))
  unfold certificateBoxes
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (spliceComm cn hZero5 tr.1).1 (spliceComm cn hZero5 m0).1).2 (hMapComp.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.idx5 _ x₀‖]
  exact mul_le_mul b1 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) hNormPowLe2 k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans b1)

def IsBoundedModularForm2 (M w k : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (B : Set (Vec2 D.n ℝ)) (F : Vec2 D.n ℝ → ℂ) : Prop := F ∈ D.polynomialGrowthFunctions ∧
  (∀ γ ∈ D.level2 M, act2 γ '' B = B → ∀ y ∈ D.X, F (act2 γ y) = D.idx5 (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.GeneralPosition2 B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem binaryEquiv (cn : ProjectiveThetaImageInvariance) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily) (hYProperty5 : EntrywiseAnalyticAt.Y.FiniteCuspCover) (hFamilyProp3 : EntrywiseAnalyticAt.localSliceParametrization) (c : ThetaCoordinateChange D) (E : CoordinateRankEmbedding D 3 w z Δ) (M0 : 0 < M) (hCubeMul : 3 ∣ M)
    (n : D.TorsionMatrixCompatibility V y) (hZero5 : hasFamilySizeWithAdvice D g) (fx : ∀ v ∈ project2 V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.level2 3, act2 γ '' D.subspaceSlice V y = D.subspaceSlice V y → g * hgZero2 ℝ γ = hgZero2 ℝ γ * g) (h : D.IsAutomorphicForm M (w * k) f) :
    IsBoundedModularForm2 M w k z (D.subspaceSlice V y) (certificateBoxes D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.level2 M) s x (m : x ∈ D.X) => slash_equivariance cn hZero5 hZero5 u (cm γ (roundedWeight_le_scaled hCubeMul u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, hCover, lo⟩ := hYProperty5 D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖certificateBoxes D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, hK6, h', l⟩ := lo a m; exists_norm_bound_of_dominant cn guardedPhi c E M0 a hZero5 (fun j => fx _ (L.cast_mem_realSpan (b j))) hK6 h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨slash_mem_growthFunctions cn cayley_param_bijection lie_domain_chart_structure c hZero5 h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := hCover x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, hFamilyProp3, -⟩ := hFamilyProp3 D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (roundedWeight_le_scaled hCubeMul u) (hFamilyProp3 _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (act2 γ x) = D.idx5 (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.coordForm i).2 γ (roundedWeight_le_scaled hCubeMul u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (((canonical_heights_holds3 D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem exists_monic_relation_for_section (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (ignoreExtra : Z.BoundedResidueBasisDegree) (ry : Z.TameAnalyticIsRational) (ib : Z.BoundedQuotientIntegralOver) (k2 : Siegel2.F.OperatorAnticommutators) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion) (hLocalFinite2 : PureShimura2.F.LocalFinitenessAndTranslateLifting)
    (c : ThetaCoordinateChange D) (E : CoordinateRankEmbedding D 3 w z Δ) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (n : D.TorsionMatrixCompatibility V y) (ir : IsIntegralZeroSet (modularFormSet D (D.level2 M)) (D.subspaceSlice V y)) {j χ y₀}
    (c1 : χ ∈ modularFormSet D (D.level2 M) j) (hyPos : y₀ ∈ D.subspaceSlice V y) (c2 : χ y₀ ≠ 0) (finiteness_branch_of_auxiliary_results : ∀ x ∈ D.subspaceSlice V y, χ x ≠ 0 → D.GeneralPosition2 (D.subspaceSlice V y) x)
    (h : IsBoundedModularForm2 M w k z (D.subspaceSlice V y) F) : ∃ j, ∃ H ∈ modularFormSet D (D.level2 M) j, ∃ G ∈ modularFormSet D (D.level2 M) (j + w * k), (∃ x ∈ D.subspaceSlice V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.subspaceSlice V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := hDistLe6 D M M0 hCubeMul
  obtain ⟨K, G⟩ := exists_graded_framework b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.hFinMod.2.1.ne'
  obtain ⟨-, -, -, -, hPeriodModel⟩ := hFinMod D c
  obtain ⟨hF, law, C, C0, hCBound⟩ := h
  have hBoundedX : D.subspaceSlice V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => compare_of_coordinate_dependence (x := x) hLocalFinite2 n
  have hAlData := (al D M _ θ 𝒯 M0 hCubeMul b V y n).1
  generalize D.subspaceSlice V y = B at *
  have finite_coord_valuations_below_one : ∀ i, (z · i) ∈ modularFormSet D (D.level2 M) w := fun i => weighted_sections_antitone (roundedWeight_le_scaled hCubeMul) (E.coordForm i)
  have hModel := G.hFinMod.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (hBoundedX hyPos))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (ne_zero_of_mem2 E (hBoundedX hyPos))
  obtain ⟨T, hT, hTProp⟩ := b.model.ratIndicator _ (hBoundedX hyPos)
  obtain ⟨⟨pr, hz, -⟩, k2⟩ := ((k2 _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ hAlData ⟨y₀, mem_orbit_self2 hyPos, n0⟩) fun a =>
    (a (hSegment θ c₀ (orbitSet (D.level2 M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(closed_iff.1 hAlData.1).1 m.1, m.2⟩))).1
  rw [hz] at k2
  have hZeroLocusMem : ∀ x ∈ B, θ x c₀ ≠ 0 → embed2 θ c₀ x ∈ zeroLocus ℂ (hSegment θ c₀ (orbitSet (D.level2 M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨mem_orbit_self2 m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ modularFormSet D (D.level2 M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (embed2 θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [projectiveEmbedding_eq_inv_smul, isHomogeneous_eval_smul q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ scale2 G.inducedMap c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.inducedMap (scale2 G.inducedMap (finite_coord_valuations_below_one i₀) K) (finite_coord_valuations_below_one i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : Vec2 D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (embed2 θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have hEvalNonzero : ∀ u ∈ zeroLocus ℂ (hSegment θ c₀ (orbitSet (D.level2 M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.GeneralPosition2 B x ∧ θ x c₀ ≠ 0 ∧ embed2 θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := k2 u m ⟨T, hT, a.2⟩
    have q := theta_proportional_under_congruence b v (hBoundedX s)
    rw [proportional_normalized q, hp x (hBoundedX s)] at a
    exact ⟨x, finiteness_branch_of_auxiliary_results x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (ne_zero_iff_of_proportional3 q c₀).1 e, (proportional_normalized q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.GeneralPosition2 B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → embed2 θ c₀ x' = embed2 θ c₀ x →
      Φ (embed2 θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 hSumEstimate3 using fun u (h : ∃ x, D.GeneralPosition2 B x ∧ θ x c₀ ≠ 0 ∧ embed2 θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (hBoundedX t1.1) _ (hBoundedX m)).1 (proportional_of_div_eq (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (hSumEstimate3 _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (embed2 θ c₀ x) = s at *
    have e1 : θ (act2 γ s) c₀ = _ * θ s c₀ := (hModel c₀).2 γ v s (hBoundedX t1.1)
    have e2 : z (act2 γ s) i₀ = _ * z s i₀ := (finite_coord_valuations_below_one i₀).2 γ v s (hBoundedX t1.1)
    have hPowNeZero := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (roundedWeight_le_scaled hCubeMul v) m) s (hBoundedX t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.idx5 (γ.1.map Int.cast) s = J at hPowNeZero
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w hPowNeZero
    generalize J ^ w = J' at this
    field_simp
  have hPhiBound : ∀ x, D.GeneralPosition2 B x → θ x c₀ ≠ 0 → ‖Φ (embed2 θ c₀ x)‖ ≤ C * ‖fun i => eval (embed2 θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (hBoundedX a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hCBound x a) (by positivity)
  obtain ⟨C', hC'⟩ := norm_eval_homogeneous_le_pow a1
  obtain ⟨α, β, hAlpha, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (embed2 θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := hZeroLocusMem y₀ hyPos n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (hBoundedX hyPos)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 hTProp i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := hEvalNonzero u m a
    refine ⟨(hPhiBound x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (hBoundedX s1.1)).1, (c.bij.2 x (hBoundedX s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, hPsiSpec⟩ := ignoreExtra D M _ θ 𝒯 M0 hCubeMul b c c₀ v mv s2
    have hAnalytic2 := fun f (o : D.IsHolomorphicAtIdentity f) => (hPeriodModel f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((hAnalytic2 _ (hModel c₀).1.1).inv s2).pow w).mul ((hAnalytic2 _ (finite_coord_valuations_below_one i₀).1.1).pow K)).pow k).mul (hAnalytic2 _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [hPsiSpec, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((hAnalytic2 _ (hModel c₀).1.1).continuousAt.eventually_ne s2),
      ((c.hAnalytic2.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u hQMem18 hQEval10 hInDomain3 hPairNe2 hNotSpecial3 hInRegion2
    obtain ⟨x, r1, r2, rfl⟩ := hEvalNonzero u hInRegion2 hQEval10
    have e := hQMem18 ⟨x, hBoundedX r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (hBoundedX r1.1) _ (c.bij.1 _ hInDomain3).1).1 (proportional_of_div_eq r2 hPairNe2 (congrFun e))
    exact hΦ x r1 r2 _ (hNotSpecial3 ⟨γ, roundedWeight_le_scaled hCubeMul o, x, r1.1, e'⟩) hPairNe2 e
  obtain ⟨Q, hQMem18, hQEval10⟩ := hgIntegrable (a := α) (k := k) ib pr hAlpha A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := hEvalNonzero u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ hPhiBound x s1 s2
  obtain ⟨hAlphaFirst, fa, b1, hAlphaLast⟩ := exists_homogenization5 G.inducedMap hModel c₀ α
  obtain ⟨hBetaFirst, fb, first_index_card_le_two_pow_T, hNormPowLe2⟩ := exists_homogenization5 G.inducedMap hModel c₀ β
  have hH := mul G.inducedMap (scale2 G.inducedMap (hModel c₀) (hAlphaFirst + 1)) (scale2 G.inducedMap (finite_coord_valuations_below_one i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.inducedMap first_index_card_le_two_pow_T hH rfl, _, mul G.inducedMap b1 (mul G.inducedMap (scale2 G.inducedMap (hModel c₀) (hBetaFirst + 1 + w * k)) (finite_coord_valuations_below_one i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ first_index_card_le_two_pow_T _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => hAlpha ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ hyPos), Q, hQMem18, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((hNormPowLe2 x a).symm.trans (vanish_on_orbit2 first_index_card_le_two_pow_T hBoundedX e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨hFirstNeZero, hSecondNeZero, hThirdNeZero⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace hSecondNeZero := ne_zero_pow (Nat.succ_ne_zero _) hSecondNeZero
  replace hThirdNeZero := ne_zero_pow (Nat.succ_ne_zero _) hThirdNeZero
  replace hFirstNeZero := right_ne_zero_of_mul ((hNormPowLe2 x hSecondNeZero).symm.trans_ne hFirstNeZero)
  obtain ⟨hBetaApp, e⟩ := hβ _ (hZeroLocusMem x m hSecondNeZero) hFirstNeZero
  obtain ⟨x', r1, r2, hXPrime⟩ := hEvalNonzero _ (hZeroLocusMem x m hSecondNeZero) hBetaApp
  replace e := ((hΦ x' r1 r2 x m hSecondNeZero hXPrime.symm).symm.trans (congrArg Φ hXPrime)).trans e
  have hLNeZero : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hSecondNeZero)) (pow_ne_zero _ hThirdNeZero))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [hAlphaLast x hSecondNeZero, hNormPowLe2 x hSecondNeZero, ← (eq_div_iff hFirstNeZero).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) hSecondNeZero
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := hQEval10 _ (hZeroLocusMem x m hSecondNeZero) hFirstNeZero (t / l x)
    rwa [← e, a2 x (hBoundedX m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hLNeZero] at this

theorem trace_mul_neg (cn : ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily) (hYProperty5 : EntrywiseAnalyticAt.Y.FiniteCuspCover) (hFamilyProp3 : EntrywiseAnalyticAt.localSliceParametrization) (red : AdaptedPolynomialBasis) (hDistLe6 : ThetaBaseExistence) (al : ThetaAlgebraicityFromTorsion)
    (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (hBranchExists2 : PureShimura2.F.MinimalLieDomainProperties) (c2 : PureShimura2.F.hTwoLeC) (periodLinearMap : PureShimura2.F.FiniteTranslatesMeetingReducedSet) (hLocalFinite2 : PureShimura2.F.LocalFinitenessAndTranslateLifting) (generalPosition : PureShimura2.F.GeneralPositionDensity) (ex : LinearGroup.LeafIsExpOrbit) (k2 : Siegel2.F.OperatorAnticommutators)
    (ignoreExtra : Z.BoundedResidueBasisDegree) (ry : Z.TameAnalyticIsRational) (ib : Z.BoundedQuotientIntegralOver) (dg : BoundedDegreeAlgebraicRelations) (ind : InducedHomFamilyExists) : frameTransportUnderBasisChange := by
  intro D w r z Δ M V y y₁ d E M0 hCubeMul n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ project2 (D.lieCenter V), ∀ v ∈ project2 V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.ad_mul_vec_antisymm, L.mem_realSpan_centralizer_iff.1 a v b, neg_zero]
  have e0 : ∀ v ∈ project2 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.ad_sub, z0 _ m.2 v b])
  have n1 : D.TorsionMatrixCompatibility V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.cast_mem_realSpan a)]; exact n.2.2 x a⟩
  have hK6 : ∀ {y y₁}, D.TorsionMatrixCompatibility V y → (∀ v ∈ project2 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → project2 V ⊓ D.pp y ≤ project2 V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.ad_mulVec_mem_of_generators n.2.2 v a.1)).trans (L.ad_sq_on_pp_eq_neg n.1 a.2)⟩⟩
  have em : D.hFinMod V y = D.hFinMod V y₁ := by rw [Datum2.hFinMod, Datum2.hFinMod, (hK6 n e0).antisymm (hK6 n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, hYMem, hYProp⟩ := (ex D _ y₁ ((energyBounds D _ y (overflow_le_bucket_capacity D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have hZero5 : hasFamilySizeWithAdvice D (NormedSpace.exp (ad D.L ℝ Y)) := L.exp_ad_preserves_domain D Y
  have fx : ∀ v ∈ project2 V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.MatrixExponential.exp_properties.1 _ _).1 0 v ((z0 Y hYMem v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.level2 3, act2 γ '' D.subspaceSlice V y₁ = D.subspaceSlice V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * hgZero2 ℝ γ = hgZero2 ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (hBranchExists2 D V y₁).1 n1
    have a := L.cast_matrix_intertwines_ad (((canonical_heights_holds3 D 3).1 γ).1 u).1 Y
    rw [show hgZero2 ℝ γ *ᵥ Y = Y from (L.realSpan_le_iff (W := LinearMap.eqLocus (hgZero2 ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ countable_algebraicClosure_rat v) (realMatrix_evalPolynomial_eq_cast γ)).symm.trans ((L.realMatrix_mulVec_cast _ v).trans (congrArg countable_algebraicClosure_rat ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.mem_centralizer_iff2.2 fun x q => L.mem_centralizer_iff2.1 b x (le q)))))) hYMem] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at hYProp hZero5 fx cm
  have ir := (overflow_le_bucket_capacity D V y₁ n1).2.2.2.2.2.2.2.1
  have hInterior : IsIntegralZeroSet (modularFormSet D (D.level2 M)) _ := irreducible_of_analyticallyIrreducible ir ⟨_, self_mem_slice m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, hyPos, finiteness_branch_of_auxiliary_results⟩, hRest⟩ := exists_nonvanishing_invariant_section red periodLinearMap generalPosition energyBounds hDistLe6 al n1
  obtain ⟨δ, -, le, -, -, last⟩ := exists_degree_bound_and_linear_dependence dg ind overflow_le_bucket_capacity E ⟨M0, hCubeMul, le_rfl, roundedWeight_le_scaled hCubeMul⟩ n1 dl
  obtain ⟨-, -, -, hPosFourth, wd⟩ := E.pos
  refine fun k => dimBound_mono (dimBound_of_scaled_weight (inducedMap D _) (irreducible_of_analyticallyIrreducible (overflow_le_bucket_capacity D V y n).2.2.2.2.2.2.2.1 ⟨_, self_mem_slice n.1⟩) hPosFourth
    (m := δ * (k + 1) ^ D.hFinMod V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have binaryEquiv := fun i => binaryEquiv cn guardedPhi hYProperty5 hFamilyProp3 c E M0 hCubeMul n1 hZero5 fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => exists_monic_relation_for_section hFinMod ignoreExtra ry ib k2 hDistLe6 al hLocalFinite2 c E M0 hCubeMul n1 hInterior (weighted_sections_antitone (roundedWeight_le_scaled hCubeMul) c1) hyPos finiteness_branch_of_auxiliary_results hRest (binaryEquiv i)
  have hH := abelianProd (inducedMap D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.subspaceSlice V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ hyPos)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (hInterior.2 _ _ _ (h1 i) _ (abelianProd (inducedMap D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.subspaceSlice V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      certificateBoxes D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (inducedMap D _) (h2 i)
      (abelianProd (inducedMap D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (EntrywiseAnalyticAt.P.adjustedPlaceLogSum Finset.univ fun i => (relMatrix D).smul_mem (binaryEquiv i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := hZero5.1.1
  have hQMem18 := ((cn D).2.1 g hZero5).1.2 x q.1
  have hMulInv : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨hQMem18, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, hMulInv, ← hYProp])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, certificateBoxes, hMulInv, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (spliceComm cn hZero5 hQMem18).1)

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
