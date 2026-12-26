/- Reading edition
Pulls polarised variation data back along analytic equivariant maps. Shows the period map
is continuous with an attached variation, and assembles graded family properties from
Lie-theoretic inputs.
-/

import P.PureShimura.F.FinitenessEstimateStatements
import P.PureShimura.T.TensorOperationsOnPolarizedVariations
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.VariationPullback
open Matrix Complex PureShimura2.H PureShimura2.FunctionalTranscendence PureShimura2.FunctionalTranscendence.rangeSubfield2 PureShimura2.L Kronecker
open Siegel2.AnalyticUniformization (hNeg MatrixInvDetDerivative hNoPrimeFactor matrixFderiv_comp)

def pull {g g₀ : ActionDatum} {p : Type} [Fintype p] [DecidableEq p] (R : PolarizedVariationData g₀ p) (π : SubFamily g →* SubFamily g₀) (f : Point3 g → Point3 g₀)
    (a : AnalyticOnNhd ℂ f g.X) (m : ∀ v ∈ g.X, f v ∈ g₀.X ∧ ∀ γ, f (act5 γ v) = act5 (π γ) (f v)) : PolarizedVariationData g p where
  ρ := R.ρ.comp π
  K v := R.K (f v)
  H v := R.H (f v)
  hAnalytic2 := ⟨fun i j v h => (R.hAnalytic2.1 i j _ (m v h).1).comp (a v h).restrictScalars,
    fun i j v h => (R.hAnalytic2.2 i j _ (m v h).1).comp (a v h).restrictScalars⟩
  pos v h := ⟨(R.pos _ (m v h).1).1, fun w => by
    have h3 := (a v h).differentiableAt
    rw [matrixFderiv_comp (fun i j => (R.hAnalytic2.2 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ),
      matrixFderiv_comp (fun i j => (R.hAnalytic2.1 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ (m v h).1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * hNoPrimeFactor ℝ R.K _ z) ((fderiv ℂ f v).map_smul I w).symm⟩
  inv γ v h := by rw [(m v h).2]; exact R.inv (π γ) _ (m v h).1
  tagCoordMap β h h' := R.tagCoordMap (f ∘ β) (a.comp h h') fun _ hu => (m _ (h' hu)).1

theorem continuous_point (chartBound_scale : PeriodCoordinateTopology) (reduction_main2 : ChartVariationExists) {D : Datum2} {g : ActionDatum} (R : pairConsistencyIndicator D g) (j : Bool) : ContinuousOn (R.pt j) g.X ∧
    ∃ H : PolarizedVariationData g (Fin D.n), (∀ γ, H.ρ γ = (R.ρ j γ).1.1) ∧ ∀ v ∈ g.X, H.K v = (2 : ℝ) • ad D.L ℝ (R.pt j v) := by
  obtain ⟨c, hc⟩ := chartBound_scale D
  obtain ⟨a, ρ, hWeightControlled, hAdmissible, hInterp, h₁, h₂⟩ := hc 3
  obtain ⟨H, r1, r2⟩ := reduction_main2 D c 3 a ρ hWeightControlled hAdmissible h₁ h₂ hInterp
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have b := fun v h => c.bij.2 _ (R.mem j v h).1
  have hAnalytic2 : AnalyticOnNhd ℂ (fun v => c.cd (R.pt j v)) g.X := AnalyticOnNhd.congr g.op
    (fun v h => ((LinearMap.toContinuousLinearMap l).analyticAt _).comp (R.hAnalytic2 j v h)) fun v h =>
      (congrArg l (b v h).2.2.symm).trans (LinearMap.congr_fun hl _)
  exact ⟨(c.hAnalytic2.1.continuousOn.comp hAnalytic2.continuousOn fun v h => (b v h).1).congr fun v h => (b v h).2.1.symm,
    pull H (R.ρ j) _ hAnalytic2 fun v h => ⟨(b v h).1, fun γ => ((if_pos (b v h).1).trans ((hInterp.1 _ _).1.trans (by
      rw [(b v h).2.1, (R.mem j v h).2]))).symm⟩, fun γ => r1 _, fun v h => (r2 _).trans (by rw [(b v h).2.1])⟩

variable {D : Datum2}
theorem diagonal_equalizer_stable {φ : Module.End ℝ (SquareMatrix D.n ℝ)} {Λ : Set (SquareMatrix D.n ℤ)} (h : ∀ y ∈ Λ, φ (toReal2 y) ∈ realSpan3 Λ) : Stab φ Λ :=
  fun _ m => (Submodule.span_le (p := (realSpan3 Λ).comap φ)).2 (Set.image_subset_iff.2 h) m
theorem mulVec_eq_act (γ : IntGL D.n) (y : Vec2 D.n ℝ) : realMatrix (castMap2 γ) *ᵥ y = act2 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem exists_fixed_center (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (c2 : F.hTwoLeC) {B : Set (Vec2 D.n ℝ)} {U : RationalSubspace D.n}
    (n : B.Nonempty) (h : ∀ y ∈ B, D.TorsionMatrixCompatibility U y ∧ B ⊆ D.subspaceSlice U y) :
    ∃ Z, (∀ y ∈ B, y - Z ∈ project2 U) ∧ ∀ γ ∈ D.level2 3, act2 γ '' B = B → act2 γ Z = Z := by
  obtain ⟨y, m⟩ := n
  obtain ⟨W, hWAdmissible, hWLeast⟩ : ∃ W, IsLeast {V | ∀ y ∈ B, D.TorsionMatrixCompatibility V y ∧ B ⊆ D.subspaceSlice V y} W :=
    ⟨sInf _, fun z k => ⟨⟨(h z k).1.1, sInf_isSub fun V a => (a z k).1.2.1, fun x b => mem_realSpan_sInf_iff.2 fun V a =>
      (a z k).1.2.2 x (sInf_le a b)⟩, fun x b => ⟨(h x b).1.1, mem_realSpan_sInf_iff.2 fun V a => ((a z k).2 b).2⟩⟩,
      fun _ => sInf_le⟩
  obtain ⟨V, v1, v2, v3⟩ := (minLie D W y).1 (hWAdmissible y m).1
  obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D V y v2.1).2.2.1
  refine ⟨y - a, fun z k => ?_, fun γ g e => ?_⟩
  · rw [← sub_add]
    exact add_mem ((h y m).2 k).2 (realSpan_le_realSpan_iff.2 (v1.trans (hWLeast h)) a1)
  have k := fun z b => map_arithmeticAction2 D D _ W z ((lv D 3).2 γ (((lv D 3).1 γ).1 g).1) (hWAdmissible z b).1
  simp only [show (realMatrix (castMap2 γ)).mulVec = act2 γ from funext (mulVec_eq_act γ)] at k
  have q := Submodule.eq_of_le_of_finrank_le (hWLeast (a := W.map (castMap2 γ).mulVecLin) fun z b => by
    obtain ⟨z', b', rfl⟩ := e.ge b
    exact ⟨(k z' b').1, e.ge.trans ((Set.image_mono (hWAdmissible z' b').2).trans (k z' b').2.1.le)⟩) (Submodule.finrank_map_le _ _)
  have f := (c2 D V y γ g v2 (by
    rw [v3, (k y m).2.1, ← q]
    exact Set.ext fun x => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel x (act2 γ y) y, (project2 W).add_mem_iff_left ((hWAdmissible y m).2 (e.le ⟨y, m, rfl⟩)).2])).2
  exact (mulVec_eq_act γ _).symm.trans ((realSpan_le_iff (W := LinearMap.eqLocus (realMatrix (castMap2 γ)).mulVecLin .id)).2
    (fun z b => (realMatrix_mulVec_cast _ z).trans (congrArg countable_algebraicClosure_rat (f z b))) a2)

theorem weightedColumnBlocks (u1 : hNeg) (hLeMul3 : MatrixInvDetDerivative) (reduction_main2 : ChartVariationExists) : mainChain := by
  intro lv overflow_le_bucket_capacity minLie map_arithmeticAction2 c2 chartBound_scale _ key mon D g R d e _ _ h S Γ hSetConditions con four
  have hSecondMemX : ∀ p ∈ S, p.2.1 ∈ g.X := fun p m => (hSetConditions.mem p m).2 1 (one_mem Γ)
  choose height_bound_of_offdiag H r1 r2 using continuous_point chartBound_scale reduction_main2 R
  have hAdContinuous : Continuous (ad D.L ℝ) := (adLinear D.L ℝ).continuous_of_finiteDimensional
  have mv : ∀ (γ : Γ), ∀ p ∈ S, ∀ j, R.pt j (p.1, actFiber γ.1 p.2).2.1 = act2 (taggedConsistencyRows R Γ j γ).1 (R.pt j p.2.1) :=
    fun γ p m j => (R.mem j _ (hSecondMemX p m)).2 γ
  refine ⟨fun τ m => ⟨m.2, fun γ => ⟨map_mem_closure (f := fun (τ : Bool → Vec2 D.n ℝ) j => act2 (taggedConsistencyRows R Γ j γ).1 (τ j))
    (continuous_pi fun j => continuous_const.matrix_mulVec (continuous_apply j)) m.1 ?_, fun j =>
      (((lv D 3).1 _).1 (taggedConsistencyRows R Γ j γ).2).1.2.le ⟨_, m.2 j, rfl⟩⟩⟩, (con.isPreconnected.image _ (continuousOn_pi.2 fun j =>
        (height_bound_of_offdiag j).comp (continuous_fst.comp continuous_snd).continuousOn hSecondMemX)).subset_closure (Set.subset_inter subset_closure
        (Set.image_subset_iff.2 fun p m j => (R.mem j _ (hSecondMemX p m)).1)) Set.inter_subset_left,
    fun j γ => four γ γ.2 j, fun i j Λ hLambda5 τ m τ' m' => diagonal_equalizer_stable fun y k => ?_, ?_⟩
  · rintro _ ⟨p, m, rfl⟩
    exact ⟨_, hSetConditions.exists_stabilize_of_monotone γ γ.2 p m, funext (mv γ p m)⟩
  · refine (realSpan3 Λ).closed_of_finiteDimensional.closure_subset (map_mem_closure₂ (f := fun τ τ' : Bool → Vec2 D.n ℝ =>
      ad D.L ℝ (τ j - τ' j) * toReal2 y - toReal2 y * ad D.L ℝ (τ i - τ' i)) (by unfold Function.uncurry; fun_prop) m.1 m'.1 ?_)
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    obtain ⟨R', s1, s2⟩ : ∃ R' : PolarizedVariationData g (Fin D.n × Fin D.n), (∀ γ, R'.ρ γ = (H j).ρ γ ⊗ₖ ((H i).ρ γ⁻¹)ᵀ) ∧
        ∀ v, R'.K v = (H j).K v ⊗ₖ (1 : SquareMatrix D.n ℝ)ᵀ + (1 : SquareMatrix D.n ℝ) ⊗ₖ (-(H i).K v)ᵀ :=
      ⟨tensorRep (H j) (dualRep u1 hLeMul3 (H i)), fun γ => rfl, fun v => by rw [transpose_one]; rfl⟩
    have hKeyApplied := key g d e h S Γ hSetConditions con _ R' (Submodule.span ℤ
      ((fun (z : SquareMatrix D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)) (fun γ c z t => (Submodule.span_le (p :=
        (Submodule.span ℤ ((fun (z : SquareMatrix D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)).comap
          (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨z, t, rfl⟩
        refine Submodule.subset_span ⟨_, hLambda5 ⟨γ, c⟩ z t, funext fun x => ?_⟩
        rw [mulVecLin_apply, s1, r1, r1, map_inv]
        exact (kronecker_transpose_mulVec _ _ z x).symm) t) p a q b _ (Submodule.subset_span ⟨y, k, rfl⟩)
    refine ((realSpan3 Λ).smul_mem_iff (two_ne_zero' ℝ)).1 (mem_span_of_vec_span Λ (fun z => z) ?_)
    convert hKeyApplied using 1
    refine funext fun x => Eq.symm ?_
    show ((R'.K p.2.1 - R'.K q.2.1) *ᵥ fun x : Fin D.n × Fin D.n => toReal2 y x.1 x.2) x = _
    simp only [s2, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, kronecker_transpose_mulVec, fun j => r2 j _ (hSecondMemX p a),
      fun j => r2 j _ (hSecondMemX q b), ad_sub, mul_one, one_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  obtain ⟨U, t1, t2⟩ := mon D g R d e h S Γ false hSetConditions con
  obtain ⟨Z, hZBound, hZProperty⟩ := exists_fixed_center lv overflow_le_bucket_capacity minLie map_arithmeticAction2 c2 (con.nonempty.image _) fun y m => (t1 y m).imp_left And.left
  refine ⟨Z, fun γ => hZProperty _ (taggedConsistencyRows R Γ false γ).2 (Set.Subset.antisymm ?_ ?_), fun Λ hLambda5 τ m => diagonal_equalizer_stable fun y k => ?_⟩
  · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨_, hSetConditions.exists_stabilize_of_monotone γ γ.2 p m, mv γ p m false⟩
  · rintro _ ⟨p, m, rfl⟩
    refine ⟨_, ⟨_, hSetConditions.exists_stabilize_of_monotone _ γ⁻¹.2 p m, mv γ⁻¹ p m false⟩, ?_⟩
    rw [map_inv, act2, act2, mulVec_mulVec]
    exact (congrArg (· *ᵥ _) (cast_integral_matrix_inv_products _).1).trans (one_mulVec _)
  refine (realSpan_le_iff (W := (realSpan3 Λ).comap ((LinearMap.mulRight ℝ (toReal2 y) - LinearMap.mulLeft ℝ (toReal2 y)) ∘ₗ adLinear D.L ℝ))).2
    (fun x a => ?_) ((project2 U).closed_of_finiteDimensional.closure_subset (map_mem_closure
      (f := fun τ : Bool → Vec2 D.n ℝ => τ false - Z) (by fun_prop) m.1 ?_))
  · obtain ⟨n, c, γ, g1, g2⟩ := t2 x a
    have q : ∀ M : SquareMatrix D.n ℤ, (Rat.castHom ℝ).mapMatrix (M.map Int.cast) = (Int.castRingHom ℝ).mapMatrix M :=
      fun M => Matrix.ext fun _ _ => Rat.cast_intCast _
    have := congrArg (Rat.castHom ℝ).mapMatrix (g2 (y.map Int.cast))
    simp only [map_sub, map_mul, map_sum, map_rat_smul, q] at this
    show ad D.L ℝ (countable_algebraicClosure_rat x) * toReal2 y - toReal2 y * ad D.L ℝ (countable_algebraicClosure_rat x) ∈ realSpan3 Λ
    rw [ad_rat_cast_real]
    refine (congrArg (· ∈ realSpan3 Λ) this).mpr (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _
      (sub_mem ?_ (Submodule.subset_span ⟨y, k, rfl⟩)))
    obtain ⟨δ, b, e⟩ := g1 i
    rw [← map_mul, ← map_mul, ← e]
    exact Submodule.subset_span ⟨_, hLambda5 ⟨δ, b⟩ y k, rfl⟩
  · rintro _ ⟨p, m, rfl⟩
    exact hZBound _ ⟨p, m, rfl⟩

end PureShimura2.FinitenessEstimates.VariationPullback
