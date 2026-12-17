/- Reading edition
Develops proportionality of complex vectors up to nonzero scalars and studies derivatives
of homogeneous lifts along vector fields, proving linearity, holomorphy and compatibility
with matrix actions and chart transports.
-/

import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.PureShimura.M.ModularDescentOfCorrespondences
import P.PureShimura.J.JetCorrespondenceGroupoid
import P.PureShimura.C.ComplexifiedProjectionProperties
import P.PureShimura.R.RationalStructureOfDomainProjection
import P.PureShimura.E.EigenvectorsOfComplexStructure

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
open PureShimura2 PureShimura2.Datum2 PureShimura2.scaleFactor5 PureShimura2.scaleFactor5.ChartVectorFieldCalculus Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt (domainActionMatrix hasFamilySizeWithAdvice)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)

structure PointCountHypotheses : Prop where
  cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance
  ch : PureShimura2.N.BoundedFrobeniusPrime
  idealUnit : PureShimura2.N.domainAutomorphismProperties
  hcLe2 : scaleFactor5.torsionLevelFromThreeBounds
  hBlockEnd : ConjugationDataLaws
  valuation_criterion_of_bound : valuationModelCriterion
  it : ChartAnalyticityLaws
  haStep : EntrywiseAnalyticAt.automorphicFormsClosure
  finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer
  hyPolar : AdaptedProfileScheme
  pf : ValuationLowerBound2
  logDetDefect : BoundedGenericLift2
  sp : ModelTransitionBounds
  ignoreExtra : ContinuationAlongContractible
  hDistLe6 : TraceBallsContractibleAndCovering
  b2 : TraceBallProperties
  rowSchedule : RationalProjection2.spanCondition
  gp : SubdataAndModularForms.QuadraticFieldExtensionBound
  hOrderAux : RetractionForLocalCharts
  li : AnalyticDilationRigidity
section
variable {κ : Type} {a b c : κ → ℂ}
theorem symm11 : NonzeroScalarProportional a b → NonzeroScalarProportional b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem trans7 : NonzeroScalarProportional a b → NonzeroScalarProportional b c → NonzeroScalarProportional a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem proportional_of_eq_smul {s : ℂ} (n : b ≠ 0) (e : b = s • a) : NonzeroScalarProportional a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem proportional_of_ring_auto (σ : ℂ ≃+* ℂ) : NonzeroScalarProportional (σ ∘ a) (σ ∘ b) → NonzeroScalarProportional a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem proportional_of_products_eq {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : NonzeroScalarProportional a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine proportional_of_eq_smul (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem eventually_eq_of_pow_eq {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : Datum2} {K : LocalAlgebraicChart D} (H : PointCountHypotheses) {k w r M : ℕ} {θ θ' : Vec2 D.n ℝ → Fin r → ℂ} {ψ : Vec2 D.n ℝ → Vec2 D.n ℝ} {J f f' : ComplexFunction2 D}
  {x y : Vec2 D.n ℝ} {z z' : ℂ × Vec2 D.n ℂ} {ξ : Vec2 D.n ℂ} {s s' : ℂ} {d : HasBoundedDuplicationModel D} {g : SquareMatrix D.n ℝ}
variable (K k z f) in
def iteratedPderiv4 : ComplexFunction2 D := fun y => coordWeight K.V z (K.hat k f) (1, K.cd y)
theorem hat_eq_pow_mul (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem mapped_derivative_congr (e : f =ᶠ[𝓝[D.X] y] f') : iteratedPderiv4 K k f z =ᶠ[𝓝[D.X] y] iteratedPderiv4 K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (JetCorrespondenceAlgebra.derivAlong_congr (hat_eventuallyEq K m.2 m.1 1)).eq_of_nhds
theorem tendsto_point (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (tendsto_pt_nhdsWithin2 K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem tendsto_matrix_action_within (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def IsNondegenerate : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure paddedTensor : Prop where
  m : x ∈ D.X
  j : isChartAnalyticAt D J x
  p : ∀ i, isChartAnalyticAt D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def productCoeff (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def slashAction : ComplexFunction2 D := fun y => J y ^ w * f (ψ y)
namespace paddedTensor
variable (l : paddedTensor K k θ θ' ψ J x)
include l
theorem hAnalytic2 (s : ℂ) : AnalyticAt ℂ (productCoeff K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((chartAnalytic_iff_analyticAt K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (chartAnalytic_iff_analyticAt K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : productCoeff K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [productCoeff, (K.bij.2 x l.m).2.1]
theorem mem_hom_iff_intertwines : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (slashAction w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ productCoeff K ψ J :=
  ((tendsto_point l.m s).eventually l.e).mono fun p m => ((hat_eq_pow_mul m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem holomorphic (h : isChartAnalyticAt D f (ψ x)) : isChartAnalyticAt D (slashAction w ψ J f) x :=
  chartAnalytic_of_hat_analytic K l.m one_ne_zero (((analyticAt_hat K l.mem_hom_iff_intertwines h _).comp_of_eq (l.hAnalytic2 1) (l.val 1)).congr (l.hat 1).symm)
theorem exceptionRateNNReal (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] slashAction k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem admissible_of_choice : NonzeroScalarProportional (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, isChartAnalyticAt D (θ · i) (ψ x)) (i : IsNondegenerate K k θ' x 1) : Function.Injective (fderiv ℂ (productCoeff K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((hat_eventuallyEq K l.m (l.exceptionRateNNReal j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (analyticAt_hat K l.mem_hom_iff_intertwines (h j) _).differentiableAt)
      (l.hAnalytic2 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem exists_finite_valuation_conditions (i : Function.Injective (fderiv ℂ (productCoeff K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (productCoeff K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.hAnalytic2 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.hAnalytic2.2 _ l.mem_hom_iff_intertwines)).eventually h
include H
theorem tendsto_nhdsWithin2 : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((tendsto_pt_nhdsWithin2 K l.mem_hom_iff_intertwines).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem controlled_approx_of_same_point : ∀ᶠ y in 𝓝[D.X] x, paddedTensor K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end paddedTensor
include H
def chartLinearMap (p : ℂ × (Fin K.N → ℂ)) : (ℂ × Vec2 D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.valuation_criterion_of_bound D K).2.1 p).1
theorem mapped_derivative_affine (a : ℂ) : iteratedPderiv4 K k f (a • z + z') y = a * iteratedPderiv4 K k f z y + iteratedPderiv4 K k f z' y :=
  (congrArg _ (((chartLinearMap H _).map_add _ _).trans (congrArg (· + _) ((chartLinearMap H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem derivative_hat_eventually_eq (hy : y ∈ D.X) (h : isChartAnalyticAt D f y) (s : ℂ) : coordWeight K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (iteratedPderiv4 K k f z) :=
  (derivative_hat_eventually K hy h s z).trans (hat_eventuallyEq K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((derivative_hat_eventually K m.2 m.1 1 z).eq_of_nhds.trans ((hat_eq_pow_mul m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem mapped_derivative_holomorphic (hy : y ∈ D.X) (h : isChartAnalyticAt D f y) : isChartAnalyticAt D (iteratedPderiv4 K k f z) y :=
  chartAnalytic_of_hat_analytic K hy one_ne_zero ((JetCorrespondenceAlgebra.derivAlong_analyticAt (vectorField_analyticAt K) (analyticAt_hat K hy h 1)).congr (derivative_hat_eventually_eq H hy h 1))
theorem monomialProduct (j : K.J d k f f') : isChartAnalyticAt D f d.y ∧ isChartAnalyticAt D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.hBlockEnd D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem jet_relation_mapped (j : K.J d k f f') : K.J d k (iteratedPderiv4 K k f z) (iteratedPderiv4 K k f' (d.τ z)) :=
  JetCorrespondenceAlgebra.IsGaloisJetCorrespondence.congr (JetCorrespondenceAlgebra.IsGaloisJetCorrespondence.coordWeight (vectorField_analyticAt K) j z) (derivative_hat_eventually_eq H d.ok.1 (monomialProduct H j).1 1) (derivative_hat_eventually_eq H d.ok.2.1 (monomialProduct H j).2.1 _)
theorem holomorphic (m : f ∈ D.polynomialGrowthFunctions) (hx : x ∈ D.X) : isChartAnalyticAt D f x := (H.it D f).1.1 m.1 x hx
theorem real_matrix_action_eq (K : LocalAlgebraicChart D) (a : hasFamilySizeWithAdvice D g) (hx : x ∈ D.X) : weightedPullback D (g.map ofReal) k f x = certificateBoxes D g k f x :=
  congrArg (f · / _) (H.hcLe2 D K _ (isAutomorphism_map_ofReal a.1) x hx _ (movesTo_map_ofReal2 (a.2 x hx))).1
theorem mapped_derivative_action_comm (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) (h : isChartAnalyticAt D f (g *ᵥ y)) :
    iteratedPderiv4 K k (certificateBoxes D g k f) (0, ξ) y = certificateBoxes D g k (iteratedPderiv4 K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((mapped_derivative_congr (eventually_mem_nhdsWithin.mono fun _ => real_matrix_action_eq H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.hcLe2 D K _ (isAutomorphism_map_ofReal a.1) y hy _ (movesTo_map_ofReal2 (a.2 y hy))).2.2.2 k f h).2 ξ).trans (real_matrix_action_eq H K a hy))
theorem exists_translation_datum (d : HasBoundedDuplicationModel D) (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : ∃ m : HasBoundedDuplicationModel D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, isChartAnalyticAt D f (g *ᵥ y) → K.J m k (certificateBoxes D g k f) f := by
  obtain ⟨t, t1, t2, hTCond, hZilberPink, hTRest⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.2.2.2 _ (isAutomorphism_map_ofReal a.1) _ hy _ (movesTo_map_ofReal2 (a.2 y hy))
  exact ⟨t, t1, t2, hTCond, hZilberPink, fun k f o => (((H.hBlockEnd D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨hTCond ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [hTRest, one_pow, one_smul, hZilberPink, real_matrix_action_eq H K a hx]⟩⟩
theorem IsNondegenerate.nondegenerate_congr (i : IsNondegenerate K k θ y s) (hy : y ∈ D.X) (h : ∀ i, isChartAnalyticAt D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : IsNondegenerate K k θ y s' := fun u e => by
  have a := fun s j => (derivative_hat_eventually_eq (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (hat_eq_pow_mul hy)
  simp only [coordWeight, vectorField_on_B_image] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem nondegenerate_one (M0 : 0 < M) (hCubeMul : 3 ∣ M) (B : ExpansionTermIndex M k θ) (hy : y ∈ D.X) : IsNondegenerate K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.hOrderAux D K M k r θ M0 hCubeMul B y hy).1 u (by
    rw [fderiv_pi fun i => (analyticAt_hat K hy (holomorphic H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem IsNondegenerate.powAct (i : IsNondegenerate K k θ d.y 1) (j : K.IsComponentwiseRelated d k θ θ') : IsNondegenerate K k θ' d.y' 1 := by
  refine IsNondegenerate.nondegenerate_congr H (fun u e => ?_) d.ok.2.1 (fun i => (monomialProduct H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := chartLinearMap H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((JetCorrespondenceAlgebra.IsGaloisJetCorrespondence.val (JetCorrespondenceAlgebra.IsGaloisJetCorrespondence.coordWeight (vectorField_analyticAt K) (j l) _)).trans ((congrArg (coordWeight K.V · _ _) t).trans (e l)))
    simpa [vectorField_on_B_image, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem exists_preconnected_relOpen_nhds_subset {U : Set (Vec2 D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, PolynomialAction D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.hDistLe6 D y hy).2.2.2 U u
  ⟨_, b, (H.b2 D y hy ρ).1, Set.inter_self (shiftedVertexProduct D y ρ) ▸ (H.hDistLe6 D y hy).2.2.1 y hy ρ, ((H.b2 D y hy ρ).2.1 a).1⟩
theorem expansion_transfer {k' r' a : ℕ} {coeffFamily3 : _ → Fin r' → ℂ} (B₀ : ExpansionTermIndex (D := D) 3 k' coeffFamily3) (e : k = k' * a) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (B : ExpansionTermIndex M k θ)
    (S : PreservesProjectiveImage d.σ θ) (hx : x ∈ D.X) (p : NonzeroScalarProportional (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.IsComponentwiseRelated d k θ θ' ∧ paddedTensor K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.logDetDefect D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (ModularDescentOfCorrespondences.growthRate H.cn H.haStep H.finiteIndex M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.IsComponentwiseRelated d (k' * a) θ fun y i => f i y := j
  have q := symm11 (trans7 (ModularDescentOfCorrespondences.proportional_theta_at_correspondence H.hBlockEnd j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.hOrderAux D K M _ r θ M0 hCubeMul B x hx).2.2 _ d.ok.2.1 _ (fun i => (monomialProduct H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := jetCorrespondence_homogeneous_eval K d j (u.of_map d.σ.injective)
    refine (((monomialProduct H t).2.2 _).1 (ModularDescentOfCorrespondences.jetCorrespondence_congr H.hBlockEnd (ModularDescentOfCorrespondences.jetCorrespondence_smul H.hBlockEnd t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
