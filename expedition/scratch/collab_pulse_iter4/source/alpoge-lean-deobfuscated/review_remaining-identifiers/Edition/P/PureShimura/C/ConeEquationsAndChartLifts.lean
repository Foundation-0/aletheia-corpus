/- Reading edition
Lifts functions on the domain to homogeneous functions on a cone over chart coordinates,
computes their values, derivatives and analyticity there, and shows the resulting
differential equation system is polynomially closed.
-/

import P.PureShimura.D.DifferentialClosureOfAnalyticAlgebras
import P.PureShimura.L.LocalChartAnalyticity
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.A.AnalyticMatricesAndEigenprojections
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.S
open Matrix Complex Filter Topology MvPolynomial
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (E relMatrix chart_single_step_contraction chart2 integral_automorph_props arithmeticAction_mem_of_terms base_point_mem_domain)
variable {D : Datum2} (K : LocalAlgebraicChart D) {x y : Vec2 D.n ℝ} {f : ComplexFunction2 D} {k m r : ℕ} {S : Set (Vec2 D.n ℝ)} {s : ℂ}

theorem projection_eq_conj_mul_and_inv : D.bracket2 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.exists_fourth_roots.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.exists_fourth_roots.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [Datum2.bracket2, Datum2.pm, N.ComplexStructureProjections.ad_ofReal_eq_map, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def natSmulCancels (S : Set (Vec2 D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem domain_open_rel_self : PolynomialAction D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem cone_mem_nhds (h : PolynomialAction D S) (hx : x ∈ S) (s0 : s ≠ 0) : natSmulCancels K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.tendsto_pt_nhdsWithin K.toThetaCoordinateChange (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def logDeriv2 (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.parameterFiber q).det
def ConeLiftCondition (Q : ArithmeticCompatibleForms D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : SquareMatrix D.n ℂ) (θ : Vec2 D.n ℝ → Fin r → ℂ) (G : Vec2 D.n ℝ → SquareMatrix D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  Scheme2 Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => coordWeight K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => coordWeight K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem chainDim_linear (valuation_criterion_of_bound : valuationModelCriterion) (z : Vec2 D.n ℂ) : K.directionalDerivative11 k z f y = ∑ l, z l * K.directionalDerivative11 k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((valuation_criterion_of_bound D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem hat_at_chart : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem hat_matrix_at_chart (G : Vec2 D.n ℝ → SquareMatrix D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => hat_at_chart K (f := (G · i j)) hy
theorem fiber_at_chart : K.parameterFiber (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem hat_analyticAt_chart (h : isChartAnalyticAt D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem coordWeight_hat_eq (valuation_criterion_of_bound : valuationModelCriterion) (h : isChartAnalyticAt D f y) (z : ℂ × Vec2 D.n ℂ) :
    coordWeight K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.directionalDerivative11 k z.2 f y) :=
  (((((valuation_criterion_of_bound D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (hat_at_chart K hy)
theorem euler_derivative_eval (valuation_criterion_of_bound : valuationModelCriterion) (h : isChartAnalyticAt D f y) (g : SquareMatrix D.n ℂ) :
    coordWeight K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [coordWeight_hat_eq K hy valuation_criterion_of_bound h, hat_at_chart K hy, chainDim_linear K valuation_criterion_of_bound]
  simp [mul_left_comm]
theorem chainDim_transform_under_automorphism (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (it : ChartAnalyticityLaws) (valuation_criterion_of_bound : valuationModelCriterion) (hcLe2 : torsionLevelFromThreeBounds) {γ : IntGL D.n} (a : IsAut2 D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → ComplexFunction2 D} {c : ι → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) (hu : ∀ i, u i ∈ D.polynomialGrowthFunctions)
    (e : ∀ x ∈ D.X, f (act2 γ x) = D.idx5 (domainActionMatrix D γ) x ^ k * ∑ i, c i * u i x) (G : SquareMatrix D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.idx5 (domainActionMatrix D γ) y ^ m • (domainActionMatrix D γ * G)) l b * K.directionalDerivative11 k (Pi.single l 1) f (act2 γ y) =
      D.idx5 (domainActionMatrix D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.directionalDerivative11 k (Pi.single l 1) (u i) y := by
  have t := fun x hx => hcLe2 D K _ (integral_automorph_props a).1 x hx _ ((integral_automorph_props a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one (y := x) cn a hx).1
  have q : K.directionalDerivative11 k (G · b) (weightedPullback D (domainActionMatrix D γ) k f) y = ∑ i, c i * K.directionalDerivative11 k (G · b) (u i) y :=
    fderiv_eq_sum_of_eventually_eq_sum (fun i => hat_analyticAt_chart K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (cone_mem_nhds K domain_open_rel_self hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [hat_at_chart K hx, weightedPullback, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (arithmeticAction_mem_of_terms a hy))).2, weightedPullback, (t y hy).1, div_eq_iff (n y hy), chainDim_linear K valuation_criterion_of_bound] at q
  simp only [chainDim_linear K valuation_criterion_of_bound (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties)
include ch idealUnit
theorem parameterFiber : D.bracket2 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.bracket2 y) = D.bracket2 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := projection_eq_conj_mul_and_inv K
  have b : D.bracket2 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.bracket2 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (chart_single_step_contraction ch idealUnit hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, EntrywiseAnalyticAt.P.projection_mul_identity ch idealUnit hy,
      mul_nonsing_inv_cancel_left _ _ (chart_single_step_contraction ch idealUnit hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.bracket2 _), (chart2 ch idealUnit hy).2.2, b, q]
theorem mul_map_star_B_eq_of_proj_eq_zero {G : SquareMatrix D.n ℂ} (h : (1 - D.bracket2 y) * G * D.bracket2 D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(projection_eq_conj_mul_and_inv K).1, Matrix.mul_assoc, (projection_eq_conj_mul_and_inv K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (parameterFiber K hy ch idealUnit).2.1]
end

theorem rankStructure (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (hOrderAux : EntrywiseAnalyticAt.existsEquivariantMatrixForm) (it : ChartAnalyticityLaws) (valuation_criterion_of_bound : valuationModelCriterion) (hcLe2 : torsionLevelFromThreeBounds) : AdaptedProfileScheme := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.level2 3, (domainActionMatrix D γ).det = 1 := fun γ h => det_eq_one_of_congr_one_mod_three γ (((lv D 3).1 γ).1 h).2
  have hTransformingFunction := fun j (f : ComplexFunction2 D) (a : f ∈ relMatrix D) (b : ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : IsEquivariantMatrixForm D (k * m) G) => hTransformingFunction (m * D.n) _ (det_adjugate_mem_subalgebra h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have hExistence := (valuation_criterion_of_bound D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (Vec2 D.n ℝ → SquareMatrix D.n ℂ) // IsEquivariantMatrixForm D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := embedInterval P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hOrderAux D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, hGTransform⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, hGTransform⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have hMatrixTransform := fun j w (F : Vec2 D.n ℝ → SquareMatrix D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ relMatrix D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.level2 3, F (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w • (domainActionMatrix D γ * F y)) i l =>
    hTransformingFunction j (fun y => ((G y).adjugate * F y) i l) (left_auxiliary_condition_proof ((det_adjugate_mem_subalgebra h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (domainActionMatrix D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, hTransformingFunction _ _ (pow_mem (det_adjugate_mem_subalgebra (F := fun y => K.A.map star * G y * K.B.map star) fun i j => left_auxiliary_condition_proof
    (fun l => left_auxiliary_condition_proof (fun _ => (relMatrix D).algebraMap_mem _) fun p => h.1 p l) fun _ => (relMatrix D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => hTransformingFunction _ _ (left_auxiliary_condition_proof (fun l => h.1 l a) fun l => hExistence _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (domainActionMatrix D γ * G y) * K.B.map star =
        K.A.map star * domainActionMatrix D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * domainActionMatrix D γ * ·) (mul_map_star_B_eq_of_proj_eq_zero K v ch idealUnit (h.2 y v).1)
    show (K.A.map star * G (act2 γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((valuation_criterion_of_bound D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using chainDim_transform_under_automorphism K v cn it valuation_criterion_of_bound hcLe2 (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨hMatrixTransform _ _ _ e (fun i j => left_auxiliary_condition_proof (fun l => h.1 l a) fun l => hExistence _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => hMatrixTransform _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact chainDim_transform_under_automorphism K v cn it valuation_criterion_of_bound hcLe2 (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine hMatrixTransform _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.ComplexStructureProjections.BoundedEntries.mul (N.ComplexStructureProjections.HasPolynomialCoordinates.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.ad_smul _ (domainActionMatrix D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (integral_automorph_props (ia γ u)).1.2]

variable {θ : Vec2 D.n ℝ → Fin r → ℂ} {G : Vec2 D.n ℝ → SquareMatrix D.n ℂ}
theorem compatible_and_exists_form (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (it : ChartAnalyticityLaws) (valuation_criterion_of_bound : valuationModelCriterion) (hyPolar : AdaptedProfileScheme) (bs : ExpansionTermIndex 3 k θ) (h : IsEquivariantMatrixForm D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, isChartAnalyticAt D (θ · i) x) ∧ ∀ a b, isChartAnalyticAt D (G · a b) x) ∧
      ∃ Q : ArithmeticCompatibleForms D.n r, ∀ q ∈ natSmulCancels K D.X, ConeLiftCondition K Q k m (.id ℂ) 1 θ G (logDeriv2 K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨firstFunction, a1, hFirstTransform⟩, ⟨secondFunction, a2, hSecondTransform⟩, c⟩ := (hyPolar D K k r θ bs).2 m G h
  choose hErrorNonneg2 a3 hDyadicSpec using fun a => (c a).1
  choose hProductNonneg2 hOmegaEq10 hExtensionSpec12 using fun a i j => ((c a).2 i j).1
  choose hFirstProduct2 ack_iterate_bound hQuinticSpec using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨firstFunction, secondFunction, hErrorNonneg2, hProductNonneg2, hFirstProduct2⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [ConeLiftCondition, logDeriv2, hat_at_chart K hy, fiber_at_chart K hy, coordWeight_hat_eq K hy valuation_criterion_of_bound ((h0 y hy).1 _), coordWeight_hat_eq K hy valuation_criterion_of_bound ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine Scheme2.smul (Q := ⟨firstFunction, secondFunction, hErrorNonneg2, hProductNonneg2, hFirstProduct2⟩) (t := θ y) (g := G y) (dt := fun l i => K.directionalDerivative11 k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.directionalDerivative11 (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨hFirstTransform y hy, fun L => ?_, (hDyadicSpec · · y hy), (hExtensionSpec12 · · · y hy), (hQuinticSpec · · · y hy)⟩ a1 a2 a3 hOmegaEq10 ack_iterate_bound s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) secondFunction * (L * (E D y * K.B.map star)).det ^ k
  rw [← hSecondTransform y hy, Matrix.mul_assoc L, mul_map_star_B_eq_of_proj_eq_zero K hy ch idealUnit (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev analytic_inputs (k m : ℕ) (θ : Vec2 D.n ℝ → Fin r → ℂ) (G : Vec2 D.n ℝ → SquareMatrix D.n ℂ) (w : SquareMatrix D.n ℂ) :=
  weightedColumnBlocks (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem weightLevelSet (valuation_criterion_of_bound : valuationModelCriterion) (Q : ArithmeticCompatibleForms D.n r) (k m : ℕ) : ∃ R : ℂ × Vec2 D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : SquareMatrix D.n ℂ), w.det = 1 → PolynomialAction D S →
      (∀ x ∈ S, (∀ i, isChartAnalyticAt D (θ · i) x) ∧ ∀ a b, isChartAnalyticAt D (G · a b) x) → (∀ q ∈ natSmulCancels K S, ∃ ω, ConeLiftCondition K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (analytic_inputs K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × Vec2 D.n ℂ,
        coordWeight K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (analytic_inputs K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (analytic_inputs K k m θ G w · q) (R z j) := by
  refine (exists_polynomial_fderiv_formula (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w hWeight op ho hOperatorBound s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w hWeight
    (fun q => (((valuation_criterion_of_bound D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => hat_analyticAt_chart K hX ((ho x hx).1 i))
    (fun i j => hat_analyticAt_chart K hX ((ho x hx).2 i j)) ((congrArg det (hat_matrix_at_chart K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (cone_mem_nhds K op hx s0) fun q hq => ⟨hOperatorBound q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => euler_derivative_eval K (op x hx).1 valuation_criterion_of_bound ((ho x hx).1 i) h, fun i j => euler_derivative_eval K (op x hx).1 valuation_criterion_of_bound ((ho x hx).2 i j) h⟩
theorem kerFixedField (z : ℂ × Vec2 D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : SquareMatrix D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end PureShimura2.scaleFactor5.S
