/- Reading edition
Collects chart facts on invariance, value consistency, continuity, holomorphic dependence
and algebraicity of adjoint solutions, then combines many conditional inputs into the
transformed growth sum statement.
-/

import P.PureShimura.F.FrameRealizationComparison

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex GradedPairingData)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n N : ℕ} {c : FiniteCoords μ n} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ψ : T.F →+* μ.M} {x : T.X}

theorem pr_mem3 (o : TorsionExponents T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem chart_defined_of_unit_ne_zero (a : SubringExtensionData m n) (h : T.ev x a.u ≠ 0) : a.Support2 x :=
  let ⟨_, _, _, e, _⟩ := a.hu.2
  left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [e, map_mul, map_mul] at h))
theorem chartUnit_invariant (a : SubringExtensionData m n) : a.u ∈ T.fixedPoints m.Γ := by
  obtain ⟨k, -, u, e, s⟩ := a.hu.2
  have z := fun i => Algebra.subset_adjoin (R := AlgNumbers) (Set.mem_range_self (f := m.z) i)
  have l := s.trans ((Subring.closure_le (t := (Algebra.adjoin AlgNumbers (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, z i]))
  exact (m.full _).2 (e ▸ mul_mem (mul_mem (mul_mem (z _) (l (.inr rfl))) (prod_mem fun i _ => pow_mem (z i) _)) (l (.inl rfl)))
theorem mem_lift2 (hIgnore : hasSplitHeight μ o m ψ) {a : SubringExtensionData m n} {ε} (h : a.FieldInequalityAt x ε) (f : a.A) : consistentBlockSum μ (o.pr x) (ψ f) (ε f) :=
  (hIgnore.val _ _ _).1 (val_bot4 (h.2 f))
theorem continuousOn_ev_section (K : LocalAlgebraicChart D) (o : TorsionExponents T D) {j : ℕ} {u : T.R} (h : T.extendedDegree j u) : ContinuousOn (fun y => T.ev (o.sec y) u) D.X := by
  obtain ⟨A, a, f⟩ := T.exists_finite_valuation_conditions u
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact EntrywiseAnalyticAt.P.continuousOn_of_holomorphic2 K.toThetaCoordinateChange ((o.coordForm M j _ p).2 ⟨1, fun _ => 1, fun _ => u, fun _ => ⟨h, fun g γ r e => f g (q g γ r e)⟩,
    fun y _ => by simp⟩).1.1
theorem chart_coords_differentiable (K : LocalAlgebraicChart D) {w : ℂ → Vec2 D.n ℝ} (h : D.LocalModelGrowth w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => K.cd (w z)) z ∧ ∀ᶠ z' in 𝓝 z, w z' = K.pt (K.cd (w z')) :=
  have o := Metric.isOpen_ball.eventually_mem hz
  ⟨(K.A.mulVecLin.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.2 fun i => (h.1 i).differentiableAt o)
    ).congr_of_eventuallyEq (o.mono fun z p => ((congrArg (K.A *ᵥ ·) (K.bij.2 _ (h.2.1 z p)).2.2.symm).trans (by
      simp only [mulVec_mulVec, K.exists_fourth_roots.1, one_mulVec])).symm), o.mono fun z p => (K.bij.2 _ (h.2.1 z p)).2.1.symm⟩
theorem hasDerivAt_val_chain {w : ℂ → Vec2 D.n ℝ} (h : D.LocalModelGrowth w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (r : c.weightedSimplex (w z)) {a : μ.M}
    (p : a ∈ μ.O (w z)) : HasDerivAt (fun z => μ.val (w z) a)
      (∑ j, deriv (fun z => μ.val (w z) (c.t j)) z * μ.val (w z) (c.δ j a)) z := by
  obtain ⟨d, e⟩ := chart_coords_differentiable K h hz
  have k : ∀ a ∈ μ.O (w z), HasDerivAt (fun z => μ.val (w z) a) (μ.val (w z) (μ.ξ (K.B *ᵥ deriv (fun z => K.cd (w z)) z) a)) z :=
    fun a p => by
      obtain ⟨-, -, -, q, -, f⟩ := (μ.hom _ r.1).2.2.2 a p
      have := ((scaleFactor5.Ab.chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange r.1).1 q).differentiableAt.hasFDerivAt.comp_hasDerivAt z d.hasDerivAt
      exact (this.congr_of_eventuallyEq (e.mono fun z q => congrArg (μ.val · a) q)).congr_deriv (f _)
  simp only [fun j => (k _ (r.2 j).1).deriv]
  exact (k a p).congr_deriv ((congrArg _ (c.ch _ a)).trans
    (consistentBlockSum.sum2 r.1 (fun j => consistentBlockSum.mul r.1 ⟨xi_mem_local_ring r.1 (r.2 j).1 _, rfl⟩ ⟨(r.2 j).2 a p, rfl⟩) univ).2)

variable (o ψ) in
structure GaussianFiltrationData (a : SubringExtensionData m n) (P : isChartPlace a.A N n) (c : FiniteCoords μ n) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  ok : P.withinBounds
  isUnit_of_commutesWithCalc : a.Has2 P
  co : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)
  hFlatRep : ∀ x, a.Support2 x → c.weightedSimplex (o.pr x)
  re : Real c P (ψ.comp a.A.subtype) 𝓔

theorem hkReal (unipotentCriterion_holds : AlgebraicRelationProperty) (va : DiscreteValueAndLogHeightBounds) (pt : DomainPointsHaveHermitianLifts) (hk : equivariantFrameComparison) (hIgnore : hasSplitHeight μ o m ψ) {a a' : SubringExtensionData m n} {P P' c' 𝓔 ePrime} (h : GaussianFiltrationData (N := N) o ψ a P c 𝓔)
    (h' : GaussianFiltrationData (N := N) o ψ a' P' c' ePrime) (g : T.G) (π) (p : encodedChartWitness g π) : ∃ e, P.IsTransition a.A.subtype P' (π.comp a'.A.subtype) a.d e ∧
      ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) a'.u ≠ 0 → ∃ e₀ : SquareMatrix N ℂ, (∀ i j, Val ⊥ x (e i j) (e₀ i j)) ∧
        ePrime.map (μ.val (o.pr (g • x))) * ratMatrixToComplex (o.mat g) = e₀ * 𝓔.map (μ.val (o.pr x)) := by
  obtain ⟨π', p1, p2⟩ := hIgnore.pull g π p
  obtain ⟨e, e1, e2⟩ := hk T D o m K μ ψ N n a.tocomplementDigitSum a'.tocomplementDigitSum c c' _ _ P P' 𝓔 ePrime g π π' hIgnore h.ok h'.ok h.isUnit_of_commutesWithCalc h'.isUnit_of_commutesWithCalc
    (fun b f => ⟨(h.co b).2 f, (h'.co b).2 f⟩) h.re h'.re p p1 p2
  refine ⟨e, e1, fun x u u' => ?_⟩
  have r := h.hFlatRep x (chart_defined_of_unit_ne_zero a u)
  have r' := h'.hFlatRep _ (chart_defined_of_unit_ne_zero a' u')
  obtain ⟨ε, t⟩ := (((pt T m n).1 a).2.1 x u).imp fun _ => mem_lift2 hIgnore
  obtain ⟨ε', t'⟩ := (((pt T m n).1 a').2.1 _ u').imp fun _ => mem_lift2 hIgnore
  rw [o.eqv] at r' t' ⊢
  have hLift := fun y {B : Subring T.F} {P : isChartPlace B N n} {c : FiniteCoords μ n} {𝓔} {ε : B →+* ℂ} ok re (r : c.weightedSimplex y)
    (v : ∀ f : B, consistentBlockSum μ y (ψ f) (ε f)) =>
    frame_row_mem_of_closed (φ := ψ.comp B.subtype) (𝓔 := 𝓔) (P := P) ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩,
      fun _ => zero_mem _⟩ (fun a _ b k => mul_mem (v a).1 (b k)) (row_mem2 r)
  have pl := fun a => (p1 a).2 _ r.1
  choose f hf using fun i => surjective_of_translation_hom va p (a.t i)
  have j : ∀ i j, ψ (π (a'.d j (f i))) = (pull c' (isUnit_det_group_matrix g) p1).δ j (c.t i) := fun i j => by
    rw [p2, (h'.co j).2, ← (h.co i).1, ← hf, p2]; exact (conjDerivation_apply2 _ _).symm
  have s := (unipotentCriterion_holds N n _ _ _ P P' _ _ _ e (of fun i j => π (a'.d j (f i))) h.ok h'.ok e1 (map_injective ψ.injective (by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← derivation_matrix_mul_eq_one c (pull c' (isUnit_det_group_matrix g) p1)]
    exact congrArg₂ _ (Matrix.ext fun b i => ((h.co i).2 _).trans (congrArg _ ((p2 _).trans (congrArg π' (h'.re.co b).1))))
      (Matrix.ext j)))).2 ((μ.O (o.pr x)).toSubring.comap ψ) (by rintro _ ⟨f, rfl⟩; exact (t f).1)
    (by rintro _ ⟨f, rfl⟩; exact (congrArg (· ∈ μ.O _) (p2 f)).mpr ((pl _).1.2 (t' f).1))
    (fun i f q => (congrArg (· ∈ μ.O _) ((h.co i).2 f)).mpr ((r.2 i).2 _ q))
    fun i k => (congrArg (· ∈ μ.O _) (j i k)).mpr (((pull_regular_of_regular c' _ p1 r.1 r').2 k).2 _ (r.2 i).1)
  exact ⟨(e.map ψ).map (μ.val (o.pr x)), fun i j => (hIgnore.val _ _ _).2 ⟨(s i j).1, rfl⟩, Matrix.ext fun i k =>
    (entrywiseSpecializes.mul r.1 (S := ePrime.map π') (fun i k => have q := (pl _).1.2 (hLift _ h'.ok h'.re r' t' i k); ⟨q, (pl _).2 q⟩)
      (.const r.1 _) i k).2.symm.trans ((congrArg (fun M => μ.val _ (M i k)) e2).trans (entrywiseSpecializes.mul r.1 (S := e.map ψ)
        (fun i j => ⟨(s i j).1, rfl⟩) (fun i k => ⟨hLift _ h.ok h.re r t i k, rfl⟩) i k).2)⟩

theorem commute_of_fix {s : GradedPairingData} (hDet18 : (killingMatrix2 s.L ℚ).det ≠ 0) {A : Type} [CommRing A] {P : isChartPlace A s.N n} {ε : A →+* ℂ} {g : SquareMatrix s.N ℂ}
    (gi : IsCompatibleGauge P ε g) (al : ∀ a, IsAlgebraic ℚ (ε a)) {z : Vec2 s.N ℂ} {e : SquareMatrix s.N ℂ} (ae : ∀ i j, IsAlgebraic ℚ (e i j))
    (Q : Polynomial ℚ) (h : P.ad ε z = Polynomial.aeval e Q) (i : Fin s.N) : IsAlgebraic ℚ (z i) := by
  obtain ⟨l, hl, l1⟩ := exists_additive_kernel_algebraic
  let e₁ : SquareMatrix s.N AlgNumbers := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (ae i j)⟩
  have q : Polynomial.aeval e Q = AlgNumbers.val.mapMatrix (Polynomial.aeval e₁ Q) := Polynomial.aeval_algHom_apply AlgNumbers.val.mapMatrix e₁ Q
  have z0 : P.ad ε (l ∘ z) = 0 := Matrix.ext fun p r => Eq.trans (by
    simp only [isChartPlace.ad, continuous_ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, mul_comm (z _), l1 _ _ (al _),
      Function.comp_apply, mul_comm (l _)]) ((congrArg (fun M => l (M p r)) (h.trans q)).trans
        ((hl _).2 (mem_algebraicClosure_iff.1 (Subtype.property _))))
  have := gi.2.1 (l ∘ z)
  rw [z0, mul_zero, eq_comm, gi.1.mul_left_eq_zero, ← ad_zero (L := s.L)] at this
  have k : ∀ (S : Type) [CommRing S], (killingMatrix2 s.L S).det = ((killingMatrix2 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 s.L ℤ)).symm
  exact (hl _).1 (congrFun (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 gi.1).ne_zero
    (ad_injective2 (Ne.isUnit (k ℂ ▸ Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (k ℚ ▸ hDet18)))) this)) i)

theorem transformed_growth_sum_holds : transformedGrowthSumAssembly := fun c2 el unipotentCriterion_holds coordDepStronger fs va unmatchedRankBits pt isFormulaMemSet ln gaussValuation sp fr ta hk T D o C m is => by
  classical
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := isFormulaMemSet D K
  obtain ⟨ψ, hIgnore⟩ := ln T D o C m is K μ
  obtain ⟨s, l, H, ν, 𝒬, E₀, sh, hSp⟩ := sp D
  suffices ∀ x, ∃ a : FrameReduction o m H 𝒬 E₀, T.ev x a.u ≠ 0 ∧ ∃ c 𝓔, GaussianFiltrationData o ψ a.toSubringExtensionData a.P c 𝓔 ∧ a.E = fun y => 𝓔.map (μ.val y) by
    choose a a1 c 𝓔 a2 a3 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨chartUnit_invariant _, a1 x⟩
    exact ⟨s, l, H, ν, 𝒬, E₀, r, fun i => a (x i), sh, hIgnore.cm, fun i j g π p => by
      simpa only [a3] using hkReal unipotentCriterion_holds va pt hk hIgnore (a2 (x i)) (a2 (x j)) g π p, h⟩
  intro x
  obtain ⟨a₀, hBasePoint⟩ := ((va T).2.2 m s.m).1 (hSp.1.trans o.can.2.symm) x
  obtain ⟨c, hc, hFlatRep⟩ := hIgnore.co _ a₀
  obtain ⟨L, hLCondition, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, 𝓔, hP0, hs, hP0Aux⟩ := gaussValuation T D o m K μ ψ _ a₀ c x L hIgnore hc hFlatRep hBasePoint hL s E₀ hSp
  obtain ⟨τ, hTau⟩ := ta D s l H ν 𝒬 E₀ sh hSp T o m K μ ψ a₀ c x L P₀ 𝓔 hIgnore hFlatRep hBasePoint hL hP0 hP0Aux
  obtain ⟨S, hS⟩ := coordDepStronger _ _ L { P₀ with τ := τ } 𝒬 ⟨hP0.1, hP0.2, hP0.3, hP0.4, hP0.5, hP0.6, hP0.7⟩
  obtain ⟨a, rfl, hNe, hEq⟩ := unmatchedRankBits T m _ a₀ x (S.image Subtype.val) hBasePoint fun f p => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 p; exact (hL _).1 f.2
  obtain ⟨pointData, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x hNe).choose_spec.2 ⟨f, p⟩⟩
  obtain ⟨P, ok, up⟩ := hS a.A (Subring.inclusion le) (Subring.inclusion_injective le)
    (fun f p => ⟨⟨f, hEq _ (mem_image_of_mem _ p)⟩, rfl⟩) fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩
  have dt : GaussianFiltrationData o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, hFlatRep,
    (realLift_comp (φ := ψ.comp L.subtype) up ⟨hP0Aux.1, hP0Aux.2⟩ :)⟩
  have hTauCondition : EquationsCompatible P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← hTau Q q, show τ Q = _ from up.2.2.2.1 Q q, ← substPoly_map_id (ψ.comp L.subtype), MvPolynomial.map_map, substPoly_map_id]; rfl
  have f := fun x ε (h : a.FieldInequalityAt x ε) => fr D s l H ν 𝒬 E₀ sh hSp K μ c a.A P _ 𝓔 _ ε ok dt.re (hFlatRep x (chart_defined_of_unit_ne_zero a h.1)) (mem_lift2 hIgnore h)
  have iso : ∀ x ε, a.FieldInequalityAt x ε → ∃ g, EquivariantBasisChanges P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 hTauCondition).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.isUnit_of_commutesWithCalc, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q hTauCondition).1, fun γ p => ?_, fun hMem z hd => ?_⟩, fun x w u hwSpec hwAux => ?_⟩,
    hNe, c, 𝓔, dt, rfl⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => hNe (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ comp_map g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← map_substPoly, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := hkReal unipotentCriterion_holds va pt hk hIgnore dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (chartUnit_invariant a γ p ▸ (T.ev_smul_action γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => invariant_of_val q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.isUnit_of_commutesWithCalc b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (unipotentCriterion_holds _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : SquareMatrix s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, isChartPlace.localPairing]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((hIgnore.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (entrywiseSpecializes.one2 (pr_mem3 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (pr_mem3 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (exists_height2 a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := hkReal unipotentCriterion_holds va pt hk hIgnore dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have hIntertwine : ∀ Q : Polynomial ℚ, V * ratMatrixToComplex (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show ratMatrixToComplex _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine commute_of_fix (sh.standard_statement.1 ▸ sh.standard_statement.2.1.killingMatrix2) gi (fun f => hMem _ _ (val_bot4 (h.2 f))) (fun i j => hMem _ _ (v i j)) Q
      (gi.1.mul_left_cancel (eq_of_mul_right_inverse (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← hIntertwine, ← a3]
    exact congrArg (fun M : SquareMatrix D.n ℂ => g * (V * M)) (ad_map_ringHom (Rat.castHom ℂ) z).symm
  · have hTendsto : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := chart_coords_differentiable K hwSpec (Metric.mem_ball_self one_pos)
      hwAux ▸ ((scaleFactor5.Ab.tendsto_pt_nhdsWithin K.toThetaCoordinateChange (hwSpec.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (pr_mem3 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuousOn_ev_section K o a.hu.1 _
      (pr_mem3 o x)).tendsto.comp hTendsto).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (hwSpec.2.1 z p1)).1
    have r := e ▸ hFlatRep _ (chart_defined_of_unit_ne_zero a p2)
    have v := e ▸ mem_lift2 hIgnore h
    have hSpec := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (mem_lift2 hIgnore (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (hwSpec.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((hasDerivAt_val_chain hwSpec p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (hasDerivAt_val_chain hwSpec p1 r (hSpec i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (entrywiseSpecializes.mul r.1 (fun _ _ => v _) (fun i k => ⟨hSpec i k, rfl⟩) i k).2)

end PureShimura2.matrixSubring2.P
