/- Reading edition
Develops relatively open regions, slash actions by rational automorphisms and lift
relations, showing lifts of modular functions continue analytically across contractible
regions with polynomial growth bounds.
-/

import P.PureShimura.A.AnalyticAndGaloisHypotheses
import P.PureShimura.S.SlashActionOnGrowthFunctions
import P.PureShimura.G.GramFactorContinuityAndBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.AnalyticContinuation
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
variable {D : Datum2} {K : LocalAlgebraicChart D} {k r : ℕ} {θ θ' θ₁ : Vec2 D.n ℝ → Fin r → ℂ} {f f' φ φ' : ComplexFunction2 D} {c d : HasBoundedDuplicationModel D} {g : SquareMatrix D.n ℝ}
  {x x' : Vec2 D.n ℝ} {S T : Set (Vec2 D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem pow_bound_le_counting_bound (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem exists_pow_eval_lower_bound {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem relOpen_inter (a : PolynomialAction D S) (b : PolynomialAction D T) : PolynomialAction D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem nhdsWithin_self : PolynomialAction D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem shiftedBall_mono {s t : ℝ} (h : s ≤ t) : shiftedVertexProduct D x s ⊆ shiftedVertexProduct D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem slash_congr_nhds (a : hasFamilySizeWithAdvice D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : certificateBoxes D g k f =ᶠ[𝓝[D.X] x] certificateBoxes D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.idx5 (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def withinBounds : Prop := ∀ x ∈ S, ∃ d, FieldInequalityAt K k θ θ' σ x d

variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hBlockEnd : ConjugationDataLaws) (hcLe2 : torsionLevelFromThreeBounds) (eq_zero_of_eventually_zero_convex : ChartAnalyticityLaws) (rk : ModularAlgebraicityLaws) (ignoreExtra : ContinuationAlongContractible) (hDistLe6 : TraceBallsContractibleAndCovering) (b2 : TraceBallProperties)
include cn in
theorem action_inv_action_eqOn (a : hasFamilySizeWithAdvice D g) : EqOn (certificateBoxes D g⁻¹ k (certificateBoxes D g k f)) f D.X := fun y hy => by
  rw [scaleFactor5.K.slash_slash_eq_slash_mul cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, scaleFactor5.K.slash_one_apply cn hy]
include cn in
theorem exists_lift_embedding (B : ExpansionTermIndex 3 k θ) (i : Fin r) : TaggedMatrixRank D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.idx5 · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (scaleFactor5.K.spliceComm cn (scaleFactor5.K.realAut_of_intAut cn h) y.2).1)⟩
include cn in
theorem exists_bound_automorphy_factor (G : SquareMatrix D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.idx5 G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : Vec2 D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul EntrywiseAnalyticAt.P.e2_mulVec_basepoint).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem slash_preserves_tagged (K : LocalAlgebraicChart D) (B : ExpansionTermIndex 3 k θ) {w : ℕ} (e : k ∣ w) (h : TaggedMatrixRank D w f) {a : SquareMatrix D.n ℚ} (q : padicGL D a) : TaggedMatrixRank D w (certificateBoxes D (realMatrix a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include ignoreExtra in
theorem lift (B : ExpansionTermIndex 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → ComplexFunction2 D) (o : PolynomialAction D S) (t : ContractibleSpace S)
    (a : withinBounds K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.IsComponentwiseRelated c k θ θ') (h : ∀ i, k ∣ w i ∧ TaggedMatrixRank D (w i) (F i)) : ∃ F' : ι → ComplexFunction2 D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, FieldInequalityAt K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact ignoreExtra D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include hBlockEnd
theorem huSpec3 (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((hBlockEnd D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem holomorphic (h : K.J d k f f') : isChartAnalyticAt D f' d.y' := ((hBlockEnd D K d).2.2.2.1 k f f' h).2.1
theorem congr_left_eqOn (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (hBlockEnd D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((huSpec3 hBlockEnd ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem congr_right_eqOn (h : K.J d k f f') (o : PolynomialAction D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (huSpec3 hBlockEnd h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem FieldInequalityAt.congr_eqOn (h : FieldInequalityAt K k θ θ' σ x d) (o : PolynomialAction D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : FieldInequalityAt K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => congr_right_eqOn hBlockEnd (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem withinBounds.holomorphic (a : withinBounds K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, isChartAnalyticAt D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ AnalyticContinuation.holomorphic hBlockEnd (e.2.2 i)
include eq_zero_of_eventually_zero_convex in
theorem continuations_agree_on_inter (o : PolynomialAction D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : withinBounds K k θ θ' S σ) (b : withinBounds K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (eq_zero_of_eventually_zero_convex D _).2.2 _ _ o p (fun y u => ⟨a.holomorphic hBlockEnd i y u.1, b.holomorphic hBlockEnd i y u.2⟩) x m (e i) z
include rk in
theorem int (B : ExpansionTermIndex 3 k θ) {j : ℕ} (h : TaggedMatrixRank D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', FieldInequalityAt K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ EntrywiseAnalyticAt.P.base_point_mem_domain
  obtain ⟨C, c0, hC⟩ := pow_bound_le_counting_bound _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((hBlockEnd D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((hBlockEnd D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn hcLe2
theorem translateWitt (a : hasFamilySizeWithAdvice D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : HasBoundedDuplicationModel D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (certificateBoxes D g k f) (certificateBoxes D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : HasBoundedDuplicationModel D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, isChartAnalyticAt D f (g *ᵥ x) → K.J e k (certificateBoxes D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, e3, hECompat, hEFinal⟩ := (hBlockEnd D K d).2.2.2.2.2.2.2.2.2 _ (EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.c a) x m _ (t x m)
      refine ⟨e, e1, e2, e3, fun k f h => (((hBlockEnd D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨e3 ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [hEFinal, one_pow, one_smul, hECompat, weightedPullback, (hcLe2 D K _ (EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, hPEq, hPCompat⟩ := u x m
  obtain ⟨q, hQLeft, hQRight, hQEq, hQCompat⟩ := u x' m'
  obtain ⟨q', s1, s2, hQPrimeStep, -, -, hQPrimeFrame⟩ := (hBlockEnd D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, hVCompat⟩ := (hBlockEnd D K p).2.2.2.2.2.2.2.1 d (e.symm.trans hPEq.symm)
  obtain ⟨w, hWLeft, hWRight, hWEq, -, -, -, hWCompat⟩ := (hBlockEnd D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, hQEq, v3, e'])
  exact ⟨w, by rw [hWLeft, v1, s1, p1, hQLeft]; rfl, by rw [hWRight, v2, p2], by rw [hWEq, hQPrimeStep, hQRight], fun k f f' h =>
    hWCompat _ _ _ _ (hVCompat _ _ _ _ (hPCompat k f (e ▸ ((hBlockEnd D K d).2.2.2.1 k f f' h).1)) h) ((hQPrimeFrame _ _ _).1 (hQCompat k f' (e' ▸ holomorphic hBlockEnd h)))⟩
theorem exists_translated_config (a : hasFamilySizeWithAdvice D g) (d : HasBoundedDuplicationModel D) : ∃ d' : HasBoundedDuplicationModel D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (certificateBoxes D g k f) f' → K.J d' k f (certificateBoxes D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (translateWitt cn hBlockEnd hcLe2 ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => congr_left_eqOn hBlockEnd (e.2.2.2 k _ _ h) (action_inv_action_eqOn cn a)⟩
theorem hsAux7 (a : hasFamilySizeWithAdvice D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : isChartAnalyticAt D (certificateBoxes D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := translateWitt (K := K) (d := d) cn hBlockEnd hcLe2 a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact holomorphic hBlockEnd (t _ _ _ h)
include eq_zero_of_eventually_zero_convex rk ignoreExtra hDistLe6 b2
theorem exists_continuation_on_biUnion_translates (B : ExpansionTermIndex 3 k θ) {ρ : ℝ} {𝒜 : Set (SquareMatrix D.n ℚ)} (n : D.n < ρ) (bounds_pull : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.IsComponentwiseRelated c k θ θ')
    (A : ∀ a ∈ 𝒜, padicGL D a ∧ realMatrix a *ᵥ c.y' ∈ shiftedVertexProduct D c.y' ρ ∧ K.IsComponentwiseRelated c k (translateFamily D a k θ) (translateFamily D a k θ')) (o : withinBounds K k θ θ' (shiftedVertexProduct D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (shiftedVertexProduct D c.y' ρ) ∧ withinBounds K k θ θ₂ (⋃ a ∈ 𝒜, (realMatrix a).mulVec '' shiftedVertexProduct D c.y' ρ) c.σ := by
  have := bounds_pull.to_subtype
  have p := c.ok.2.1
  obtain ⟨hOneLeIOne, hThreeLeTwoPowIOne, hOneLeCo, -, hKMulCoBound, -⟩ := b2 D _ p ρ
  have hZero5 := fun a : 𝒜 => scaleFactor5.K.isGood_realMatrix_of_rational (A a a.2).1.1
  have op := fun a : 𝒜 => b2 D _ ((hZero5 a).2 _ p) ρ
  obtain ⟨φ, hLift30, hLiftSpec19⟩ := lift ignoreExtra B (fun _ : 𝒜 × Fin r => k) (fun t => certificateBoxes D (realMatrix t.1.1) k (θ · t.2)) hOneLeIOne (hThreeLeTwoPowIOne n).2 o (hThreeLeTwoPowIOne n).1 j
    fun t => ⟨dvd_rfl, slash_preserves_tagged rk K B dvd_rfl (exists_lift_embedding cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, withinBounds K k θ (fun x i => certificateBoxes D (realMatrix a.1)⁻¹ k (φ (a, i)) x) (shiftedVertexProduct D (realMatrix a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (hOneLeCo _ (hZero5 a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := hLiftSpec19 y q
    obtain ⟨e, e1, -, e2, e3⟩ := exists_translated_config (K := K) cn hBlockEnd hcLe2 (hZero5 a) d
    exact ⟨e, e1.trans d1, e2, fun i => e3 _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => continuations_agree_on_inter hBlockEnd eq_zero_of_eventually_zero_convex (relOpen_inter (op a).1 hOneLeIOne) ((hDistLe6 D _ ((hZero5 a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (slash_congr_nhds ((cn D).2.1 _ (hZero5 a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (hZero5 a).1.1, one_mulVec]
      exact (huSpec3 hBlockEnd (hLift30 (a, i))).1 ((A a a.2).2.2 i))).trans ((action_inv_action_eqOn cn (hZero5 a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (hKMulCoBound _ ((hZero5 a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (relOpen_inter (op a).1 hOneLeIOne _ ⟨pm a, (hThreeLeTwoPowIOne n).1⟩).2
  obtain ⟨ψ, e⟩ := exists_pow_eval_lower_bound fun a b : 𝒜 => continuations_agree_on_inter hBlockEnd eq_zero_of_eventually_zero_convex (relOpen_inter (op a).1 (op b).1) ((hDistLe6 D _ ((hZero5 a).2 _ p)).2.2.1 _ ((hZero5 b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ shiftedVertexProduct D (realMatrix (1 : SquareMatrix D.n ℚ) *ᵥ c.y') ρ := by rwa [L.realMatrix_one, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (hOneLeCo _ (hZero5 ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => FieldInequalityAt.congr_eqOn hBlockEnd z (op _).1 this (e ⟨a, q⟩)

theorem exists_mask_index_congr_one2 : ThetaAnalyticContinuation2 := fun D K k r θ B c θ' r₀ l 𝒜 n l1 bounds_pull one j A hACondition o => by
  have p := c.ok.2.1
  have hRZeroPos : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left hRZeroPos.le (one_le_pow₀ l1.le)
  have op := fun ρ => (b2 D _ p ρ).1
  have p0 := ((b2 D _ p r₀).2.1 n).1
  have hZero5 := fun a q => scaleFactor5.K.isGood_realMatrix_of_rational (A a q).1.1
  have hEqOnTransfer : ∀ {θ₁}, EqOn θ₁ θ' (shiftedVertexProduct D c.y' r₀) → K.IsComponentwiseRelated c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.IsComponentwiseRelated c k (translateFamily D a k θ) (translateFamily D a k θ₁) := fun e =>
    ⟨(FieldInequalityAt.congr_eqOn hBlockEnd ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (huSpec3 hBlockEnd ((A a q).2.2 i)).2 (slash_congr_nhds (hZero5 a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (shiftedVertexProduct D c.y' r₀) ∧ withinBounds K k θ θ₁ (shiftedVertexProduct D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := exists_continuation_on_biUnion_translates cn hBlockEnd hcLe2 eq_zero_of_eventually_zero_convex rk ignoreExtra hDistLe6 b2 B (n.trans_le (le m)) bounds_pull one (hEqOnTransfer a).1
        (fun x q => ⟨(A x q).1, shiftedBall_mono (le m) (A x q).2.1, (hEqOnTransfer a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (shiftedBall_mono (le m))).trans a, fun x q => v x (hACondition _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := exists_pow_eval_lower_bound fun a b => continuations_agree_on_inter hBlockEnd eq_zero_of_eventually_zero_convex (relOpen_inter (op _) (op _)) (by
    have := (hDistLe6 D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : shiftedVertexProduct D _ _ = shiftedVertexProduct D _ _ ∩ shiftedVertexProduct D _ _) ▸ this)
    (t2 a) (t2 b) ⟨shiftedBall_mono (le a) p0, shiftedBall_mono (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (b2 D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ shiftedVertexProduct D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, shiftedBall_mono (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le hRZeroPos.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ hRZeroPos.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : withinBounds K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => FieldInequalityAt.congr_eqOn hBlockEnd u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (shiftedVertexProduct D c.y' r₀) := ((e 0).mono (shiftedBall_mono (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (realMatrix a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite bounds_pull).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have hAuxEstimate := slash_preserves_tagged rk K B dvd_rfl (exists_lift_embedding cn B i) (A a q).1
    obtain ⟨φ, hLift30, hLiftSpec19⟩ := lift ignoreExtra B (fun _ : Unit => k) _ nhdsWithin_self (hDistLe6 D _ p).2.1 ok p (hEqOnTransfer e0).1 fun _ => ⟨dvd_rfl, hAuxEstimate⟩
    have := (eq_zero_of_eventually_zero_convex D _).2.2 _ _ nhdsWithin_self isPreconnected_connectedComponentIn (fun y z => ⟨(hLiftSpec19 y z).elim fun d u => u.1.2.1 ▸ holomorphic hBlockEnd (u.2 ()),
      (ok _ ((hZero5 a q).2 y z)).elim fun d u => hsAux7 cn hBlockEnd hcLe2 (hZero5 a q) z u.2.1 (u.2.2 i)⟩) _ p ((huSpec3 hBlockEnd (hLift30 ())).1 ((hEqOnTransfer e0).2 a q i))
    obtain ⟨F, hFCondition, hF⟩ := int (K := K) (j := 1) hBlockEnd rk B (by rw [mul_one]; exact hAuxEstimate) c.σ
    obtain ⟨G, hG⟩ := exists_bound_automorphy_factor cn ((realMatrix a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := hLiftSpec19 x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, certificateBoxes, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (scaleFactor5.K.spliceComm cn (hZero5 a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, hTBound⟩ := (b2 D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((eq_zero_of_eventually_zero_convex D _).2.1 y (hTBound z).1 (ok.holomorphic hBlockEnd i y (hTBound z).1)).1.mono fun _ z => (hTBound z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have hPsiGrowth : ∀ m : ℕ, ∀ y ∈ shiftedVertexProduct D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (hACondition _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (realMatrix a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(eq_zero_of_eventually_zero_convex D _).1.2 (ok.holomorphic hBlockEnd i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((hPsiGrowth _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end PureShimura2.scaleFactor5.AnalyticContinuation
