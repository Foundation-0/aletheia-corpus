/- Reading edition
Develops composition and inversion of moves between domain points by automorphism matrices
and shows slash operators transport compatibly, enabling pre and post composition of
correspondence data.
-/

import P.PureShimura.P.ProjectionTwistAndLimitRing
import P.PureShimura.S.SlashActionOnGrowthFunctions
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.Transport4
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
variable {D : Datum2} {K : LocalAlgebraicChart D} {k w : ℕ} {f f' φ : ComplexFunction2 D} {c d : HasBoundedDuplicationModel D} {g : SquareMatrix D.n ℝ} {u m : SquareMatrix D.n ℂ} {x y z : Vec2 D.n ℝ}
  (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (idealUnit : N.domainAutomorphismProperties) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws)

theorem rel_one_refl (h : y ∈ D.X) : N.movesTo D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem movesTo_of_mul_eq_on_projection {e} (he : IsCompactFactorProjection D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.movesTo D u x y) : N.movesTo D m x y := by
  have : ∀ u : SquareMatrix D.n ℂ, u *ᵥ permutationTags x = (u * e.map ofReal) *ᵥ permutationTags x := fun u => by rw [← mulVec_mulVec, ← complexify_mulVec2, he.1 x hx]
  rwa [N.movesTo, this, ← h, ← this]
theorem isAutomorphism_ofReal_of_good (a : hasFamilySizeWithAdvice D g) : N.isAutomorphismMatrix D (g.map ofReal) := mapMatrix_mem ofRealHom a.1
section
include idealUnit
theorem rational_action_mul (hx : x ∈ D.X) (a : N.isAutomorphismMatrix D u) (b : N.isAutomorphismMatrix D m) (t : N.movesTo D u x y) : N.movesTo D m y z ↔ N.movesTo D (m * u) x z :=
  (((idealUnit D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem rel_inv (hx : x ∈ D.X) (a : N.isAutomorphismMatrix D u) (t : N.movesTo D u x y) : N.movesTo D u⁻¹ y x :=
  (rational_action_mul idealUnit hx a (inv_mem2 a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact rel_one_refl hx)
include cn hcLe2 K
theorem slash_slash_eq_slash_mul_of_moves (hx : x ∈ D.X) (a : N.isAutomorphismMatrix D u) (b : N.isAutomorphismMatrix D m) (t : N.movesTo D u x y) (t' : N.movesTo D m y z) :
    weightedPullback D u w (weightedPullback D m w f) x = weightedPullback D (m * u) w f x := by
  rw [weightedPullback, weightedPullback, weightedPullback, (hcLe2 D K u a x hx y t).1, (hcLe2 D K m b y t.1 z t').1,
    (hcLe2 D K _ (mul_mem6 b a) x hx z ((rational_action_mul idealUnit hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn hcLe2 K
theorem complexSlash_eq_realSlash (a : hasFamilySizeWithAdvice D g) (hx : x ∈ D.X) : weightedPullback D (g.map ofReal) w f x = certificateBoxes D g w f x := by
  rw [weightedPullback, (hcLe2 D K _ (isAutomorphism_ofReal_of_good a) x hx _ (((cn D).2.1 g a).2 x hx)).1, certificateBoxes]
theorem eventually_movesTo_mem_open (a : hasFamilySizeWithAdvice D g) {T W} (t : IsCompact T) (hTSubset2 : T ⊆ D.X) (o : PolynomialAction D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.isAutomorphismMatrix D m → ∀ x ∈ T, N.movesTo D m x (modularAction D m x) ∧ modularAction D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.isAutomorphismMatrix D m → N.movesTo D m x (modularAction D m x) ∧ modularAction D m x ∈ W)
    fun y hy => by
      have := (hcLe2 D K _ (isAutomorphism_ofReal_of_good a) y (hTSubset2 hy) _ (((cn D).2.1 g a).2 y (hTSubset2 hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (hTSubset2 hx) b
end
include hcLe2 K in
theorem eventually_rel_near (a : N.isAutomorphismMatrix D u) (hx : x ∈ D.X) (t : N.movesTo D u x y) {P : Vec2 D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.movesTo D u z (modularAction D u z) ∧ P (modularAction D u z) :=
  ((hcLe2 D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include hBlockEnd
theorem huSpec3 (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((hBlockEnd D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem holomorphic (h : K.J d k f f') : isChartAnalyticAt D f' d.y' := ((hBlockEnd D K d).2.2.2.1 k f f' h).2.1
theorem one2 (d : HasBoundedDuplicationModel D) (a : N.isAutomorphismMatrix D u) (hx : x ∈ D.X) (t : N.movesTo D u x y) : ∃ e : HasBoundedDuplicationModel D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, isChartAnalyticAt D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] weightedPullback D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, hCompat41⟩ := (hBlockEnd D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, hCompat41, fun w f h φ k => (((hBlockEnd D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [hCompat41, one_pow, one_smul]⟩⟩
theorem post (d : HasBoundedDuplicationModel D) (a : N.isAutomorphismMatrix D u) (hx : x ∈ D.X) (t : N.movesTo D u x d.y') : ∃ e : HasBoundedDuplicationModel D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (weightedPullback D u w f') := by
  obtain ⟨b, b1, b2, first_index_card_le_two_pow_T, -, -, hBlockProp⟩ := one2 (K := K) hBlockEnd d a hx t
  obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results, -, -, slotLabels⟩ := (hBlockEnd D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, e3, -, -, -, hSpec43⟩ := (hBlockEnd D K d).2.2.2.2.2.2.2.1 c (c2.trans first_index_card_le_two_pow_T)
  exact ⟨e, by rw [e1, c1, b1]; rfl, e2, e3.trans (finiteness_branch_of_auxiliary_results.trans b2), fun w f f' h =>
    hSpec43 w _ _ _ h ((slotLabels w _ _).1 (hBlockProp w f' (holomorphic hBlockEnd h) _ .rfl))⟩
include cn hcLe2
theorem pre (d : HasBoundedDuplicationModel D) {a : SquareMatrix D.n ℚ} (r : hasFamilySizeWithAdvice D (realMatrix a)) (hx : x ∈ D.X) (t : d.y = realMatrix a *ᵥ x) : ∃ e : HasBoundedDuplicationModel D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * ratMatrixToComplex D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (certificateBoxes D (realMatrix a) w f) f' := by
  obtain ⟨b, b1, b2, first_index_card_le_two_pow_T, hBlockProp, hTagBound2, hBlockSpec⟩ := one2 (K := K) hBlockEnd d (isAutomorphism_ofReal_of_good r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, e3, hSpec43, -, hCompat41, hEStep3⟩ := (hBlockEnd D K b).2.2.2.2.2.2.2.1 d (t.trans first_index_card_le_two_pow_T.symm)
  refine ⟨e, by rw [e1, b1]; rfl, e2.trans b2, e3, ?_, by rw [hCompat41, hTagBound2, map_one, one_mul], fun w f f' h => hEStep3 w _ _ _
    (hBlockSpec w f (t ▸ ((hBlockEnd D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (complexSlash_eq_realSlash (K := K) cn hcLe2 r hy).symm)) h⟩
  rw [hSpec43, hBlockProp]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem degree_blockSum_ge {a : SquareMatrix D.n ℚ} (r : hasFamilySizeWithAdvice D (realMatrix a)) (s : d.σ = c.σ) (t : d.y = realMatrix a *ᵥ c.y) : N.isAutomorphismMatrix D (d.h * ratMatrixToComplex D a * c.h⁻¹) ∧
    N.movesTo D (d.h * ratMatrixToComplex D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (certificateBoxes D (realMatrix a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] weightedPullback D (d.h * ratMatrixToComplex D a * c.h⁻¹) w f' := by
  obtain ⟨b, b1, b2, first_index_card_le_two_pow_T, hBlockProp, hTagBound2, hBlockSpec⟩ := pre (K := K) cn hcLe2 hBlockEnd d r c.ok.1 t
  obtain ⟨i, hiProp, hiCond, hiSpec, hiEq, hiAux, hiExtra⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, e3, hSpec43, -, hCompat41, hEStep3⟩ := (hBlockEnd D K i).2.2.2.2.2.2.2.1 b (b2.trans hiSpec.symm)
  obtain ⟨hMem63, hMatch2⟩ := (hBlockEnd D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, hiProp, b1, s]; exact c.σ.symm_trans_self)
  have hOkSpec := e.ok.2.2.1
  rw [hSpec43, hBlockProp, hiEq, b1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at hMem63 hMatch2 hOkSpec
  rw [e2, e3, hiCond, first_index_card_le_two_pow_T] at hMem63 hMatch2
  refine ⟨hOkSpec, hMem63, fun w f f' φ l h h' => ?_⟩
  have := ((hMatch2 w φ f').1 (hEStep3 w _ _ _ ((hiExtra w _ _).1 h') (hBlockSpec w f f' h))).2
  rwa [hCompat41, hTagBound2, b1, s, mul_pow, l, ← mul_pow, hiAux, one_pow, one_smul] at this

include idealUnit
theorem preserves_pairing_of_additivity (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (eq_zero_of_eventually_zero_convex : ChartAnalyticityLaws) (rk : ModularAlgebraicityLaws) (hDistLe6 : TraceBallsContractibleAndCovering) (b2 : TraceBallProperties) (htPos2 : frameTransportUnderBasisChange) (ar : CocycleCorrection) : LocalGaloisDeformation := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := htPos2 D K k r θ B p cm
  obtain ⟨ρ', n1, hRhoPrimeLt⟩ := exists_between n0
  obtain ⟨o', m', hmPrimeProp, cp, -⟩ := b2 D p cm.1 ρ'
  obtain ⟨C, c1, c2, finiteness_branch_of_auxiliary_results⟩ := cp ρ hRhoPrimeLt
  have o := (b2 D p cm.1 ρ).1
  have hmPrimeLeft := (m' n1).1
  have hcTrans := c2.trans finiteness_branch_of_auxiliary_results
  obtain ⟨e, he, heSpec, -, -⟩ := hIdempotentExists D
  have hMatProp : ∀ {g}, padicGL D g → hasFamilySizeWithAdvice D (realMatrix g) := fun a => ((el D).2.1 _ a).2.1
  have hThetaProp : ∀ i, TaggedMatrixRank D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (scaleFactor5.K.spliceComm cn (scaleFactor5.K.realAut_of_intAut cn h) y.2).1
    rwa [show (hgZero2 ℝ γ).map ofReal = EntrywiseAnalyticAt.domainActionMatrix D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have hActionPreserves : ∀ {w f g}, k ∣ w → TaggedMatrixRank D w f → padicGL D g → TaggedMatrixRank D w (certificateBoxes D (realMatrix g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → TaggedMatrixRank D w f → ∀ᶠ σ in hProd5, ∀ x ∈ shiftedVertexProduct D p ρ, isChartAnalyticAt D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ holomorphic hBlockEnd (b.2 ())
  have ty : ∀ q ∈ shiftedVertexProduct D p ρ', Tendsto (fun σ => (d q σ).y') hProd5 (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.binaryEquiv q (hcTrans m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : SquareMatrix D.n ℚ → Vec2 D.n ℝ → (ℂ ≃+* ℂ) → SquareMatrix D.n ℂ, ∀ g q σ, (d (realMatrix g *ᵥ q) σ).h * ratMatrixToComplex D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, padicGL D g → ∀ q ∈ shiftedVertexProduct D p ρ', realMatrix g *ᵥ q ∈ shiftedVertexProduct D p ρ' → Tendsto (μ g q) hProd5 (𝓝 (ratMatrixToComplex D g)) ∧
      (∀ᶠ σ in hProd5, N.isAutomorphismMatrix D (μ g q σ) ∧ N.movesTo D (μ g q σ) (d q σ).y' (d (realMatrix g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → TaggedMatrixRank D w f → ∀ᶠ σ in hProd5,
        S σ w (certificateBoxes D (realMatrix g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] weightedPullback D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.binaryEquiv q (hcTrans m)).1.and (T.binaryEquiv _ (hcTrans m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (degree_blockSum_ge (K := K) cn hcLe2 hBlockEnd (hMatProp a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.binaryEquiv _ (hcTrans m₁)).2.2.1.mul_const (ratMatrixToComplex D g)).mul (ProjectionLimits.tendsto_inv_one (T.binaryEquiv q (hcTrans m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f k1_2 k2 => (A.and (((T.binaryEquiv _ (hcTrans m₁)).2.2.2.1 w f k1_2 k2).and
      ((T.binaryEquiv q (hcTrans m)).2.2.2.1 w _ k1_2 (hActionPreserves k1_2 k2 a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := k1_2; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, padicGL D g → realMatrix g *ᵥ p ∈ shiftedVertexProduct D p ρ' → ∀ O ∈ 𝓝[D.X] (realMatrix g *ᵥ p), ∀ q ∈ shiftedVertexProduct D p ρ', realMatrix g *ᵥ q ∈ shiftedVertexProduct D p ρ' → ∀ᶠ σ in hProd5,
      ∀ᶠ x in 𝓝[D.X] p, (N.movesTo D (μ g q σ) x (modularAction D (μ g q σ) x) ∧ modularAction D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (certificateBoxes D (realMatrix g) k (θ · i)) x = weightedPullback D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have hMatSpec := ((cn D).2.1 _ (hMatProp a)).1
    have hInvMulVecSelf : ∀ x, (realMatrix g)⁻¹ *ᵥ realMatrix g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (hMatProp a).1.1, one_mulVec]
    have hAtRhoPrime := (b2 D _ (hMatSpec.2 p cm.1) ρ').1
    have pc := (hDistLe6 D p cm.1).2.2.1 _ (hMatSpec.2 p cm.1) ρ'
    rw [← hmPrimeProp _ hMatSpec] at hAtRhoPrime pc
    have hInterProp : PolynomialAction D (shiftedVertexProduct D p ρ' ∩ (realMatrix g)⁻¹.mulVec '' shiftedVertexProduct D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (hAtRhoPrime x b.2).2⟩
    obtain ⟨u1, hLeMul3, hDvdEventually⟩ := t0 g a q m m₁
    filter_upwards [hLeMul3, eventually_all.2 fun i => hDvdEventually k _ dvd_rfl (hThetaProp i), eventually_all.2 fun i => hl dvd_rfl (hThetaProp i),
      eventually_all.2 fun i => hl dvd_rfl (hActionPreserves dvd_rfl (hThetaProp i) a), (ty q m).eventually (hInterProp q ⟨m, _, m₁, hInvMulVecSelf q⟩).2,
      u1.eventually (eventually_movesTo_mem_open (K := K) cn hcLe2 (hMatProp a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (realMatrix g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact hMatSpec.2 x (finiteness_branch_of_auxiliary_results b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show realMatrix g *ᵥ (realMatrix g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (hMatProp a).1.1, one_mulVec]; exact finiteness_branch_of_auxiliary_results b)),
      u1.eventually ((hcLe2 D K _ (isAutomorphism_ofReal_of_good (hMatProp a)) p cm.1 _ (((cn D).2.1 _ (hMatProp a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 hPointwise23 hLocalBound27 v6 hEventually32
    filter_upwards [hEventually32, (hInterProp p ⟨hmPrimeLeft, _, mp, hInvMulVecSelf p⟩).2] with x hWidthBound periodVector3
    refine ⟨hWidthBound v1.1, fun i => (eq_zero_of_eventually_zero_convex D _).2.2 _ _ hInterProp pc (fun y b => ⟨hPointwise23 i y (hcTrans b.1), ?_⟩) _ hLocalBound27 (v2 i) periodVector3⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((hcLe2 D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, padicGL D g → ∀ q ∈ shiftedVertexProduct D p ρ', realMatrix g *ᵥ q ∈ shiftedVertexProduct D p ρ' → realMatrix g *ᵥ p ∈ shiftedVertexProduct D p ρ' → ∀ᶠ σ in hProd5,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, hMem63, hMatch2⟩ := (T.binaryEquiv _ (hcTrans mp)).2.2.2.2
    filter_upwards [hMatch2, t1 g a mp O hMem63 q m m₁, t1 g a mp O hMem63 p hmPrimeLeft mp, (t0 g a q m m₁).2.1, (t0 g a p hmPrimeLeft mp).2.1] with σ v1 v2 v3 hPointwise23 hLocalBound27
    have := ((flip_conjugate_holds D e he).2.2.2 p cm.1).2 _ (mul_mem6 (inv_mem2 hLocalBound27.1) hPointwise23.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x hWidthBound periodVector3 hx
      have hPowNeZeroLeft := pow_ne_zero k ((cn D).1 _ hPointwise23.1 x hx _ hWidthBound.1.1).1
      have hPowNeZeroRight := pow_ne_zero k ((cn D).1 _ hLocalBound27.1 x hx _ periodVector3.1.1).1
      refine (rational_action_mul idealUnit hx hPointwise23.1 (inv_mem2 hLocalBound27.1) hWidthBound.1.1).1 ?_
      rw [v1 _ hWidthBound.1.2 _ periodVector3.1.2 ⟨_, div_ne_zero hPowNeZeroRight hPowNeZeroLeft, funext fun i => ((div_eq_iff hPowNeZeroRight).1 ((periodVector3.2 i).symm.trans (hWidthBound.2 i))).trans (by
        rw [weightedPullback, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact rel_inv idealUnit hx hLocalBound27.1 periodVector3.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) hLocalBound27.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, hLeMul3, hDvdEventually⟩ := ar D e _ hProd5 (fun q σ => (d q σ).h) p he cm _ (o' p hmPrimeLeft).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.binaryEquiv q (hcTrans m)).2.2.1, by
      filter_upwards [(T.binaryEquiv q (hcTrans m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in hProd5, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (flip_conjugate_holds D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (heSpec i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at hDvdEventually
  have hEventuallyAtQ : ∀ q ∈ shiftedVertexProduct D p ρ', D.IsSpecialPoint q → ∀ᶠ σ in hProd5, N.movesTo D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p hmPrimeLeft).2)).eventually_nhds
    obtain ⟨t, zilber_pink_of_orthogonal_to_both, htSpec⟩ := (((((continuous_exp_smul_const (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← ad_smul] at zilber_pink_of_orthogonal_to_both
    obtain ⟨O, hMem63, hMatch2⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one htSpec.1 htSpec.2).ne' this
    obtain ⟨_, ⟨d1, hdRight⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((hMatch2 O hMem63).and zilber_pink_of_orthogonal_to_both)
    obtain ⟨z, -, -, hz⟩ := d1 (hMatProp d2).1
    replace hdRight := hdRight ((hMatProp d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [hLeMul3, hDvdEventually δ d2 (o' _ hdRight).2, t2 δ d2 q m (d3.symm ▸ m) hdRight, k, ((ProjectionLimits.tendsto_inv_one u1).prodMk (ty q m)).eventually
      ((hcLe2 D K 1 ⟨by simp, by simp⟩ q c.1 q (rel_one_refl c.1)).2.1 O hMem63)] with σ v1 v2 v3 hPointwise23 hLocalBound27
    obtain ⟨hWidthBound, periodVector3⟩ := hLocalBound27 (inv_mem2 v1.1)
    have cube_apply_eq_zero := rel_inv idealUnit (d q σ).ok.2.1 (inv_mem2 v1.1) hWidthBound
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at cube_apply_eq_zero
    have hScaleLe4 := (rational_action_mul idealUnit hWidthBound.1 (isAutomorphism_ofReal_of_good (hMatProp d2)) v1.1 (((cn D).2.1 _ (hMatProp d2)).2 _ hWidthBound.1)).2 (movesTo_of_mul_eq_on_projection he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) hWidthBound.1 ((rational_action_mul idealUnit hWidthBound.1 v1.1 hPointwise23.1 cube_apply_eq_zero).1 hPointwise23.2))
    have hFirstBound18 := (hcLe2 D K _ (inv_mem2 v1.1) _ (d q σ).ok.2.1 _ (rel_inv idealUnit ((hMatProp d2).2 _ hWidthBound.1) v1.1 hScaleLe4)).1
    rwa [(hz _ periodVector3 hFirstBound18.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 hMem63) d3).symm] at cube_apply_eq_zero
  have hEventuallyAll : ∀ᶠ σ in hProd5, ∀ x ∈ shiftedVertexProduct D p ρ', N.movesTo D (u σ) x (modularAction D (u σ) x) ∧ modularAction D (u σ) x ∈ shiftedVertexProduct D p ρ := by
    have := eventually_movesTo_mem_open (K := K) (g := 1) cn hcLe2 ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (finiteness_branch_of_auxiliary_results b).1) o fun x b => (one_mulVec x).symm ▸ finiteness_branch_of_auxiliary_results b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and hLeMul3).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have zilber_pink_of_orthogonal_to_both : ∀ g, padicGL D g → realMatrix g *ᵥ p ∈ shiftedVertexProduct D p ρ' → ∀ w f, k ∣ w → TaggedMatrixRank D w f → ∀ᶠ σ in hProd5, ∀ c : HasBoundedDuplicationModel D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (weightedPullback D (u σ) w f')) →
      K.J c w (certificateBoxes D (realMatrix g) w f) (certificateBoxes D (realMatrix g) w (weightedPullback D (u σ) w (S σ w f))) := fun g a m w f k1_2 k2 => by
    filter_upwards [hLeMul3, hDvdEventually g a (o' _ m).2, hEventuallyAll, hEventuallyAtQ p hmPrimeLeft cm, (t0 g a p hmPrimeLeft m).2.1, (t0 g a p hmPrimeLeft m).2.2 w f k1_2 k2,
      (T.binaryEquiv p (hcTrans hmPrimeLeft)).2.2.2.1 w _ k1_2 (hActionPreserves k1_2 k2 a)] with σ v1 v2 v3 hPointwise23 hLocalBound27 v6 hEventually32 c c1 c2
    rw [huSpec3 hBlockEnd (c2 _ _ _ hEventually32), c1]
    filter_upwards [eventually_rel_near (K := K) hcLe2 v1.1 cm.1 hPointwise23 (v6.and (eventually_rel_near (K := K) hcLe2 hLocalBound27.1 hPointwise23.1 hLocalBound27.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (hMatProp a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x hWidthBound periodVector3 hx
    have := ((flip_conjugate_holds D e he).2.2.2 x hx).1 _ _ v2
    rw [← complexSlash_eq_realSlash (K := K) cn hcLe2 (hMatProp a) hx, slash_slash_eq_slash_mul_of_moves (K := K) cn idealUnit hcLe2 hx (isAutomorphism_ofReal_of_good (hMatProp a)) v1.1 (((cn D).2.1 _ (hMatProp a)).2 x hx) (v3 _ periodVector3).1, weightedPullback,
      hWidthBound.2.1, ← weightedPullback, slash_slash_eq_slash_mul_of_moves (K := K) cn idealUnit hcLe2 hx v1.1 hLocalBound27.1 hWidthBound.1 hWidthBound.2.2.1, weightedPullback, weightedPullback, this.1, this.2]
    rfl
  refine ⟨_, (o' p hmPrimeLeft).2, fun ι _ j f 𝒢 hf fg hg Q hQProp hQSpec hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ shiftedVertexProduct D p ρ' ∧ D.IsSpecialPoint q := Set.forall_mem_insert.2 ⟨⟨hmPrimeLeft, cm⟩, fun q b => ⟨hQProp b, hq q b⟩⟩
  filter_upwards [hLeMul3, hEventuallyAll, T.all ι j f hf, (eventually_all_finite (hQSpec.insert p)).2 fun q b => ((hEventuallyAtQ q (iq q b).1 (iq q b).2).and
      (T.binaryEquiv q (hcTrans (iq q b).1)).1).and ((eventually_all.2 fun i => (T.binaryEquiv q (hcTrans (iq q b).1)).2.2.2.1 k _ dvd_rfl (hThetaProp i)).and
        (eventually_all.2 fun i => (T.binaryEquiv q (hcTrans (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => zilber_pink_of_orthogonal_to_both g (hg g b).1 (hg g b).2 k _ dvd_rfl (hThetaProp i)).and
      (eventually_all.2 fun i => zilber_pink_of_orthogonal_to_both g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 hPointwise23 hLocalBound27
  refine ⟨fun y i => weightedPullback D (u σ) k (S σ k (θ · i)) y, fun i => weightedPullback D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨hWidthBound, periodVector3, cube_apply_eq_zero, -⟩, hScaleLe4, hFirstBound18⟩ := hPointwise23 x b
    obtain ⟨c, k1_2, k2, hcProp, hcSpec⟩ := post (K := K) hBlockEnd (d x σ) v1.1 hx.1 hWidthBound
    refine ⟨c, ⟨k1_2.trans periodVector3, hcProp, fun i => hcSpec _ _ _ (hScaleLe4 i)⟩, fun _ => k2.trans cube_apply_eq_zero, fun i => hcSpec _ _ _ (hFirstBound18 i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (hLocalBound27 g a).1 i c hcProp hcSpec, fun i => (hLocalBound27 g a).2 i c hcProp hcSpec⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, haSpec⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, finiteness_branch_of_auxiliary_results, slotLabels⟩ := post (K := K) hBlockEnd a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, finiteness_branch_of_auxiliary_results, fun i => slotLabels _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => slotLabels _ _ _ (haSpec i),
      fun z => absurd (.inl z) b⟩

end PureShimura2.scaleFactor5.Transport4
