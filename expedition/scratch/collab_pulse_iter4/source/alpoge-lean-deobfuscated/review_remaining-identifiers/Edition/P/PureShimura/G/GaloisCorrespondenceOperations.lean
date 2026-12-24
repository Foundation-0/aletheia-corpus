/- Reading edition
Develops Galois-twisted correspondences between modular-type functions at points, giving
matrix cast identities, composition, pre- and post-composition by admissible rational
matrices, and transitions between correspondences sharing source data via congruence
elements.
-/

import P.PureShimura.A.AnalyticAndGaloisHypotheses
import P.PureShimura.G.GaloisDatumUniqueness
import P.PureShimura.S.SlashActionOnGrowthFunctions
import P.PureShimura.H.HolomorphicJetOperatorsInCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.DominatesLogIterates
open Matrix Complex Filter Topology PureShimura2.scaleFactor5.Ab
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (arithmeticAction_mem_of_terms)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)

structure PointCountHypotheses : Prop where
  cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance
  hcLe2 : torsionLevelFromThreeBounds
  hBlockEnd : ConjugationDataLaws
  compact_projection_laws : CompactProjectionLaws
  it : ChartAnalyticityLaws
  rk : ModularAlgebraicityLaws
  un : PolyGrowthCongruentIsUnipotent
  ignoreExtra : ContinuationAlongContractible
  shiftedVertexProduct : TraceBallsContractibleAndCovering
  el : SpecialPointStructure2
variable {D : Datum2} (K : LocalAlgebraicChart D) (H : PointCountHypotheses) {k w r : ℕ} {f f' g g' : ComplexFunction2 D} {x y y' : Vec2 D.n ℝ} {c d : HasBoundedDuplicationModel D} {a : SquareMatrix D.n ℚ}
  {β γ : IntGL D.n} {e : SquareMatrix D.n ℝ} {θ η : Vec2 D.n ℝ → Fin r → ℂ} {h h' : SquareMatrix D.n ℂ}

theorem map_mul6 (σ : ℂ ≃+* ℂ) (A B : SquareMatrix D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem map_ratComplexMatrix_eq (σ : ℂ ≃+* ℂ) : (ratMatrixToComplex D a).map σ = ratMatrixToComplex D a := Matrix.ext fun i j => by simp [ratMatrixToComplex, realMatrix]
theorem map_mul9 (a b : SquareMatrix D.n ℚ) : ratMatrixToComplex D (a * b) = ratMatrixToComplex D a * ratMatrixToComplex D b :=
  (congrArg (·.map ofReal) (L.ratMatrixToReal_mul a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem realMatrix_intMatrix_eq_cast (γ : IntGL D.n) : realMatrix (castMap2 γ) = L.hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem complexMatrix_intMatrix_eq (γ : IntGL D.n) : ratMatrixToComplex D (castMap2 γ) = domainActionMatrix D γ := Matrix.ext fun i j => by simp [ratMatrixToComplex, realMatrix, castMap2, domainActionMatrix]
theorem action_realMatrix_cast : certificateBoxes D (realMatrix (castMap2 γ)) k f = EntrywiseAnalyticAt.certificateBoxes D γ k f := by rw [realMatrix_intMatrix_eq_cast, scaleFactor5.K.intSlash_eq_realSlash_cast]
theorem nhdsWithin_self2 : PolynomialAction D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem slash_congr_on_domain (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.level2 3) (hx : x ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ k f x = EntrywiseAnalyticAt.certificateBoxes D γ k g x :=
  congrArg (· / _) (e _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence m) hx))
theorem mul_eq_of_inv_mul_eq {A B Z E : SquareMatrix D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem polynomial_root_map_ringHom (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem congruence_mem_admissible (m : γ ∈ D.level2 3) : padicGL D (castMap2 γ) := (H.el D).2.2.1 γ m
theorem hZero5 (q : padicGL D a) : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realMatrix a) := ((H.el D).2.1 a q).2.1
theorem holomorphic (m : f ∈ D.polynomialGrowthFunctions) (hx : x ∈ D.X) : isChartAnalyticAt D f x := (H.it D f).1.1 m.1 x hx
theorem eqOn_of_eventuallyEq3 (m : f ∈ D.polynomialGrowthFunctions) (m' : g ∈ D.polynomialGrowthFunctions) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ nhdsWithin_self2 isPreconnected_connectedComponentIn (fun _ h => ⟨holomorphic H m h, holomorphic H m' h⟩) y hy e
theorem diagonal_equalizer_stable {ι : Type} [Finite ι] {f : ι → ComplexFunction2 D} (h : ∀ i, TaggedMatrixRank D k (f i)) : ∃ Γ : Subgroup (IntGL D.n),
    Γ.relIndex (D.level2 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ k (f i) x = f i x := by
  let Γ : Subgroup (IntGL D.n) :=
    { carrier := {γ | γ ∈ D.level2 3 ∧ ∀ i, ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [scaleFactor5.K.intSlash_eq_realSlash_cast, L.cast_integral_matrix_one, scaleFactor5.K.slash_one_apply H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (certificateBoxes_comp H.cn b.1 hx).symm.trans ((slash_congr_on_domain (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (slash_congr_on_domain (a.2 i) (inv_mem a.1) hx).symm.trans (certificateBoxes_inv_cancel H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.level2 3 ⧸ Γ.subgroupOf (D.level2 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => EntrywiseAnalyticAt.certificateBoxes D γ k (f i) y) '' D.level2 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (certificateBoxes_comp H.cn q'.out.2 hx).symm.trans ((slash_congr_on_domain (g := EntrywiseAnalyticAt.certificateBoxes D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using certificateBoxes_inv_cancel H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem properties_and_iff (j : K.J c k f f') : isChartAnalyticAt D f c.y ∧ isChartAnalyticAt D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.hBlockEnd D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem congr_eqOn2 (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (j_left_iff_eventuallyEq K H.hBlockEnd (((properties_and_iff H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : HasBoundedDuplicationModel D) (h : d.y = c.y') : ∃ u : HasBoundedDuplicationModel D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, hLeMul3, hMemCover2, u4, -, hScaleEq23, hComposeEq⟩ := (H.hBlockEnd D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', b1, b2, hTagBound3, hNodeBound, hBlockAux, hStepSpec10⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, hVCondition, -, hVAux, v6⟩ := (H.hBlockEnd D K u).2.2.2.2.2.2.2.1 d' (b2.trans hMemCover2.symm)
  have ev : v = c := datum_ext K (by rw [v1, u1, b1]; ext z; simp) (v2.trans hLeMul3) (v3.trans (hTagBound3.trans h)) (by
    rw [hVCondition, hNodeBound, b1, u4, ← map_mul6, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.hBlockEnd D K c).1 (d.σ.injective (by
      rw [hVAux, b1, map_mul, RingEquiv.apply_symm_apply, hScaleEq23, mul_assoc, mul_comm (K.lam d), hBlockAux, mul_one]))
  exact ⟨u, u1, hLeMul3, hMemCover2, u4, hScaleEq23, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((hStepSpec10 _ _ _).1 j), fun i => hComposeEq _ _ _ _ i j⟩⟩
theorem mk (c : HasBoundedDuplicationModel D) (a : N.isAutomorphismMatrix D h) (hy : y ∈ D.X) (t : N.movesTo D h y y') {l : ℂ} (hlNeZero : l ≠ 0) : ∃ d : HasBoundedDuplicationModel D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', isChartAnalyticAt D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • weightedPullback D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, hBlockWitnessSpec⟩ := (H.hBlockEnd D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : HasBoundedDuplicationModel D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 hlNeZero, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) hBlockWitnessSpec).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.hBlockEnd D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem slash_eq_of_admissible (q : padicGL D a) (hx : x ∈ D.X) : weightedPullback D (ratMatrixToComplex D a) k f x = certificateBoxes D (realMatrix a) k f x :=
  congrArg (f · / _) (H.hcLe2 D K _ (ChartVectorFieldCalculus.isAutomorphism_map_ofReal (hZero5 H q).1) x hx _ (ChartVectorFieldCalculus.movesTo_map_ofReal2 ((hZero5 H q).2 x hx))).1
theorem sigma_equivariant (c : HasBoundedDuplicationModel D) (q : padicGL D a) (hy : y ∈ D.X) : ∃ m : HasBoundedDuplicationModel D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = realMatrix a *ᵥ y ∧ m.h = ratMatrixToComplex D a ∧
    K.lam m = 1 ∧ ∀ k f, isChartAnalyticAt D f (realMatrix a *ᵥ y) → K.J m k (certificateBoxes D (realMatrix a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (ChartVectorFieldCalculus.isAutomorphism_map_ofReal (hZero5 H q).1) hy (ChartVectorFieldCalculus.movesTo_map_ofReal2 ((hZero5 H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (slash_eq_of_admissible K H q hx).symm)⟩
omit K in
theorem commute_ofReal_of_refl (hEmbedding6 : IsCompactFactorProjection D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.compact_projection_laws D e hEmbedding6).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem expMap (c : HasBoundedDuplicationModel D) (hEmbedding6 : IsCompactFactorProjection D e) (q : padicGL D a) : ratMatrixToComplex D a * e.map ofReal = e.map ofReal * ratMatrixToComplex D a :=
  let ⟨_, a, _, _, d, _⟩ := sigma_equivariant K H c q c.ok.1
  d ▸ commute_ofReal_of_refl H hEmbedding6 a
theorem pre (q : padicGL D a) (hy : y ∈ D.X) (e : d.y = realMatrix a *ᵥ y) : ∃ u : HasBoundedDuplicationModel D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * ratMatrixToComplex D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (certificateBoxes D (realMatrix a) k f) f' := by
  obtain ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData, hMAux, hEquivariant11⟩ := sigma_equivariant K H d q hy
  obtain ⟨u, u1, hLeMul3, hMemCover2, u4, hScaleEq23, hComposeEq⟩ := comp K H m d (e.trans base_ad_cube_mul_vec.symm)
  exact ⟨u, by rw [u1, m1]; rfl, hLeMul3.trans rho_inv_mul_rho, hMemCover2, by rw [u4, hPullData, map_ratComplexMatrix_eq], by rw [hScaleEq23, hMAux, map_one, one_mul],
    fun k f f' j => (hComposeEq _ _ _ _ j).2 (hEquivariant11 k f (e ▸ (properties_and_iff H j).1))⟩
theorem post (c : HasBoundedDuplicationModel D) (q : padicGL D a) : ∃ u : HasBoundedDuplicationModel D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = realMatrix a *ᵥ c.y' ∧ u.h = ratMatrixToComplex D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.polynomialGrowthFunctions, K.J u k f f' ↔ K.J c k f (certificateBoxes D (realMatrix a) k f') := by
  obtain ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData, -, hEquivariant11⟩ := sigma_equivariant K H c q c.ok.2.1
  obtain ⟨u, u1, hLeMul3, hMemCover2, u4, -, hComposeEq⟩ := comp K H c m rho_inv_mul_rho
  exact ⟨u, by rw [u1, m1]; rfl, hLeMul3, hMemCover2.trans base_ad_cube_mul_vec, by rw [u4, hPullData, m1]; rfl,
    fun k f f' p => hComposeEq _ _ _ _ (hEquivariant11 k f' (holomorphic H p (base_ad_cube_mul_vec ▸ m.ok.2.1)))⟩
theorem exists_transition_between_pairs (q : padicGL D a) (s : d.σ = c.σ) (e : d.y = realMatrix a *ᵥ c.y) : ∃ T : HasBoundedDuplicationModel D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * ratMatrixToComplex D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (certificateBoxes D (realMatrix a) k f) f'') := by
  obtain ⟨u, u1, hLeMul3, hMemCover2, u4, hScaleEq23, hComposeEq⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, hSigmaEq13, hBlockCondition, hMatrixBound6⟩ := (H.hBlockEnd D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, hCompositionCondition, hCompositionAux, hCompositionSpec, hCompositionConclusion⟩ := comp K H c' u (hLeMul3.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, hCompositionCondition.trans hMemCover2, ?_, by
    rw [hCompositionSpec, u1, s, hScaleEq23, mul_right_comm, hBlockCondition, one_mul], fun k f f' f'' j => (hCompositionConclusion _ _ _ _ (hComposeEq _ _ _ j)).trans (hMatrixBound6 _ _ _).symm⟩
  rw [hCompositionAux, u4, hSigmaEq13, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : ExpansionTermIndex 3 k θ)
include B
theorem exists_congruence_relating_pairs (hEmbedding6 : IsCompactFactorProjection D e) (hRowCurrent : K.IsComponentwiseRelated c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (hRowNext : K.IsComponentwiseRelated d k η θ) : ∃ β ∈ D.level2 3,
    d.y' = act2 β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = domainActionMatrix D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (EntrywiseAnalyticAt.certificateBoxes D β w f')) := by
  obtain ⟨c', a1, a2, a3, hSigmaEq13, -, hMatrixBound6⟩ := (H.hBlockEnd D K c).2.2.2.2.2.2.1
  obtain ⟨d', b1, b2, hTagBound3, hNodeBound, -, hStepSpec10⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, hUniformSpec⟩ := H.un D K k r θ B e c' d' η hEmbedding6 (fun i => (hMatrixBound6 _ _ _).1 (hRowCurrent i)) (by rw [a1, b1, s])
    (by rw [a3, hTagBound3, p]) fun i => (hStepSpec10 _ _ _).1 (hRowNext i)
  refine ⟨β, m, by rw [← a2, ← b2, p1], fun z => mul_eq_of_inv_mul_eq c.ok.2.2.1.1 d.ok.2.2.1.1 (commute_ofReal_of_refl H hEmbedding6 z) ?_, ?_⟩
  · rw [hSigmaEq13, hNodeBound, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [hMatrixBound6, hStepSpec10, hUniformSpec]
include K in
theorem taggedRank_action (v : k ∣ w) (m : TaggedMatrixRank D w f) (q : padicGL D a) : TaggedMatrixRank D w (certificateBoxes D (realMatrix a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem theta_coord_isModular (i : Fin r) : TaggedMatrixRank D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => slash_eq_of_invariant H.cn (B.2.2.1 i) m y.2)⟩
theorem up (hRowCurrent : K.IsComponentwiseRelated c k θ θ) (t : ∀ x ∈ D.X, ∃ d, FieldInequalityAt K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → ComplexFunction2 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, TaggedMatrixRank D (w i) (f i)) : ∃ f' : ι → ComplexFunction2 D, (∀ i, TaggedMatrixRank D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, FieldInequalityAt K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.ignoreExtra D K k r θ B c θ D.X ι j f nhdsWithin_self2 (H.shiftedVertexProduct D _ c.ok.1).2.1 t c.ok.2.1 hRowCurrent m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, hRankAux, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((hRankAux i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (properties_and_iff H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, hDegree17⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert polynomial_root_map_ringHom (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (properties_and_iff H (hDegree17 i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (properties_and_iff H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem exists_conjugate_family_matching (hRowCurrent : K.IsComponentwiseRelated c k θ θ) (t : ParameterFiberPair c.σ (K.IsComponentwiseRelated · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → ComplexFunction2 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, TaggedMatrixRank D (w i) (f' i)) : ∃ f : ι → ComplexFunction2 D, (∀ i, TaggedMatrixRank D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ ∧ d.y = x ∧ K.IsComponentwiseRelated d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, hMatrixBound6⟩ := (H.hBlockEnd D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (hMatrixBound6 _ _ _).1 (hRowCurrent i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', b1, -, hTagBound3, -, -, hStepSpec10⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [b1, a1, d1], hTagBound3.trans d2, fun i => (hStepSpec10 _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (hMatrixBound6 _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, hDegree17⟩ := q x hx
  obtain ⟨d', b1, b2, -, -, -, hStepSpec10⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [b1, d1, a1]; rfl, b2.trans d2, fun i => (hStepSpec10 _ _ _).1 (d3 i), fun i => (hStepSpec10 _ _ _).1 (hDegree17 i)⟩

end PureShimura2.scaleFactor5.DominatesLogIterates
