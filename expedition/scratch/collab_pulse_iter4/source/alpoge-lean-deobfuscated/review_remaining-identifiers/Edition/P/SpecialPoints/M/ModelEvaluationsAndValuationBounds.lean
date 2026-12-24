/- Reading edition
Combines bounds for polynomial evaluations and rescaled period map lifts with valuation
estimates for nonzero model expressions and prime power actions.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.M.ModularSectionsAndPrimeFieldClosure
import P.PureShimura.V.ValuationAndHomogeneityToolkit
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ModelEvaluationBounds
open PureShimura2 Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.Lattice3 AlgebraicHeight
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open PureShimura2.Lattice3.Reduction25 hiding splitData_of_large_primes valData_to_split_alias splitData_mono_imp splitData_forall splitData_and splitData_not_dvd algebraic_mem_valuationSubring_eventually splitData_valuation_eq_one splitData_pow_valid_act primeFieldClosure_eventually_of_isogeny
open normProduct (Place2 IsBoundedIsogeny isAdaptedTripleBlock queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart)
open Filter Topology

theorem right_independent_of_basis_change {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem pow_bound_le_counting_bound {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : Scheme2} (inducedMap : MonotoneWithAckermannLowerBound F) {R M r : ℕ} {D : Datum2} {T T' : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {m' : T'.termModel} {x : T.X} {y : T'.X} {f : T.R}
include inducedMap
theorem polynomial_model_eval_bound (z : FrobeniusNorm m R) (h : HasBoundedAlgCoords m R x) (k : SubFamily m R f) : flagWeightsSatisfy (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (boundedPoly_bind (σ := Empty) (by simp) z.2.1 (K.P.eq_zero_of_zsmul_eq_zero z.1) (fun i => boundedPoly_C (x := (⟨_, mem_algebraic_numbers (h.flagWeights_ev i)⟩ : AlgNumbers))
    (K.P.bound_of_injective_map (algebraMap AlgNumbers ℂ) (h.flagWeights_ev i))) p).2 0
  rw [pow_bound_le_counting_bound, MvPolynomial.coeff_zero_C] at this
  have e := K.P.height_bound_map (algebraMap AlgNumbers ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact alg_bound_mono e ((iterate_le_A_one_of_large z.1).trans inducedMap.iter_le_of_le_nine)
theorem integral_model_eval_bound (z : FrobeniusNorm m R) (h : HasBoundedAlgCoords m R x) (k : IsBoundedIntegral m R f) : flagWeightsSatisfy (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : ScaleAtLeast65536 (F R) := z.1.trans (inducedMap.le_apply_self R)
  refine alg_bound_mono (bounded_of_root (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.eq_zero_of_zsmul_eq_zero B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (inducedMap.le_apply_self R)))
    (fun i => ?_) ?_) ((iterate_le_A_one_of_large B).trans inducedMap.iter_le_of_le_nine)
  · rw [Polynomial.coeff_map]; exact polynomial_model_eval_bound inducedMap z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem height_bound_of_mul_fourth_pow_eq_one {s : ℂ} {b : ℕ} (h : flagWeightsSatisfy R (s ^ b)) (exists_injective_family_of_distinct_fibers : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : flagWeightsSatisfy (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero exists_injective_family_of_distinct_fibers).2 a, (Polynomial.natDegree_expand ..).trans_le (inducedMap.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand exists_injective_family_of_distinct_fibers]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (inducedMap.le_apply_self R))
  · simp
theorem exists_bounded_rescaled_lift (L : RationalPeriodMap T T') (z : FrobeniusNorm m' R) (ry : HasBoundedAlgCoords m' R y) (hxBounded : HasBoundedAlgCoords m R x) (smul_of_isIntegral : BoxOutputIndex m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), HasBoundedAlgCoords m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := base_proof L ry.embed2 hxBounded.embed2 h
  have := inducedMap.selectCoordinateBlock z.1
  obtain ⟨i, n⟩ := exists_ev_ne_zero m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← ev_lam_eq L e]; exact (L.ev.2 a 1 _ (m.hOneLeZ2 i)).1 s y
  have u := inducedMap.bounded_div ((hxBounded.flagWeights_ev i).up (R' := F (F R))) (integral_model_eval_bound inducedMap z ry (smul_of_isIntegral.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .of_dist_le2 fun j => ev_smul_coord s y j ▸ inducedMap.bounded_mul4 (height_bound_of_mul_fourth_pow_eq_one inducedMap u L.ev.1 (by omega) (by omega)) (ry.flagWeights_ev j).up, e, k⟩
theorem discriminant_eval_valuation_one (z : HasBoundedModelData m R) (h : HasBoundedAlgCoords m R x) {c I} (n : T.ev x (logHeight2 m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (logHeight2 m c I)) = 1 := by
  simp only [logHeight2, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (inducedMap.le_apply_self R).trans_lt t
  rw [large_primes_valuation_eq_one (h.flagWeights_ev _) n.2.1 p hp l V v, large_primes_valuation_eq_one (polynomial_model_eval_bound inducedMap z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [large_primes_valuation_eq_one (h.flagWeights_ev i) ((m.map_monomial_ne_zero_iff (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem valuation_bound_prime_power_actions (coprime_similitude_spec_holds : CoprimeSimilitudeZpowersSpec F S) (al : GoodReductionAndHeckeBounds F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    ExpansionTermIndex (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, IsBoundedIsogeny D D (r ^ j) (o.mat η)) → PrimeFieldClosure2 m v.V Δ := by
  refine splitData_mono_imp (splitData_and (splitData_and (valData_to_split_alias (coprime_similitude_spec_holds _ _ _ _ o m r z)) (splitData_pow_valid_act inducedMap r D.n hr.pos z.to_combined_input.2.2.2.2 le_rfl z.sd.1))
    (valData_to_split_alias (valData_preserves_relation al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem assemble_model_valuation_bounds (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (lv : PureShimura2.F.CanonicalHeights2) (tm : Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration) (etale_integrality_holds : Lattice3.integral_expansion_and_rigid_ring_maps) (u0 : ModPFrobenius.UniformConstantsImplication) (sub : ModPFrobenius.DensePeriodSubspaceIsTop) (inj : ModPFrobenius.GoodPointStatement)
    (framework_mem_of_intertwine : Lattice3.exists_adapted_valuation_of_chart) (nilpotent_family_criterion_of_inputs : Lattice3.nilpotent_family_prime_criterion) (hTowerAux2 : Lattice3.BoundedSymplecticDiagonalization) (exists_dual_derivations9 : Lattice3.extension_transfers_reduction_props) (progression2 : Lattice3.BoundedWeightEigenbasis) (congruence_level_data_holds : Lattice3.CongruenceSubgroupLevelData) (ext : Lattice3.ResiduePowerLifting) (hDim10 : ExistsThetaCoordModel F S) (full_model_reduction_of_tower : GoodReductionOutsideModelBound F)
    (exists_finite_fiber_values : ExistsBoundedBaseRep F) (cp : LimitStructureStatement F S) (exists_iterated_contraction : BoundedSymplecticDiagonalization F) (hDynamical : DynamicalSetting2 F S) (hModelChart : ModelChartReductionBridge F S) (bounded_subspace_datum : ExistsBoundedSubdomainData F) (hModelPullback : BoundedAffineModelPullback F S) (coprime_similitude_spec_holds : CoprimeSimilitudeZpowersSpec F S)
    (al : GoodReductionAndHeckeBounds F S) (binomialMatrix : AnalyticRelationPropagation F) (level2 : IntegralFamilyStabilizerIndexBound) : AllSubspacesVanishingSpec (hxPolar F) S := by
  intro D c 𝔱 M T o m R exists_model_with_given_periods traceOrthogonalCenter
  classical
  have := inducedMap.selectCoordinateBlock exists_model_with_given_periods.1.1
  obtain ⟨M0, -, is, -⟩ := traceOrthogonalCenter.to_combined_input
  refine splitData_mono_imp (splitData_forall (b := hxPolar F R) (P := fun (U : {U // isAdaptedTripleBlock c 𝔱 U}) r _ => SubspaceVanishingFactorSpec r (hxPolar F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, hDSpec, φ, z, l, b₁, hbSpec, sz⟩ := bounded_subspace_datum D c 𝔱 R exists_model_with_given_periods U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := hDim10.slotDegree rfl b₁.1 logT_three2
  have hIs2 := z₁.is
  obtain ⟨ρ, hRho⟩ := exists_finite_fiber_values _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, smul_of_isIntegral, lb, lp, hPeriods⟩ := hModelPullback _ _ _ _ o m (F (F R)) traceOrthogonalCenter.up _ _ _ _ o₁ m₁ _ z z₁ (matrix_bounded_mono hbSpec) (coords_bounded_mono sz) l.ignoreExtra.1
  refine splitData_mono_imp_gt (hDynamical _ _ ρ _ _ _ o₁ m₁ _ hRho z₁) fun r _ hr monoElt den x hx2 hxBounded I => ?_
  have := inducedMap.selectCoordinateBlock (show ScaleAtLeast65536 r from show 65536 ≤ r by omega)
  have c1 : c = realMatrix (φ.map Int.cast) *ᵥ D₁.y₀ + z := realCast_intMatrix (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, hPr, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), HasBoundedAlgCoords m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (hModelChart _ _ _ _ o₁ m₁ _ z₁).1 _ (progression2 _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := exists_bounded_rescaled_lift inducedMap L (y := y) ms.1.up (.of_dist_le2 fun i => by rw [e.hFinMod.1, (e.act y).2.2]; exact (r1.flagWeights_ev _).up) hxBounded smul_of_isIntegral.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, pr_smul4, p1, hx2, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, pr_smul4, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := exists_common_prime_valuation (eventually_of_large_primes (full_model_reduction_of_tower T' m' _ ms)) (eventually_of_large_primes ry.point2)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, hEvNe2⟩ := c₀.2.1
  replace hEvNe2 : T'.ev y (logHeight2 m' u I₁) ≠ 0 := fun t => by simp [t] at hEvNe2
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (binomialMatrix T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ hEvNe2)) c₀.2.2 (smul_of_isIntegral.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c exists_model_with_given_periods.2.1.1.1).1.trans hx2.symm)
    obtain ⟨hWidthBound, hGeodesic⟩ := dyadicScale L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, w0, k, rfl⟩)
    · exact hWidthBound
    obtain ⟨w₁, exists_injective_family_of_distinct_fibers, b1, b2⟩ := exists_lift_to_subdomain ch idealUnit hbMem l a w0 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans hPr.symm)
    refine hGeodesic (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, exists_injective_family_of_distinct_fibers, h']))
      (congrArg _ w0) (fun j f d => ?_) (fun i => differentiableAt_comp_of_holomorphic2 (holomorphic_coordinate_section M0 is i) a.2.1 (differentiableAt_coord_basepoint a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (b2 _ (hPeriods j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, pr_smul4, e.x.apply_symm_apply, (o₁.sc _ (b1 s u).1).1, (o.sc _ (a.2.1 s u)).1, realCast_intMatrix, (b1 s u).2])
  obtain ⟨A, hAFin, hACard, dA⟩ := level2 T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => smul_of_isIntegral.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (congruence_level_data_holds _ _ _ _ o₁ m₁ three_pos dvd_rfl hIs2).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine splitData_mono_imp (splitData_and (splitData_and (splitData_and (splitData_mono (b := hxPolar F r) (valData_to_split_alias (hModelChart _ _ _ _ o m _ traceOrthogonalCenter).2)) (splitData_and (splitData_mono (b := hxPolar F r)
    (splitData_of_large_primes (full_model_reduction_of_tower T₁ m₁ _ z₁.hasBoundedModelData))) (splitData_mono (b := hxPolar F r) (splitData_of_large_primes (full_model_reduction_of_tower T' m' _ ms))))) (splitData_and (splitData_mono (b := hxPolar F r) (splitData_of_large_primes (exists_iterated_contraction T' m' r ms.1.up T m L
    traceOrthogonalCenter.hasBoundedModelData.1.up smul_of_isIntegral.up))) (splitData_and (splitData_mono (b := hxPolar F r) (splitData_of_large_primes (cp _ _ ρ _ _ _ o₁ m₁ _ hRho z₁))) (splitData_mono (b := hxPolar F r) (splitData_of_large_primes hxBounded.point2)))))
    (splitData_and (splitData_and (splitData_mono (b := hxPolar F r) (splitData_of_large_primes ry.point2)) (splitData_and (splitData_mono (b := hxPolar F r) (splitData_of_large_primes (discriminant_eval_valuation_one inducedMap ms.up ry hEvNe2)))
      (splitData_mono (b := hxPolar F r) (splitData_gt (F (F (F R))))))) (splitData_and (splitData_mono (b := hxPolar F r) (valuation_bound_prime_power_actions inducedMap coprime_similitude_spec_holds al traceOrthogonalCenter.up hr))
      (splitData_and (splitData_mono (b := hxPolar F r) (valuation_bound_prime_power_actions inducedMap coprime_similitude_spec_holds al z₁.up hr)) (splitData_mono (b := hxPolar F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, monoElt, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, hCp⟩, ⟨hValFst, hValSnd, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have hValInt : ∀ a i y I τ, IsGoodPoint4 m' v.V y I τ → rescaleRange v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (etale_integrality_holds T' m' _ p G' A hAFin.1 hAFin.2.1 (tm T' m' _ p G' A ⟨hAFin.1, hAFin.2.1, hAFin.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.mem_integral_iff.2 ⟨hACard _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.mem_integral_iff.1 (b a _ (m.A_top_le_B bot_le (m.z_mem2 _ i)))).2⟩)
  obtain ⟨f1, f2, hFSpec⟩ := exists_dual_derivations9 _ _ m₁ m' e _ p G₁ G'
  have ignoreExtra : ∀ y' ∈ D.subspaceSlice U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.CoordinateFamily v.V y ∧ t.1 = L.s a y ∧ m.CoordinateFamily v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := hCompact2 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [pr_smul4, lp, (e.act _).1, pr_smul4, e.x.apply_symm_apply, (o₁.sc _ k').1, realCast_intMatrix]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f b1 f' b2 d d' h hDiff => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := ignoreExtra y' k
    exact (monoElt _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : IsGoodPoint4 m' v.V y I₁ τ₁ := ⟨hValFst, ⟨u, u1, hValSnd⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.extendedDegree j f → (∀ y I τ, IsGoodPoint4 m v.V y I τ → rescaleRange v.V (τ f)) → (∀ a, SmallAtGaussianPlaces m' v.V (L.lam a f)) →
      (∀ y, m.CoordinateFamily v.V y → o.pr y ∈ D.subspaceSlice U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, IsGoodPoint4 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f b1 d h hValLt =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := ignoreExtra _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuation_ev_smul_of_homogeneous d (valuation_eq_one_of_wittFamily_smul h3 P), ← ev_lam_eq L h2]
      exact (nilpotent_family_criterion_of_inputs T' m' _ p G').1 _ (b a f b1) (hValLt a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := framework_mem_of_intertwine T' m' _ p G' y I₁ τ₁ c₁
      rw [← (hTowerAux2 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (coeffsIn_lam_of_coeffsIn L sub inj G q hValInt d h a c₁)).2.1 (hValLt a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (empty2 L sub inj G b q hValInt nilpotent_family_criterion_of_inputs G' (Δ' := fiberTranslationCentralizer o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) hCp
    ((hFSpec Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => grading_degree_le_of_relation lv hIs2 g₁ ((e.hFinMod.2.1 a).1 k)) hValFst ((hFSpec Δ₁).2 y (den Δ₁ _ g₁ hPr ((f1 y).1 hValFst)))
    (f2 cp) ry.embed2 (stepIndex (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    b1 b2 d d' h hDiff).elim (fun n => ⟨f, .inl rfl, fn j f b1 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' b2 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, pr_smul4, (e.act _).2.1, o.eqv, o₁.eqv, hx2, hPr, c1]
    show realMatrix _ *ᵥ _ = _ *ᵥ realMatrix (μ η') *ᵥ _ + _
    rw [mulVec_add, realMatrix_mulVec_fixed l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← PureShimura2.L.ratMatrixToReal_mul, ← PureShimura2.L.ratMatrixToReal_mul, w]

theorem combine_good_reduction_bounds (hGoodReduction : ModPFrobenius.GoodReductionBound2) (hInjective27 : ModPFrobenius.GoodPointStatement) (hLocalTransfer2 : Lattice3.lower_of_linear_coeff_vanishing) (hEigenbasis : Lattice3.BoundedWeightEigenbasis) (hLevelData2 : Lattice3.CongruenceSubgroupLevelData) (hGrowthEstimate3 : Lattice3.TangentExpressionsSpanAll) (hModelChart : ModelChartReductionBridge F S) (coprime_similitude_spec_holds : CoprimeSimilitudeZpowersSpec F S)
    (al : GoodReductionAndHeckeBounds F S) (reduction_of_canonical_inputs : AllSubspacesVanishingSpec F S) : GeneralPrimePowerOrbit (hxPolar F) S := by
  intro D c 𝔱 M T o m R exists_model_with_given_periods traceOrthogonalCenter
  have := inducedMap.selectCoordinateBlock exists_model_with_given_periods.1.1
  have := traceOrthogonalCenter.hasBoundedModelData.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := traceOrthogonalCenter.to_combined_input
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (hGoodReduction T).1
  have hSplit := (hEigenbasis D c 𝔱 exists_model_with_given_periods.2.1).1
  obtain ⟨x₀, hx0Mem, hx₀⟩ := (hModelChart _ _ _ _ o m _ traceOrthogonalCenter).1 c hSplit exists_model_with_given_periods.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c hSplit.1).1.trans hx0Mem.symm)
  refine splitData_mono_imp_gt (reduction_of_canonical_inputs D c 𝔱 M T o m R exists_model_with_given_periods traceOrthogonalCenter) fun r _ hr monoElt hLr => ?_
  have := inducedMap.selectCoordinateBlock (show ScaleAtLeast65536 r from show 65536 ≤ r by omega)
  choose W _ hGeneratorsAlg hCover33 hGraphInput using fun q : AdaptedSubspace c 𝔱 × LayeredIndex m => hLr q.1.1 q.1.2 x₀ hx0Mem hx₀.up q.2
  refine splitData_mono_imp (splitData_and (splitData_and (splitData_forall hGraphInput) (valuation_bound_prime_power_actions inducedMap coprime_similitude_spec_holds al traceOrthogonalCenter.up hr)) (splitData_and (splitData_and (valData_to_split_alias (hModelChart _ _ _ _ o m _ traceOrthogonalCenter).2) (splitData_of_large_primes hx₀.point2))
    (splitData_gt (F (F r))))) fun p v hp ⟨⟨h1, hTLe⟩, ⟨⟨hG3, _⟩, h5⟩, hDepthExpLower⟩ Δ x hΔ hxc hValuationAux => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (hx0Mem.trans hxc.symm)
  have hValOne : v.V.valuation s.1 = 1 := valuation_scalar_eq_one_of_reductions m v.V x₀ s h5 (hs ▸ hValuationAux)
  rw [hs]
  refine lower_smul m v.V Δ x₀ s hValOne ?_
  obtain ⟨I, τ, hTauSpec⟩ := (hInjective27 T m v.V p hG3 x₀).1 h5
  apply hLocalTransfer2 T m v.V p hG3 Δ x₀ I τ (hTLe Δ fun η k => ((hΔ η).1 k).1) hTauSpec
  intro j f hfB hDeg hfI hEtaCond b
  obtain ⟨c', hc', hcSpec⟩ := hTauSpec.2.1
  have hEvNe : T.ev x₀ (logHeight2 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hcSpec; exact zero_ne_one hcSpec
  have hEvSecNe : T.ev (o.sec c) (logHeight2 m c' I) ≠ 0 :=
    ev_ne_zero_of_smul_ne_zero (homogeneous_logHeight hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact hEvNe)
  have hInst := hGrowthEstimate3 D (S.C D) M T o m hM h3 hIs c 𝔱 exists_model_with_given_periods.2.1 c' hc' I hEvSecNe
  have hSpanTop : Submodule.span ℂ (⋃ u : AdaptedSubspace c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← hInst, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : AdaptedSubspace c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (hCover33 (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := right_independent_of_basis_change hSpanTop
  refine coord_valuation_lt_one_of_combination v.V _ (E b) g (fun i => large_primes_mem_valuation (inducedMap.bounded_inverse_entries (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => hGeneratorsAlg (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp hDepthExpLower _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨hDelta, Δ', -, hDeltaAux⟩ := (hLevelData2 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have hVanish : VanishesAtPoint v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have hEtaMem : η ∈ Δ := (hΔ η).2 ((hDeltaAux η).1 hη).1
    have := hEtaCond η hEtaMem t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨gFun, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j hDeltaAux f hfB f hfB hDeg hDeg
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) hVanish
  have hGEq : gFun = f := by simpa using hg0
  subst hGEq
  exact hW τ hTauSpec (g i) hu


end PureShimuraBounds2.M.ModelEvaluationBounds
