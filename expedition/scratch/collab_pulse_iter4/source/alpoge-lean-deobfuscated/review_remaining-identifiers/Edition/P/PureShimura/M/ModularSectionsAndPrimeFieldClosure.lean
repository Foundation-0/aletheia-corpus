/- Reading edition
Shows that coordinate functions along sections are holomorphic at the identity. For almost
all primes, subgroups acting by prime-power isogenies satisfy the prime-field closure
property, and these facts are assembled into a reduction statement.
-/

import P.PureShimura.V.ValuativeReductionToolkit
import P.PureShimura.H.HolomorphicCurvesThroughSubdomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.Reduction25
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open normProduct (Place2 IsBoundedIsogeny Eqv isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart LocalAlgebraicChart Control UniformResiduesBelowDepth ResidueProductClosure commonUnitTranslate)
open Filter Topology
variable {D : Datum2} {C : D.ThetaFamilyData} {T T' : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {m' : T'.termModel} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem pr_smul4 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem expTower (hDim10 : ExistsJointDomainModels) (C : D.ThetaFamilyData) (M0 : 0 < M) (hCubeMul : 3 ∣ M) : ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := hDim10 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, hCubeMul⟩
  ⟨T, o, h 0⟩
theorem grading_degree_le_of_relation (lv : F.CanonicalHeights2) (is : Is o 1 C M m) (g : IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.level2 M, o.mat a = queryKey γ.1 := fun a h => by simpa using (is.level2 a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem primeFieldClosure_eventually_of_isogeny (coprime_similitude_spec_holds : CoprimeSimilitudeZpowersSpec) {S} (al : normProduct.GoodReductionAndHeckeBounds S) (M0 : 0 < M) (hCubeMul : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    FunctionalTranscendence fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, IsBoundedIsogeny D D (r ^ j) (o.mat η)) → PrimeFieldClosure2 m v.V Δ := by
  obtain ⟨N, hNPos, h⟩ := al D D
  refine splitData_mono_imp (splitData_and (splitData_and (valData_to_split_alias (coprime_similitude_spec_holds _ _ _ _ o m M0 hCubeMul is)) (splitData_pow_valid_act D.n hr.pos)) (splitData_not_dvd hNPos)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem holomorphic_coordinate_section (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.IsHolomorphicAtIdentity fun y => T.ev (o.sec y) (m.z i) := ((o.coordForm M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.hOneLeZ2 i, fun a γ h e => m.z_mem_invariants i a ((is.level2 a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : RationalPeriodMap T T')
theorem base_proof (ry : m'.CoordinatesIn AlgNumbers y) (hxBounded : m.CoordinatesIn AlgNumbers x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.CoordinatesIn AlgNumbers (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.cast_val_of_dvd y
  obtain ⟨i, i0⟩ := exists_ev_ne_zero m x
  have w := L.ev.2 a 1 _ (m.hOneLeZ2 i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [ev_smul_coord, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have exists_injective_family_of_distinct_fibers := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) exists_injective_family_of_distinct_fibers
  have s1 : s ∈ AlgNumbers := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (hxBounded i) (embed2 ry _))).of_pow exists_injective_family_of_distinct_fibers)
  lift s to ℂˣ using (ne_zero_pow exists_injective_family_of_distinct_fibers.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => ev_smul_coord s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (ev_smul_coord u _ i ▸ i0)) ?_, rfl⟩
  rw [← ev_smul_coord, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem dyadicScale (u0 : UniformConstantsImplication) (G : TaggedIndex m' V p) {I₁ τ} (c : IsGoodPoint4 m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : LayeredIndex m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.extendedDegree j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.extendedDegree j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [posDef_succ_smul_sub_of_form_le u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.hOneLeZ2 i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [ev_lam_eq L e, hx, ev_smul_coord]
  have d : ∀ j f, T'.extendedDegree j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := exists_ev_ne_zero m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, ev_smul_coord]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem reduction_of_canonical_inputs (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (lv : F.CanonicalHeights2) (tm : isBoundedMeasurable2.KummerInertiaRootGeneration) (etale_integrality_holds : integral_expansion_and_rigid_ring_maps) : SubspaceVanishingAssembly := by
  intro hDim10 hSecondLemma hBoundedLift _ u0 sub inj hFiniteFiber cp jet_algebraic_and_equivariant_holds hPrelimLemma hAuxLemma hIterContraction exists_dual_derivations9 hThreeLemma hSupportLemma progression hCubeRestrict boundedSubspace ext period_map_of_bounded_extension coprime_similitude_spec_holds S al D c 𝔱 M T o m exists_model_with_given_periods M0 hCubeMul is
  have := (progression D c 𝔱 exists_model_with_given_periods).2.1.to_subtype
  refine splitData_mono_imp (splitData_forall (R := fun (U : {U | isAdaptedTripleBlock c 𝔱 U}) r _ => SubspaceVanishingFactorSpec (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, hD1Spec, φ, z, l⟩ := boundedSubspace D c 𝔱 U exists_model_with_given_periods rk
  obtain ⟨T₁, o₁, m₁, hT1Spec⟩ := expTower hDim10 (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := hFiniteFiber _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, hLSpec⟩ := period_map_of_bounded_extension _ _ _ _ o m M0 hCubeMul is _ _ _ _ o₁ m₁ three_pos dvd_rfl hT1Spec _ z l.ignoreExtra.1
  refine splitData_mono_imp (splitData_and (hThreeLemma _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl hT1Spec) (splitData_not_dvd three_pos)) fun r _ hr ⟨den, hDen⟩ x hNumerator hxBounded I => ?_
  have c1 : c = realMatrix (φ.map Int.cast) *ᵥ D₁.y₀ + z := realCast_intMatrix (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, hProjEq, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.CoordinatesIn AlgNumbers y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (hSupportLemma _ _ _ _ o₁ m₁ three_pos dvd_rfl hT1Spec).1 _ (progression _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := base_proof L (m' := m') (y := y) (fun i => by rw [e.hFinMod.1, (e.act y).2.2]; exact r1 _) hxBounded fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, pr_smul4, p1, hNumerator, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, pr_smul4, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := exists_common_prime_valuation (hSecondLemma T' m' can) ((hBoundedLift T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (jet_algebraic_and_equivariant_holds _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c exists_model_with_given_periods.1.1).1.trans hNumerator.symm)
    obtain ⟨hWidthBound, hGeodesic⟩ := dyadicScale L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, w0, k, rfl⟩)
    · exact hWidthBound
    obtain ⟨w₁, exists_injective_family_of_distinct_fibers, b1, b2⟩ := exists_lift_to_subdomain ch idealUnit hbMem l a w0 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans hProjEq.symm)
    refine hGeodesic (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, exists_injective_family_of_distinct_fibers, h']))
      (congrArg _ w0) (fun j f d => ?_) (fun i => differentiableAt_comp_of_holomorphic2 (holomorphic_coordinate_section M0 is i) a.2.1 (differentiableAt_coord_basepoint a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (b2 _ (hLSpec j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, pr_smul4, e.x.apply_symm_apply, (o₁.sc _ (b1 s u).1).1, (o.sc _ (a.2.1 s u)).1, realCast_intMatrix, (b1 s u).2])
  obtain ⟨A, hAMem, hASpec⟩ := m'.level_bound fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, hUSpec⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (hCubeRestrict _ _ _ _ o₁ m₁ three_pos dvd_rfl hT1Spec).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => hDen t.dvd) M0
  refine splitData_mono_imp (splitData_and (splitData_and (splitData_and (valData_to_split_alias (hSupportLemma _ _ _ _ o m M0 hCubeMul is).2) (splitData_and (splitData_of_large_primes (hSecondLemma T₁ m₁ o₁.can.1)) (splitData_of_large_primes (hSecondLemma T' m' can))))
    (splitData_and (splitData_of_large_primes (hIterContraction T T' m m' L).1) (splitData_and (splitData_of_large_primes (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl hT1Spec)) (splitData_of_large_primes ((hBoundedLift T m m).2 x hxBounded)))))
    (splitData_and (splitData_and (splitData_of_large_primes ((hBoundedLift T' m' m').2 y ry)) (splitData_and (splitData_valuation_eq_one (embed2 ry (logHeight2 m' u I₁)) fun t => by simp [t] at hUSpec)
      (splitData_not_dvd (Nat.pos_of_ne_zero (m'.op.2 A hAMem.op))))) (splitData_and (primeFieldClosure_eventually_of_isogeny coprime_similitude_spec_holds al M0 hCubeMul is hr) (splitData_and (primeFieldClosure_eventually_of_isogeny coprime_similitude_spec_holds al three_pos dvd_rfl hT1Spec hr) den))))
    fun p v hp ⟨⟨⟨⟨G, hGMem, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, hCpSpec⟩, ⟨hDiffFirst, hMonodromyZero, n⟩, K, K₁, den⟩ => ?_
  have hValInt : ∀ a i y I τ, IsGoodPoint4 m' v.V y I τ → rescaleRange v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (etale_integrality_holds T' m' _ p G' A hAMem.op hAMem.le (tm T' m' _ p G' A ⟨hAMem.op, hAMem.le, hAMem.norm2⟩ n)).1 y I τ c _
      (m'.mem_integral_iff.2 ⟨hASpec (a, i), (m'.mem_integral_iff.1 (b a _ (m.A_top_le_B bot_le (m.z_mem2 _ i)))).2⟩)
  obtain ⟨f1, f2, hFSpec⟩ := exists_dual_derivations9 _ _ m₁ m' e _ p G₁ G'
  have ignoreExtra : ∀ y' ∈ D.subspaceSlice U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.CoordinateFamily v.V y ∧ t.1 = L.s a y ∧ m.CoordinateFamily v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := hCompact2 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [pr_smul4, lp, (e.act _).1, pr_smul4, e.x.apply_symm_apply, (o₁.sc _ k').1, realCast_intMatrix]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f b1 f' b2 d d' h hDiff => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := ignoreExtra y' k
    exact (hGMem _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : IsGoodPoint4 m' v.V y I₁ τ₁ := ⟨hDiffFirst, ⟨u, u1, hMonodromyZero⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.extendedDegree j f → (∀ y I τ, IsGoodPoint4 m v.V y I τ → rescaleRange v.V (τ f)) → (∀ a, SmallAtGaussianPlaces m' v.V (L.lam a f)) →
      (∀ y, m.CoordinateFamily v.V y → o.pr y ∈ D.subspaceSlice U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, IsGoodPoint4 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f b1 d h hValLt =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := ignoreExtra _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuation_ev_smul_of_homogeneous d (valuation_eq_one_of_wittFamily_smul h3 P), ← ev_lam_eq L h2]
      exact (hAuxLemma T' m' _ p G').1 _ (b a f b1) (hValLt a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := hPrelimLemma T' m' _ p G' y I₁ τ₁ c₁
      rw [← (hIterContraction T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (coeffsIn_lam_of_coeffsIn L sub inj G q hValInt d h a c₁)).2.1 (hValLt a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (empty2 L sub inj G b q hValInt hAuxLemma G' (Δ' := fiberTranslationCentralizer o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) hCpSpec
    ((hFSpec Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => grading_degree_le_of_relation lv hT1Spec g₁ ((e.hFinMod.2.1 a).1 k)) hDiffFirst ((hFSpec Δ₁).2 y (den Δ₁ _ g₁ hProjEq ((f1 y).1 hDiffFirst)))
    (f2 cp) ry (stepIndex (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    b1 b2 d d' h hDiff).elim (fun n => ⟨f, .inl rfl, fn j f b1 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' b2 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, pr_smul4, (e.act _).2.1, o.eqv, o₁.eqv, hNumerator, hProjEq, c1]
    show realMatrix _ *ᵥ _ = _ *ᵥ realMatrix (μ η') *ᵥ _ + _
    rw [mulVec_add, realMatrix_mulVec_fixed l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← PureShimura2.L.ratMatrixToReal_mul, ← PureShimura2.L.ratMatrixToReal_mul, w]

end PureShimura2.Lattice3.Reduction25
