/- Reading edition
Shows that sums of Lie subspaces remain subalgebras under a centralizer condition and that
Galois automorphisms transport level-three theta values. It also locates conjugate points
within arithmetic orbits of weakly special loci.
-/

import P.Shimura.H.HeightBoundsAndSpecialLociStatements
import P.PureShimura.P.PolynomialBoundArithmeticForDescent
import P.PureShimura.P.PartnerSubalgebraMembership

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.MatrixPresentation
open Matrix Module PureShimura2 PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup
open MixedShimura2.Special2 (coordinateRatio)

variable {D : Datum2} {x y x' y' : Vec2 D.n ℝ} {U b : RationalSubspace D.n}

theorem sup_sub_of_le_center (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.lieCenter b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [ad_add, add_mulVec, mulVec_add, mulVec_add, mem_centralizer_iff2.1 (c hz') a ha, ad_mul_vec_antisymm z a', mem_centralizer_iff2.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem shift_derivation_le_lie_center (overflow_le_bucket_capacity : F.SpecialLieStructure) {t : Vec2 D.n ℤ} (nb : D.TorsionMatrixCompatibility b x) (p : RationalSlTwoFrame D b t x) (hU : U ≤ D.partner x) : D.shiftDerivation U ≤ D.lieCenter b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, hAuxSpec, am, -⟩ := overflow_le_bucket_capacity D b x nb
  have nm := (overflow_le_bucket_capacity D _ x (compatible_of_admissible am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := p.2 _ p.1 (ad_mulVec_self _)
    have h2 := mem_realSpan_centralizer_iff.1 hz _ (cast_mem_realSpan p.1)
    rwa [ad_mul_vec_antisymm, ad_sub, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.partner x ≤ (b ⊓ D.lieCenter (D.partner x)) ⊔ D.lieCenter b := sInf_le ⟨sup_sub_of_le_center (compatible_inf nb nm).2.1 hAuxSpec.2.1 fun z hz =>
      mem_centralizer_iff2.2 fun a ha => mem_centralizer_iff2.1 hz a ha.1, by
    rw [realSpan_sup]
    refine Submodule.mem_sup.2 ⟨a, mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 ha φ, (CoordinateAgreement.mem_partner_subalgebra_iff nb.1).2 (p.2 _ (mem_real_span_iff_rho_add_central.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← functional_comp_ad_mulVec, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, mem_centralizer_iff2.1 ha'.2 m (hU hm), zero_add, ← e, ad_add, add_mulVec, mem_centralizer_iff2.1 hz' a ha.1, zero_add]
  exact hAuxSpec.2.1 z hz z' hz'

theorem isMinimalLie_sup_of_rationalSlTwoFrame (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (exists_iterated_contraction : BoundedSymplecticDiagonalization) {t : Vec2 D.n ℤ} {N N' : ℕ} (tb : D.IsMinimalLie b y) (lb : b ≤ D.partner y)
    (w : x ∈ D.subspaceSlice b y) (p : RationalSlTwoFrame D b t x) (hFlatX3 : D.IsMinimalLie U x) (hULePartner : U ≤ D.partner x) (ne : U ≠ ⊥) (hOrbitB : D.PrimePowerOrbitLocalSpec b N) (hOrbitU : D.PrimePowerOrbitLocalSpec U N') :
    D.IsMinimalLie (b ⊔ U) y ∧ b ⊔ U ≤ D.partner y ∧ b < b ⊔ U ∧ D.PrimePowerOrbitLocalSpec (b ⊔ U) (N * N') := by
  obtain ⟨hFlatB, hYSpec, -⟩ := (minLie D b y).2 tb
  replace hFlatB := hFlatB x w
  have c : U ≤ D.lieCenter b := ((minLie D U x).2 hFlatX3).2.1.ge.trans (shift_derivation_le_lie_center overflow_le_bucket_capacity hFlatB.1 p hULePartner)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((exists_iterated_contraction D).2 x w.1).2.2 b hYSpec _ (cast_mem_realSpan ha) _ (cast_mem_realSpan (c hz))
    rw [bounded_generated_field_properties, PrimeFiltrationFamily.killing_pairing_rat_cast_real] at this
    exact_mod_cast this
  have hSupAtX : D.IsMinimalLie (b ⊔ U) x := ⟨⟨w.1, sup_sub_of_le_center hFlatB.1.2.1 hFlatX3.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [ratCast_add, mulVec_add, realSpan_sup]
      exact Submodule.add_mem_sup (hFlatB.1.2.2 a ha) (hFlatX3.1.2.2 z hz)⟩, fun V s h => sup_le
    (hFlatB.2 V s ((inf_le_inf_right _ (realSpan_le_realSpan_iff.2 le_sup_left)).trans h))
    (hFlatX3.2 V s ((inf_le_inf_right _ (realSpan_le_realSpan_iff.2 le_sup_right)).trans h))⟩
  refine ⟨((minLie D _ x).2 hSupAtX).1 y ⟨tb.1.1, realSpan_le_realSpan_iff.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (hULePartner.trans (sInf_le ⟨(admissible_minimal_subspace tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos hOrbitB.1 hOrbitU.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (realSpan_le_realSpan_iff.2 lb w.2) (admissible_minimal_subspace tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => PrimeFiltrationFamily.trace_form_nondegenerate hFlatX3.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, hFirstPointSpec⟩ := hOrbitB.2 a
    obtain ⟨p2, hSecondPointMem, hSecondPointSpec⟩ := hOrbitU.2 a
    have e : matrixCentralizer ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • matrixCentralizer p1 + (N : ℚ) • matrixCentralizer p2 := by ext i; simp [matrixCentralizer]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ hSecondPointMem), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := hFirstPointSpec r hr
    have a2 := hSecondPointSpec z hz
    have a3 := o _ m1 z hz
    have hMulLeftLe := (killing_symm _ _).trans (o r hr _ hSecondPointMem)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * hMulLeftLe

theorem fix_advice (re : AdaptedPolynomialBasis) (hExtend7 : QuadraticProjectionBound) (m0 : FrobeniusNorm) (pt : DominatingRationalVectorExists) (t1 : HeightSizeComparisons) (t2 : hMulLe17) (hEstimate13 : hBetaLe5) (C : D.ThetaFamilyData) :
    ∃ (κ : ℕ) (R : Set (Vec2 D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.level2 3, act2 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.IsMinimalLie U y → D.PrimePowerOrbitLocalSpec U X →
      ∃ x ∈ D.subspaceSlice U y, ∃ t, RationalSlTwoFrame D U t x ∧ ∃ Q : Finset (Vec2 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.GaloisCompatibleData σ y y u → ∃ x' ∈ Q, ∃ v, C.GaloisCompatibleData σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E hExtend7 using fun P => hExtend7 D P c c0
  choose κ hEstimate13 using fun P P' => hEstimate13 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := CoordinateAgreement.exists_quadratic_killing_bound D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.IntegralChangeOfBasis P c y}, re, fun y ⟨P, hP, hr⟩ U X hFlatY de => ?_⟩
  obtain ⟨v, hVSpec, hVRelation⟩ := hExtend7 P U y X hr hFlatY.1 de
  obtain ⟨y₁, w, fix_advice⟩ := t1 D t U y X v pt hFlatY.1 ⟨de.1, hVRelation⟩
  choose Q countable4 hQ using fun P' => hEstimate13 P P' y U X (B * (A * X ^ 2) ^ 2) hr hFlatY de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (hVSpec p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, fix_advice, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (countable4 P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (CoordinateAgreement.le_pow_of_le_pow le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, hMulLeftLe⟩ := t2 D _ σ y u U _ y₁ mk hFlatY w fix_advice
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (hMulLeftLe ▸ tr) r'⟩, _, ((m0 D (correspondenceOfDatum C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem level_power_operator_arithmetic_action_left (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) {γ : IntGL D.n} (hγ : γ ∈ D.level2 3) {X : ℝ} : levelPowerOperator D X y y' → levelPowerOperator D X (act2 γ y) y' := by
  rintro ⟨U, N, hFlatY, le, de, hN, δ, hδ, w, hw, rfl⟩
  have hGammaMem := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := map_arithmeticAction2 D D _ U y ((lv D 3).2 γ hGammaMem) hFlatY.1
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at im cm t
  exact ⟨_, N, t hFlatY, (Submodule.map_mono le).trans cm.ge, PrimeFiltrationFamily.projection_level_map_aut hGammaMem de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right]⟩

variable {C : D.ThetaFamilyData} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
theorem galois_theta_value_transport (h : σ (C.ζ 3) = C.ζ 3) (m : C.GaloisCompatibleData σ x x' u) : coordinateRatio (C.θ 3 x') = fun i => σ (coordinateRatio (C.θ 3 x) i) :=
  funext fun _ => (CoordinateAgreement.ratio_eq_of_proportional2 ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem theta_eq_iff_mem_congruence_orbit (hx : x ∈ D.X) (hy : y ∈ D.X) : coordinateRatio (C.θ 3 y) = coordinateRatio (C.θ 3 x) ↔ y ∈ orbitSet (D.level2 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => CoordinateAgreement.ratio_eq_of_proportional2 ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have hThetaNeZero : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero hThetaNeZero hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ hThetaNeZero]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem exists_galois_lift_of_theta_eq (m0 : FrobeniusNorm) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : coordinateRatio (C.θ 3 y) = fun i => σ (coordinateRatio (C.θ 3 x) i)) :
    ∃ u, C.GaloisCompatibleData σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (theta_eq_iff_mem_congruence_orbit (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (galois_theta_value_transport h m).symm)
  exact ⟨_, ((m0 D (correspondenceOfDatum C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem restrictedStabilizer (powAct : GaloisTransportOfLieDomains) (m0 : FrobeniusNorm) (hK : K) (commutatorPreimage_eq : SelfCorrespondencePreservesLeafSpace) {S : Scheme2} (hFlatB : D.IsMinimalLie b x) (hy : y ∈ D.subspaceSlice b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).GaloisCompatibleData σ x x u) (hy' : y' ∈ D.X)
    (e : coordinateRatio ((S.C D).θ 3 y') = fun i => σ (coordinateRatio ((S.C D).θ 3 y) i)) : y' ∈ orbitSet (D.level2 3) (D.subspaceSlice b x) := by
  obtain ⟨V, -, hVCondition, fr, -, H⟩ := (powAct S D σ x x u m).2.2 b hFlatB
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (commutatorPreimage_eq D _ σ x u b m hFlatB)).2.1 b V hVCondition).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, hVSpec2, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (theta_eq_iff_mem_congruence_orbit hz.1 hy').1 (e.trans (galois_theta_value_transport h hVSpec2).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, realSpan_le_realSpan_iff.2 le hz.2⟩, rfl⟩
end MixedShimura3.MatrixPresentation
