/- Reading edition
Bounds the algebraic complexity of level constants and uses their invariance under field
automorphisms to transfer conjugacy from product coordinates to the flipped point.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.T.ThetaConjugacyForProductSchemes
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura3.ThetaConjugacy
open PureShimura2 PureShimura2.LinearGroup MixedDatum
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated)
open PureShimuraBounds2 (flagWeightsSatisfy MonotoneWithAckermannLowerBound)
variable {F : ℕ → ℕ} {S : Scheme2} {g M R n : ℕ}

theorem exists_conjugate_and_flip_witness (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) {c 𝒯 r} {𝔲 : MixedShimura2.Sub r} (hg : MixedShimura2.Good g M c 𝒯) (base_ad_cube_mul_vec : 3 ∣ M) (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (B : MixedDatum g)
    {σ : ℂ ≃+* ℂ} (s1 : σ (Siegel2.seq2 M) = Siegel2.seq2 M) (s2 : σ ((S.C B.D).ζ M) = (S.C B.D).ζ M) (mulVec_eq_zero_of_det_ne_zero : σ ((S.C B.E).ζ 3) = (S.C B.E).ζ 3)
    (x : B.P r) (hx : x ∈ B.X r) : (∃ x', GaloisRelated (B.X r) (MixedDatum.stateAt 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧
      ∀ x', GaloisRelated (B.X r) (MixedDatum.stateAt 𝒟.θ ((S.C B.D).θ M)) σ x x' → ∃ u, (S.C B.E).GaloisCompatibleData σ (B.flipFirstBlock x) (B.flipFirstBlock x') u := by
  have M0 := hg.grading_rep.1
  obtain ⟨hBase, -⟩ := (S.C B.D).base M M0 base_ad_cube_mul_vec
  obtain ⟨T, -, -, c1⟩ := a.b.hThetaSum g r M M0 hg.is_galois_of_algebraic_alg_closed σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 base_ad_cube_mul_vec s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := product_theta_conjugacy 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := proportional_factors_of_product (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.discriminant_ne_zero_of_adjoint h.2.1.1) (hBase.model.ne _ h.2.1.2)
    (projectively_equivalent_trans (projectively_equivalent_symm c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, hDelta, e'⟩ := (hBase.sep p c2.2.1 _ h.2.1.2).1 h2
  have hTauCoords : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 T) = fun k => MixedShimura2.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have hTauEq : MixedShimura2.tau2 w = MixedShimura2.tau2 T := by
    rw [(((a.l.hMatrixInput g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul]
  obtain ⟨v, m1, hVRelation⟩ := exists_conjugacy_trivial_mod_three a.G hg base_ad_cube_mul_vec s1 (τ := MixedShimura2.tau2 x.1) (τ' := MixedShimura2.tau2 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine projectively_equivalent_trans (y := Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 T)) ?_ ?_
    · rw [hTauCoords _ hx.1, hTauCoords _ c1.2.1]; exact proportional_comp _ c1.2.2
    · rw [← hTauEq, hTauCoords _ g2.1, hTauCoords _ h.2.1.1, e]; exact proportional_comp _ ((((a.b.hMLeB2 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨auxWitness, t1, t2⟩ := y.theta_values_galois_transform g _ _ _ B.sum_single_mul_eq
  obtain ⟨u1, hUSpec, -⟩ := t2 σ _ _ v m1 hVRelation
  obtain ⟨z', hzProp, hzSpec, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl mulVec_eq_zero_of_det_ne_zero).1 (B.flipFirstBlock x) (paired_point_mem_domain hx)
  have hDeltaCondition := ((y.m0 _ (correspondenceOfDatum (S.C B.D)) σ _ _ u m).2.2.1 δ (roundedWeight_le_scaled base_ad_cube_mul_vec hDelta)).1
  rw [← e'] at hDeltaCondition
  exact abelianProd y B.levelPowerOperator_prod (P := correspondenceOfDatum (S.C B.E)) (y.hOrderAux g _ _ _ B.sum_single_mul_eq auxWitness t1 _ _) (y.pc _ _ _ (S.C B.D)) hUSpec hDeltaCondition hzSpec
theorem three_dvd_admissible_level (h : ZilberPink3.logT n g M) : 3 ∣ M :=
  (Nat.dvd_factorial three_pos (le_trans (by omega) (GrowthBounds.le_E n (g + 65536)))).trans h.2
theorem level_root_algebraic_bound (h : 0 < M) : flagWeightsSatisfy (2 * M ^ 2) (Siegel2.seq2 M) := by
  have p : 0 < 2 * M ^ 2 := by positivity
  refine ⟨_, Polynomial.X_pow_sub_C_ne_zero p 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · refine le_trans ?_ (Int.ofNat_le.2 p)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp
  · have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, Siegel2.seq2, Siegel2.ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
variable (inducedMap : MonotoneWithAckermannLowerBound F) (nm : PureShimuraBounds2.ExplicitInequalities2 F S)
include inducedMap nm
theorem level_constants_algebraic_bound (lv : ZilberPink3.logT n g M) {i : LayeredIndex g M} (h : ShimuraComponentBounds.layeredSizeAtMost i R) :
    ∀ z ∈ ({Siegel2.seq2 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), flagWeightsSatisfy (F R) z := by
  have b := h.2.1.1
  have l := (GrowthBounds.le_E 95 M).trans h.1.1.1
  rintro _ (rfl | rfl | rfl)
  · exact ShimuraComponentBounds.flagWeightsSatisfy_mono (level_root_algebraic_bound lv.1) ((PureShimuraBounds2.Setup6.segmentProfile b (PureShimuraBounds2.Setup6.constantLift b (by decide)) (PureShimuraBounds2.Setup6.scale2 (j := 7) b (PureShimuraBounds2.Setup6.standardProductBasis l)
      (PureShimuraBounds2.Setup6.constantLift b (by decide)))).trans (inducedMap.le R))
  · exact (nm.nm _ M R h.2.1 ⟨lv.1, three_dvd_admissible_level lv, l⟩).ζ
  · exact (nm.nm _ 3 R h.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).ζ
theorem flip_conjugacy_of_fixed_constants (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (hRelation3 : MixedShimura2.growthFunctionExists 8) : ShimuraComponentBounds.GaloisConjugateCompat F S := fun g M lv i _ R h σ s x x' c => by
  obtain ⟨_, _, hg⟩ := hRelation3 g M lv
  have k := fun z u => s z (level_constants_algebraic_bound inducedMap nm lv h z u)
  exact (exists_conjugate_and_flip_witness a y hg (three_dvd_admissible_level lv) i.𝒟 i.B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) x c.1).2 x' c
theorem flip_conjugacy_enlarged_bound (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (hRelation3 : MixedShimura2.growthFunctionExists 8) : ShimuraComponentBounds.GaloisConjugateCompat (PureShimuraBounds2.hxPolar F) S := fun g M lv i f R h σ s =>
  flip_conjugacy_of_fixed_constants inducedMap nm a y hRelation3 g M lv i f R h σ fun z u => s z (ShimuraComponentBounds.flagWeightsSatisfy_mono u (ShimuraComponentBounds.iterate_mono_count (m := 1) (n := 99) inducedMap (by norm_num) R))
theorem exists_data_with_bounded_zeta (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (powAct : GaloisTransportOfLieDomains) (l1 : SpecialSubvarietyAxioms) (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (hRelation3 : MixedShimura2.growthFunctionExists n) (al : MixedCoordinateModels.SliceSubvarietyAndDimension n)
    (lv : ZilberPink3.logT n g M) {i : LayeredIndex g M} (f : QuasiperiodicLift S i) : ∃ f' : QuasiperiodicLift S i, ∀ R, ShimuraComponentBounds.layeredSizeAtMost i R → flagWeightsSatisfy (F (F R)) f'.ζ := by
  classical
  by_cases ex : ∃ R, ShimuraComponentBounds.layeredSizeAtMost i R
  swap
  · exact ⟨f, fun R h => (ex ⟨R, h⟩).elim⟩
  have h := Nat.find_spec ex
  obtain ⟨-, -, ζ, hZetaMem, hZetaBound, -, hZetaCompat, -⟩ := fl _ _ (h.2.1.1.trans (ShimuraComponentBounds.lt_growth_self inducedMap _).le) (level_constants_algebraic_bound inducedMap nm lv h)
  refine ⟨⟨f.𝒯, ζ, f.model, ⟨f.spec.1, f.spec.2, f.spec.3, fun σ s p hp => ?_, f.spec.5⟩, (hZetaBound.tower_top (A := ℚ)).isAlgebraic,
    f.orbit, f.arith⟩, fun R u => ShimuraComponentBounds.flagWeightsSatisfy_mono hZetaMem (((ShimuraComponentBounds.ackIterate_mono (by norm_num) _).trans (inducedMap.le _)).trans
      (inducedMap.mono (inducedMap.mono (Nat.find_min' ex u))))⟩
  have k : ∀ z ∈ ({Siegel2.seq2 M, (S.C i.B.D).ζ M, (S.C i.B.E).ζ 3} : Set ℂ), σ z = z := fun z u => by
    obtain ⟨q, -, -, rfl⟩ := hZetaCompat z u
    exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) s)
  obtain ⟨r, 𝔲, 𝒟, B⟩ := i
  obtain ⟨_, _, hg⟩ := hRelation3 g M lv
  have base_ad_cube_mul_vec := three_dvd_admissible_level lv
  replace al := al g M lv r 𝔲 𝒟 base_ad_cube_mul_vec B _ _ _ ((S.C B.D).base M lv.1 base_ad_cube_mul_vec).1
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, MixedDatum.IsAdmissibleExtension l p → MixedDatum.TorsionMatrixCompatibility l p := fun h => ((L2 _ _).1 h).1
  obtain ⟨T, u, m, c1⟩ := a.b.hThetaSum g r M lv.1 hg.is_galois_of_algebraic_alg_closed σ (k _ (.inl rfl)) p.1 hp.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ lv.1 base_ad_cube_mul_vec (k _ (.inr (.inl rfl)))
  obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
  have c0 := product_theta_conjugacy 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
  obtain ⟨w, n⟩ := (exists_conjugate_and_flip_witness a y hg base_ad_cube_mul_vec 𝒟 B (k _ (.inl rfl)) (k _ (.inr (.inl rfl))) (k _ (.inr (.inr rfl))) p hp).2 _ c0
  have hAtP := (L1 p hp).2.2.2
  have hAtC := (L1 _ c0.2.1).2.2.2
  rw [(a.b.reductionBound g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (powAct S B.E σ _ _ w n).1, ← hAtP] at hAtC
  exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel hAtC).trans
    (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
end MixedShimura3.ThetaConjugacy
