/- Reading edition
Shows that the boundedness of a datum is monotone in its bound, and combines generation,
Lie and auxiliary inputs to prove iterated growth conclusions and the main statement.
-/

import P.SpecialSubvarieties.P.ProductDataAndComplexProjectionBounds
import P.Shimura.G.GaloisCompatibilityOfThetaCoordinates
import P.Shimura.A.ArithmeticSaturationOfAdmissibleLoci
import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem MixedShimura2.ParabolicLieAlgebraBounds.lie_algebra_size_at_most_of_tower_le (l : MixedShimura2.auxiliaryForms) {g r R : ℕ} (hB : GrowthBounds.ScaleAtLeast65536 R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : Siegel2.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ MixedShimura2.IsParabolicInfinitesimal A)
    {N : ℕ} (n : GrowthBounds.E 9 R ≤ N) : MixedShimura2.SizeAtMost2 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := inter_parabolic_bounded l.hML2 _ (dimension_bounds_of_tower hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact size_at_most_of_integral_span (generator_bound_mono this (le_trans (GrowthBounds.up (GrowthBounds.le_E_succ_of_Le hB (pf.val GrowthBounds.Le.discriminant_estimates_le_bound).mono)) n))
namespace ShimuraComponentBounds.BoundedDatumAssembly
open PureShimura2 MixedShimura3 MixedShimura3.ThetaConjugacy MixedShimura3.MixedDatum Matrix
open Siegel2 (NonzeroScalarProportional)
open PureShimuraBounds2 (ScaleAtLeast65536 MonotoneWithAckermannLowerBound coeffBound2 isBoundedDatum hxPolar)
variable {F : ℕ → ℕ} {S : Scheme2}
theorem isBoundedDatum_mono4 {D : Datum2} {R R' : ℕ} (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => PureShimuraBounds2.AlgebraicHeight.alg_bound_mono (h.2.2 j) l⟩
theorem orthogonal_arithmeticAction (x : LieAndAnalyticInputs) {D : Datum2} (C : D.ThetaFamilyData) {M : ℕ} (m0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.level2 M) :
    NonzeroScalarProportional (C.θ M y) (C.θ M (act2 γ y)) :=
  ((C.base M m0 base_ad_cube_mul_vec).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem iterated_conclusion_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (hRelation3 : MixedShimura2.growthFunctionExists 8) (fa : ∀ g M, ZilberPink3.logT 8 g M → ∀ i : LayeredIndex g M, Nonempty (QuasiperiodicLift S i)) (inducedMap : MonotoneWithAckermannLowerBound F)
    (nm : PureShimuraBounds2.ExplicitInequalities2 F S) (pd : boundedProductDatum F) (ht : WeaklySpecialComplexity F S) : BoundedLocalDataPrimes F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨hAffineType, hDBound, hWidthBound, hComm, hRhoSpec⟩
  obtain ⟨b, hg, hr, hM⟩ := ZilberPink3.layeredSizeAtMost.hundred_le_lam lv hAffineType.1
  have m0 := lv.1
  have base_ad_cube_mul_vec := three_dvd_admissible_level lv
  have l1 := (lt_growth_self inducedMap R).le
  have hNormLe := (lt_growth_self inducedMap (F R)).le
  obtain ⟨_, _, go⟩ := hRelation3 g M lv
  have hCompBound := a.b.hMLeB2 g r M _ _ go
  obtain ⟨E', e', h', hChartData⟩ := pd _ _ R hWidthBound hComm
  obtain ⟨U, u1, hLeMul, hDiffZero⟩ := exists_separating_subspace B.levelPowerOperator_prod h'
  obtain ⟨α, a1, a2, a3⟩ := exists_bounded_second_projection B.levelPowerOperator_prod
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.hCoefficientNorm g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.hSymmetricInput g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').flipFirstBlock (p.1, B.flipFirstBlock p) ∈ project2 U := fun p => (hDiffZero _ _ _).2 rfl
  have hFlipMem : ∀ p ∈ B.X r, (B.up h').flipFirstBlock (p.1, B.flipFirstBlock p) ∈ E'.X := fun p u => paired_point_mem_domain (B := B.up h') (p := (p.1, B.flipFirstBlock p)) ⟨u.1, paired_point_mem_domain u⟩
  have W : ∀ z, z ∈ pairedLocus (B := B.up h') (𝔭, U) (o.1, B.flipFirstBlock o) ↔ ∃ p ∈ B.X r, z = (p.1, B.flipFirstBlock p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨hAdjointPair, hKAddTwo, hLower⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := LinearGroup.SubmoduleModel.exists_paired_vector (e := B.e) z
      obtain rfl : B.π (MixedShimura2.tau2 T) = c := (hDiffZero _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 hLower)
      exact ⟨(T, d), ⟨hAdjointPair.1, ((B.levelPowerOperator_prod.2.1 _ _).1 ((h'.2.1 _ _).1 hKAddTwo).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, hFlipMem p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨hAffineType.1.1.trans l1, hAffineType.1.2.trans l1⟩, hAffineType.2.1.trans l1, fun i => (hAffineType.2.2.1 i).trans l1,
    MixedShimura2.ParabolicLieAlgebraBounds.generator_bound_mono hAffineType.2.2.2 l1⟩, isBoundedDatum_mono4 hComm l1, isBoundedDatum_mono4 hWidthBound l1, hChartData, fun i j k => PureShimuraBounds2.AlgebraicHeight.alg_bound_mono (hRhoSpec i j k) l1⟩ (𝔭, U) (o.1, B.flipFirstBlock o)
    ⟨(hp' _ m.1).1, hFlipMem o m, u1, i0 o⟩ ⟨MixedShimura2.ParabolicLieAlgebraBounds.lie_algebra_size_at_most_of_tower_le a.l b hg hr hp (iterate_bound_step inducedMap (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), hLeMul⟩
  have hLogT : PureShimuraBounds2.logT M R := ⟨m0, base_ad_cube_mul_vec, hM⟩
  have v3 : PureShimuraBounds2.logT 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, PureShimuraBounds2.hasBoundedCoords ℝ R (0 : Vec2 n ℝ) := fun _ _ => PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (le_trans (by decide) b)
  have G := nm.inducedMap _ _ α 0 M M R hComm hDBound hLogT hLogT (a2 R b) (z0 _) a1
  have G' := nm.inducedMap _ _ 1 0 M 3 R hComm hComm hLogT v3 (fun i j => by rw [one_apply]; exact indicator_rat_height_bound b _) (z0 _)
    (equivariant_of_intertwining (fun x => by simp) fun y u => (realMatrix_one_mulVec y).symm ▸ u)
  have c : ∀ {D N}, isBoundedDatum D R → PureShimuraBounds2.logT N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans hNormLe)
  have K := complex_bound_monomial_product_image inducedMap (b.trans (l1.trans hNormLe)) ((ZilberPink3.R.card_paired_coord_index_le b hg hr hM).trans ((iterate_bound_step inducedMap (m := 0) b le_rfl).trans hNormLe))
    ((Fintype.card_fin _).trans_le (hAffineType.2.1.trans (l1.trans hNormLe))) (c hDBound hLogT) (c hComm v3) (c hComm hLogT) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((hAffineType.2.2.1 i).trans (l1.trans hNormLe))) H (PureShimuraBounds2.K.P.predicate_bound_mono G hNormLe) (PureShimuraBounds2.K.P.predicate_bound_mono G' hNormLe)
  refine (congrArg (coeffBound2 _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, hSecondIterate, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (hCompBound.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 base_ad_cube_mul_vec).1
    obtain ⟨p1, p2⟩ := proportional_factors_of_product (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (paired_point_mem_domain n))
      (projectively_equivalent_symm (projectively_equivalent_trans (proportional_product (((hCompBound.mem γ).1 g1).2 _ n.1) (orthogonal_arithmeticAction x (S.C B.E) m0 base_ad_cube_mul_vec (paired_point_mem_domain n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (paired_point_mem_domain n) _ m1).1 (projectively_equivalent_symm (projectively_equivalent_trans ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (paired_point_mem_domain n) _ hSecondIterate).1 (projectively_equivalent_symm (projectively_equivalent_trans ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, hFactorEq⟩ := ((y.lp _ _ _ _ B.levelPowerOperator_prod).1 M δ₁ base_ad_cube_mul_vec).1 d1
    obtain ⟨N, hN⟩ := exists_common_monomial_degree 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (realMatrix α *ᵥ act2 δ₁ (LinearGroup.prob B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (realMatrix 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [LinearGroup.SubmoduleModel.arithmeticAction_baseChangePointMap hFactorEq, a3] at e1
    rw [realMatrix_one_mulVec] at e2
    refine ⟨p, n, ?_, projectively_equivalent_trans (orthogonal_arithmeticAction x _ three_pos dvd_rfl (paired_point_mem_domain n) (LinearGroup.roundedWeight_le_scaled base_ad_cube_mul_vec d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = commutatorPreimage_eq (MixedShimura2.monomialMap 𝒟.α u) w from funext e]
    exact proportional_product (proportional_homogeneous_monomials hN (projectively_equivalent_symm p1)) (projectively_equivalent_trans (orthogonal_arithmeticAction x _ m0 base_ad_cube_mul_vec n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨MixedShimura2.co M p.1, (S.C B.E).θ M (B.flipFirstBlock p), s • (S.C B.D).θ M p.2, ⟨_, ThetaConjugacy.mem_orbit_hull ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, paired_point_mem_domain n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, paired_point_mem_domain n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (realMatrix_one_mulVec _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem branch_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (l1 : SpecialSubvarietyAxioms) (hRelation3 : MixedShimura2.growthFunctionExists 8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension 8)
    (fa : ∀ S, uniformKernelLevelBound S → ∀ g M, ZilberPink3.logT 8 g M → ∀ i : LayeredIndex g M, Nonempty (QuasiperiodicLift S i)) :
    ZilberPinkAssembly (fun F S => boundedProductDatum F ∧ WeaklySpecialComplexity F S) fun F S => BoundedLocalDataPrimes F S ∧ embeddingFactorizationBound F S := fun F S p h => by
  have inducedMap := p.inducedMap.toMonotoneWithAckermannLowerBound
  have L := iterated_conclusion_of_inputs a x y hRelation3 (fa S p.exists_scheme_bound_of_orthogonality) inducedMap p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => PureShimuraBounds2.K.P.predicate_bound_mono (L g M lv i f R k) (iterate_mono_count inducedMap (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : ZilberPink3.logT 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.exists_scheme_bound_of_orthogonality g M lv i
  obtain ⟨f, hf⟩ := exists_data_with_bounded_zeta inducedMap p.nm a y y.conj l1 PureShimuraBounds2.K.everyAtom.kerFixedField hRelation3 al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := ZilberPink3.layeredSizeAtMost.hundred_le_lam lv k.1.1
  have l := (lt_growth_self inducedMap R).le
  have c : Fintype.card f.toFamily2.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (PureShimuraBounds2.Setup6.segmentProfile (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, three_dvd_admissible_level lv, hM⟩).r) ((ackIterate_mono (by decide) _).trans (inducedMap.le _)))
  have u := iterate_mono_count inducedMap (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, flagWeightsSatisfy_mono (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), PureShimuraBounds2.K.P.predicate_bound_mono ?_ (iterate_mono_count inducedMap (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (coeffBound2 _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (complex_bound_exists_right inducedMap (b.trans (iterate_mono_count inducedMap (m := 0) (by norm_num) R)) (c.trans (iterate_mono_count inducedMap (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (iterate_mono_count inducedMap (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem main_of_inputs_and_product_bound (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (l1 : SpecialSubvarietyAxioms) (hRelation3 : MixedShimura2.growthFunctionExists 8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension 8)
    (fa : ∀ S, uniformKernelLevelBound S → ∀ g M, ZilberPink3.logT 8 g M → ∀ i : LayeredIndex g M, Nonempty (QuasiperiodicLift S i)) (pd : ∀ F, MonotoneWithAckermannLowerBound F → boundedProductDatum F) : BranchAssembly :=
  fun F S p h => branch_of_inputs a x y l1 hRelation3 al fa F S p ⟨pd F p.inducedMap.toMonotoneWithAckermannLowerBound, h⟩
end ShimuraComponentBounds.BoundedDatumAssembly
