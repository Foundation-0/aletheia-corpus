/- Reading edition
Assembles arithmetic translation, reduction to a fundamental region, rank bounds and
explicit numeric inequalities into the final counting argument. All constants are
controlled by a tower bound in the complexity parameter R.
-/

import P.MixedShimura.C.CountingToDeformationBounds
import P.MixedShimura.B.BoundedLieExtensionsAlongSymmetricOrbits
import P.SpecialSubvarieties.E.ExtensionDegreeBoundAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SymmetricOrbitExtensions
open Matrix Complex Siegel2 Filter Topology Metric MvPolynomial MixedShimura2.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ZilberPink3 (JordanSl2Decomposition CountingToAnalyticCurve logT layeredSizeAtMost UniformThetaBoundsAndRelations LiftedCountingEstimates)
open ZilberPink3.S (ad pow_le_of_le_max dimension_constant_le_E_one)
open GrowthBounds (E ScaleAtLeast65536 Le)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

theorem epsilon_eq_first_offset_mul_ratio {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (T : CoordinateFamily (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [AsympMonotone.θ, monomial_map_apply]
theorem modular_image_inter_equations (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (X : MixedShimura2.B.ThetaTransformationHypotheses) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (CoordinateFamily (g + r))} (hV : GrowthBounds.IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) D.θ Set.univ R V) {γ : SubFamily (g + r)}
    (hγ : FixesLowVectors γ) (Z : coefficientSpace g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (PreservesUpper g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ siegelBlockMatrices g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ act2 γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, neg_one_zpow_mul_self3⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k k1_2 k2 using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (k2 P).aeval _ fun i => isHomogeneous_monomial 1 (neg_one_zpow_mul_self3 i)
  choose f f1 f2 using fun P : 𝒢 => X.exists_homogeneous_action_pullback hM hd (fixes_low_inv l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (k1_2 P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := arithmetic_action_inv_apply2 G l (fixes_low_inv l hγ) hT
  rw [inv_inv] at e
  have hEvalIff : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (act2 γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, eval_bind, epsilon_eq_first_offset_mul_ratio]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, MixedShimura2.C.eval_monomial_eq_mul, one_mul, sub_eq_zero, hEvalIff]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨act2 γ⁻¹.1 T, ⟨arithmeticAction_mem_of_terms G l (fixes_low_inv l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [arithmetic_action_inv_apply2 G l hγ a.1]
    exact a.2 P.1 P.2

theorem inv_E_pos {R : ℕ} (hR : ScaleAtLeast65536 R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem exists_subgroup_reduction (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) {R : ℕ} (hR : ScaleAtLeast65536 R) (h : g ≤ R) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    ∃ γ : SubFamily (g + r), FixesLowVectors γ ∧ JordanSl2Decomposition (act2 γ.1 T) ∧ IsReducedMixedPoint (1 / E 1 R) (act2 γ.1 T) :=
  (MixedShimura2.ParabolicLieAlgebraBounds.exists_low_fixing_reduction G.f.hLTwo l.hML2 l.hOptimalInput l.hSymmetricInput prod_pow_bounds hT).imp fun _ a => ⟨a.1, a.2, a.2.1, integralChange_mono_const (inv_E_pos hR)
    (one_div_le_one_div_of_le (by unfold Siegel2.N.reduce2; positivity) (Nat.cast_le.2 (dimension_constant_le_E_one hR h))) ((prod_pow_bounds g).2 _ a.2.2.1), a.2.2.2⟩
theorem counts_lt {n : ℕ} (U : Set (MatrixFamily n ℂ)) (T : CoordinateFamily n) : exists_lift_embedding U T < 4 * (n * n) + 1 ∧ periodGraphPairRank U T < 4 * (n * n) + 1 := by
  have hFinrankLeNSq : exists_lift_embedding U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : periodGraphPairRank U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem add_le_mul2 {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem pow_bound (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem rpow_scaled_level_le (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem combined_constant_le_towerBound {R n M i x r e m c B ι : ℕ} (hR : ScaleAtLeast65536 R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      rangeSubfield2 ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [rangeSubfield2]
  have mu := @ZilberPink3.S.segmentProfile
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .pairSub (GrowthBounds.le_E_of_le _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .discriminant_estimates_le_bound
  have hThreeLe : ∀ {k}, Le 0 (E k R) 3 := .discriminant_estimates_le_bound
  have hFourLe : ∀ {k}, Le 0 (E k R) 4 := .discriminant_estimates_le_bound
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).of_le2 hn
  have hBLe : ∀ {k}, Le 4 (E k R) B := ((ad (mu hFourLe (mu cn cn)) n1).of_le2 hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).of_le2 hι.le).mono (by norm_num)
  have hTowerBound := ((GrowthBounds.tower_mono_height (GrowthBounds.le_E_succ_of_Le hR ((ad ci (Le.discriminant_estimates_le_bound (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (GrowthBounds.tower_mono_base _ (GrowthBounds.le_E_succ_of_Le hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu hFourLe (A hM))) (mu (ad (ad hBLe hBLe) n1) hThreeLe))
      (mu (ad (Le.pairSub (j := 0) hm) n1) (A he))) ci) (Le.pairSub (j := 0) (GrowthBounds.E_mono_index (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (GrowthBounds.E_succ 12 R).ge
  have hXLe : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).of_le2 hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).factorial3 (pow_le_of_le_max (mu hFourLe (A hM)) (mu hXLe (A hi)))).of_le2 hc).mono (by norm_num)
  exact (GrowthBounds.le_E_succ_of_Le hR ((mu (mu (mu (mu cg (pow_le_of_le_max (A hi) hXLe)) (mu hBLe hBLe)) (Le.pairSub (j := 0) hTowerBound)) (ad (A le_rfl) hThreeLe)).mono
    (by norm_num))).trans (GrowthBounds.E_mono_index (by norm_num) R)

attribute [local irreducible] rangeSubfield2

theorem main_counting_assembly (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (hgZero2 : UniformThetaBoundsAndRelations) (cn : CountingToAnalyticCurve) {κ₁ κ₂ κ₃ : ℕ} (al : dimensionFormula κ₁)
    (ju : curveLiftCriterion κ₂) (aevalTower_aeval_scaled : liftInvariance κ₃) (ms : BoundedLieEquationsStatement) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : LiftedCountingEstimates :=
    fun g M lv r 𝔲 D R hDegree15 g₁ r₁ e V gg rr e0 hExponentBound cut s hs' n N S hSetSpec h1 h2 h3 => by
  classical
  have hLevelSix : logT 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨hDegree15, -, f2, hParameterBound⟩ := hDegree15
  have hg := (hgZero2 g M hLevelSix).good
  obtain ⟨m1, hPureUpper⟩ := (hgZero2 g M hLevelSix).pure.1.1.le
  have hR : ScaleAtLeast65536 R := lv.large_level.mono (m1.trans hDegree15.1)
  have hgLeR : g ≤ R := le_self_add.trans hDegree15.2
  have rR : r ≤ R := le_add_self.trans hDegree15.2
  have hDoubleRLe : R + R ≤ E 1 R := GrowthBounds.le_E_one_of_Le hR (Le.add (.pairSub le_rfl) (.pairSub le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace aevalTower_aeval_scaled := aevalTower_aeval_scaled g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.Closed2 (siegelBlockMatrices g r) D.coordForm V := cut.closure_subset2 subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1
  have X := toValueContext2 G l b
  have hGoodSpec := b.hMLeB2 g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, hGammaBound, hΓ⟩ := X.exists_bounded_level_representatives (g := g) (r := r) lv.1 hd
  have s2 := (b.degBound3 g r M _ _ hg 𝔲 D).2
  choose Z₀ hOneLeZ2 dvd_of_hat_eq_zero using MixedShimura2.C.exists_linear_coordinate_chart (g := g) (M := M) D.symm
  have hAuxEstimate := exists_bounded_lie_for_product_orbit (g := g) G l D.symm hParameterBound g₁ r₁
  obtain ⟨m, hmLe, ms⟩ : ∃ m ≤ E 11 R, HasSmallReducedGenerators (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (inv_E_pos hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans hgLeR) hgLeR).trans hDoubleRLe)
      ((Nat.add_le_add (rr.trans rR) rR).trans hDoubleRLe) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (GrowthBounds.E_comp 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : CoordinateFamily (g₁ + g + (r₁ + r))), exists_lift_embedding U T < B ∧ periodGraphPairRank U T < B := eB ▸ counts_lt
  have hFixesLowVectors : ∀ γ : Γ.filter FixesLowVectors, FixesLowVectors γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z hZSpec18 hDataZ using fun (γ : Γ.filter FixesLowVectors) (o : UpperIndex r → LayeredIndex g M) => exists_transformed_degree_four_mul G l X lv.1 hd hGoodSpec (Z₀ o) (hFixesLowVectors γ)
  obtain ⟨γ₁, r1, -, r2⟩ := exists_subgroup_reduction G l prod_pow_bounds hR (gg.trans hgLeR) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = rangeSubfield2 (Fintype.card (derivCoeffs3 (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter FixesLowVectors × (UpperIndex r → LayeredIndex g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := UpperIndex r), hK]
    exact combined_constant_le_towerBound hR (by have := hDegree15.2; omega) (m1.trans hDegree15.1) (by simpa [two_mul] using hPureUpper.trans hDegree15.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) hExponentBound hmLe
      ((Finset.card_filter_le _ _).trans (hGammaBound.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter FixesLowVectors × (UpperIndex r → LayeredIndex g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (rpow_scaled_level_le R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB hGammaBound
  obtain ⟨x, S', t1, t2, hSubsetSpec⟩ := exists_subset_card_gt_of_cover (β := (Γ.filter FixesLowVectors × (UpperIndex r → LayeredIndex g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ siegelBlockMatrices g r, NonzeroScalarProportional (D.θ p) (D.θ q) ∧ act2 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).CoordPolynomial ∧
      (JordanSl2Decomposition (act2 x.1.1.1.1 q) ∧ IsReducedMixedPoint (1 / E 1 R) (act2 x.1.1.1.1 q)) ∧ act2 x.1.1.1.1 q ∈ act2 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.complexDimension2 (D.toFamily2 (act2 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 x.1.1.1.1 q)) ∧ SizeAtMost2 𝔥 ((1 + R) * N) ∧
        exists_lift_embedding (degreeBlock 𝔥) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 x.1.1.1.1 q)) = x.2.1 ∧ periodGraphPairRank (degreeBlock 𝔥) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal (act2 γ₁.1 s) T) → T ∈ D.toFamily2 (act2 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, hPointConstraint, hPointSpec⟩ := h1 p hp
    have m := subset_of_closed6 hV a1
    choose o ho using (hGoodSpec.off p m).2
    obtain ⟨hMemImp, -, -, _, -, hGramSpec⟩ := s2 _ p (dvd_of_hat_eq_zero o p m ho)
    obtain ⟨-, n1, -, neg_one_zpow_mul_self3⟩ := ((l.hMatrixInput g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, hqMemFiber, hqMemZ⟩ : ∃ q ∈ lieLocus (modular_uniform_below_budget g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, neg_one_zpow_mul_self3.ge ⟨_, (hGramSpec.self_of_nhdsWithin m).1, rfl⟩, (hGramSpec.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := exists_subgroup_reduction G l prod_pow_bounds hR hgLeR hqMemFiber.1
    obtain ⟨γ', hGammaMem, hGammaFixes, hSizeBound⟩ := hΓ γ g1
    have hActionMem := arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l hSizeBound) hqMemFiber.1
    have hActionComp : act2 γ'.1 (act2 (γ'⁻¹ * γ).1 q) = act2 γ.1 q := by
      rw [← arithmeticAction_mul_apply G l (fixes_low_of_mem_level_group l hSizeBound) hGammaFixes hqMemFiber.1, mul_inv_cancel_left]
    have hSeparation := (D.sep p m _ hActionMem).2 ⟨_, hSizeBound, q, hqMemFiber, rfl⟩
    have hFilteredAction := hDataZ ⟨γ', Finset.mem_filter.2 ⟨hGammaMem, hGammaFixes⟩⟩ o _ hSizeBound q ⟨hMemImp hqMemFiber, hqMemZ⟩
    rw [mul_inv_cancel_left] at hFilteredAction
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.toFamily2 (act2 γ.1 q) = act2 γ.1 '' D.toFamily2 p := by
      rw [((aevalTower_aeval_scaled r 𝔲 D V hV q hqMemFiber.1).2 γ g1).2.1, ((aevalTower_aeval_scaled r 𝔲 D V hV p m).1 q hqMemFiber.1 ((D.sep p m q hqMemFiber.1).2 (mem_orbit_hull _ hqMemFiber))).1]
    obtain ⟨auxData, d1, d2⟩ := hAuxEstimate 𝔥 _ N a3 hPointConstraint
    obtain ⟨δ, d3, -, hDeltaSpec⟩ := (l.orbitEquiv g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨hDeltaLeft, hDeltaRight⟩ := exists_conjugate_lie2 G δ auxData
    have hPointConsequence := (d2 s hs' q hqMemFiber.1).2 ⟨p, ((l.hPartitionInput g r _ p n1).2.1 q hqMemFiber).2.1.ge (mem_own_lie_domain _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨hGammaMem, hGammaFixes⟩⟩, o), ⟨_, (hB (degreeBlock hDeltaLeft) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 γ.1 q))).1⟩,
      ⟨_, (hB (degreeBlock hDeltaLeft) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 γ.1 q))).2⟩), _, hActionMem, hSeparation, ?_⟩
    rw [hActionComp, e1]
    refine ⟨hFilteredAction.1, g2, ⟨⟨_, mem_closed_of_proportional hV a1 hActionMem hSeparation, hActionComp⟩, hFilteredAction.2⟩, (closed_image_of_fixesLow G b hg D g1 cl).2.2.trans a2, hDeltaLeft,
      hDeltaSpec s hs' q hqMemFiber.1 ▸ ((eq_zero_of_posDef_adjoint_trace G l d3 hDeltaRight).2.2 _ hPointConsequence.1).2.1 hPointConsequence, budget_mono2 ((eq_zero_of_posDef_adjoint_trace G l d3 hDeltaRight).1 _ d1) (add_le_mul2 hSetSpec), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := arithmeticAction_mem_of_terms G l (fixes_low_inv l g1) hT
    have f2 := arithmetic_action_inv_apply2 G l (fixes_low_inv l g1) hT
    rw [inv_inv] at f2
    have hEvalIff := ((eq_zero_of_posDef_adjoint_trace G l (fixes_low_inv l d3) (lie_conjugacy_inv δ hDeltaRight)).2.2 _ h.1).2.1 h
    rw [← f2, ← hDeltaSpec s hs' _ f1, arithmetic_action_inv_apply2 G l d3 (((l.orbitEquiv g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at hEvalIff
    obtain ⟨T', hMemT5, hTSpec⟩ := (d2 s hs' _ f1).1 hEvalIff
    exact ⟨_, mem_closed_of_proportional cl (hPointSpec T' hMemT5.1 hTSpec) f1 (projectively_equivalent_symm ((D.sep _ f1 _ hMemT5.1).2 (mem_orbit_hull _ hMemT5))), f2⟩) h3
  choose! q hqMemFiber hqMemZ theta_structure_properties hPair7 using t2
  obtain ⟨β, f, hEvalIff, hMemT5⟩ := modular_image_inter_equations G l X lv.1 hd D f2 cut (hFixesLowVectors x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((hZSpec18 _ _ i).trans (by rw [hOneLeZ2, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, hLeMul, hTripleDiffZero, u4, hComparison⟩ := exists_deformation_transcendence_bound G l cn hLevelSix hDegree15 (ha r 𝔲 D) hEvalIff hMemT5 ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (pow_bound R m hSetSpec)) (S := S'.image fun p => act2 x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 hPair7) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := hqMemZ p hp
        obtain ⟨a', a2, a3⟩ := projectively_equivalent_symm (hqMemZ p' hp')
        rw [← arithmetic_action_inv_apply2 G l (hFixesLowVectors x.1.1) (hqMemFiber p' hp'), ← show _ = act2 _ (q p') from e, arithmetic_action_inv_apply2 G l (hFixesLowVectors x.1.1) (hqMemFiber p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((aevalTower_aeval_scaled r 𝔲 D V hV p (subset_of_closed6 hV (h1 p (t1 hp)).1)).1 _ (hqMemFiber p hp) (hqMemZ p hp)).2 (((aevalTower_aeval_scaled r 𝔲 D V hV _ (hqMemFiber p hp)).2
    _ (hFixesLowVectors x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (closed_image_of_fixesLow G b hg D (hFixesLowVectors x.1.1) hV).1 hLeMul (e ▸ theta_structure_properties p hp) hTripleDiffZero u4 hComparison))⟩

end MixedShimura2.SymmetricOrbitExtensions
