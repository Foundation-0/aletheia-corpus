/- Reading edition
Encodes explicit polynomial bounds at Ackermann level thirty and gives level bounds for
the constants of a lattice-integrality statement and the equal-power statement.
-/

import P.SpecialPoints.G.GrowthBoundExistentials
import P.PureShimura.W.WronskianRatioProportionality
import P.PureShimura.H.HolomorphicRatioAndLocalExpansion

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
open Matrix PureShimura2.W.CramerKernelSpan
open W (IsBoundedAlgebraic)
theorem linear_power_bound_encoded {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {n : ℕ} (_ : n ≤ level10) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 30 level10) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
theorem composite_bound_encoded {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {n c₁ : ℕ} (_ : n ≤ level10) (_ : c₁ ≤ level10) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 30 level10) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + cubicTagBound n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [cubicTagBound, b1]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
end PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
namespace PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
open Matrix PureShimura2.W.CramerKernelSpan
open W (IsBoundedAlgebraic)
theorem exists_bound_discriminant_estimates {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {n c₁ : ℕ} (h0 : n ≤ level10) (h1 : c₁ ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 32 level10, PureShimuraBounds2.Schedule.rowSchedule (fun _ : True => exists_pow_bound_with_upper_bound n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := PureShimuraBounds2.Schedule.hRBound7 hContainsSL (linear_power_bound_encoded hContainsSL h0)
  obtain ⟨b, s₂, hb⟩ := PureShimuraBounds2.Schedule.hRBound7 hContainsSL (composite_bound_encoded hContainsSL h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, PureShimuraBounds2.Setup6.segmentProfile hContainsSL s₁ s₂, fun Δ B importedConstantZero => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (traceOrthogonalCenter n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [traceOrthogonalCenter]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ traceOrthogonalCenter n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
namespace PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
open Matrix PureShimura2.ModelValuationsAndHeights.K
open W (IsBoundedAlgebraic HasBoundedRepresentative HolomorphicGrowth domainComplexDimension directionalJetDet)
set_option maxSynthPendingDepth 3 in
theorem lam_power_const_of_integrality {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (monoElt : ModelChartReductionBridge) (pr : SubdataAndModularForms.QuotientGrowthBound) {n : ℕ} (h0 : n ≤ level10) (li : ∃ c ≤ level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : W.LinearRelationBound => h n) c) :
    ∃ c ≤ PureShimuraBounds2.A 32 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : W.existsGoodWronskianScalar => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := exists_bound_discriminant_estimates hContainsSL h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ hDown hDelta2 E r' u β Q S B importedConstantZero hβ hQ hFormulaSet hLinearIndep sp hS => ?_⟩
  clear h2
  obtain ⟨cd, ch⟩ := ex monoElt hβ
  obtain ⟨-, M0, hMSpec, hWSpec, wr'⟩ := E.pos
  have en : domainComplexDimension D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans hDown
  have hPr := fun J => (pr D M w r z β J M0 hMSpec E.coordForm hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left hDown 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have hBound : (domainComplexDimension D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (domainComplexDimension D + 1) ^ domainComplexDimension D * 1) ≤ traceOrthogonalCenter n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : domainComplexDimension D + 1 ≤ traceOrthogonalCenter n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans hBound
  have hDeltaLe : Δ + 1 ≤ traceOrthogonalCenter n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans hBound
  obtain ⟨V, hZLeV, hAuxB, hV⟩ := nu Δ B importedConstantZero
  obtain ⟨V₀, hVZeroMem, hVZeroBound, hVZeroAux⟩ := nu Δ 0 le_rfl
  generalize traceOrthogonalCenter n Δ = Z at hBound eZ hDeltaLe hZLeV hVZeroMem
  have hWLeZ : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have hNonneg : ∀ V : ℝ, 0 ≤ V → 0 ≤ cubicTagBound n V := fun V h => by unfold cubicTagBound b1; positivity
  have hSumLeQ : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := hNonneg V₀ hVZeroBound
    rw [add_zero] at hVZeroAux
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans hVZeroAux))) hQ
  have mZ : w * (domainComplexDimension D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (domainComplexDimension D + 1) + 1 := Nat.succ_pos _
  have hMulLe := Nat.mul_le_mul hWLeZ mZ
  have hWZLe : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul hWLeZ ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.theta_tangent_eq_zero_of_proportional β hβ _ (EntrywiseAnalyticAt.P.base_point_mem_domain (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, hGSpec⟩ := exists_proportional_bounded_weighted_sections ch E hFormulaSet (fun y m => ⟨t0 y m, fun i => W.CramerKernelSpan.mono (ht y m i) hAuxB⟩) hΔ hBound (by omega) hZLeV en hI
    rZ eZ fun J => (hPr J).1.1
  have hNestedMulLe := Nat.mul_le_mul hWLeZ (Nat.mul_le_mul hWLeZ d1)
  have hSpanSingle : ∀ i, D.IsAutomorphicForm M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have hDim := E.dim M _ _ _ M0 hSpanSingle hLinearIndep
  have hBLeAux := importedConstantZero.trans hAuxB
  have hCastLeV : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans hZLeV
  have hOneLeV : 1 ≤ V := Nat.cast_one.symm.trans_le (hCastLeV (by omega))
  have hCastLeVSq : ((w * (domainComplexDimension D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have hCastLeVCube : ((w * (w * (domainComplexDimension D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 hMulLe).trans (by push_cast; gcongr)
  have hRLe : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 hDim).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (hCastLeV (by omega)) ((pow_le_pow_left₀ (by positivity) (hCastLeV (by omega)) _).trans (pow_le_pow_right₀ hOneLeV
      (Nat.pow_le_pow_left hDown 2))) (by positivity) hBLeAux) ((pow_le_pow_left₀ (by positivity) (add_le_add hCastLeVCube le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * b1 (n + 2) V + V)) := by unfold b1; positivity
  have p2 : B ≤ (V * V + 1) * V := hAuxB.trans (le_mul_of_one_le_left hBLeAux (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : Vec2 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (domainComplexDimension D + 1) + 1) + w * k' ≤ Q → (∀ j, BoundedWeightedSection M w k' S t (g · j) (cubicTagBound n V) ∧ D.IsAutomorphicForm M (w * (w * (domainComplexDimension D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, IsBoundedAlgebraic B (s * u y i)) → ∀ j, IsBoundedAlgebraic ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 hIterAckFour ⟨y, hy, i, hYI⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, hLamSpec, l1, hRoutingLower⟩ := li D r M w z Δ hDown hDelta2 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (hNonneg V hBLeAux)
      ⟨hFormulaSet.1, fun k l => hFormulaSet.2 k (l.trans a2)⟩ hSpanSingle hLinearIndep (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, b1, hISpec⟩ := hIterAckFour y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact ne_zero_and_exists_smul_of_proportional (i := i) b1 fun l => hISpec _) ⟨y, hy, fun o => hYI ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.CramerKernelSpan.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, hLamSpec, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hRoutingLower y (hFormulaSet.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := hNonneg V hBLeAux
    have := hCastLeV (a := Δ) (by omega)
    exact W.CramerKernelSpan.mono (isBoundedAlgebraic_dotProduct (l1 j) (u := s • u y) hs) (le_trans (add_le_add hRLe (add_le_add (by gcongr) hAuxB))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have hExistsNonzero : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, hIndexJ⟩ := E.theta_tangent_eq_zero_of_proportional β hβ y hy
    hIndexJ (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have hPowSpan : ∀ i, D.IsAutomorphicForm M (w * (w * (domainComplexDimension D + 1) + 1)) fun y => z y i ^ (w * (domainComplexDimension D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact homogeneous_pow3 (E.coordForm i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (domainComplexDimension D + 1) + 1)) (fun y i => z y i ^ (w * (domainComplexDimension D + 1) + 1)) (w * (domainComplexDimension D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (hCastLeV rZ).trans (le_self_pow₀ hOneLeV n.succ_ne_zero)) (by omega) (fun i => ⟨⟨hPowSpan i, fun y m => by
      rw [← mul_pow]
      exact W.CramerKernelSpan.mono (W.CramerKernelSpan.pow (ht y m i) _) ((mul_le_mul hCastLeVSq hAuxB importedConstantZero (by positivity)).trans (le_add_of_nonneg_left p1))⟩, hPowSpan i⟩)
    (fun y hy => (hExistsNonzero y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (hExistsNonzero x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (domainComplexDimension D + 1) → Fin r) (fun y J => directionalJetDet D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (hCastLeV rZ) _).trans (pow_le_pow_right₀ hOneLeV (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (hCastLeV hWLeZ) (by unfold b1; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), homogeneous_pow3 (hPr J) w⟩)
    (fun y hy => (E.theta_tangent_eq_zero_of_proportional β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, hGSpec J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, hFormulaSet, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => exists_root_of_pow_eq m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J
end PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
namespace PureShimura2.ModelValuationsAndHeights
open Matrix MvPolynomial
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation heightBound24 isGaussValued logDerivIntegral logDerivIntegralityExtends boundedIntegralFromGaloisBound
theorem explicit_integrality_const (hFinrank13 : ModelChartReductionBridge) (n₀ : ℕ) : PureShimuraBounds2.Schedule.rowSchedule (fun h : W.LinearRelationBound => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ hDelta hDim2 hE k r' n u h g k' S B hB0 hS hu hli hg hPointwise hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : domainComplexDimension D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (hFinrank13 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ domainComplexDimension D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have hGHomogeneous : ∀ j, D.IsAutomorphicForm M k' (g · j) := fun j => (hg j).1
  choose coeffVector4 hCoeffSpec14 using fun j => (hg j).2
  let H : Vec2 D.n ℝ → Fin n → ℂ := fun y j => coeffVector4 j ⬝ᵥ u y
  have hHHomogeneous : ∀ j, D.IsAutomorphicForm M k (H · j) := fun j => weighted_form_dotProduct hu (coeffVector4 j)
  have hHEqOnX : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => hCoeffSpec14 j y hy
  have hHNeZeroOnX : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => hHEqOnX y hy ▸ (hPointwise y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (hPointwise y hy).2
    exact ⟨t, fun i => by rw [ht, hHEqOnX y hy]; rfl⟩
  have hUScaleExists : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, IsBoundedAlgebraic B (t * u y l) := fun y => (hH y y.2).1.2
  have hGScaleExists : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, IsBoundedAlgebraic B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (CramerKernelSpan.topPath : IsBoundedAlgebraic B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose gaugeWeight hValueNonneg3 hUScaleExists using hUScaleExists
  choose tg hFactorNeZero2 hGScaleExists using hGScaleExists
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (gaugeWeight p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (gaugeWeight p.1 * u p.1 q.2)
  have hREntryBound : ∀ p q, IsBoundedAlgebraic (B + B) (R p q) := by
    intro p q
    show IsBoundedAlgebraic (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (gaugeWeight p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (gaugeWeight p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact CramerKernelSpan.topPath
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact CramerKernelSpan.mul (hGScaleExists _ _) (hUScaleExists _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using CramerKernelSpan.signOf (CramerKernelSpan.mul (hGScaleExists p.1 p.2.2) (hUScaleExists p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact CramerKernelSpan.topPath
  let V : ((Fin n × Fin r') → ℂ) → Vec2 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have hRDotEq : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * gaugeWeight p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => coeffVector4 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [hRDotEq]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * gaugeWeight p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have hKernelSpan := CramerKernelSpan.hSizeBound18 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) hREntryBound hrank x₀ hx₀
  obtain ⟨v, ⟨hVKernel, hVBound⟩, y₂, hy₂, j₂, hVCoordNeZero⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, IsBoundedAlgebraic (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v hVMem => show v ∈ Z from hc v hVMem) hKernelSpan
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact hHNeZeroOnX y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have hMinorsZeroOnS : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := hVKernel (⟨y, hy⟩, i, j)
      rw [hRDotEq] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (hFactorNeZero2 ⟨y, hy⟩ hg0) (hValueNonneg3 ⟨y, hy⟩))
      · exact h4
  have hVHomogeneous : ∀ j, D.IsAutomorphicForm M k (V v · j) := fun j => weighted_form_dotProduct hu (fun l => v (j, l))
  have hMinorsZeroOnX : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.IsAutomorphicForm M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      weighted_form_sub (weighted_form_mul (hGHomogeneous i) (hVHomogeneous j)) (weighted_form_mul (hGHomogeneous j) (hVHomogeneous i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => hMinorsZeroOnS y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : Vec2 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have hMZeroOfGNe : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have hTNeZero : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := hMinorsZeroOnX y hy i j
      rw [ht i, ht j] at h5
      have hTMulMZero : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 hTMulMZero).resolve_left hTNeZero
    have hGCoordEq : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [hMZeroOfGNe y hy hgy]; ring
    have hOneAddM : D.IsHolomorphicAtIdentity (fun y => 1 + m y) := isHolomorphic_add3 D (isHolomorphic_const D 1)
      (isHolomorphic_sub3 D (isHolomorphic_mul3 D (hHHomogeneous i).1.1 (hVHomogeneous j).1.1) (isHolomorphic_mul3 D (hHHomogeneous j).1.1 (hVHomogeneous i).1.1))
    rcases hE.modular_form_division_statement k' (g · l₁) (g · l₁) (fun y => 1 + m y) (hGHomogeneous l₁) (hGHomogeneous l₁) hOneAddM hGCoordEq with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have hMZeroAtWitness : m y₁ = 0 := hMZeroOfGNe y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + hMZeroAtWitness
  obtain ⟨ψ, hψ, hPsiRelation⟩ := exists_holomorphic_ratio D H (V v) (fun j => (hHHomogeneous j).1.1) (fun j => (hVHomogeneous j).1.1) hHNeZeroOnX
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => hVCoordNeZero (by rw [hPsiRelation y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.modular_form_division_statement k (V v · j₂) (H · j₂) ψ (hVHomogeneous j₂) (hHHomogeneous j₂) hψ (fun y hy => hPsiRelation y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply hVCoordNeZero
      rw [hPsiRelation y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact CramerKernelSpan.mono (hVBound (j, l)) (rank_product_bound_le_pow n₀ D.n (domainComplexDimension D) Δ M k n r' B hB0 hDelta (hde.trans hDelta) hDim2 hr')
    · intro y hy j
      rw [hCoeffSpec14 j y hy, ← hc y hy]
      exact (hPsiRelation y hy j).symm
theorem integrality_const_level_five {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (b : ModelChartReductionBridge) {n : ℕ} (_ : n ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 5 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : W.LinearRelationBound => h n) c := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL, explicit_integrality_const b n⟩
theorem lam_power_const_level_bound {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (b : ModelChartReductionBridge) (p : SubdataAndModularForms.QuotientGrowthBound) {n : ℕ} (h : n ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 37 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : W.existsGoodWronskianScalar => h n) c :=
  PureShimuraBounds2.Schedule.exists_le_ack_add (j := 32) (k := 5) (PureShimura2.ModelValuationsAndHeights.RationalPeriodMap.lam_power_const_of_integrality (PureShimuraBounds2.Setup6.hundred_le_lam hContainsSL) b p (PureShimuraBounds2.Setup6.standardProductBasis h) (integrality_const_level_five hContainsSL b h))
end PureShimura2.ModelValuationsAndHeights
