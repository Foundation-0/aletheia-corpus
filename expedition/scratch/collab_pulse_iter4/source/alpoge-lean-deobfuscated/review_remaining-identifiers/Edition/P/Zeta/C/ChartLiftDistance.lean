/- Reading edition
Combines a squared distance expansion for box sums, truncation estimates for scaled
elements, and an arithmetic inequality to bound the distance between chart-lifted families
and their targets.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.C.ChartFiberAverageEstimates
import P.Zeta.I.IntegerStepConvolution
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.PrimeCoordinates.P.ProjectiveChartInterpolation
import P.Auxiliary.G.GluedFiberChartProperties
import P.Auxiliary.S.StandardThreePointsAndReduction
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.ZeroEstimates.C.CoordinatePartitionSumEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}
variable {Codomain3 Γ Bits : Type} [Fintype Codomain3] [Fintype Γ] [Fintype Bits] {k : ℕ} {ν : Fin k → ℤ}

private theorem dist_box_sq_le (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + norm2 F ^ 2 + 2 * pairing2 x F - 2 * pairing2 u F := by
  have h1 := dist_sq_eq_norm_sq_sub_inner u (x ⊞₂ F)
  have h2 := dist_sq_eq_norm_sq_sub_inner u x
  have h3 := normOf_box_sq x F
  have h4 := inner_box_left_of_compatible u x F
  nlinarith

private theorem fixed_by_stabilizer_normalize_trunc_smul2 {Δ : Type} {Z : SampleDomain → Δ} {y : w.A.M.F} (h : Invariant2 Z y) (R : ℕ) (t : ℝ≥0) :
    Invariant2 Z (LocalModels.normalizeTrunc R (t • y)) := by
  intro g hg
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.modularAction, FibreLimits.normalizeTrunc_hom_map, ← EquivariantModel.modularAction,
    ← EquivariantModel.smul_eq_actOn, smul_comm g t y, h g hg]

private theorem generic_fiber_const_chart_eq_card_smul {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : LocalModels.IsIntegerStep L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
      (fun _ => L) R (fun _ => hL)).supportFiltration.eval2 p = (k : ℝ≥0) • L := by
  set D := gradedDataOfIntegralMatrices (A := w.A) (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.mass2 = 1 := mass_sub_eq_one w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with hNEq3
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = LocalModels.chartMatrix (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, gradedDataOfIntegralMatrices, chartMatrix, LocalModels.chartMatrix, N, ]
  have hNormLe : norm2 (D.supportFiltration.eval2 p) ≤ k * norm2 L := by
    have h1 := (GrowthScaleModels.dist_and_norm_gluedFiber_le hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [GrowthScaleModels.gluedFiber_eq_genericFiber_of_eq hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, pairing2 (D.z v) L ≤ pairing2 (D.supportFiltration.eval2 p) L := LocalModels.scaled_adjoint_product_nonneg D p hp L
  have hsum : ∑ v, pairing2 (D.z v) L = k * norm2 L ^ 2 := by
    have hz : ∀ v, pairing2 (D.z v) L = norm2 L ^ 2 := fun _ => inner_self L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_sq_eq_norm_sq_sub_inner (D.supportFiltration.eval2 p) ((k : ℝ≥0) • L)
  rw [normOf_smul, inner_smul_right2] at hd
  have hF0 := normOf_nonneg (D.supportFiltration.eval2 p)
  have hLNonneg5 := normOf_nonneg L
  have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : norm2 (D.supportFiltration.eval2 p) ^ 2 ≤ (k * norm2 L) ^ 2 := pow_le_pow_left₀ hF0 hNormLe 2
  have hle : dist (D.supportFiltration.eval2 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.supportFiltration.eval2 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.supportFiltration.eval2 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem truncate_smul_eq_self_of_bounded2 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ hScalarCondition, neg_mul, div_mul_cancel₀ _ hScalarCondition.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hScalarCondition

private theorem dist_normalize_trunc_smul_le2 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have hDistTrunc : dist ((t • x).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • x)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • x).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncate_smul_eq_self_of_bounded2 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)), dist_comm (t • u) (t • x)]


private theorem exists_trunc_dist_le_two (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (LocalModels.normalizeTrunc R' (t • x)) (t • x) ≤ 2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  obtain ⟨n, hn⟩ := ((Filtration2.tendsto_dist_truncate (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have hDistTrunc : dist ((t • x).truncate2 (n : ℝ≥0)) (LocalModels.normalizeTrunc n (t • x)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • x).truncate2 (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (LocalModels.normalizeTrunc n (t • x)) ((t • x).truncate2 (n : ℝ≥0)) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc n (t • x)) ((t • x).truncate2 (n : ℝ≥0)),
    dist_comm ((t • x).truncate2 (n : ℝ≥0)) (t • x)]

private theorem le_of_sq_le_diff_sq_add_error {D d radius14 e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (hRadiusNonneg4 : 0 ≤ radius14) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (hPowDvdPow : 0 ≤ d) (hd : d ≤ radius14 + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + radius14 ^ 2 + 2 * e₁ - 2 * radius14 ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (radius14 + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have hInvTPos : 0 < 1 / t := by positivity
  have hBPos : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set sqrtTerm := √(b * (radius14 + 1)) with hS2
  have hS1Nonneg : 0 ≤ S1 := Real.sqrt_nonneg _
  have hS2Nonneg : 0 ≤ sqrtTerm := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have hS2Sq : sqrtTerm ^ 2 = b * (radius14 + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have hDSqLe : d ^ 2 ≤ (radius14 + a) ^ 2 := pow_le_pow_left₀ hPowDvdPow hd 2
  have hDSqBound : D ^ 2 ≤ (100 * (b + S1 + sqrtTerm)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * radius14 + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * radius14 ≤ 32 * (b * radius14) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * radius14 ≤ sqrtTerm ^ 2 := by rw [hS2Sq]; nlinarith
    nlinarith [mul_nonneg hBPos.le hS1Nonneg, mul_nonneg hBPos.le hS2Nonneg, mul_nonneg hS1Nonneg hS2Nonneg]
  have hBoundNonneg : 0 ≤ 100 * (b + S1 + sqrtTerm) := by positivity
  have hDLe : D ≤ 100 * (b + S1 + sqrtTerm) := by
    by_contra h
    have h' : 100 * (b + S1 + sqrtTerm) < D := lt_of_not_ge h
    nlinarith
  have hRewrite : 100 * (e₀ + S1 + sqrtTerm + o + 1 / t) = 100 * (b + S1 + sqrtTerm) := by rw [hb]; ring
  rw [hRewrite]
  exact hDLe

theorem chart_lift_dist_le (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → StructuralData w Codomain3) (inputFamily2 : Fin k → StructuralData w Γ) (j : Bits × Γ → Codomain3)
    (hj : isBalancedMap j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, HasUniformBoundedApproximation (ξ v) (R / t) o)
    (hCover28 : ∀ v, HasUniformBoundedApproximation (inputFamily2 v) (R / t) o) {B : SampleDomain → Bits} {X : SampleDomain → Γ} (hBX : Uniform2 fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ partitionValue w.A.toEquivariantModel B)
      ((inputFamily2 v).Y X ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ e₀)
    (h₁ : pairing2 ((averagedStructuralData hν pt t R ξ).Y fun o => j (B o, X o)) (partitionValue w.A.toEquivariantModel B) ≤ e₁) :
    dist ((averagedStructuralData hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ partitionValue w.A.toEquivariantModel B)
      ((averagedStructuralData hν pt t R inputFamily2).Y X ⊞₂ partitionValue w.A.toEquivariantModel B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (norm2 (partitionValue w.A.toEquivariantModel B) + 1)) + o + 1 / t) := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  have hCardNe2 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, hIndep⟩ := nondegenerate_pair_iff.1 hBX
  have hJNondeg : Uniform2 fun o => j (B o, X o) := nondegenerate_comp_balanced hj _ hBX
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hCoeffBound15.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := partitionValue w.A.toEquivariantModel B with hFEq5
  set Z : SampleDomain → Codomain3 := fun o => j (B o, X o) with hZDef
  obtain ⟨R', hR'⟩ := exists_trunc_dist_le_two F t
  set normF := LocalModels.normalizeTrunc R' (t • F) with hNormalizeDef
  set normY : Fin k → w.A.M.F := fun v => LocalModels.normalizeTrunc R (t • (inputFamily2 v).Y X) with hSetEq7
  have hL : ∀ v, dist (LocalModels.normalizeTrunc R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z hJNondeg
    exact dist_normalize_trunc_smul_le2 ht hu hud
  have hLNonneg5 : ∀ v, dist (normY v) (t • (inputFamily2 v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hCover28 v X hX
    exact dist_normalize_trunc_smul_le2 ht hu hud
  have hDistBound : ∀ v, dist (LocalModels.normalizeTrunc R (t • (ξ v).Y Z)) (normF ⊞₂ normY v) ≤
      t * (norm2 F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (inputFamily2 v).Y X) ≤ norm2 F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (inputFamily2 v).Y X)
      rw [dist_self_box, box_comm F] at h
      rw [box_comm F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (inputFamily2 v).Y X) ≤ t * (norm2 F + e₀) := by
      rw [← smul_box, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (inputFamily2 v).Y X) (normF ⊞₂ normY v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (inputFamily2 v).Y X)]
      exact add_le_add hR' (hLNonneg5 v)
    have h4 := dist_triangle4 (LocalModels.normalizeTrunc R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (inputFamily2 v).Y X) (normF ⊞₂ normY v)
    linarith [hL v]

  have hsL : ∀ v, LocalModels.IsIntegerStep (normF ⊞₂ normY v) (R' + R) := fun v =>
    IntegerStepFamilies.is_integer_step_box (LocalModels.boundedBy_rounded_truncation R' _) (LocalModels.boundedBy_rounded_truncation R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hqDef2
  set f := (truncatedChartData hν t R ξ Z).supportFiltration.eval2 q with hF4
  set fiberVal := (truncatedChartData hν t R inputFamily2 X).supportFiltration.eval2 q with hValueDef
  have hSupportDist := LocalModels.dist_supportFiltration_eval_le (truncatedChartData hν t R ξ Z)
    (chartData hν (fun v => normF ⊞₂ normY v) (R' + R) hsL) rfl q hPtNeZero
  have hApprox := dist_fiber_add_le hν hCoeffBound15 (A := B) (X := X) hBX (y := fun _ => normF) (y' := normY)
    (R := R') (R' := R) (fun _ => LocalModels.boundedBy_rounded_truncation R' _) (fun v => LocalModels.boundedBy_rounded_truncation R _) hsL
    (fun _ => fixed_by_stabilizer_normalize_trunc_smul2 (partitionElement_fixedByStabilizer hB.1) R' t) (fun v => fixed_by_stabilizer_normalize_trunc_smul2 ((inputFamily2 v).fix X hX) R t)
  have hconst : (chartData hν (fun _ => normF) R' (fun _ => LocalModels.boundedBy_rounded_truncation R' _)).supportFiltration.eval2 q =
      (k : ℝ≥0) • normF := generic_fiber_const_chart_eq_card_smul hν normF R' (LocalModels.boundedBy_rounded_truncation R' _) hPtNeZero
  rw [hconst] at hApprox
  have hsum : ∑ v, dist (LocalModels.normalizeTrunc R (t • (ξ v).Y Z)) (normF ⊞₂ normY v) ≤
      k * (t * (norm2 F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hDistBound v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hFiberDist : dist f ((chartData hν (fun v => normF ⊞₂ normY v) (R' + R) hsL).supportFiltration.eval2 q) ≤
      k * (t * (norm2 F + e₀) + 4 * (t * o) + 4) := le_trans hSupportDist hsum
  have hDistLe : dist f ((k : ℝ≥0) • normF ⊞₂ fiberVal) ≤ k * (t * (norm2 F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((chartData hν (fun v => normF ⊞₂ normY v) (R' + R) hsL).supportFiltration.eval2 q)
      ((k : ℝ≥0) • normF ⊞₂ fiberVal)
    have h' : dist ((chartData hν (fun v => normF ⊞₂ normY v) (R' + R) hsL).supportFiltration.eval2 q) ((k : ℝ≥0) • normF ⊞₂ fiberVal) ≤ 10 * k :=
      hApprox
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hsDef
  set c := (averagedStructuralData hν pt t R ξ).Y Z with hcEq
  set c0 := (averagedStructuralData hν pt t R inputFamily2).Y X with hc0Def
  have hc : c = s • f.center2 := rfl
  have hc0 : c0 = s • fiberVal.center2 := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [hsDef, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • normF ⊞₂ fiberVal) = t⁻¹ • normF ⊞₂ s • fiberVal := by
    rw [smul_box, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • normF ⊞₂ s • fiberVal).center2 ≤ s * dist f ((k : ℝ≥0) • normF ⊞₂ fiberVal) := by
    rw [hc, ← Filtration2.truncation_smul, ← hM]
    refine (Filtration2.dist_truncation_le hm _ _).trans ?_
    rw [MetricCone.dist_smul_smul]
  have hC0Eq : c0 = (s • fiberVal).translate2 (-(s • fiberVal).mean2) := by
    rw [hc0, ← Filtration2.truncation_smul]
    rfl
  have hCenteredEq : (t⁻¹ • normF ⊞₂ s • fiberVal).center2 = (t⁻¹ • normF ⊞₂ c0).center2 := by
    rw [hC0Eq, box_comm (t⁻¹ • normF) ((s • fiberVal).translate2 _), Filtration2.box_translate_left, Filtration2.truncation_translate hm,
      box_comm (t⁻¹ • normF) (s • fiberVal)]
  have hMeanZero : (c0 ⊞₂ F).mean2 = 0 := by
    rw [Filtration2.degree_box, (averagedStructuralData hν pt t R inputFamily2).mean X hX, hFEq5, DeterminedBy.first_moment_partition_element_eq_zero _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).center2 = c0 ⊞₂ F := by
    have h := PrimeCoordinates.LevelStepLifting.dist_centered_eq_abs_first_moment hm (c0 ⊞₂ F)
    rw [hMeanZero, abs_zero] at h
    exact dist_eq_zero.1 h
  have hDistF : dist (t⁻¹ • normF) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', MetricCone.dist_smul_smul]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist normF (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have hDistCentered : dist (t⁻¹ • normF ⊞₂ s • fiberVal).center2 (c0 ⊞₂ F) ≤ 2 / t := by
    rw [hCenteredEq, ← hT, box_comm c0 F]
    refine (Filtration2.dist_truncation_le hm _ _).trans ?_
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hDistF
  have hDistC : dist c (c0 ⊞₂ F) ≤ norm2 F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • normF ⊞₂ fiberVal) ≤ norm2 F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • normF ⊞₂ fiberVal)
          ≤ (s : ℝ) * (k * (t * (norm2 F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left hDistLe s.2
        _ = norm2 F + e₀ + 4 * o + 14 / t := by
            rw [hsDef]
            push_cast
            field_simp
            ring
    have hSplit2 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • normF ⊞₂ s • fiberVal).center2 (c0 ⊞₂ F)]
  have hGramZero : pairing2 c0 F = 0 := (gram_pair_of_indep_fixed hIndep.symm ((averagedStructuralData hν pt t R inputFamily2).fix X hX)).2
  have hNormSqLeGram2 : norm2 F ^ 2 ≤ pairing2 (c0 ⊞₂ F) F := by
    have h := inner_box_left_of_compatible F c0 F
    rw [inner_comm F c0, hGramZero, inner_self, inner_comm F (c0 ⊞₂ F)] at h
    linarith
  have hcone := dist_box_sq_le (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact le_of_sq_le_diff_sq_add_error (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (normOf_nonneg F)
    he₀ ho hScalarCondition dist_nonneg (by rw [dist_comm]; exact hDistC) (by linarith)

end ZetaTheory.PrimePowerApproximation
