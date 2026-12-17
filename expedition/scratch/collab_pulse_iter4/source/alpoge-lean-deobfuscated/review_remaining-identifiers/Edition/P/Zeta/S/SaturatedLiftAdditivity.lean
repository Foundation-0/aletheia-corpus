/- Reading edition
Proves stabilizer invariance under scaling and normalized truncation, centering additivity
for box sums, and an approximate additivity distance bound for saturated lifts of paired
graded families.
-/

module

public import P.Zeta.C.ChartFiberAverageEstimates
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.PrimeCoordinates.P.ProjectiveChartInterpolation
import P.Auxiliary.I.IntegerStepFiltrationBounds
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SaturatedLiftAdditivity

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

namespace Rounding2

theorem fixedByStabilizer_normalizeTrunc_smul {Γ : Type} {Z : SampleDomain → Γ} {y : w.A.M.F} (h : Invariant2 Z y) (A : ℕ) (c : ℝ≥0) :
    Invariant2 Z (LocalModels.normalizeTrunc A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  have e2 : w.A.toEquivariantModel.modularAction g (c • y) = c • y := by rw [EquivariantModel.actOn_smul, e]
  calc w.A.toEquivariantModel.modularAction g (LocalModels.normalizeTrunc A (c • y))
      = LocalModels.normalizeTrunc A (w.A.toEquivariantModel.modularAction g (c • y)) := FibreLimits.normalizeTrunc_hom_map _ _ A _
    _ = LocalModels.normalizeTrunc A (c • y) := by rw [e2]

theorem dist_normalize_trunc_le_add_one {x p : w.A.M.F} {A : ℕ} (hp : IsBoundedBy p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (LocalModels.normalizeTrunc A x) p ≤ e + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have h1 : dist (x.truncate2 (A : ℝ≥0)) (LocalModels.normalizeTrunc A x) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : IsBoundedBy p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.truncate2 (A : ℝ≥0) = p := IsBoundedBy.truncate_eq_self hp'
  have h2 : dist (x.truncate2 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.truncate2 (A : ℝ≥0)) p = dist (x.truncate2 (A : ℝ≥0)) (p.truncate2 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (Filtration2.lipschitz_truncate (A : ℝ≥0)).dist_le_mul x p
  calc dist (LocalModels.normalizeTrunc A x) p ≤ dist (LocalModels.normalizeTrunc A x) (x.truncate2 (A : ℝ≥0)) + dist (x.truncate2 (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (LocalModels.normalizeTrunc A x)]; linarith

theorem centered_box_add2 (x y : w.A.M.F) : (x ⊞₂ y).center2 = x.center2 ⊞₂ y.center2 := by
  show (x ⊞₂ y).translate2 (-(x ⊞₂ y).mean2) = x.translate2 (-x.mean2) ⊞₂ y.translate2 (-y.mean2)
  rw [Filtration2.box_translate_left, MetricCone.box_comm x (y.translate2 _), Filtration2.box_translate_left, MetricCone.box_comm y x,
    Filtration2.translate2_translate2, Filtration2.degree_box]
  congr 1
  ring

end Rounding2

theorem dist_box_saturated_lift_le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → StructuralData w Γ} {y : Fin k → StructuralData w Δ} {o : ℝ} (hξ : ∀ v, HasUniformBoundedApproximation (ξ v) (R / t) o)
    (hy : ∀ v, HasUniformBoundedApproximation (y v) (R' / t) o) {B : SampleDomain → Γ} {X : SampleDomain → Δ} (hBX : Uniform2 (pair2 B X)) :
    dist ((averagedStructuralData hν pt t R ξ).Y B ⊞₂ (averagedStructuralData hν pt t R' y).Y X)
      ((averagedStructuralData hν pt t (R + R') fun v =>
        add (comap2 Prod.fst fst_isBalanced (ξ v)) (comap2 Prod.snd snd_isBalanced (y v))).Y (pair2 B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hTRealPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hTRealNeZero : (t : ℝ) ≠ 0 := hTRealPos.ne'
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKRealNeZero : (k : ℝ) ≠ 0 := hKRealPos.ne'
  have hKTRealPos : (0 : ℝ) < k * t := mul_pos hKRealPos hTRealPos
  have hB : Uniform2 B := Uniform2.comp hBX (fst_isBalanced (Γ := Γ) (Φ := Δ))
  have hX : Uniform2 X := Uniform2.comp hBX (snd_isBalanced (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' huPrimeSpec using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, IsBoundedBy (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, IsBoundedBy (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, IsBoundedBy (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left (huPrimeSpec v) t.2
  have ha : ∀ v, dist (LocalModels.normalizeTrunc R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    Rounding2.dist_normalize_trunc_le_add_one (hp v) (hx v)
  have hb : ∀ v, dist (LocalModels.normalizeTrunc R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    Rounding2.dist_normalize_trunc_le_add_one (hp' v) (hx' v)
  have hc : ∀ v, dist (LocalModels.normalizeTrunc (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply Rounding2.dist_normalize_trunc_le_add_one (hpp v)
    rw [MetricCone.smul_box]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := MetricCone.dist_box_eq_of_compatible _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have hTruncDistBound : ∀ v, dist (LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X))
      (LocalModels.normalizeTrunc (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := MetricCone.dist_box_eq_of_compatible (LocalModels.normalizeTrunc R (t • (ξ v).Y B)) (LocalModels.normalizeTrunc R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (LocalModels.normalizeTrunc (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, Invariant2 B (LocalModels.normalizeTrunc R (t • (ξ v).Y B)) := fun v =>
    Rounding2.fixedByStabilizer_normalizeTrunc_smul ((ξ v).fix B hB) R t
  have hTruncFixed : ∀ v, Invariant2 X (LocalModels.normalizeTrunc R' (t • (y v).Y X)) := fun v =>
    Rounding2.fixedByStabilizer_normalizeTrunc_smul ((y v).fix X hX) R' t
  have hs : ∀ v, LocalModels.IsIntegerStep (LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X)) (R + R') :=
    fun v => LocalModels.IsIntegerStep.box3 (LocalModels.boundedBy_rounded_truncation R _) (LocalModels.boundedBy_rounded_truncation R' _)
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hCoeffBound15.1
    rw [f1, f2] at hg
    simp at hg
  set combinedFamily2 : Fin k → StructuralData w (Γ × Δ) := fun v =>
    add (comap2 Prod.fst fst_isBalanced (ξ v)) (comap2 Prod.snd snd_isBalanced (y v))
  have hChartDistBound : dist ((gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
        (fun v => LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X)) (R + R') hs).supportFiltration.eval2
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((truncatedChartData hν t R ξ B).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (truncatedChartData hν t R' y X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    TransferCertificate.dist_fiber_add_le hν hCoeffBound15 hBX (fun v => LocalModels.boundedBy_rounded_truncation R _) (fun v => LocalModels.boundedBy_rounded_truncation R' _) hs
      hA hTruncFixed
  have hChartTruncAux := LocalModels.dist_supportFiltration_eval_le (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) (fun v => LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X)) (R + R') hs)
    (truncatedChartData hν t (R + R') combinedFamily2 (pair2 B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) hPtNeZero
  have hz : ∀ v, (truncatedChartData hν t (R + R') combinedFamily2 (pair2 B X)).z v =
      LocalModels.normalizeTrunc (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have hChartPointwise : ∀ v, (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
      (fun v => LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X)) (R + R') hs).z v =
      LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, hChartPointwise] at hChartTruncAux
  have hSumTruncDistBound : ∑ v, dist (LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X))
      (LocalModels.normalizeTrunc (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => hTruncDistBound v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set fiberB := (truncatedChartData hν t R ξ B).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))
  set fiberX := (truncatedChartData hν t R' y X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))
  set fiberPair := (truncatedChartData hν t (R + R') combinedFamily2 (pair2 B X)).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))
  set combinedFamily := (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun v => LocalModels.normalizeTrunc R (t • (ξ v).Y B) ⊞₂ LocalModels.normalizeTrunc R' (t • (y v).Y X)) (R + R') hs).supportFiltration.eval2
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have hFiltrationDist := Filtration2.dist_truncation_le hm (fiberB ⊞₂ fiberX) fiberPair
  have hDistTriangle := dist_triangle (fiberB ⊞₂ fiberX) combinedFamily fiberPair
  rw [dist_comm (fiberB ⊞₂ fiberX) combinedFamily] at hDistTriangle
  have hCenteredDistBound : dist (fiberB ⊞₂ fiberX).center2 fiberPair.center2 ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • fiberB.center2 ⊞₂ s • fiberX.center2) (s • fiberPair.center2) ≤ 4 * o + 44 / t
  rw [← MetricCone.smul_box, MetricCone.dist_smul_smul, ← Rounding2.centered_box_add2, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have hThirteenDivLe : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) hTRealPos.le
  calc ((k : ℝ) * t)⁻¹ * dist (fiberB ⊞₂ fiberX).center2 fiberPair.center2 ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left hCenteredDistBound (inv_nonneg.mpr hKTRealPos.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end ZetaTheory.SaturatedLiftAdditivity
