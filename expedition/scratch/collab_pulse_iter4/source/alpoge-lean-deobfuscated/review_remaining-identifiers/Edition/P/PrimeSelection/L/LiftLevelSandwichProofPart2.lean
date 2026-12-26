/- Reading edition
Proves that lifted base kernel and cutoff subspaces are sandwiched between graded level
sets, using strip membership bounds, strip inclusion in the admissible region, and
parameter inequalities at the grid corner.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (GeometricPoint2 SampleSpace StripData weightedGaussianCoordSum
    coordSum measurable_weightedSum)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (CoordIndex)

section OrthogonalSetup
variable {B : Type} (P : StripData)

private theorem mem_boundedStrip_bounds {ω : SampleSpace B} (h : ω ∈ P.boundedStrip) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [StripData.boundedStrip, StripData.sumStrip, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have hBeta := (h.1 β)
  simp only [StripData.y, coordSum] at hBeta ⊢
  constructor <;> linarith [hBeta.1, hBeta.2]

private theorem boundedStrip_subset_admissible : (P.boundedStrip : Set (SampleSpace B)) ⊆ P.admissibleRegion := by
  intro ω h
  simp only [StripData.boundedStrip, StripData.sumStrip, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurable_set_coord_box2 [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : SampleSpace B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_y).sub_const _)) measurable_const

end OrthogonalSetup

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem weightedCoordSum_one_eq_sum (t : CoordIndex dep → ℕ) : weightedCoordSum p 1 t = ∑ β, scaledCoord2 p t β := by
  simp [weightedCoordSum]

private theorem gridCorner_param_bounds [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : cornerScaleBounds)
    (S : ScaledSetup p dep n a e σ) :
    3 * (Fintype.card (CoordIndex dep) : ℝ) +
        Fintype.card (CoordIndex dep) * (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).Δ ≤
      e * (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (CoordIndex dep) : ℝ) * (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).Δ ∧
    (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).N ≤ (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, hScaleBound, -, -, hScaleAux, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (CoordIndex dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (gridCorner (Fintype.card (CoordIndex dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (CoordIndex dep))]
  · rw [hR]
    nlinarith

private theorem exceptional_strip_weight_lower {P : StripData} {t : CoordIndex dep →
    ℕ} {ω : SampleSpace (CoordIndex dep)} (hO : ω ∈ P.exceptionalRegion)
    (hg : ω ∈ P.boundedStrip) (hω : ∀ β, |P.y ω β - scaledCoord2 p t β| ≤ 3) :
    P.N - 3 * Fintype.card (CoordIndex dep) ≤ weightedCoordSum p 1 t := by
  obtain ⟨-, hOmegaBound⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases hOmegaBound with ⟨β, hβ⟩ | h
    · simp only [StripData.boundedStrip, StripData.sumStrip, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, scaledCoord2 p t β := Finset.sum_le_sum fun β _ => by
    linarith [(mem_boundedStrip_bounds P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [weightedCoordSum_one_eq_sum]
  linarith

theorem liftWeightBounds : scaleToSandwich := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨hGapLe, hSizeAux, hNReal⟩ := gridCorner_param_bounds scale S
  have he := S.sizes.eBounds.1
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ
  have hO : ∀ {t : CoordIndex dep → ℕ} {ω : SampleSpace (CoordIndex dep)}, ω ∈ P.exceptionalRegion → ω ∈ P.boundedStrip →
      (∀ β, |P.y ω β - scaledCoord2 p t β| ≤ 3) → (1 - e) * P.N ≤ weightedCoordSum p 1 t :=
    fun hO hg hω => by linarith [exceptional_strip_weight_lower (p := p) hO hg hω]
  have hMeasRegion := P.measurableSet_lower_region (B := CoordIndex dep)
  have hMeasBoundary := P.measurableSet_boundary_region (B := CoordIndex dep)
  have hMeasStrip := P.measurableSet_truncated_strip (B := CoordIndex dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.cell_mono_ae (hMeasRegion.diff hMeasStrip) hMeasBoundary
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra hOmegaBounds
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hOmegaBounds
    refine hg ⟨fun β => ⟨(hM β).1, hOmegaBounds.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [hOmegaBounds.2]
  · exact S.X.C.cell_mono_ae hMeasBoundary hMeasRegion Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.sub_le_of_singleton_le fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.cell_mono_ae (hMeasStrip.inter (measurable_set_coord_box2 _ _ _)) hMeasBoundary
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨boundedStrip_subset_admissible _ hg, .inr ?_⟩)
    have key : ∑ β, (scaledCoord2 p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(mem_boundedStrip_bounds _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, scaledCoord2 p t β := by
      simpa [weightedCoordSum_one_eq_sum] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ hMeasBoundary).trans
      (S.Z.G.sub_mono_on_support fun t ⟨ω, ⟨hOmegaBounds, hg⟩, hω⟩ _ => hO hOmegaBounds hg hω)
  · intro w γ hw
    have hMeasRatioSet : MeasurableSet {ω : SampleSpace (CoordIndex dep) | γ * P.N ≤ weightedGaussianCoordSum 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_weightedSum _ _)
    have hCellEq : initialNodeLabel S.X.toGeometricPoint2 P (.c w γ) =
        S.X.C.cell (P.admissibleRegion ∩ {ω | γ * P.N ≤ weightedGaussianCoordSum 0 (fun β => w β.1.1) ω} ∪ P.exceptionalRegion) := by
      rw [initialNodeLabel, S.X.zero_eq_cell, GeometricPoint2.M, GeometricPoint2.exceptionalCell,
          ← S.X.C.cellInter _ _ hMeasRegion hMeasRatioSet,
        ← S.X.C.cellUnion _ _ (hMeasRegion.inter hMeasRatioSet) hMeasBoundary]
    rw [hCellEq]
    refine (S.Z.L.lift_le _ ((hMeasRegion.inter hMeasRatioSet).union hMeasBoundary)).trans
      (S.Z.G.sub_mono_on_support fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | hOmegaBounds
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, weightedGaussianCoordSum, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * scaledCoord2 p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ scaledCoord2 p t β := by
            linarith [(mem_boundedStrip_bounds _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ weightedCoordSum p (fun l => (w l : ℝ)) t
      simp only [weightedCoordSum]
      nlinarith
    · exact .inr (hO hOmegaBounds hg hω)

end ArithmeticCore.PrimeBounds
