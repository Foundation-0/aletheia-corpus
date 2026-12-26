/- Reading edition
Proves Lipschitz continuity and boundedness properties of the local map, bounds truncation
distance for filtrations with Gaussian moments, and constructs bounded zero-volume local
approximations.
-/

module
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.D.DenseEquivariantModelPredicates
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.ZeroEstimates.B.BoundedFiltrationTensorEstimates
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.F.FirstMomentIntegralFormula
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

section IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem volume_stageMap_zero (y : Filtration2 𝔏) : v.volume3 (v.nu2 y) = 0 :=
  (v.center_properties y y).2.1

theorem center_dist_le (y y' : Filtration2 𝔏) : dist (v.nu2 y) (v.nu2 y') ≤ dist y y' :=
  (v.center_properties y y').1.trans (Filtration2.dist_truncation_le v.mass_eq_one y y')

theorem bounded_stageMap_of_bounded {y : Filtration2 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : IsBoundedBy y.center2 φ) :
    v.T.Bounded2 (v.nu2 y).pt.1 φ :=
  BoundedFiltrationEstimates.nu_bound_of_centered_isBoundedBy v hφ hy

theorem truncate_centered_bounded (hm : mass2 𝔏 = 1) (y : Filtration2 𝔏) (a : ℝ≥0) : IsBoundedBy (y.truncate2 a).center2 (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hTruncFirstMomentLe : (y.truncate2 a).mean2 ≤ a := by
    have hs : ∀ β, (y.truncate2 a).step β ≤ (Filtration2.const (a : ℝ) : Filtration2 𝔏).step β := by
      intro β
      rw [Filtration2.step_truncate, Filtration2.step_const]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := Filtration2.firstMoment_mono hs
    rwa [Filtration2.firstMoment_const, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.truncate2 a).mean2 := by
    have hs : ∀ β, (Filtration2.const (-(a : ℝ)) : Filtration2 𝔏).step β ≤ (y.truncate2 a).step β := by
      intro β
      rw [Filtration2.step_truncate, Filtration2.step_const]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := Filtration2.firstMoment_mono hs
    rwa [Filtration2.firstMoment_const, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.truncate2 a).mean2 ≤ -(a : ℝ) := by linarith
    rw [Filtration2.center2, Filtration2.step_translate, Filtration2.step_truncate, if_pos h1]
  · have h1 : ¬ β - -(y.truncate2 a).mean2 ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.truncate2 a).mean2 ≤ (a : ℝ) := by push_neg; linarith
    rw [Filtration2.center2, Filtration2.step_translate, Filtration2.step_truncate, if_neg h1, if_neg h2]

theorem dist_truncate_le3 {x : Filtration2 𝔏} (hx : HasGaussianMoments x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.truncate2 a) ≤ 4 * norm2 x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.dist_truncate_eq (σ := norm2 x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.truncate2 a) ^ 2 ≤ (4 * norm2 x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * norm2 x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.truncate2 a)]

theorem exists_bounded_near_stageMap {x : Filtration2 𝔏} (hx : HasGaussianMoments x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toMeasuredLattice.X, v.volume3 n = 0 ∧ v.T.Bounded2 n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.nu2 x) ≤ 4 * norm2 x ^ 2 / a := by
  refine ⟨v.nu2 (x.truncate2 a), volume_stageMap_zero v _, bounded_stageMap_of_bounded v (by positivity) (truncate_centered_bounded v.mass_eq_one x a), ?_⟩
  calc dist (v.nu2 (x.truncate2 a)) (v.nu2 x) ≤ dist (x.truncate2 a) x := center_dist_le v _ _
    _ = dist x (x.truncate2 a) := dist_comm _ _
    _ ≤ 4 * norm2 x ^ 2 / a := dist_truncate_le3 hx ha

end IndexSet

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem gaussianMoments_of_realized {x : h.W.M.F} (hx : InAdaptedPathRange h x) : HasGaussianMoments x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact gaussian_moments_of_adapted (W := h.W) hy

theorem exists_bounded_near_stage_realized (p : Place2 L) {x : h.W.M.F} (hx : InAdaptedPathRange h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.stageFactor p).T.toMeasuredLattice.X, (h.stageFactor p).volume3 n = 0 ∧ (h.stageFactor p).T.Bounded2 n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.stageFactor p).nu2 x) ≤ 4 * norm2 x ^ 2 / a :=
  exists_bounded_near_stageMap (h.stageFactor p) (gaussianMoments_of_realized h hx) ha

end Host

end ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation
