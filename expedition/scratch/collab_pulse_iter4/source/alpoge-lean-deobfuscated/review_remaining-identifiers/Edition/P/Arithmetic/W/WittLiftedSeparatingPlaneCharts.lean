/- Reading edition
Constructs separating plane charts from lifted polynomial data, identifies their reduced
coordinates, and proves coordinate transition identities and coverage at every place.
-/

module
public import P.Arithmetic.R.RectangleCoreAtlasAndPoleDivisor
public import P.Arithmetic.S.SeparatingChartCoverProperties
public import P.Arithmetic.S.SimpleRootWittLifting
public import P.Arithmetic.R.RegularWittLiftFunctional

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K]
  [CharP K p] [CommRing A] [Algebra (WittTwo p k) A] {σ : RectangleRepresentation} {x : σ.ChartParameterIndex → WittTwo p k}
  {M : WittCurveModel p k K A} {z : A}

namespace RectangleRepresentation

abbrev firstCoeffs {ι : Type} (x : ι → WittTwo p k) : ι → k := fun l => firstCoeff (x l)

def evaluatedSection (x : σ.ChartParameterIndex → WittTwo p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (baseNumerator x (σ.s a.1 a.2))

structure LiftedChartData (x : σ.ChartParameterIndex → WittTwo p k) (M : WittCurveModel p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (baseEquation x) = 0
  realizes_atlas_of_plane_model : RealizesPlaneAtlas (firstCoeffs x) M.base_proof (M.red z)

omit [IsAlgClosed k] in
theorem reduce_equation (x : σ.ChartParameterIndex → WittTwo p k) (c : σ.Γ) :
    reduceCoeffs2 (equation2 x c) = equation2 (firstCoeffs x) c := (equation_map2 firstCoeff x c).symm

omit [IsAlgClosed k] in
theorem reduce_coordinate_numerator (x : σ.ChartParameterIndex → WittTwo p k) (c : σ.Γ) (s : σ.coefficientSpace) :
    reduceCoeffs2 (chartNumerator x c s) = chartNumerator (firstCoeffs x) c s := (coordinateNumerator_map firstCoeff x c s).symm

omit [IsAlgClosed k] [CharP K p] [hasGraphSizeBound k K] in
private theorem red_evaluated_section (c : σ.Γ) (j : Fin 3) :
    M.red (evaluatedSection x M.coord z (c, j)) =
      aevalAeval M.base_proof (M.red z) (baseNumerator (firstCoeffs x) (σ.s c j)) := by
  rw [evaluatedSection, M.red_aevalAeval, reduce_coordinate_numerator]

omit [IsAlgClosed k] [CharP K p] [hasGraphSizeBound k K] in
private theorem red_eval_homogenized_derivative (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.homogenizedDerivative (equation2 x) (baseNumerator x) c)) =
      aevalAeval M.base_proof (M.red z) (σ.homogenizedDerivative (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c) := by
  have e1 : (fun c => (equation2 x c).map (mapRingHom firstCoeff)) = equation2 (firstCoeffs x) :=
    funext fun c => (equation_map2 firstCoeff x c).symm
  have e2 : (fun s => (baseNumerator x s).map (mapRingHom firstCoeff)) = baseNumerator (firstCoeffs x) :=
    funext fun s => (coordinateNumerator_map firstCoeff x σ.baseChart s).symm
  rw [M.red_aevalAeval, reduceCoeffs2, ← homogenizedDerivative_map, e1, e2]

private theorem mul_eq_of_common_factor {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem Core.exists_lifted_chart_data (h : Core x) {ξ υ : K} (hA : RealizesPlaneAtlas (firstCoeffs x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (WittTwo p k) A) (M : WittCurveModel p k K A) (z : A),
      M.base_proof = ξ ∧ M.red z = υ ∧ LiftedChartData x M z := by
  obtain ⟨witness, -, hy⟩ := hA.toIsPlaneAtlas.to_chart_system.base_chart_properties
  have e := reduce_equation x σ.baseChart
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := exists_witt_curve_model_of_simple_root (G := baseEquation x) (x := ξ) (y := υ)
    (by rw [e]; exact witness.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace LiftedChartData

variable (h : LiftedChartData x M z)
include h

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem is_separating_parameter2 : IsSeparatingElement k M.base_proof :=
  h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.base_chart_properties.2.1

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem red_section_zero_ne_zero (c : σ.Γ) : M.red (evaluatedSection x M.coord z (c, 0)) ≠ 0 := by
  rw [red_evaluated_section]
  intro e
  apply h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.ne_zero c
  simp only [chartTriple, baseSectionEval, normalizedEval, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem isUnit_section_zero (c : σ.Γ) : IsUnit (evaluatedSection x M.coord z (c, 0)) :=
  M.isUnitOfRedNeZero _ (h.red_section_zero_ne_zero c)

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem isUnit_eval_homogenized_derivative (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.homogenizedDerivative (equation2 x) (baseNumerator x) c)) := by
  refine M.isUnitOfRedNeZero _ ?_
  rw [red_eval_homogenized_derivative]
  intro e
  apply (h.realizes_atlas_of_plane_model.toIsPlaneAtlas.chart2 c).derivative_section_ne_zero
  rw [← h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.derivative_numerator_eval c, baseSectionEval, normalizedEval, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem section_ratio_mul_denominator (c : σ.Γ) (j : Fin 3) :
    evaluatedSection x M.coord z (c, j) * Ring.inverse (evaluatedSection x M.coord z (c, 0)) *
      aevalAeval M.coord z (baseNumerator x (σ.s c 0)) = aevalAeval M.coord z (baseNumerator x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (baseNumerator x (σ.s c 0)) = evaluatedSection x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.isUnit_section_zero c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem red_section_ratio (c : σ.Γ) (j : Fin 3) :
    M.red (evaluatedSection x M.coord z (c, j) * Ring.inverse (evaluatedSection x M.coord z (c, 0))) =
      σ.chartTriple M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c j /
        σ.chartTriple M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c 0 := by
  have hy := h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.base_chart_properties.2.2
  rw [map_mul, M.red_ring_inverse, red_evaluated_section, red_evaluated_section, ← div_eq_mul_inv]
  simp only [chartTriple, baseSectionEval, normalizedEval]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def chart2 (h : LiftedChartData x M z) (c : σ.Γ) : SeparatingPlaneChart M (evaluatedSection x M.coord z) where
  x := evaluatedSection x M.coord z (c, 1) * Ring.inverse (evaluatedSection x M.coord z (c, 0))
  y := evaluatedSection x M.coord z (c, 2) * Ring.inverse (evaluatedSection x M.coord z (c, 0))
  s := evaluatedSection x M.coord z (c, 0)
  G := equation2 x c
  Q a := chartNumerator x c (σ.s a.1 a.2) * unitWitness x c
  N := 4 * σ.chartDegree2 + 1
  monic := equation_monic x c
  aeval_eq_zero := (h.core.chart_transition_evaluation h.aeval_eq_zero (h.section_ratio_mul_denominator c 1) (h.section_ratio_mul_denominator c 2)
    (h.isUnit_section_zero c) (h.isUnit_eval_homogenized_derivative c)).1
  hSpanMem16 := Submodule.subset_span ⟨(c, 0), rfl⟩
  mulMemSpan := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.isUnit_section_zero c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  redNeZero := h.red_section_zero_ne_zero c
  hDerivative3 := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.chart_transition_evaluation h.aeval_eq_zero (h.section_ratio_mul_denominator c 1)
      (h.section_ratio_mul_denominator c 2) (h.isUnit_section_zero c) (h.isUnit_eval_homogenized_derivative c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.sectionWeight] at ha hs
    rw [map_mul]
    exact mul_eq_of_common_factor ha hs hU
  heightBound22 := by
    rw [h.red_section_ratio c 1, h.red_section_ratio c 2]
    exact (h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.isPlaneModel c).heightBound22
  is_separating_parameter2 := by
    rw [h.red_section_ratio c 1]
    exact h.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.is_separating_parameter2 c

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem chart_equation (c : σ.Γ) : (h.chart2 c).G = equation2 x c := rfl

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem red_chart_x (c : σ.Γ) : M.red (h.chart2 c).x =
    σ.chartX3 M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c :=
  h.red_section_ratio c 1

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem red_chart_y (c : σ.Γ) : M.red (h.chart2 c).y =
    σ.chartY3 M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c :=
  h.red_section_ratio c 2

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem base_chart_coordinates : (h.chart2 σ.baseChart).x = M.coord ∧ (h.chart2 σ.baseChart).y = z := by
  have ev : ∀ {B B' : (WittTwo p k)[X][Y]}, baseEquation x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.isUnit_section_zero σ.baseChart
  have e1 := ev h.core.hDividesDiff
  have e2 := ev h.core.hDivides6
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (baseNumerator x (σ.s σ.baseChart 1)) *
      Ring.inverse (aevalAeval M.coord z (baseNumerator x (σ.s σ.baseChart 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (baseNumerator x (σ.s σ.baseChart 0))) hu, mul_one]
  · show aevalAeval M.coord z (baseNumerator x (σ.s σ.baseChart 2)) *
      Ring.inverse (aevalAeval M.coord z (baseNumerator x (σ.s σ.baseChart 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (baseNumerator x (σ.s σ.baseChart 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem good_iff_chart_good_at (c : σ.Γ) (P : Place2 k K) : (h.chart2 c).Good P ↔
    σ.chartGoodAt M.base_proof (M.red z) (equation2 (firstCoeffs x)) (baseNumerator (firstCoeffs x)) c P := by
  rw [SeparatingPlaneChart.Good, h.red_chart_x, h.red_chart_y, h.chart_equation, reduce_equation]

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem exists_triangular_factorization (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (baseNumerator x s) =
    aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, hWitness⟩ := h.core.chart_transition_evaluation h.aeval_eq_zero (h.section_ratio_mul_denominator c 1)
    (h.section_ratio_mul_denominator c 2) (h.isUnit_section_zero c) (h.isUnit_eval_homogenized_derivative c)
  exact ⟨κ, hκ, hWitness⟩

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem chart_x_transition (c c' : σ.Γ) :
    (h.chart2 c').x * aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s c' 0)) =
      aevalAeval (h.chart2 c).x (h.chart2 c).y (chartNumerator x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, hWitness⟩ := h.exists_triangular_factorization c
  have h0 := hWitness (σ.s c' 0)
  have h1 := hWitness (σ.s c' 1)
  rw [σ.sectionWeight] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.section_ratio_mul_denominator c' 1

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem exists_good_chart (P : Place2 k K) : ∃ c, (h.chart2 c).Good P := by
  rcases h.realizes_atlas_of_plane_model.toIsPlaneAtlas.cover P with hP | hP
  · exact ⟨_, (h.good_iff_chart_good_at _ P).2 hP⟩
  · exact ⟨_, (h.good_iff_chart_good_at _ P).2 hP⟩

theorem point_condition_of_chart_cover (P : Place2 k K) : M.HasLocalDifferentialWitness (evaluatedSection x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.exists_good_chart P
  exact hc.point_condition_of_chart_cover h.is_separating_parameter2

theorem nonempty_of_separating_chart_cover : Nonempty (RegularLiftFamily M (evaluatedSection x M.coord z)) :=
  ArithmeticCore.FrobeniusProjectiveFiltration.nonempty_of_separating_chart_cover fun P => by
    obtain ⟨c, hc⟩ := h.exists_good_chart P
    exact hc.exists_regular_lift

end LiftedChartData

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
