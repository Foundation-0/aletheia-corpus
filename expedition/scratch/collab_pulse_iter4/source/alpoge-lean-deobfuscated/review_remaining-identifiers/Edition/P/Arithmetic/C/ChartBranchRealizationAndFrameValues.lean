/- Reading edition
Constructs compatible curve realizations and derives pluricanonical basis properties,
separating line coordinates, scaled frame identities, trace compatibility, and explicit
branch formulas.
-/

module
public import P.Arithmetic.C.ChartGeneratorChangeIdentities
public import P.Arithmetic.B.BranchConditionsFromFrameIdentities
public import P.Arithmetic.R.RectangleCoreAtlasAndPoleDivisor

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

structure RectangleRealization {σ : RectangleRepresentation} {k : Type} [Field k] [IsAlgClosed k] (x : σ.ChartParameterIndex → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : hasGraphSizeBound k K]
  ξ : K
  υ : K
  realizes_atlas_of_plane_model : RectangleRepresentation.RealizesPlaneAtlas x ξ υ

attribute [instance] RectangleRealization.field RectangleRealization.algebra RectangleRealization.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : RectangleRepresentation} {x : σ.ChartParameterIndex → k} (C : RectangleRealization x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem RectangleRepresentation.Core.exists_compatible_realization2 {σ : RectangleRepresentation} {x : σ.ChartParameterIndex → k} (h : RectangleRepresentation.Core x)
    (hk : NonzeroNatCastsThrough k σ.chartDegree2) : Nonempty (RectangleRealization x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.exists_specialized_equation_model hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, realizes_atlas_of_plane_model := h.realizes_atlas_of_plane_model hk hc }⟩

theorem nonzero_nat_casts_of_lt_char (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : NonzeroNatCastsThrough k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace ChartBranchData

variable {s : WeightedBasisSetup} (b : ChartBranchData s k) (C : RectangleRealization b.core)

def basisValue (i : WeightedBasisIndex s.σ.g) : C.K :=
  s.σ.sectionValue3 C.ξ C.υ (RectangleRepresentation.equation2 b.core) (RectangleRepresentation.baseNumerator b.core) (s.basis i)

abbrev chartX2 (c : s.σ.Γ) : C.K := s.σ.chartX3 C.ξ C.υ (RectangleRepresentation.equation2 b.core) (RectangleRepresentation.baseNumerator b.core) c

abbrev chartY2 (c : s.σ.Γ) : C.K := s.σ.chartY3 C.ξ C.υ (RectangleRepresentation.equation2 b.core) (RectangleRepresentation.baseNumerator b.core) c

def lineParameter2 (η : s.LineIndex) : C.K := aeval (b.chartX2 C (s.lineChart η)) (b.coordPoly3 η)

def lineDenominatorValue (η : s.LineIndex) : C.K :=
  aevalAeval (b.chartX2 C (s.lineChart η)) (b.chartY2 C (s.lineChart η)) (b.auxiliaryNumerator2 η)

def extendedFrameValues (sc : ExtendedBasisIndex s.σ.g → k) (η : s.LineIndex) : ExtendedBasisIndex s.σ.g → C.K :=
  (b.eventual_base_mem sc η).value2 (b.chartX2 C (s.lineChart η)) (b.chartY2 C (s.lineChart η))

abbrev branchParameter : C.K := aeval C.ξ (BranchSetup.branchPolynomial b.branch)

theorem base_parameter_separating : IsSeparatingElement k C.ξ :=
  C.realizes_atlas_of_plane_model.toIsPlaneAtlas.to_chart_system.base_chart_properties.2.1

theorem two_le_genus : 2 ≤ genus2 k C.K :=
  C.realizes_atlas_of_plane_model.genusEq ▸ s.σ.two_le

theorem chart_plane_model (c : s.σ.Γ) : IsPlaneModel (b.chartX2 C c) (b.chartY2 C c) (b.equation2 c) :=
  (C.realizes_atlas_of_plane_model.chart2 c).isPlaneModel

theorem chart_derivative_ne_zero (c : s.σ.Γ) : aevalAeval (b.chartX2 C c) (b.chartY2 C c) (derivative (b.equation2 c)) ≠ 0 :=
  (b.chart_plane_model C c).derivative_ne_zero_iff_separating.2 (C.realizes_atlas_of_plane_model.chart2 c).is_separating_parameter2

theorem basisValue_mem_pluricanonical (i : WeightedBasisIndex s.σ.g) : b.basisValue C i ∈ pluricanonicalSpace k C.ξ i.1.1 := by
  have hm := C.realizes_atlas_of_plane_model.mem (s.basis i)
  rw [s.basisWeight i] at hm
  exact hm

theorem basisValue_numerator_identity (c : s.σ.Γ) (i : WeightedBasisIndex s.σ.g) :
    aevalAeval (b.chartX2 C c) (b.chartY2 C c) (b.chartNumerator c (s.basis i)) * derivativeWrt k C.ξ (b.chartX2 C c) ^ i.1.1 =
      b.basisValue C i *
        aevalAeval (b.chartX2 C c) (b.chartY2 C c) (derivative (b.equation2 c)) ^ (i.1.1 * s.σ.chartDegree2) := by
  have hBasisValue := C.realizes_atlas_of_plane_model.value c (s.basis i)
  rw [s.basisWeight i] at hBasisValue
  have h0 := b.chart_derivative_ne_zero C c
  simp only [basisValue, hBasisValue, RectangleRepresentation.chartSectionEval, normalizedEval]
  field_simp

theorem extendedFrameValues_inr_true (sc : ExtendedBasisIndex s.σ.g → k) (η : s.LineIndex) :
    b.extendedFrameValues C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.lineDenominatorValue C η :=
  value_inr_true_eq_scaled_auxiliary

variable {b} (hb : b.Valid2)
include hb

private theorem basisValues_independent_and_span (w : PluricanonicalIndex s.σ.g) :
    (LinearIndependent k fun a => b.basisValue C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.basisValue C ⟨w, a⟩) = pluricanonicalSpace k C.ξ w.1 :=
  C.realizes_atlas_of_plane_model.section_values_linear_independent_and_span (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.basisWeight ⟨w, a⟩) (Fintype.card_fin _)

theorem Valid2.pluricanonical_le_span_basisValues (w : PluricanonicalIndex s.σ.g) :
    pluricanonicalSpace k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.basisValue C ⟨w, a⟩) :=
  (basisValues_independent_and_span C hb w).2.ge

theorem Valid2.basisValue_ne_zero (i : WeightedBasisIndex s.σ.g) : b.basisValue C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (basisValues_independent_and_span C hb w).1.ne_zero a

theorem Valid2.line_coordinate_separating (η : s.LineIndex) : IsSeparatingElement k (b.lineParameter2 C η) := by
  have hX := (C.realizes_atlas_of_plane_model.chart2 (s.lineChart η)).is_separating_parameter2
  refine (isSeparating_iff_derivative_ne_zero hX).2 ?_
  exact hb.derivation_substitution_ne_zero (b.chart_plane_model C _) (b.chart_derivative_ne_zero C _)
    (by rw [derivative_self hX]; exact one_ne_zero)

theorem Valid2.line_denominator_value_ne_zero (η : s.LineIndex) : b.lineDenominatorValue C η ≠ 0 :=
  hb.aeval_auxiliary_numerator_ne_zero (b.chart_plane_model C _) (b.chart_derivative_ne_zero C _)

theorem Valid2.extendedFrameValues_basis_identity (sc : ExtendedBasisIndex s.σ.g → k) (η : s.LineIndex) (i : WeightedBasisIndex s.σ.g) :
    b.extendedFrameValues C sc η (.inl i) * derivativeWrt k C.ξ (b.lineParameter2 C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.basisValue C i * b.lineDenominatorValue C η ^ i.1.1 :=
  hb.weighted_generator_derivation_eq (b.chart_plane_model C _) (b.chart_derivative_ne_zero C _) (derivativeWrt k C.ξ) i
    (b.basisValue_numerator_identity C _ i)

theorem Valid2.grade_exposed_of_table_compatible {sc : ExtendedBasisIndex s.σ.g → k} {η : s.LineIndex}
    {t : EquationTraceTable (ExtendedBasisIndex s.σ.g) s.traceExponentCount k} (ht : t.TableCompatibility (b.eventual_base_mem sc η) s.σ.chartDegree2 (s.lineDegree η)) :
    t.RealizesTraceTable (b.lineParameter2 C η) (b.extendedFrameValues C sc η) :=
  hb.published_result (b.chart_plane_model C _) ht

theorem Valid2.branch_conditions : s.β.BranchConditions C.ξ
    (s.σ.sectionValue3 C.ξ C.υ (RectangleRepresentation.equation2 b.core) (RectangleRepresentation.baseNumerator b.core)) (BranchSetup.branchPolynomial b.branch)
    b.value2 :=
  hb.branch.branch_conditions C.realizes_atlas_of_plane_model

theorem Valid2.branch_line_coordinate_eq (v : MarkedBranchSet (Fin s.β.r)) : b.lineParameter2 C (.inr v) =
    (b.branchParameter C - algebraMap k C.K (b.value2 v.1.2.1)) / algebraMap k C.K (b.value2 v.1.2.2 - b.value2 v.1.2.1) := by
  have hx : b.chartX2 C (s.lineChart (.inr v)) = C.ξ := C.realizes_atlas_of_plane_model.xEq
  rw [lineParameter2, hx, aeval_branch_substitution_eq_ratio hb.branch]

theorem Valid2.branch_line_multiplier_eq (v : MarkedBranchSet (Fin s.β.r)) :
    b.lineDenominatorValue C (.inr v) = aeval (b.lineParameter2 C (.inr v)) (markedSetPolynomial (Difference.differenceRatio b.value2) v) := by
  rw [lineDenominatorValue, aeval_branch_auxiliary_eq, branch_ratio_polynomial_eq hb.branch, lineParameter2]

end ChartBranchData

end ArithmeticCore.FrobeniusProjectiveFiltration
