/- Reading edition
Shows the identity component of the automorphism set is a closed, locally compact
topological group, then uses Haar measure to produce an invariant measure under the
closedness framework hypotheses.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
set_option autoImplicit false

noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Metric

section TraceDescent
variable (D : Datum2)

theorem isUnit_det_of_mem_component {g : SquareMatrix D.n ℝ} (hg : g ∈ FrameworkConditions D) : IsUnit g.det := by
  have h : g ∈ {g : SquareMatrix D.n ℝ | hasFamilySizeWithAdvice D g} := connectedComponentIn_subset {g : SquareMatrix D.n ℝ | hasFamilySizeWithAdvice D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem one_mem_component2 : (1 : SquareMatrix D.n ℝ) ∈ FrameworkConditions D := by
  apply mem_connectedComponentIn
  show hasFamilySizeWithAdvice D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev ComponentGroup : Type := {g : SquareMatrix D.n ℝ // g ∈ FrameworkConditions D}

variable [hG : Fact QuadraticFieldExtensionBound]
include hG

theorem component_isClosed : IsClosed (FrameworkConditions D) := (hG.out D).1

theorem inv_mem_component2 {g : SquareMatrix D.n ℝ} (hg : g ∈ FrameworkConditions D) : g⁻¹ ∈ FrameworkConditions D := ((hG.out D).2.2.1 g hg).2.1

theorem mul_mem_component2 {g h : SquareMatrix D.n ℝ} (hg : g ∈ FrameworkConditions D) (hh : h ∈ FrameworkConditions D) : g * h ∈ FrameworkConditions D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance instGroupComponentGroup : Group (ComponentGroup D) where
  mul a b := ⟨a.1 * b.1, mul_mem_component2 D a.2 b.2⟩
  one := ⟨1, one_mem_component2 D⟩
  inv a := ⟨a.1⁻¹, inv_mem_component2 D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (isUnit_det_of_mem_component D a.2))

instance instTopGroupComponentGroup : IsTopologicalGroup (ComponentGroup D) where
  continuous_mul := by
    show Continuous fun p : ComponentGroup D × ComponentGroup D => (⟨p.1.1 * p.2.1, mul_mem_component2 D p.1.2 p.2.2⟩ : ComponentGroup D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : ComponentGroup D => (⟨a.1⁻¹, inv_mem_component2 D a.2⟩ : ComponentGroup D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : ComponentGroup D, a.1.det ≠ 0 := fun a => (isUnit_det_of_mem_component D a.2).ne_zero
    have he : (fun a : ComponentGroup D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance instLocallyCompactComponentGroup : LocallyCompactSpace (ComponentGroup D) := by
  haveI : LocallyCompactSpace (SquareMatrix D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (component_isClosed D).locallyCompactSpace

theorem exists_invariant_measure : ∃ ν, isInvariantGroupMeasure D ν := by
  letI : MeasurableSpace (ComponentGroup D) := borel _
  haveI : BorelSpace (ComponentGroup D) := ⟨rfl⟩
  let μ : Measure (ComponentGroup D) := Measure.haar
  let f : ComponentGroup D → hasGraphSizeBound D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hContDist : Continuous fun g : hasGraphSizeBound D.n => domainSeparation D D.y₀ (of g *ᵥ D.y₀) := by
    have hContDiff : Continuous fun g : hasGraphSizeBound D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact hContDiff.dotProduct (continuous_const.matrix_mulVec hContDiff)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((FrameworkConditions D)ᶜ : Set (hasGraphSizeBound D.n)) := (component_isClosed D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ fun g : hasGraphSizeBound D.n => (h * of g : SquareMatrix D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := hasGraphSizeBound D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : ComponentGroup D => (⟨h, hh⟩ : ComponentGroup D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : ComponentGroup D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : hasGraphSizeBound D.n | domainSeparation D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le hContDist continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : ComponentGroup D | domainSeparation D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (hContDist.comp hfc) continuous_const
      have h1 : (1 : ComponentGroup D) ∈ {a : ComponentGroup D | domainSeparation D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show domainSeparation D D.y₀ ((1 : SquareMatrix D.n ℝ) *ᵥ D.y₀) < r
        simpa [domainSeparation, hPolar] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : domainSeparation D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show domainSeparation D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (component_isClosed D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : hasGraphSizeBound D.n | domainSeparation D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ FrameworkConditions D | domainSeparation D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end TraceDescent

theorem invariant_measure_exists_of_closed : liftStatement := by
  intro hG D
  haveI : Fact QuadraticFieldExtensionBound := ⟨hG⟩
  exact exists_invariant_measure D

end PureShimura2.SubdataAndModularForms
