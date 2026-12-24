/- Reading edition
Shows that nondegenerate sampling from a finite product of integer boxes yields the
product law and constructs samples avoiding prescribed coordinates.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxesPart2
import P.PrimeCoordinates.R.RenamingGroupFixedProjection

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels ArithmeticCore.E

open Classical in
theorem map_box_int_cast_eq_pi {τ : Type} [Fintype τ] {w : τ → ℝ} {E : SampleDomain → ∀ β, PiMeasureBox.box (w β)}
    (hE : AuxiliaryTheory.PrimeCoordinates.Uniform2 E) :
    pairConsistencyIndicator.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => uniformExpIntervalMeasure (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_of_local (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [PiMeasureBox.box_measure_singleton]
  by_cases hx : ∀ β, x β ∈ PiMeasureBox.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : pairConsistencyIndicator.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem exists_disjoint_box_family : freshProductFamilyExistence := by
  intro τ _ I w
  have : Nonempty (∀ β, PiMeasureBox.box (w β)) := ⟨fun β => ⟨0, PiMeasureBox.zero_mem_box _⟩⟩
  obtain ⟨E, J, hd, hE, hJSpec⟩ := AuxiliaryTheory.PrimeCoordinates.EventMeasure.exists_nondegenerate_disjoint_support (∀ β, PiMeasureBox.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, map_box_int_cast_eq_pi hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : PiMeasureBox.box (w β)) : ℤ)) (hJSpec h)

end ArithmeticCore.E.CoordIndex
