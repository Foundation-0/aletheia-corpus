/- Reading edition
Identifies generic fibre steps with images of section spaces under evaluation and
expresses the degree invariant of an integral filtration as a finite sum.
-/

module

public import P.ZeroEstimates.F.FiltrationStepTransitionMatrixAndEval
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.S.SupportReductionDefectBounds
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

variable {A : ArithmeticModel} {k : ℕ}

def toGradedData (E : ArithmeticModel.IntegralSupportData A k) (R : Fin k → ℕ) (h : ∀ v, LocalModels.IsIntegerStep (E.z v) (R v)) :
    LocalModels.Data2 A.M k where
  g := E.g
  det := E.det
  pairwise_first_rows_independent := E.pairwise_first_rows_independent
  z := E.z
  R := R
  int := h

theorem graded_generic_fiber_eq (E : ArithmeticModel.IntegralSupportData A k) (R : Fin k → ℕ) (h : ∀ v, LocalModels.IsIntegerStep (E.z v) (R v))
    (h₀ : E.IsAdapted (0, 1)) : (toGradedData E R h).eval2 (0, 1) = E.eval2 (0, 1) := by
  have h₀' : (toGradedData E R h).IsAdapted (0, 1) := h₀
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀', ← LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀]
  have key := LocalModels.support_genericFiber_reindex_translate E.toData2 (toGradedData E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [toGradedData]⟩) (fun v => by simp [toGradedData])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem graded_sections_eq_scaled_sections (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, LocalModels.IsIntegerStep (E.z v) (n * s v)) (e : ℕ) :
    (toGradedData E (fun v => n * s v) h).sectionSubmodule e = jointVertexSub E s n e := by
  simp only [LocalModels.Data2.sectionSubmodule, jointVertexSub, vertexSymPowSub, toGradedData]
  push_cast
  rfl


theorem generic_fiber_step_eq_map_eval_row (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, LocalModels.IsIntegerStep (E.z v) (n * s v)) (j : ℕ) :
    (E.eval2 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) (j + 1)) (jointVertexSub E s n (j + 1)) := by
  have h₀' : (toGradedData E (fun v => n * s v) h).IsAdapted (0, 1) := h₀
  have key := SupportReduction.eval_step_eq_map_evalRow (toGradedData E (fun v => n * s v) h) h₀' j
  rw [graded_generic_fiber_eq E _ h h₀, graded_sections_eq_scaled_sections] at key
  have hRadiusLe7 : ((toGradedData E (fun v => n * s v) h).degree2 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [LocalModels.Data2.degree2, toGradedData, Finset.mul_sum]
  rw [hRadiusLe7] at key
  exact key

theorem map_eval_row_sections_eq_generic_fiber_step (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : IsCommonStepApproximation E s W) {N : ℕ} (hN : ∀ v, LocalModels.IsIntegerStep (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) e) (jointVertexSub E s ((N : ℤ) - t) e) =
        (E.eval2 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (generic_fiber_step_eq_map_eval_row E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have hOffsetEstimate := map_eval_row_sections_succ_eq E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at hOffsetEstimate
    rw [← hOffsetEstimate, ih (by omega)]
    congr 1
    push_cast
    ring

theorem genericFiber_isFiniteBasic (E : ArithmeticModel.IntegralSupportData A k) : A.isFiniteBasic (E.eval2 (0, 1)) :=
  ArithmeticModel.finite_basic_data_fiber E.toData2 E.fin ((0 : ℚ), (1 : ℚ))

theorem genericFiber_isIntegerStep (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, LocalModels.IsIntegerStep (E.z v) (m * s v)) : LocalModels.IsIntegerStep (E.eval2 (0, 1)) (m * ∑ v, s v) := by
  have key := LocalModels.Data2.supportFiltration_eval_boundedBy (toGradedData E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (toGradedData E (fun v => m * s v) hm).IsAdapted (0, 1) := h₀
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀', graded_generic_fiber_eq E _ hm h₀] at key
  have hRadiusLe7 : (toGradedData E (fun v => m * s v) hm).degree2 = m * ∑ v, s v := by
    simp [LocalModels.Data2.degree2, toGradedData, Finset.mul_sum]
  rwa [hRadiusLe7] at key

theorem degree_eq_neg_sum_step_degrees2 (d : DegreeTheory A) {y : A.M.F} (hy : A.isFiniteBasic y) {R : ℕ} (hR : LocalModels.IsIntegerStep y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.adjustedD_triv, d.adjustedD_eq_neg_sum (ArithmeticModel.LocalPointData.triv A) hy hR]
  simp [d.adjustedDegree_triv]

end ZeroEstimates
