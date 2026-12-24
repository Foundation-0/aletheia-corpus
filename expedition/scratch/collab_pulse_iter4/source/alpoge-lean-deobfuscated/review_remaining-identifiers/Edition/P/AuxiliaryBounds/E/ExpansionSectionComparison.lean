/- Reading edition
Identifies the sections of the integer-radius data with the jointly cut subspaces and
expresses each step of the generic fiber as the image of such a subspace under an
evaluation row map.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.Auxiliary.S.SupportReductionDefectBounds
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
namespace SectionComparison2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

def withRadii (E : h.ExpansionData k) (R : Fin k → ℕ) (hR : ∀ v, LocalModels.IsIntegerStep (E.z v) (R v)) : LocalModels.Data2 h.W.M k where
  g := E.g
  det := E.det
  pairwise_first_rows_independent := E.pairwise_first_rows_independent
  z := E.z
  R := R
  int := hR

theorem generic_fiber_with_radii_eq2 (E : h.ExpansionData k) (R : Fin k → ℕ) (hR : ∀ v, LocalModels.IsIntegerStep (E.z v) (R v))
    (h₀ : E.IsAdapted (0, 1)) : (withRadii E R hR).eval2 (0, 1) = E.eval2 (0, 1) := by
  have h₀' : (withRadii E R hR).IsAdapted (0, 1) := h₀
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀', ← LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀]
  have key := LocalModels.support_genericFiber_reindex_translate E.toData2 (withRadii E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [withRadii]⟩) (fun v => by simp [withRadii])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem sections_eq_jointVertexSub (E : h.ExpansionData k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, LocalModels.IsIntegerStep (E.z v) (n * s v)) (e : ℕ) :
    (withRadii E (fun v => n * s v) hR).sectionSubmodule e = jointVertexSub E s n e := by
  simp only [LocalModels.Data2.sectionSubmodule, jointVertexSub, vertexSymPowSub, withRadii]
  push_cast
  rfl

theorem genericFiber_step_eq_map_jointVertexSub (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, LocalModels.IsIntegerStep (E.z v) (n * s v)) (j : ℕ) :
    (E.eval2 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : L), (1 : L)) (j + 1)) (jointVertexSub E s n (j + 1)) := by
  have h₀' : (withRadii E (fun v => n * s v) hR).IsAdapted (0, 1) := h₀
  have key := SupportReduction.eval_step_eq_map_evalRow (withRadii E (fun v => n * s v) hR) h₀' j
  rw [generic_fiber_with_radii_eq2 E _ hR h₀, sections_eq_jointVertexSub] at key
  have hScaledSumCastEq : ((withRadii E (fun v => n * s v) hR).degree2 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [LocalModels.Data2.degree2, withRadii, Finset.mul_sum]
  rw [hScaledSumCastEq] at key
  exact key

end SectionComparison2
end ExpansionMatrix
end ZeroEstimates.Field
