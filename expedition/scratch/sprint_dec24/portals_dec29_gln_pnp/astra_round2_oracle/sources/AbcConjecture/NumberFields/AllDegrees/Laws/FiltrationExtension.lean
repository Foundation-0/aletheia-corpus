import AbcConjecture.NumberFields.AllDegrees.Laws.SumMeetStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace ExtensionLaw

variable (A : Host)

theorem extendFiltration_step (y : A.A₀.M.F) (a : ℝ) : (A.B.extendFiltration y).step a = A.B.ext (y.step a) := rfl

theorem finite_extendFiltration {y : A.A₀.M.F} (hy : A.A₀.Fin' y) : A.Fin' (A.B.extendFiltration y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [extendFiltration_step]
    exact A.B.ext_word _ (hy.2 a)

theorem isIntegerLabel_extendFiltration {y : A.A₀.M.F} {R : ℕ} (h : HarderNarasimhan.IsIntegerLabel y R) : HarderNarasimhan.IsIntegerLabel (A.B.extendFiltration y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (Fil.map_bot_of_val A.B.ext A.B.ext_length)⟩

theorem height_extendFiltration {y : A.A₀.M.F} (hy : A.A₀.Fin' y) : A.D (A.B.extendFiltration y) = A.d₀.D y := by
  simp only [Host.D, Degree.D, Host.deg, extendFiltration_step]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => A.dg.deg_ext _ (hy.2 a))

end ExtensionLaw

theorem extensionLaw : ExtensionLaw := fun A _ _ hy h =>
  ⟨ExtensionLaw.finite_extendFiltration A hy, ExtensionLaw.isIntegerLabel_extendFiltration A h, (ExtensionLaw.height_extendFiltration A hy).le⟩

end AbcNumberFields.DegreeFree.Laws
