/- Reading edition
For a point with adapted expansion data, shows the next section level meets the evaluation
row kernel exactly in the image of the previous level under the shift matrix.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.S.SectionFiltrationFromData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace SectionShift
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem sections_succ_inf_comap_eq_map_shift {k : ℕ} (E : h.ExpansionData k) {x : L} (hp : E.IsAdapted (x, 1)) (j : ℕ) :
    E.sectionSubmodule (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).comap2 (LocalModels.evalRow (x, (1 : L)) (j + 1)) =
      (E.sectionSubmodule j).map (LocalModels.shiftMatrix (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have hGradedAux := LocalModels.comap_evalRow_bot_eq_map_shiftMatrix (M := h.W.M) hp0 j
  have hAdapted : E.IsAdapted (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [LocalModels.Data2.ratio_scalar_descends, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have hAdaptedApply := E.toData2.sections_comap_linear (α := (1 : L)) (β := -x) (by simpa using hAdapted) j
  rw [hGradedAux, ← hAdaptedApply]
  apply Subtype.ext
  change (E.sectionSubmodule (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.sectionSubmodule (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end SectionShift
end ZeroEstimates.Field
