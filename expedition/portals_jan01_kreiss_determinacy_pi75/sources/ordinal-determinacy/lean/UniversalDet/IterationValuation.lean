import UniversalDet.IterationVal
import UniversalDet.SearchForcing

/-! Raw name valuation agrees with the transitive-extension
valuation in the search-tree interface. -/
namespace UniversalDet.Iteration
open ZFSet Search.Code
noncomputable section
variable {M V G t : Z} {f : Z → Z}

theorem valuation_eq (h : Valuation M V G f) (hm : M.IsTransitive) (ht : t ∈ M) :
    f t = val G t := by
  induction t using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h t ih =>
    ext x
    rw [h.recurses _ ht,mem_val_ground hm ht]
    constructor
    · rintro ⟨u,hu,p,hp,hup,rfl⟩
      exact ⟨u,hu,p,hp,hup,(ih u (first_lower hup) hu).symm⟩
    · rintro ⟨u,hu,p,hp,hup,rfl⟩
      exact ⟨u,hu,p,hp,hup,ih u (first_lower hup) hu⟩

theorem valuation_iff (hm : M.IsTransitive) :
    Valuation M V G (val G) ↔ ∀ x, x ∈ V ↔ ∃ t ∈ M, val G t = x :=
  ⟨Valuation.universe_eq,fun h => ⟨fun _ ht _ => mem_val_ground hm ht,h⟩⟩

theorem raw_valuation (h : Valuation M V G f) (hm : M.IsTransitive) :
    Valuation M V G (val G) := by
  apply (valuation_iff hm).mpr
  intro x
  rw [h.universe_eq]
  apply exists_congr
  intro y
  exact and_congr_right fun hy => by rw [valuation_eq h hm hy]

end
end UniversalDet.Iteration
