import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

namespace AbcNumberFields.E.Rep.RepresentativeProofs.ZetaEquivariant
open AbcNumberFields.E AbcNumberFields.E.Rep

theorem equiZeta : ZetaEquivariant := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.isZeta P hP).equi E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.equi E a g hU

theorem equiZeta_of : ZetaEquivariantOf := fun _ _ => equiZeta

end AbcNumberFields.E.Rep.RepresentativeProofs.ZetaEquivariant
