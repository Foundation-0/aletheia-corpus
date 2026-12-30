module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Density

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Filter Topology

theorem imageNearOf_holds : ImageNearOf := by
  intro hImage hSmallSpreadSmallDefect B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := hImage B A ι hι h hh
  obtain ⟨y, hyu, hy⟩ := hSmallSpreadSmallDefect B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (hyu n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end AbcNumberFields.ThetaHeights
