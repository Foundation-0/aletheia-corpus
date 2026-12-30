import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.IdealCovering

namespace AbcNumberFields.DegreeFree
open NumberField Module NumberField.mixedEmbedding

private lemma coverRadius_pos (F : Type) [Field F] [NumberField F] : 0 < coverRadius F := by
  unfold coverRadius
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem balancedElement : BalancedElement := by
  intro F _ _ I N hI hN hnorm
  set μ := coverRadius F
  have hμ : 0 < μ := coverRadius_pos F
  obtain ⟨u, hu, hclose⟩ := idealCovering F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := hclose w
  constructor <;> linarith

end AbcNumberFields.DegreeFree
