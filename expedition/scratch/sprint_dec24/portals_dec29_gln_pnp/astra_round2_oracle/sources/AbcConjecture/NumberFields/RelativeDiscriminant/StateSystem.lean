import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Jacobian
import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Size

namespace AbcNumberFields.Relative
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four SystemOfState

theorem stateSystem : StateSystem := by
  intro k _ _ d g e N 𝓛 c a v ξ he heg hg hS hv hξ ha
  have hr : 𝓛.s + rank 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (NotFree 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (NonzeroIndex a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [rank, Extra, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (locus 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (locus 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨rank 𝓛 a ξ, locus 𝓛 a ξ, c, point 𝓛 a ξ, tangent 𝓛 a ξ v, tangent 𝓛 a ξ v,
    fun z => .inr ((enum 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    locus_size 𝓛 a ξ hg heg hξ, rfl, ?_, rfl, fun z => ⟨by simp [point, extraValue], fun j => by
      simp [tangent, extraTangent]⟩, exists_bounded_value 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := point_ne_zero ξ ha
      zero := fun i => evalAt_system ξ c hS (enum 𝓛 a ξ i)
      jacobian_ne := aeval_jacobian_ne_zero ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => coordDeriv_system_tangent ξ c hv i (enum 𝓛 a ξ m)
      dual' := fun i j => rfl
      tangent' := fun i => ⟨fun m => coordDeriv_system_tangent ξ c hv i (enum 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end AbcNumberFields.Relative
