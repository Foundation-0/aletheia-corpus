import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.ResidueGenerator
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.CharpolyRoot
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.Hensel
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.Generator
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.RootEmbedding
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.ResidueMapDetermined

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module Polynomial

theorem pairLift : PairLift := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJ, hJψ, hθ, hψθ, hgen⟩ := exists_theta P ψ hP
  obtain ⟨hr, hd⟩ := charpoly_mul_simple_root P ψ J θ hJ hJψ hθ hψθ hgen
  obtain ⟨β, hβ, hβ0⟩ := exists_witt_root P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := exists_ringHom_apply_eq P θ (natDegree_minpoly_eq_finrank P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, eq_of_apply_theta P _ ψ J θ hJ hθ hψθ hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, hβ0]

end AbcNumberFields.DegreeFree
