import Mathlib

namespace OAI.EuclideanRamsey
open scoped TensorProduct
noncomputable section

theorem extend_additive {G F V : Type} [AddCommGroup G] [AddCommGroup F]
    [AddCommGroup V] [Module ℚ V] (e : G →+ F) (p : G →+ V)
    (h : ∀ x, e x = 0 → p x = 0) : ∃ f : F →+ V, ∀ x, f (e x) = p x := by
  let : DivisibleBy V ℤ := {
    div := fun v n => (n : ℚ)⁻¹ • v
    div_zero := by simp
    div_cancel := by
      intro n a hn
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hn)] }
  let p' := QuotientAddGroup.lift e.ker p (show e.ker ≤ p.ker from h)
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible V).extension_property_addMonoidHom
    _ (QuotientAddGroup.kerLift_injective e) p'
  exact ⟨f, fun x => DFunLike.congr_fun hf (QuotientAddGroup.mk x)⟩

theorem tensor_zero_product {F R ι : Type} [AddCommGroup F] [Module ℚ F]
    [CommRing R] [Algebra ℚ R] [Fintype ι] (x y : ι → F) (f : F →+ R)
    (h : ∑ i, x i ⊗ₜ[ℚ] y i = 0) : ∑ i, f (x i) * f (y i) = 0 := by
  let L := f.toRatLinearMap
  have he := congrArg ((LinearMap.mul' ℚ R).comp (TensorProduct.map L L)) h
  simpa only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    map_zero] using! he

end
end OAI.EuclideanRamsey
