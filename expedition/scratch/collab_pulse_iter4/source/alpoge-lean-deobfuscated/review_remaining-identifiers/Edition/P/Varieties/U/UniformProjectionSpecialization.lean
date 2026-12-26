/- Reading edition
Constructs ring homomorphisms from subrings that extend specializations of generic
coordinates, and combines them to obtain projection polynomials uniformly across
specializations of a family.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.S.SpreadingOutProjectiveRelations
import P.Varieties.U.UniversalHomogeneousFamilySpecialization
import P.Varieties.I.IntegralLiftsAndNondegenerateSpreading
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial ProjectiveVarieties2.B

theorem ExtensionCriterion.exists_subring_extension_of_ker_le {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem ExtensionCriterion.specialization_extends {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (hFinite50 : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), IsSpecialization2 y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := hFinite50.fintype
  obtain ⟨u, a, u0, ha⟩ := AffineChartSpecialization.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, hYInv, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', hYInvAlt, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := ExtensionCriterion.exists_subring_extension_of_ker_le (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (AffineChartSpecialization.specialization_extends u s hYInv hYInvAlt)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, hYInv, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem ExtensionCriterion.subring_specialization_descent {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), IsSpecialization2 y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, hFinite50, hT⟩ := SpreadingOut3.spec z
  obtain ⟨u, u0, h⟩ := ExtensionCriterion.specialization_extends top hFinite50
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := ExtensionCriterion.exists_subring_extension_of_ker_le (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem ExtensionCriterion.aeval_comp_ringHom4 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem uniform_projection_polynomial_of_inputs : GeometricHypotheses → uniformProjectionInFamilies := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw hHyp tr hTrSpec
  obtain ⟨t, χ, t1, t2, hChiSpec⟩ := o.fieldData5 n p _ R' _ tr hTrSpec
  obtain ⟨T, hFinite50, hT⟩ := o.twistExport N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) hHyp t1 hChiSpec
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := hFinite50.to_subtype
  obtain ⟨v, hvInv⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := ExtensionCriterion.subring_specialization_descent (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, hg1Spec, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, hPsiSpec, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, hMuSpec, hNuSpec⟩ := UniversalCoefficientFamily.exists_compatible_specialization_homs (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => hPsiSpec (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, hR2Spec⟩, up⟩ := (o.areaExport N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have hUp := (up R₂ j g2 hR2Spec).1
  have hMapEq : quarterMin ψ (quarterMin μ G) = quarterMin (algebraMap F (AlgebraicClosure F)) (eval2 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have hMapComp : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) hMuSpec)
  obtain ⟨t', htBound, htSpec⟩ := hT A (quarterMin μ G) (map ν χ) _ R₂ ψ _ (fun z m => hPsiSpec (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) hMapComp (hMapEq.symm ▸ hUp)
  have hMapNe : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← hMapComp, coeff_map] at hvInv
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, hPsiSpec (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext hvInv)).trans (map_one ψ)))⟩
  rw [map_map, hNuSpec.trans (ExtensionCriterion.aeval_comp_ringHom4 _ _), ← map_map] at htSpec hMapNe
  have hGenSpec : BirationalCase2.IsHomogeneousGenericPoint (hom_isSaturated (gen (quarterMin (algebraMap F (AlgebraicClosure F)) (eval2 G y')))) (j ∘ x₁) := ⟨hUp.1.2, hUp.2⟩
  rw [((o.gen N F _ (eval2 G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at hGenSpec
  exact ⟨fun z => hMapNe ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', hGenSpec, hR2Spec.2.2.trans hg1Spec, htBound, htSpec⟩

end ProjectiveVarieties2.D
