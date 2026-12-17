/- Reading edition
Proves that bounded projection data with height bounded coordinates yields a bounded
height relation over a number field extension of bounded degree.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.D.DefinableCoefficientDescent
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.E ProjectiveVarieties2.B Set Module

theorem projection_height_model : CoreFoundations → ProjectionHeightModel := by
  intro o
  obtain ⟨q, hqComputable, hq⟩ := o.directionAux
  refine ⟨_, PrimitiveElement2.computable_comp3 o.addClosure hqComputable, ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨weightedColumnBlocks, R₀, _, _, x₀, hx0, -, interp, -⟩ ⟨e, -, χ, a, f, hChiNeZero, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := PrimitiveElement2.exists_common_field_extension (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, hRoot, hSimple⟩ := PrimitiveElement2.exists_descent_of_supported o.interpolationInput hχ
  have numFieldL := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.areaExport N d K R₀ J G x₀ weightedColumnBlocks.1 hx0).2.2.2 L (algebraMap K L)
  obtain ⟨hUp, -⟩ := up R j interp li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have hGen := g₂ n d 0 0 weightedColumnBlocks
  have mm : ∀ (M : ℕ) (P : Poly2 M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have hMapComp : quarterMin (algebraMap K ℂ) G = quarterMin (algebraMap L ℂ) (quarterMin (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : Poly2 M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [hMapComp] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : On2 (gen (quarterMin (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.areaExport N d L R J _ _ hGen.1 hUp).1.1
  obtain ⟨t, t₁, t₂⟩ := PrimitiveElement2.form_homogeneous_quotient (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) hUp.1.1 hUp.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((PrimitiveElement2.vanishing_characterization o.toDirectionsIncluded hGen.2.1 H).2 u)) (fun H m u z => (PrimitiveElement2.vanishing_characterization o.toDirectionsIncluded hGen.2.1 H).1 ((hUp.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  refine ⟨L, R, inferInstance, numFieldL, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, hUp.2⟩, t₁, fun z => hChiNeZero (by rw [z, map_zero]), t₂,
    (hRoot.trans ((by omega : k ≤ s + 2).trans (Nat.le_mul_of_pos_right _ pos))).trans (Nat.le_add_right _ _),
    fun α => PrimitiveElement2.le_mul_of_le_mul_add_sum (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (hSimple α))⟩
  · exact ((finrank_mul_finrank ℚ K L).ge.trans (Nat.mul_le_mul (by omega) dg)).trans (Nat.le_add_right _ _)
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact hUp.1.2 H m u
end ProjectiveVarieties2.C
