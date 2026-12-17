/- Reading edition
Gives an explicit bound for projection heights. The proof checks that the
formula is computable using closure under addition, multiplication and
exponentiation together with the bound supplied by the core hypotheses.
-/

import P.Varieties.F.FinitenessReductionRoadmap
import P.Varieties.N.NaturalPowerBoundArithmetic
import P.Varieties.D.DefinableCoefficientDescent
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.C Set Module

namespace ProjectiveVarieties2.L

theorem projection_height_bound_of_foundations : CoreFoundations → projectionHeightBound := by
  intro o
  obtain ⟨q, hQSpec, hq⟩ := o.directionAux
  have ad := fun {f g} a b => ((o.addClosure f g).2 a b).1
  refine ⟨fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s + (q (s + 1) + (s + 1 + 1)),
    ad (C.PrimitiveElement2.computable_comp3 o.addClosure hQSpec) (ad (hQSpec.comp Computable.succ) (Computable.succ.comp Computable.succ)), ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨weightedColumnBlocks, R₀, _, _, x₀, hx0, -, interp, -⟩ ⟨e, -, χ, a, f, evalHom, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := C.PrimitiveElement2.exists_common_field_extension (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, hChiSpec, hChiRest⟩ := C.PrimitiveElement2.exists_descent_of_supported o.interpolationInput hχ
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
  obtain ⟨t, t₁, t₂⟩ := C.PrimitiveElement2.form_homogeneous_quotient (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) hUp.1.1 hUp.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((C.PrimitiveElement2.vanishing_characterization o.toDirectionsIncluded hGen.2.1 H).2 u)) (fun H m u z => (C.PrimitiveElement2.vanishing_characterization o.toDirectionsIncluded hGen.2.1 H).1 ((hUp.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  beta_reduce
  generalize (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) = E at pos dg ⊢
  have hELe : E ≤ (s + 2) * E := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨L, R, inferInstance, numFieldL, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, hUp.2⟩, t₁,
    fun z => evalHom (by rw [z, map_zero]), t₂, hChiSpec.trans ((GrowthBounds6.le_pow_self4 r2 k).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun α => (C.PrimitiveElement2.le_mul_of_le_mul_add_sum (A := 0) (s := s + finrank ℚ K) (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (hChiRest α))).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans b))⟩
  · exact (finrank_mul_finrank ℚ K L).ge.trans ((GrowthBounds6.segmentProfile (GrowthBounds6.le_two_mul_pow_one _) (dg.trans (GrowthBounds6.le_pow_self4 r2 E))).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact hUp.1.2 H m u
  · rw [zero_add]
    exact_mod_cast (GrowthBounds6.segmentProfile (GrowthBounds6.le_pow_self4 r2 _) (GrowthBounds6.ad r2 (GrowthBounds6.le_pow_self4 r2 s) (GrowthBounds6.le_two_mul_pow_one _))).trans (Nat.pow_le_pow_right (by omega) (by omega))

end ProjectiveVarieties2.L
