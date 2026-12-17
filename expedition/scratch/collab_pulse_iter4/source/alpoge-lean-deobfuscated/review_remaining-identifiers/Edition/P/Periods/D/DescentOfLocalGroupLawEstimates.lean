/- Reading edition
Proves that local group law estimates pull back along field homomorphisms and derives the
required local law from estimates over compatible local subrings of ℂ.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality
import P.Periods.L.LocalRingExtensionsAndEmbeddings
import P.AdditionalResults.S.SchemeSectionEvalAndCoords

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField MvPolynomial Torsion5 TensorProduct

theorem IntegralReductionModel.comap2 {K : ComplexSubfield} {A : AbelianVariety3 K} {ι F Ω : Type} [Field F] [Field Ω] {c : importedCharts A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : IntegralReductionModel c O π (ψ.comp i) T) :
    IntegralReductionModel c O π i (T.comap ψ) := by
  let c' : ProjectiveCoordCover A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, IsContentGenerator (T.comap ψ) x 1 ↔ IsContentGenerator T (fun k => ψ (x k)) 1 := by simp [IsContentGenerator]
  have co : ∀ {P : CoordinateFamily A i} {x}, c.IsChartCoordinates P.schemeHom x →
      c.IsChartCoordinates (CoordinateFamily.map A ψ rfl P).schemeHom fun k => ψ (x k) := fun h => ProjectiveCoordCover.FieldInequalityAt.map c' ψ h
  refine ⟨fun P Q x y hx hy hxGen2 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx hxGen2 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 hxGen2) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.exists_coords_of_local_ring (P - Q).schemeHom
    obtain ⟨a, rfl⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul c' (co hz)).1 (map_sub (CoordinateFamily.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (ProjectiveCoordCover.FieldInequalityAt.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 hxGen2)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem local_group_law_of_complex_estimates : LocalLawFromComplexCase := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K AlgNumbers)).toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := nonempty_algHom_complex_of_countable K F
  have hw : w = AbelianVarietyArithmetic.ArithmeticAuxiliaries.embeddingPrime (E.e.comp (algebraMap K AlgNumbers)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := exists_common_local_extension ψ ⟨e, fun _ => rfl⟩ (S := padicValuationSubring E.e) hR (Subring.ext fun z =>
    (AbelianVarietyArithmetic.ArithmeticAuxiliaries.valuation_le_one_iff_norm_le_one (E.e.comp (algebraMap K AlgNumbers))).symm.trans (hw ▸ .rfl))
  exact .comap2 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end PeriodLatticeRealization
