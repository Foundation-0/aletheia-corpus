/- Reading edition
Proves finiteness of Krull dimension, invariance of tangent realizations under group
isomorphism and soundness of the search for bounded abelian variety presentations.
-/

import P.AdditionalResults.A.AbelianVarietyEnumerationTransfer
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace AbelianVarietyEnumeration

open CategoryTheory AlgebraicGeometry MonObj NumberField Module AbelianVarietyGalois PeriodLatticeRealization PeriodEncodingEnumeration

def WellDefined2 (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (EquationEncoding (Fin n → ℚ)))) : Prop :=
  ∀ (K : Ground2) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, IsIntegralMultiplicationTable β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : AbelianVariety2 K, A.GoodReductionAwayFrom b δ ∧ QuotientRepresentation (β.equivFun.symm ·) x A

def DimensionAndSearchSoundness : Prop :=
  (∀ (F : Type) [Field F] (A : AbelianVariety2 F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : Ground2) (A : AbelianVariety2 K), topologicalKrullDim A.X.left = A.dim2 ∧ ∀ (B : AbelianVariety2 K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.TangentRealization o Z → A.TangentRealization o Z) ∧
    ∀ e C, WellDefined2 fun T => partialPeriodEncodings T e C

open Hypotheses.ComplexUniformization AbelianVarietyArithmetic.TorsionInertia AbelianVarietyArithmetic.ComplexPoints in
theorem exists_nat_krull_dim {F : Type} [Field F] (A : AbelianVariety2 F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := exists_etale_identity_chart ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((num_vars_le_ring_krull_dim C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (hasCompatibleGaloisLift C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', hZEq⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val hZEq, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.affine_open_ring_krull_dim_le θ y))

theorem krull_dim_eq_dimension {K : Ground2} (A : AbelianVariety2 K) : topologicalKrullDim A.X.left = A.dim2 := by
  obtain ⟨n, h⟩ := exists_nat_krull_dim A
  rw [AbelianVariety2.dim2, h]
  rfl

theorem sound (e C) : WellDefined2 fun T => partialPeriodEncodings T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = basisCombination2 β := funext fun v => by
    rw [basisCombination2, Basis.equivFun_symm_apply]
  have e₂ : basisCombination2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := exists_sound_output_complete_of_bound table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (uniformLevelHeightBound e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨toAbelianVariety6 A, good_reduction_away_iff_enumeration.2 k.1, .of_period_encoding k.2⟩⟩

open private importedCharts.comap2 importedCharts.has_chart_coordinates_comap_iff from P.Periods.P.PeriodEquivalenceAndProjectivePresentations in
theorem tangent_realization_of_group_iso {K : Ground2} {A B : AbelianVariety2 K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.TangentRealization o Z) : A.TangentRealization o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := tangent_realization_iff_enumeration.1 h
  refine tangent_realization_iff_enumeration.2 ⟨importedCharts.comap2 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [importedCharts.has_chart_coordinates_comap_iff c]
    have : (0 : GeometricPoint2 A.toAbelianVarietyData).schemeHom ≫ f.hom.left = (0 : GeometricPoint2 B.toAbelianVarietyData).schemeHom :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (importedCharts.has_chart_coordinates_comap_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (importedCharts.has_chart_coordinates_comap_iff c f _ y).2 ?_⟩
    have : P.schemeHom = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem dimension_and_search_soundness : DimensionAndSearchSoundness :=
  ⟨fun _ _ => exists_nat_krull_dim, fun _ A => ⟨krull_dim_eq_dimension A, fun _ _ _ _ i => tangent_realization_of_group_iso i⟩, sound⟩

end AbelianVarietyEnumeration
