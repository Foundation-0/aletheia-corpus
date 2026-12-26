/- Reading edition
Transfers period model results to abelian varieties and combines weighted tangent height
estimates with torsion, counting, computability and enumeration results.
-/

import P.AdditionalResults.A.AbelianVarietyBridgeAndGroundFields
import P.AdditionalResults.A.AbelianVarietyEnumerationSpecifications
import P.Periods.B.BadReductionInEveryPositiveDimension
import P.Periods.A.ArithmeticEncodingBoundComputability
import P.Periods.P.PartialPeriodEnumerationCorrectness
import P.Periods.C.ComputableListSelectionAndEncodings
import P.Periods.C.ComputablePairedPeriodHeightBounds
import P.Periods.G.GoodReductionAndThetaIntegrality
import P.Periods.C.ComputableTorsionBounds
import P.Periods.U.UniformTorsionFromWeightedTangentHeights
import P.Periods.T.TorsionBoundsUnderFieldEquivalence

namespace AbelianVarietyEnumeration

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix AbelianVarietyGalois PeriodLatticeRealization
  Witnesses PeriodEncodingEnumeration

def enumerationBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * Witnesses.combinedEncodingCountBound b n (searchBound b n (uniformLevelHeightBound e C b))

def IntegralAndThueCorollaries : Prop := CMFieldProperties2 ∧ ∀ e C, (HeightFunctions.EliminationBound e C → IsWeightedPerturbation (pairedDimensionHeightBound e C) ∧
  TorsionCountBound (torsionDimBound e C) ∧ Count2 (enumerationBound e C) ∧ EnumerationSpecification fun T => partialPeriodEncodings T e C) ∧
    (Computable e → Computable₂ C →
      Computable (pairedDimensionHeightBound e C) ∧ Computable₂ (torsionDimBound e C) ∧ Computable₂ (enumerationBound e C))

variable {K : Ground2} {A B : AbelianVariety2 K} {b n m g : ℕ}

abbrev AbelianVariety2.toAbelianVarietyData {F : Type} [Field F] (A : AbelianVariety2 F) : AbelianVariety3 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev toAbelianVariety6 (A : AbelianVariety3 K) : AbelianVariety2 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem good_reduction_iff_enumeration {w} : A.GoodReduction3 w ↔ AbelianVarietyGalois.GoodReduction3 A.toAbelianVarietyData w :=
  EffectiveAbelianVarieties.good_reduction_iff_enumeration (A := EffectiveAbelianVarieties.toAbelianVariety6 A.toAbelianVarietyData)

theorem good_reduction_away_iff_enumeration [NumberField K] {δ : 𝓞 K} : A.GoodReductionAwayFrom b δ ↔ PeriodLatticeRealization.GoodReductionAwayFrom b (δ : K) A.toAbelianVarietyData :=
  EffectiveAbelianVarieties.good_reduction_away_iff_enumeration (A := EffectiveAbelianVarieties.toAbelianVariety6 A.toAbelianVarietyData)

theorem tangent_realization_iff_enumeration {o Z} : A.TangentRealization o Z ↔ ∃ c : PeriodLatticeRealization.importedCharts A.X (Fin m),
    c.IsChartCoordinates (0 : GeometricPoint2 A.toAbelianVarietyData).schemeHom o ∧
      ∀ y, (∃ P : GeometricPoint2 A.toAbelianVarietyData, c.IsChartCoordinates P.schemeHom y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem nonempty_iso_of_isomorphic (h : Isomorphic2 A.toAbelianVarietyData B.toAbelianVarietyData) : Nonempty (A.toGrp ≅ B.toGrp) :=
  EffectiveAbelianVarieties.nonempty_iso_of_isomorphic (A := EffectiveAbelianVarieties.toAbelianVariety6 A.toAbelianVarietyData) (B := EffectiveAbelianVarieties.toAbelianVariety6 B.toAbelianVarietyData) h

theorem period_iso_of_common_tangent_model {o} {Z : Set (Fin m → _)} (h : A.TangentRealization o Z) (h' : B.TangentRealization o Z) :
    Isomorphic2 A.toAbelianVarietyData B.toAbelianVarietyData :=
  have ⟨c, o₁, h⟩ := tangent_realization_iff_enumeration.1 h
  have ⟨c', o₂, h'⟩ := tangent_realization_iff_enumeration.1 h'
  isomorphic_of_same_chart_points c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem dimension_eq_of_group_iso (f : A.toGrp ≅ B.toGrp) : A.dim2 = B.dim2 := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold AbelianVariety2.dim2
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem good_reduction_of_group_iso (f : A.toGrp ≅ B.toGrp) {w} (h : A.GoodReduction3 w) : B.GoodReduction3 w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem QuotientRepresentation.of_period_encoding {X : Type} {v : X → Algebraic2} {x : EquationEncoding X}
    (h : PeriodLatticeRealization.QuotientRepresentation (x.1.map v, x.2.map (·.map (Prod.map v id))) A.toAbelianVarietyData) : QuotientRepresentation v x A :=
  tangent_realization_iff_enumeration.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem quotient_enumeration_of_period_realizations [NumberField K] {X : Type} {v : X → Algebraic2} {l : EquationEncoding X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : AbelianVariety3 K, PeriodLatticeRealization.GoodReductionAwayFrom b (δ : K) A ∧ QuotientRepresentation v x (toAbelianVariety6 A))
    (complete : ∀ A : AbelianVariety3 K, PeriodLatticeRealization.GoodReductionAwayFrom b (δ : K) A → ∃ x, l x ∧ QuotientRepresentation v x (toAbelianVariety6 A)) :
    (∀ x, l x → ∃ A : AbelianVariety2 K, QuotientRepresentation v x A) ∧
      ∀ A : AbelianVariety2 K, A.GoodReductionAwayFrom b δ ↔ ∃ x, l x ∧ QuotientRepresentation v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (good_reduction_away_iff_enumeration.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := nonempty_iso_of_isomorphic (period_iso_of_common_tangent_model q p)
  replace k := (good_reduction_away_iff_enumeration (A := toAbelianVariety6 B)).2 k
  exact ⟨dimension_eq_of_group_iso f ▸ k.1, fun w hw => good_reduction_of_group_iso f (k.2 w hw)⟩

theorem cmFieldPropertiesProof : CMFieldProperties2 := by
  obtain ⟨h₁, -, h₂⟩ := EffectiveAbelianVarieties.cmFieldPropertiesProof
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (EffectiveAbelianVarieties.toAbelianVariety6 A.toAbelianVarietyData)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => nonempty_iso_of_isomorphic (period_iso_of_common_tangent_model h h'),
      fun b δ f k => ⟨dimension_eq_of_group_iso f ▸ k.1, fun w hw => good_reduction_of_group_iso f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, toAbelianVariety6 A.toAbelianVarietyData, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := exists_nontrivial_inertia_every_dim _ g.succ_ne_zero
    exact ⟨K, ‹_›, toAbelianVariety6 A, d, w, mt good_reduction_iff_enumeration.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, toAbelianVariety6 A.toAbelianVarietyData, h⟩

theorem enumeration_of_explicit_quotient_data {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (RawEncoding n))} (h : ∀ (K : ComplexSubfield) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, IsIntegralMultiplicationTable β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basisCombination2 β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : AbelianVariety3 K, PeriodLatticeRealization.GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ PeriodLatticeRealization.QuotientRepresentation (x.realize2 β) A) ∧
        ∀ A : AbelianVariety3 K, PeriodLatticeRealization.GoodReductionAwayFrom b (basisCombination2 β δ) A → ∃ x ∈ out, PeriodLatticeRealization.QuotientRepresentation (x.realize2 β) A) :
    EnumerationSpecification Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = basisCombination2 β := funext fun v => by
    rw [basisCombination2, Basis.equivFun_symm_apply]
  have e₂ : basisCombination2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, quotient_enumeration_of_period_realizations (fun x hx => (sound x hx).imp fun _ => And.imp_right .of_period_encoding)
    fun A k => (complete A k).imp fun _ => And.imp_right .of_period_encoding⟩

attribute [local irreducible] Computable Witnesses.combinedEncodingCountBound searchBound in
theorem integral_thue_of_pipeline : IntegralAndThueCorollaries := by
  refine ⟨cmFieldPropertiesProof, fun e C => ⟨fun h => ⟨fun K _ A => paired_bound_of_tangent_height_bound h K (PeriodLatticeMain.toAbelianVariety6 A.toAbelianVarietyData),
    fun g d F _ _ A hg hd => (torsion_bound_of_tangent_height e C h g d).torsion_encard_le2 F A.toAbelianVarietyData hd hg, fun b n K _ d D => ?_,
    enumeration_of_explicit_quotient_data (partial_period_enumeration_correct e C h)⟩,
    fun he hC => ⟨computable_bound_function he hC, computable_two he hC, ?_⟩⟩⟩
  · have h := (uniform_bounds_of_weighted_tangent e C h b n _ le_rfl).classes
    unfold enumerationBound
    generalize Witnesses.combinedEncodingCountBound _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => EffectiveAbelianVarieties.exists_small_cover
      (r := fun A B : AbelianVariety2 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.dim2 = g ∧ A.GoodReductionAwayFrom b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).toAbelianVarietyData) d D (fun i => (hf i).1) fun i => ((EffectiveAbelianVarieties.dimAndGoodReduction_iff_bridge
          (A := EffectiveAbelianVarieties.toAbelianVariety6 (f i).toAbelianVarietyData)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, nonempty_iso_of_isomorphic k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (computable_aggregate_level_height (computable_scaled_theta_level he)
      (computable_parameterized_height_sum he hC (computable_scaled_theta_level he))).comp (.fst (α := ℕ) (β := ℕ))
    exact Computable2.tailComplementSum.mul (Computable2.tailComplementSum.add .fst (.const 1)) (computable_combined_encoding_count .fst (computable_height_support_encoding .fst E .snd) .snd)

theorem smooth_proper_away_of_period_result {r : ℕ} (h : GoodReductionGivesModel (¬ · ∣ r)) : GoodReductionImpliesSmoothProperAway r := fun K _ A w hw good =>
  (Hypotheses.exists_padic_embedding_above w).elim fun E => (h K A.toAbelianVarietyData w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [placeDividesInt] using (place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ r).2 d)) (good_reduction_iff_enumeration.1 good)).imp fun _ => and_assoc.2

theorem irredundant_of_period_enumeration {L b} (h : IsIrredundantPeriodEnumeration L b) : IsIrredundantEnumeration L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : AbelianVariety3 ℚ⟮α⟯} (k : PeriodLatticeRealization.QuotientRepresentation x A) : QuotientRepresentation id x (toAbelianVariety6 A) := .of_period_encoding (by simpa using k)
  refine and_assoc.1 ⟨quotient_enumeration_of_period_realizations (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.toAbelianVarietyData B' (p'.of_isomorphic (period_iso_of_common_tangent_model p (code p'))) q' (period_iso_of_common_tangent_model q (code q'))

end AbelianVarietyEnumeration
