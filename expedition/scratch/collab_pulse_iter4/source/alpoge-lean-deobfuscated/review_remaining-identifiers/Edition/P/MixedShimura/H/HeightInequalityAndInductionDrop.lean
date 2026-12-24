/- Reading edition
Proves an elementary real inequality controlling scaled height terms by a normalized
height plus a constant, used inside a dimension-dropping induction for special point
bounds.
-/

import P.MixedShimura.P.PolynomialBoundsAndArithmeticDescent
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem scaled_height_ineq {E q h h₁ A W n : ℝ} (hKPow : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (hPowNonneg15 : 0 ≤ W) (n0 : 0 ≤ n)
    (hnLeE : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : GlobalSections2) (wt : WeightedTensor) (gc : GaloisTransportExists) {M c2 : ℕ} (M0 : 0 < M) (hTwoLeCube : 8 ∣ M)
    (ih : ∀ a < g, placeCountOrCorrespondence a r M (fun _ _ _ => True) ∧ NormalizedThetaGaloisAtLevel a M)
    (d2 : ∀ (X : ℝ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, 2 ≤ X →
      specializationData4 M T k y → isSpecialUpTo X T → ∃ g₀ < g, ∃ (T₀ : CoordinateFamily (g₀ + r)) (uPrime2 : Sub r) (k₀ : ComplexSubfield) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ specializationData4 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      depth4 uPrime2 ∧ ∀ (σ : ℂ ≃+* ℂ) T' baseTwin 𝔲 (Y : ℝ), depth4 𝔲 → σ (Special2.seq2 M) = Special2.seq2 M → F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T' →
      F.GaloisRelated (siegelBlockMatrices g₀ r) (MixedShimura2.co M) σ T₀ baseTwin → smallAdmissibleCorrespondence (𝔲 ⊔ uPrime2) Y baseTwin T₀ → smallAdmissibleCorrespondence 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y y', depth4 𝔲 → specializationData4 M T k y →
      specializationData4 M T' k y' → isSpecialUpTo A T' →
      LaurentPoly k (isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T'))) (ht y / A + A ^ c) ∨ smallAdmissibleCorrespondence 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := exists_uniform_bound_le c0 g
  obtain ⟨q, hq⟩ := exists_uniform_bound_le (fun a => Fintype.card (PreservesUpper a r M) ^ 2) g
  have pE := pairConsistencyIndicator.id2.pow c2
  have hIndicatorPoly := (((((pairConsistencyIndicator.const q).add pairConsistencyIndicator.one2).pow 2).mul (pE.pow 4)).mul pairConsistencyIndicator.id2).pow c1
  obtain ⟨c, hc⟩ := ((pairConsistencyIndicator.one2.add ((pE.pow 3).mul hIndicatorPoly)).add (pairConsistencyIndicator.const M)).add ((pairConsistencyIndicator.id2.add hIndicatorPoly).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' hLarge10 => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have hKPow : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hHost : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hKPow)))
  have hn := fun h₁ n => scaled_height_ineq (h₁ := h₁) (n := n) hKPow q0 (ht_nonneg y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans hHost) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc hHost hn
  have hPowNonneg15 : 0 ≤ A' ^ c1 := by positivity
  have hWLe3 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have hPowDiv2 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have hyPos := div_nonneg (ht_nonneg y) (zero_le_two.trans A2)
  refine laurent_poly_mono (valuation_bound_add_level wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (valuation_bound_of_nonempty_case (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({Special2.seq2 M} ∪ Set.range (coordinateRatio (MixedShimura2.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := finiteDimensional_of_subfield_le le
  have := binaryEquiv (IntermediateField.adjoin ℚ ({Special2.seq2 M} ∪ Set.range (coordinateRatio (MixedShimura2.co M T'))))
  obtain ⟨a, ha2, T₀, uPrime2, k₀, _, y₀, hyZero, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({Special2.seq2 M} ∪ Set.range (coordinateRatio (MixedShimura2.co M T'))))
    (fun i => ⟨coordinateRatio (MixedShimura2.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ hLarge10
  obtain ⟨S, hS, hSSpec⟩ := left_independent_input_proof hyZero y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (conjugate_ratio_height_le h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans hKPow))
  have hTransfer : ∀ {O σ}, IsInertiaOnAlgebraic O σ → O.valuation (M : ℂ) = 1 → (coordinateRatio (MixedShimura2.co M T') = fun i => σ (coordinateRatio (MixedShimura2.co M T) i)) →
      σ.symm (Special2.seq2 M) = Special2.seq2 M ∧ ∀ i, σ.symm (coordinateRatio (MixedShimura2.co M T') i) = coordinateRatio (MixedShimura2.co M T) i := fun i v e =>
    ⟨inertia_fixes_level_root (inertia_symm i) M0 hTwoLeCube v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine laurent_poly_mono (valuation_bound_finite_union wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, IsInertiaOnAlgebraic O σ ∧
      (coordinateRatio (MixedShimura2.co M T') = fun i => σ (coordinateRatio (MixedShimura2.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => valuation_bound_of_nonempty_case ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := ht_nonneg y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := hTransfer i₂ v₂ e₂
    obtain ⟨baseTwin, -, -, hCo⟩ := gc a r M M0 (ih a ha2).2 σ₂.symm (fixes_root_of_fixes_level_root M0 z₂) T₀ h₀.1
    have hCoEq : ∀ i, coordinateRatio (MixedShimura2.co M baseTwin) i = σ₂.symm (y₀ i) := fun i => by rw [ratios_eq_of_proportional hCo.2.2, coordinate_ratios_map_aut, h₀.2.2]
    obtain ⟨K, factorialBoundedForms, lK, curveDifferential, legendrePointEmbedding⟩ := paired_row_product_of_base_input k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨hSSpec σ fun a ha => hσ a (le ha), hSSpec ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := maps_adjoin_into_of_maps_generators σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := binaryEquiv K
    obtain ⟨B, hB⟩ := hc0 a ha2 A' hHost
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a ha2.le)
    rcases (hB (𝔲 ⊔ uPrime2) baseTwin T₀ K (fun i => ⟨_, legendrePointEmbedding (.inr i)⟩) (fun i => ⟨_, legendrePointEmbedding (.inl i)⟩) (symmetric_subspace_sup hu hu₁)
      ⟨hCo.2.1, lK hT.2.1, fun i => (hCoEq i).symm⟩ ⟨h₀.1, lK hT.2.1, h₀.2.2⟩).1 with w | n
    · refine laurent_poly_mono (((wt k).2.2.2 K _ _ (S.card * S.card) lK).2 (curveDifferential.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [hCoEq, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact conjugate_ratio_height_le h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a ha2.le)
    · refine absurd (bound_mono2 (tr σ₂.symm T baseTwin 𝔲 _ hu z₂ ⟨hT'.1, hT.1, proportional_of_coordinate_ratios_eq ?_⟩ hCo (bound_mono2 n up)) ?_) nb
      · rw [coordinate_ratios_map_aut]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, hSSpec (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := agree_on_adjoin_of_agree_on_set σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(hTransfer i v e).1.trans (hTransfer i₁ v₁ e₁).1.symm, ((hTransfer i v e).2 j).trans ((hTransfer i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem statement_of_large_index (h0 : GlobalSections2) : Special2.UniformLevelExistenceAssembly := by
  intro lw wt gc good d1 d2 hBounds21 gatherAt g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine frobenius_data_mono (eventually_divisible_and (eventually_divisible_and (lw g) (eventually_divisible_and (d2 g) (hBounds21 g))) (eventually_divisible_forall_lt _ g fun a ha => eventually_divisible_and (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, hBounds21⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.is_galois_of_algebraic_alg_closed⟩) d2
  obtain ⟨routeData, hBounds21⟩ := hBounds21 r
  obtain ⟨cd, gatherAt⟩ := gatherAt g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((pairConsistencyIndicator.const q).add pairConsistencyIndicator.one2).mul pairConsistencyIndicator.id2
  obtain ⟨c, hc⟩ := ((p1.pow routeData).add (p1.pow cd)).add (((p1.pow cd).add pairConsistencyIndicator.id2).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hHost : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, hBounds21⟩ := hBounds21 _ hHost
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have hWLe3 : 0 ≤ (((q : ℝ) + 1) * A) ^ routeData := by positivity
  have hPowDiv2 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have hBaseNonneg : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have hyPos := ht_nonneg y
  rcases gatherAt _ hHost T' k y' hT' with w | hLarge10
  · have key : ∀ Q : ValuationSubring ℂ → Prop, LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧
        maximalThetaAtPlace M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ routeData) →
        LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      valuation_bound_of_nonempty_case (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => laurent_poly_mono (laurent_poly_add_of_imp_or wt h w fun O _ x =>
        (em (maximalThetaAtPlace M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (conjugate_ratio_height_le h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans hHost)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := hBounds21 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => laurent_poly_mono (key (fun _ => True) (laurent_poly_mono h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => bound_mono2 h (by linarith),
      r2.imp (key _) fun h => subspace_point_bound_mono h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (decomposition_input_bound_mono hLarge10 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => laurent_poly_mono h (fun _ x => x.1) ?_) fun h => bound_mono2 h (by linarith),
      .inr (subspace_point_bound_mono (d1 _ 𝔲 hu T' hT'.1 hLarge10) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left hyPos (by linarith : 0 < A) (le_add_of_nonneg_left hPowDiv2)
    linarith
end MixedShimura2.PointedDifferentialAlgebra
