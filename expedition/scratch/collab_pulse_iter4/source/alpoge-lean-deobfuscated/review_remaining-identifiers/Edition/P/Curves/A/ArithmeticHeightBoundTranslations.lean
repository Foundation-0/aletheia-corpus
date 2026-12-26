/- Reading edition
Translates height bounds between finite places and prime ideals, relates pointed curves to
expansions, and derives bounds for pairs, poles and polynomial roots.
-/

import P.GeometricBounds.U.UniformExplicitBoundStatements
import P.GeometricBounds.C.CofiniteGoodReductionCriteria
import P.GeometricBounds.S.SharpnessStatements
import P.Curves.F.FinitePlaceAndCurveHeightComparison
import P.Curves.A.ArithmeticHeightBoundPredicates
import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 MilnorWood2.Field MilnorWood2.Algebra3 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : ExplicitBoundsAndTwoVarietyInputs) (U : AuxiliaryNonvanishingResults) {g n r : ℕ} {ε a b B : ℝ}

abbrev primeDivisors (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem exists_finset_primeDivisors_eq (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', primeDivisors S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem endpoint_bound_eq_overlap_integrals (S : Finset (FinitePlace F)) : bound (primeDivisors S) (1 + ε) (1 + ε) B =
    (1 + ε) * (primeSum2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← primeSum_eq_sum_log_absNorm, mul_add (1 + ε)]

include T

theorem forall_outside_primeDivisors_iff {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ primeDivisors S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.orderValuationSubring F w.maximalIdeal c).symm

include U

theorem pointed_good_of_expansion {C : SmoothCurveData F} {x : C.RationalPoint2} {j : C.field →ₐ[F] F⸨X⸩} (hx : IsExpansion2 x j) (pos : 0 < C.genus2)
    {S : Finset (FinitePlace F)} (good : C.IsGoodOutside2 (primeDivisors S)) :
    IsPointedCurve2 C.genus2 (regularOff2 j) ∧ ∀ w ∉ S, HasSmoothIntegralModel C.genus2 (regularOff2 j) w.1 :=
  ⟨(U.divisor_ideal_exists F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (forall_outside_primeDivisors_iff T S fun w O hO => (U.curve_good_reduction_iff F C x w O hO).2 j pos hx).1 good⟩

theorem discHeightAt_of_pointHeightAt (pos : 0 < g) (h : PointHeightAt2 g r ε B) : DiscHeightAt2 g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := exists_finset_primeDivisors_eq S
  exact endpoint_bound_eq_overlap_integrals S ▸ h F hr _ S (pointed_good_of_expansion T U hx pos good).1 (pointed_good_of_expansion T U hx pos good).2

theorem heightWith_of_expansion_height (pos : 0 < g) (h : WeightedDifferentialHeightBound g r a b B) : HeightWith2 g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := exists_finset_primeDivisors_eq S
  exact primeSum_eq_sum_log_absNorm S ▸ h F E hr _ S (pointed_good_of_expansion T U hx pos good).1 (pointed_good_of_expansion T U hx pos good).2 m hm

omit U in
theorem exists_preimage_regularOff {C : SmoothCurveData F} {x : C.RationalPoint2} {j : C.field →ₐ[F] F⸨X⸩} (hx : IsExpansion2 x j) (c : regularOff2 j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.curve_model_input F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem ideal_ne_bot_isRadical_finrank {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : IsExpansion2 P.x j) {I : Ideal (regularOff2 j)}
    (hI : P.IsIdeal2 j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff2 j ⧸ I) = P.degree3 := by
  obtain ⟨-, I', hI', h⟩ := U.divisor_ideal_exists F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (exists_preimage_regularOff T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem pairHeightAt_of_divisorHeightAt (pos : 0 < g) (h : DivisorHeightAt2 g n r ε B) : PairHeightAt2 g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := exists_finset_primeDivisors_eq S
  obtain ⟨ne, radical3, deg⟩ := ideal_ne_bot_isRadical_finrank T U hx hI
  exact endpoint_bound_eq_overlap_integrals S ▸ h F hr _ I S (U.divisor_ideal_exists F P j hx).1 ne radical3 deg
    ((forall_outside_primeDivisors_iff T S fun w O hO => (U.pair_good_reduction_iff F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem vanishesAt_iff_constant_eq_zero {C : SmoothCurveData F} {y : C.X} {f : C.field} {c : F} (h : VanishesAt2 y (f - algebraMap F _ c)) :
    VanishesAt2 y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem poleHeightAt_of_expansion_bound (pos : 0 < g) (h : PointedDifferentialHeightBound g n r ε B) : PoleHeightAt2 g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := exists_finset_primeDivisors_eq S
  obtain ⟨hPointed, I, hI, -⟩ := U.divisor_ideal_exists F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := exists_preimage_regularOff T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, vanishesAt_iff_constant_eq_zero (val _ f c hf)]
  exact endpoint_bound_eq_overlap_integrals S ▸ h F E hr _ χ S hPointed inj' ((forall_outside_primeDivisors_iff T S fun w O hO =>
    ((U.pair_good_reduction_iff F P w O hO).1 j I pos hx hI).trans (U.mem_prime_iff_exists_local_ring F _ n _ χ I w inj' mem)).1 good)

theorem lineHeightWith_of_polynomial_bound (additionLawsExistIff : ArithmeticModel.FinitePlaceFacts) (h0 : 0 ≤ ε) (h : UniformRootsHeightBound n r ε B) :
    LineHeightWith2 n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := exists_finset_primeDivisors_eq S
  have sep := (((U.genus_zero_monic_model F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (forall_outside_primeDivisors_iff T S fun w O hO => (U.pair_good_reduction_iff F P w O hO).2 u f hu).1 good
  have le := (additionLawsExistIff.1 F {w | ¬ HasGoodReductionAt4 f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (endpoint_bound_eq_overlap_integrals S ▸ ?_)
  gcongr

theorem diffHeight_le_of_lineHeightWith (h : LineHeightWith2 n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ HasGoodReductionAt4 f w}.Finite) :
    diffHeight2 α / finrank F E ≤ a * primeSum2 {w | ¬ HasGoodReductionAt4 f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.genus_zero_monic_model F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((forall_outside_primeDivisors_iff T fin.toFinset fun w O hO => (U.pair_good_reduction_iff F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← primeSum_eq_sum_log_absNorm, Set.Finite.coe_toFinset] at this

omit T U in
theorem lt_of_le_linear_bound {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem diff_height_coefficients_sharp_of_roots_sharp (additionLawsExistIff : ArithmeticModel.FinitePlaceFacts) (h₁ : MilnorWood2.RootsHeightSharp) (h₂ : RootsHeightSharpOverField) : DifferenceHeightCoefficientsSharp := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, hundred_le_lam, le⟩ := H _
    have := diffHeight_le_of_lineHeightWith T U h (by simp) inj hf fin
    exact hundred_le_lam.not_gt (lt_of_le_linear_bound (B₁ := B) hc (additionLawsExistIff.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, hundred_le_lam, small, le⟩ := H _
    have := diffHeight_le_of_lineHeightWith T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine hundred_le_lam.not_gt (lt_of_le_linear_bound (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(additionLawsExistIff.1 F {w | ¬ HasGoodReductionAt4 f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem degree_two_pairs_and_good_outside_of_existence (back : PoleBoundedDimension.PointedCurveFieldRealization) (pairwise_first_rows_independent : GoodReductionCofinite) (h : MilnorWood2.PointedCurveExistence) : DegreeTwoPairsAndGoodOutside := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, saturated_of_lift_base, -, -, ⟨ne, radical3, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.pointed_curve_field_realization back pos saturated_of_lift_base
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.divisor_of_radical_ideal F C x j I hx ne radical3
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (ideal_ne_bot_isRadical_finrank T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.curve_model_input F P.C).1 P.x
    obtain ⟨saturated_of_lift_base, I, hI, ne, radical3, -⟩ := U.divisor_ideal_exists F P j hx
    exact ⟨_, (forall_outside_primeDivisors_iff T ((pairwise_first_rows_independent F _ _ pos saturated_of_lift_base).2 I ne radical3).toFinset fun w O hO =>
      (U.pair_good_reduction_iff F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end ArithmeticCore.SmoothCurveData
