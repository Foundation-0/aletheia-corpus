/- Reading edition
Shows that taking the primitive part preserves curve models and degree bounds, and bounds
preimages of finite sets using uniform fiber cardinalities.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
import P.Arithmetic.S.SmoothPointGivesPlace
import P.Arithmetic.S.SingularFibreResultantBound
import P.Arithmetic.C.CurvePointBoundsFromPlaneModels
import P.Arithmetic.R.ResidueIndicatorsAndFiberBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

private theorem valuation_sub_value_lt_one {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points2 F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (residueValue O f)) < 1 := by
  have e : residueValue O f = (O.2.2 f hf).choose := by simp [residueValue, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem value_eq_of_valuation_sub_lt_one2 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points2 F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    residueValue O f = c := by
  by_contra hNonzero
  have e : algebraMap F K (residueValue O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (residueValue O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (residueValue O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (valuation_sub_value_lt_one O hf))
  rw [ArithmeticCore.HankelDeterminantsAndCurves.ValuationFiberBoundReduction.valuation_algebra_map_eq_one14 O.2.1 (sub_ne_zero.2 hNonzero)]
    at hlt
  exact lt_irrefl _ hlt

private theorem value_eq_zero_of_not_mem2 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points2 F K) {f : K} (hf : f ∉ O.1) : residueValue O f = 0 := by
  simp [residueValue, hf]

private theorem spec_eq_map_of_val_eq {k F : Type} [Field k] [Field F] (z : RationalPoint2 k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], specializePolynomial z B = B.map ι := fun B => by
    ext n
    rw [specializePolynomial, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, coe_mapRingHom, Polynomial.map_zero]

private theorem encard_preimage_finset_le {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
    (hm : ∀ b, (f ⁻¹' {b}).encard ≤ m) : (f ⁻¹' (T : Set β)).encard ≤ (T.card : ℕ∞) * m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.preimage_union, Finset.card_insert_of_notMem hb]
    calc (f ⁻¹' {b} ∪ f ⁻¹' (T : Set β)).encard ≤ (f ⁻¹' {b}).encard + (f ⁻¹' (T : Set β)).encard :=
          Set.encard_union_le _ _
      _ ≤ m + (T.card : ℕ∞) * m := add_le_add (hm b) ih
      _ = ((T.card + 1 : ℕ) : ℕ∞) * m := by push_cast; ring

private theorem self_le_iterate2 {G : ℕ → ℕ} (hG : Good G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem two_mul_poly_le_pow_self (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem is_model_primPart {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : importedIsModel P t y) : importedIsModel P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have hIndexWeightEq : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, hIndexWeightEq ▸ hM.natDegree_pos, hIndexWeightEq ▸ hM.natDegree_eq⟩
  have hRoot := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at hRoot
  refine (mul_eq_zero.1 hRoot).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem degree_le_primPart {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (hIndexWeightEq : DegreeLe2 P g) : DegreeLe2 P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ hIndexWeightEq.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ hIndexWeightEq.2 i)
    exact mul_ne_zero hc hq

theorem assemble_model_fiber_bounds : NumberFieldDescentAssembly := by
  classical
  intro hSpecialization hDescent hgen hComparison G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC hIndexWeightEq hM
  set ι := algebraMap F₀ F with hι
  let z : RationalPoint2 F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [RationalPoint2.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have hAllGamma : ∀ Γ, HasFiniteFieldModel z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := spec_eq_map_of_val_eq z ι hz P
  have hSpecModel : importedIsModel (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, hBaseModel⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        IsCurveFunctionField F₀ K₀ ∧ importedIsModel P t₀ y₀ := by
    rcases hDescent F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd hSpecModel (hΓ F z (hAllGamma Γ) K t y hC)
  have hInvariantEq : genus2 F K = genus2 F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ hBaseModel
    exact hΓ F z (hAllGamma Γ) K t y hSpecModel
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hBaseModel.natDegree_pos
  set Q := P.primPart with hQ
  have hQModel : importedIsModel Q t₀ y₀ := is_model_primPart hBaseModel
  have hQDegree : DegreeLe2 Q g := degree_le_primPart hP0 hIndexWeightEq
  set singularLocus := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with hUnique6
  have hBadCard5 : singularLocus.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := ArithmeticCore.HankelDeterminantsAndCurves.singular_fibres_bounded F₀ K₀ Q t₀ y₀ g hQModel hQDegree (isPrimitive_primPart P)
    exact_mod_cast this
  have hLeadingCoeffNe : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' singularLocus with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots hLeadingCoeffNe]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := hIndexWeightEq.2 _
    exact_mod_cast h1.trans h2
  have hSEncard : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' singularLocus).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans hBadCard5
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have hSFinite : S.Finite := Set.finite_of_encard_le_coe hSEncard
  have hMapDegreeEq : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, hMapDegreeEq]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← hMapDegreeEq]; exact hM.natDegree_pos)
  have hFiberEncard : ∀ c : F,
      ((fun O : points2 F K => residueValue O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((hSpecialization F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ hIndexWeightEq.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (points2 F K) := (fun O : points2 F K => residueValue O t) ⁻¹' (ι '' S) with hB
  have hBEncard : B.encard ≤ G' g := by
    have hImageFinite : (ι '' S).Finite := hSFinite.image ι
    have e : ι '' S = (hImageFinite.toFinset : Set F) := (Set.Finite.coe_toFinset hImageFinite).symm
    have h1 := encard_preimage_finset_le (fun O : points2 F K => residueValue O t) hImageFinite.toFinset hFiberEncard
    rw [← e] at h1
    have h2 : (hImageFinite.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans hSEncard
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (two_mul_poly_le_pow_self g).trans ((hlift.1.2 g).trans ((self_le_iterate2 hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (hImageFinite.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, hBaseModel, hInvariantEq.symm, hBEncard, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := hComparison F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', hBaseModel, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (hAllGamma Γ) K t y hSpecModel
    exact ⟨t'', y'', spec_eq_map_of_val_eq z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have hValueAvoidsS : ∀ c ∈ S, residueValue O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact hValueAvoidsS 0 (by simp [hS]) (by rw [value_eq_zero_of_not_mem2 O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => hValueAvoidsS a (by simp [hS, h]) ha.symm
    have hValSubLtOne : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact valuation_sub_value_lt_one O ht
    have hLeadingCoeffEval : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels.UniformPlaneModelPointBound.leading_coeff_eval_zero_of_pole O.2 hM.root ht h hValSubLtOne
      rw [hLeadingCoeffEval, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact valuation_sub_value_lt_one O hy
    have hPEvalZero : P.evalEval a b = 0 := by
      have := ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels.UniformPlaneModelPointBound.eval_eval_eq_zero_of_residue_coordinates O.2 hM.root ht hy hValSubLtOne hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have hQEvalZero : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at hPEvalZero
      exact (mul_eq_zero.1 hPEvalZero).resolve_left hcont
    have hDerivEvalNe3 : (derivative Q).evalEval a b ≠ 0 := fun h =>
      hValueAvoidsS a (Or.inr ⟨(a, b), ⟨hQEvalZero, h⟩, rfl⟩) ha.symm
    obtain ⟨basePoint, hBasePoint, ht₀, hy₀, hTValue, hYValue⟩ := ArithmeticCore.HankelDeterminantsAndCurves.smooth_point_gives_place
      F₀ K₀ Q t₀ y₀ hC₀ hQModel (isPrimitive_primPart P) a b hQEvalZero hDerivEvalNe3
    exact ⟨⟨basePoint, hBasePoint⟩, value_eq_of_valuation_sub_lt_one2 _ ht₀ hTValue,
      value_eq_of_valuation_sub_lt_one2 _ hy₀ hYValue⟩

end ArithmeticResults.Curves2
