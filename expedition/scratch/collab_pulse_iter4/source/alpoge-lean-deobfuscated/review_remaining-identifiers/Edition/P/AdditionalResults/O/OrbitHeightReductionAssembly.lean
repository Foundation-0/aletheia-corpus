/- Reading edition
Combines field descent, power bookkeeping and counting lemmas with the Möbius relation
result to reduce bounds on small canonical height points to the parameter schedule.
-/

import P.AdditionalResults.P.ProjectiveLineGLAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem exists_descent_preserving_small_heights (m0 : HomogeneousMapProperties) (hBound2_2 : CanonicalHeightProperties) (commutatorBound2 : ConjugationPreservesSizeAndHeight) (hExtension28 : baseChangeCompat2) (fieldDescent : fieldOfDefinitionDescent) (f1 : BilinearRelationGivesEqualizer) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : HomogeneousMap2 K de) {σ σ' : K →+* AlgNumbers} (hσ : σ ≠ σ') {a b c e : AlgNumbers}
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ evalProjective f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : HomogeneousMap2 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, canonicalHeight4 f x ≤ η * size f) → ∀ x ∈ T', canonicalHeight4 f' x ≤ η * size f' := by
  obtain ⟨C₃, -, hBound2_2⟩ := hBound2_2 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : HomogeneousMap2 K de) v, v ≠ 0 → g.act2 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K AlgNumbers σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) hNonzero rel
  obtain ⟨g, -, g₂, g₃⟩ := commutatorBound2 de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = CoordinateFamily.map26 u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : CoordinateFamily.map26 u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have hCardImage : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    CoordinateFamily.modularAction_injective u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, evalProjective g (CoordinateFamily.map26 u x) = CoordinateFamily.map26 u (evalProjective f x) := fun x => by
    obtain ⟨c, hc, h⟩ := CoordinateFamily.exists_smul_projective_rep (CoordinateFamily.mul_vec_nonzero u (CoordinateFamily.projective_rep_ne_zero x))
    rw [evalProjective, evalProjective, CoordinateFamily.modularAction_projRatio u (ne f _ (CoordinateFamily.projective_rep_ne_zero x)), CoordinateFamily.map26, h, (m0 K de g).2.2.2.2.2.2.2.2,
      CoordinateFamily.projRatio_smul (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := fieldDescent K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (evalProjective f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := hExtension28 de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, hCardImage, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (CoordinateFamily.projective_rep_ne_zero (l x))).1
    have a₂ : (fun j => K'.subtype (projCoords (l x) j)) = projCoords ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [projCoords]
    rw [a₂, hl x (h₀ x hx).1, CoordinateFamily.map26, (hBound2_2 K g _ (CoordinateFamily.mul_vec_nonzero u (CoordinateFamily.projective_rep_ne_zero x))).2.2.2.2.2,
      (g₃ _).2 (CoordinateFamily.projective_rep_ne_zero x)] at a₁
    have a₃ : hWitness f (projCoords x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [canonicalHeight_eq_limit, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem pow_mul_height_le_of_decay {w s h C : ℝ} (hWLowerBound : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have hwPos : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos hwPos _) (pow_le_pow_right₀ hWLowerBound (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos hwPos _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos hwPos _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem large_power_bounds {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem card_le_good_image_pairs_add_error (fibreCard : fibreCardLeDegree) {de E A W B : ℕ} {K : Type} [Field K] (f : HomogeneousMap2 K de) (secondMap : HomogeneousMap2 K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (hDegLeW : de ≤ W) (hELeA : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (evalProjective f)).filter fun y => evalProjective secondMap y ≠ none).eraseNone)
    (hCardLe64 : ((T ∪ T.image (evalProjective f)).filter fun y => evalProjective secondMap y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ evalProjective f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (evalProjective f) with hT₁
  set extraPoints := T₁ \ X'.image some with hBAux
  have hExtraCard : extraPoints.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← hBAux] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => evalProjective secondMap y ≠ none
    have a₄ := fibreCard K _ secondMap none (T₁.filter fun y => ¬ evalProjective secondMap y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => evalProjective secondMap y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ evalProjective f x ∈ X'.image some) ∪
      (extraPoints ∪ extraPoints.biUnion fun y => T.filter fun x => evalProjective f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : evalProjective f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul extraPoints _ W fun y _ => (fibreCard K de f y (T.filter fun x => evalProjective f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans hDegLeW).trans (Nat.mul_le_mul_right _ hExtraCard)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem le_of_add_error_and_degree_bounds {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem height_bound_reduction : SpreadGainImpliesEmbeddingRelation → HomogeneousMapProperties → CanonicalHeightProperties → ConjugationPreservesSizeAndHeight → HomogeneousMapIterateExists → baseChangeCompat2 → fieldOfDefinitionDescent → fibreCardLeDegree → BilinearRelationGivesEqualizer → PowerParameterExistence → normalizedRepresentative → SmallHeightDescent := by
  intro key m0 hBound2_2 commutatorBound2 hStep hExtension28 fieldDescent fibreCard f1 f2 hNormRep de C hde hC sup K _ _ f T i W σ σ' hW h₀ hWBound
  have desc := @exists_descent_preserving_small_heights m0 hBound2_2 commutatorBound2 hExtension28 fieldDescent f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, hBound2_2⟩ := hBound2_2 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (hNormRep de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have hDegLeW : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have hWGe : 1024 ≤ W := by omega
  have hFinrankLe : finrank ℚ K ≤ W := by omega
  have hDeOne : 1 ≤ de := by omega
  have hWLowerBound : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have hDivMul : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * budget f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [hDivMul]; exact (mul_le_mul_of_nonneg_left hWBound (by linarith)).trans (le_of_eq (by ring))
  have hOneLeDiv : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : HomogeneousMap2 K de) v, v ≠ 0 → g.act2 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have hPowW : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro hPrem hσ hRest
  obtain ⟨i₀, p₀⟩ := hPowW 9
  obtain ⟨i₁, p₁⟩ := hPowW 247
  obtain ⟨J, hJSpec⟩ := hPowW 413
  obtain ⟨P, weightDenominator, ratIntegersEquivInt, e₀, e₁, pairingBound, hP0Eq, inverseToleranceBound⟩ := f2 W hWGe
  obtain ⟨n₁, -, n₃, n₄, hHeightSpec⟩ := large_power_bounds hWGe
  obtain ⟨secondMap, hBound⟩ := hStep K de J f
  have small : ∀ y ∈ T ∪ T.image (evalProjective f), canonicalHeight4 f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (hPrem y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) hWLowerBound)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [canonicalHeight_eq_limit, evalProjective, (hBound2_2 K f _ (ne f _ (CoordinateFamily.projective_rep_ne_zero x))).2.2.2.2.2, (hBound2_2 K f _ (CoordinateFamily.projective_rep_ne_zero x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 hDegLeW) (hPrem x hx) (hBound2_2 K f _ (CoordinateFamily.projective_rep_ne_zero x)).2.1 (Nat.cast_nonneg _)
  have hIterNe : ∀ x ∈ ((T ∪ T.image (evalProjective f)).filter fun y => evalProjective secondMap y ≠ none).eraseNone, f.act2^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * hWitness f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [evalProjective, hBound, projCoords, projRatio, if_pos h]), ?_⟩
    rw [hDivMul, pairingBound, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [canonicalHeight_eq_limit, projCoords] at a
    exact pow_mul_height_le_of_decay hWLowerBound s0 hC a
  obtain ⟨a, b, c, e, hNonzero, X', hX', hCardLe64, rel⟩ := key K σ σ' P _ _ _ (weightDenominator.symm ▸ Nat.pow_le_pow_left hFinrankLe 2) hOneLeDiv
    (by rw [hP0Eq, ratIntegersEquivInt, Nat.cast_pow]; exact hRest)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (pairingBound.trans hJSpec.symm) hIterNe)
  have hHeightGap := card_le_good_image_pairs_add_error fibreCard f secondMap hDeOne (Nat.one_le_pow _ _ hDeOne) hDegLeW (hJSpec.le.trans n₁) n₃ T hX'
    (hCardLe64.trans (Nat.add_le_add_left inverseToleranceBound _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ evalProjective f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (le_of_add_error_and_degree_bounds hHeightGap hc hDegLeW n₄ hHeightSpec)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ hNonzero rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact hHeightGap,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end TwoEmbeddingInterpolation.Resultant3
