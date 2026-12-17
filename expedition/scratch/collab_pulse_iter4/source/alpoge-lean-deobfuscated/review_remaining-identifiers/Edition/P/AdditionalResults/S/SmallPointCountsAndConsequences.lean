/- Reading edition
Combines height estimates and a map size bound to control small points, then derives
preperiodic point counts, elliptic torsion bounds, and lower heights for nonpreperiodic
points.
-/

import P.AdditionalResults.E.EllipticTorsionViaDuplication
import P.AdditionalResults.C.CanonicalHeightTransferEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace DynamicalHeightBounds
open TwoEmbeddingInterpolation TwoEmbeddingInterpolation.Resultant3 Polynomial NumberField Finset Module Height
open scoped Classical

def SizeBoundOfManySmallPoints (de : ℕ) (B D η : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de),
  (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, canonicalHeight4 f x ≤ η * size f) →
    size f ≤ D * (finrank ℚ K : ℝ) * (1 + Real.log |((discr K : ℤ) : ℝ)|)

def SmallPointBoundWithConstant (de c : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
  (∀ x ∈ T, canonicalHeight4 f x ≤ size f / (c * finrank ℚ K ^ 1080 : ℕ)) → T.card ≤ c * finrank ℚ K ^ 1080

theorem auxiliary_normalization_estimate : CanonicalHeightProperties := supporting_conditions_hold.hBound2_2 supporting_conditions_hold.m0 (supporting_conditions_hold.hStepBound27 proof_ingredients_hold.slotLabels supporting_conditions_hold.m0)

theorem normalized_ratio_estimate : ConjugationPreservesSizeAndHeight := supporting_conditions_hold.commutatorBound2 supporting_conditions_hold.m0 auxiliary_normalization_estimate

theorem exists_bounded_budget_model : normalizedRepresentative := supporting_conditions_hold.normalized_representative_exists auxiliary_normalization_estimate normalized_ratio_estimate

private theorem le_of_height_estimates2 {s d w p C B : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (hC : 1 ≤ C) (hB : 0 < B) (hw : 1024 * d ≤ w)
    (hw' : 4 * C * B ≤ w) (hp : 1 ≤ p) (h : s ≤ B * d * (1 + d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5) + 2 * p))) :
    120 * (2 * C * s) ≤ w ^ 7 * p := by
  have hWLowerBound : 1024 ≤ w := by linarith
  have hdLeW : d ≤ w := by linarith
  have a : B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) ≤ s / 2 := by
    rw [show B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) = 4 * C * B * d ^ 4 / w ^ 5 * (s / 2) by
      field_simp; ring]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
    calc 4 * C * B * d ^ 4 ≤ w * w ^ 4 := by gcongr
      _ = _ := by ring
  have b : d * (1 + d ^ 2 * (2 * p)) ≤ w * (w ^ 2 * p + w ^ 2 * (2 * p)) := by
    gcongr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hp
  have c : s ≤ 6 * B * (w ^ 3 * p) := by nlinarith [mul_le_mul_of_nonneg_left b hB.le]
  calc 120 * (2 * C * s) ≤ 120 * (2 * C * (6 * B * (w ^ 3 * p))) := by gcongr
    _ = 360 * 1 * (4 * C * B) * (w ^ 3 * p) := by ring
    _ ≤ w * w ^ 2 * w * (w ^ 3 * p) := by
        gcongr
        · linarith
        · exact one_le_pow₀ (by linarith)
    _ = _ := by ring

theorem exists_vanishing_polynomial2 {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : SmallHeightBasisAndInterpolation de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (hundred_le_lam : SizeBoundOfManySmallPoints de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) (K : Type) [Field K] [NumberField K]
    (f : HomogeneousMap2 K de) (T : Finset (Option K)) (i W : ℕ) (hW : W = de ^ i) (h₀ : (c₀ + 1024) * finrank ℚ K ≤ W)
    (hBudget8 : budget f ≤ 2 * size f) (scaleChain : ∀ x ∈ T, canonicalHeight4 f x ≤ size f / W ^ 1000)
    (tensorEval2 : ∀ σ σ' : K →+* AlgNumbers, σ ≠ σ' → ¬ AdelicallyClose σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) :
    T.card ≤ W ^ 1041 := by
  obtain ⟨hMainFirst, hMainSecond, -⟩ := proof_ingredients_hold.main_results_of_ingredients
  have normalized_representative_exists := exists_bounded_budget_model
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (normalized_representative_exists de hde K f ∅).1
  have n₁ : c₀ + 1024 ≤ W := (Nat.le_mul_of_pos_right _ d0).trans h₀
  have n₂ : 1024 * finrank ℚ K ≤ W := (Nat.mul_le_mul_right _ (by omega)).trans h₀
  have w₁ : B + 4 * C * D + η⁻¹ ≤ W := hc₀.trans (Nat.cast_le.2 (by omega))
  have hWLowerBound : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have p₁ : 0 < 4 * C * D := by positivity
  have p₂ : 0 < η⁻¹ := inv_pos.2 hη
  by_cases hc : B < T.card
  swap
  · have : T.card ≤ W := by exact_mod_cast (not_lt.1 hc).trans (show B ≤ (W : ℝ) by linarith)
    exact this.trans (Nat.le_self_pow (by norm_num) _)
  have b := hundred_le_lam K f ⟨T, hc, fun x hx => (scaleChain x hx).trans (by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hη ?_) (by linarith)
    exact le_trans (by linarith) (le_self_pow₀ hWLowerBound (by norm_num)))⟩
  have l := hMainFirst K (W ^ 513) _ (by have : 0 ≤ size f := by linarith
                                         positivity) tensorEval2
  have k := le_of_height_estimates2 (p := (W : ℝ) ^ 513) (w := W) d1 (by linarith : 0 ≤ size f) hC hD (by exact_mod_cast n₂) (by linarith)
    (one_le_pow₀ hWLowerBound) (b.trans (by
      rw [Nat.cast_pow] at l
      gcongr))
  have hDivMul : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have i0 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hW; omega
  obtain ⟨g, hg, hgBound⟩ := (sup K f (2 * C * size f / finrank ℚ K) (by rw [hDivMul]; nlinarith)).1 (i * 520) (by omega)
  have hPowEq : de ^ (i * 520) = W ^ 520 := by rw [pow_mul, ← hW]
  have := hMainSecond K _ (de ^ (i * 520)) T.eraseNone (by rw [hDivMul]; nlinarith)
    (by rw [hDivMul, hPowEq, Nat.cast_pow]; exact k.trans (le_of_eq (by rw [← pow_add]))) ⟨g, hg, fun x hx => hgBound x (by
      have a : hWitness f ![x, 1] ≤ size f / W ^ 1000 := scaleChain (some x) (mem_eraseNone.1 hx)
      have a' : size f / (W : ℝ) ^ 1000 ≤ size f / W ^ 520 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ hWLowerBound (by norm_num))
      rw [Set.mem_ofPred_eq, hDivMul, hPowEq, Nat.cast_pow]
      have a'' := (le_div_iff₀' (by positivity)).1 (a.trans a')
      nlinarith)⟩
  rw [hPowEq, ← pow_mul, card_eraseNone_eq_card_erase] at this
  have e := pred_card_le_card_erase (s := T) (a := none)
  have : 65 * W ^ (520 * 2) ≤ W ^ 1041 := by
    rw [pow_succ' W 1040]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem small_point_bound_of_size_bound {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : SmallHeightBasisAndInterpolation de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (hundred_le_lam : SizeBoundOfManySmallPoints de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) :
    SmallPointBoundWithConstant de (2 * (de * (c₀ + 1024)) ^ 1080) := by
  have t := supporting_conditions_hold
  have normalized_representative_exists := exists_bounded_budget_model
  have ha := exists_vanishing_polynomial2 hde hC sup hB hD hη hundred_le_lam hc₀
  have hb := t.height_bound_reduction proof_ingredients_hold.main_results_of_ingredients.2.2 t.m0 auxiliary_normalization_estimate normalized_ratio_estimate t.keyEst (t.hProductBound13 t.m0 t.m1 auxiliary_normalization_estimate) (t.fieldDescent t.m0)
    (t.fibreCard t.m0) t.f1 t.f2 normalized_representative_exists de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have hAPos : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  rw [← hA]
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, canonicalHeight4 f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 from
    fun K _ _ f T hT => h _ K f T rfl hT
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := normalized_representative_exists de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, canonicalHeight4 f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have hWPos : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right hWPos hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have scaleChain : ∀ x ∈ T, canonicalHeight4 f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 hWPos) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases tensorEval2 : ∀ σ σ' : K →+* AlgNumbers, σ ≠ σ' → ¬ AdelicallyClose σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ scaleChain tensorEval2
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at tensorEval2
  obtain ⟨σ, σ', hσ, tensorEval2⟩ := tensorEval2
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ scaleChain hσ tensorEval2 with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have hFinrankPos : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (normalized_representative_exists de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos hFinrankPos _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

theorem SmallPointBoundWithConstant.mono {de c c' : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (hc' : c ≤ c') (h : SmallPointBoundWithConstant de c) :
    SmallPointBoundWithConstant de c' := fun K _ _ f T hT =>
  (h K f T fun x hx => (hT x hx).trans (div_le_div_of_nonneg_left
    ((Nat.cast_nonneg _).trans (exists_bounded_budget_model de hde K f ∅).1)
    (Nat.cast_pos.2 (Nat.mul_pos hc (pow_pos finrank_pos _))) (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc')))).trans
      (Nat.mul_le_mul_right _ hc')

theorem SmallPointBoundWithConstant.preperiodic_card_le {de c : ℕ} (hde : 2 ≤ de) (h : SmallPointBoundWithConstant de c) (K : Type) [Field K] [NumberField K]
    (f : HomogeneousMap2 K de) (T : Finset (Option K)) (hT : ∀ x ∈ T, isPreperiodic3 f x) : T.card ≤ c * finrank ℚ K ^ 1080 := by
  have m0 := supporting_conditions_hold.m0
  have normalized_representative_exists := exists_bounded_budget_model
  have hBound2_2 := canonicalHeight_props hde
  refine h K f T fun x hx => ?_
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.act2^[n] (projCoords x) ≠ 0 ∧ hWitness f (f.act2^[n] (projCoords x)) = (de : ℝ) ^ n * hWitness f (projCoords x) := by
    intro n
    induction n with
    | zero => exact ⟨CoordinateFamily.projective_rep_ne_zero x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(hBound2_2 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (hBound2_2 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : hWitness f (projCoords x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [canonicalHeight_eq_limit, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (normalized_representative_exists de hde K f ∅).1) (Nat.cast_nonneg _)

open Proof8 in
theorem SmallPointBoundWithConstant.height_lower_of_not_preperiodic {de c : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (h : SmallPointBoundWithConstant de c) (K : Type) [Field K]
    [NumberField K] (f : HomogeneousMap2 K de) (x : Option K) (hx : ¬ isPreperiodic3 f x) :
    size f / (de : ℝ) ^ (2 * c * finrank ℚ K ^ 1080) ≤ canonicalHeight4 f x := by
  have t := supporting_conditions_hold
  have hBound2_2 := canonicalHeight_props hde
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (exists_bounded_budget_model de hde K f ∅).1
  have h := h K f
  have hProdPos : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h hProdPos ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, canonicalHeight4 f ((evalProjective f)^[n] x) = (de : ℝ) ^ n * canonicalHeight4 f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', canonicalHeight_eq_limit, evalProjective.eq_1 f ((evalProjective f)^[n] x),
        (hBound2_2 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (CoordinateFamily.projective_rep_ne_zero _))).2.2.2.2.2, (hBound2_2 K f _ (CoordinateFamily.projective_rep_ne_zero _)).2.2.2.1,
        ← canonicalHeight_eq_limit, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (evalProjective f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (hBound2_2 K f _ (CoordinateFamily.projective_rep_ne_zero x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 hProdPos)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (preperiodic_of_iterate_eq f x hmn e), card_range] at this
  omega

open Proof8 in
theorem SmallPointBoundWithConstant.torsion_card_le2 {c : ℕ} (h : SmallPointBoundWithConstant 4 c) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : Finset W.toAffine.Point) (hT : ∀ P ∈ T, IsOfFinAddOrder P) :
    T.card ≤ 2 * c * finrank ℚ K ^ 1080 := by
  have h := h.preperiodic_card_le (by norm_num)
  have it : ∀ (P : W.toAffine.Point) n, (evalProjective (duplicationMap W))^[n] (projRatio P.xRep) = projRatio (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, duplicationMap_xRep, pow_succ', mul_smul, two_smul]
  have a := h K (duplicationMap W) (T.image fun P => projRatio P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact preperiodic_of_iterate_eq _ _ hmn (by rw [it, it, e])
  have back : ∀ P : W.toAffine.Point, projCoords (projRatio P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg projCoords (CoordinateFamily.projRatio_projCoords none)
    | some x y h => exact congrArg projCoords (CoordinateFamily.projRatio_projCoords (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => projRatio P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg projCoords (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)


end DynamicalHeightBounds
