/- Reading edition
Bounds normalized weights between zero and one quarter and uses auxiliary polynomials,
refinement and Witt vanishing to establish the binary form radical bound.
-/

import P.NumberFields.W.WittGraphRadicalBoundParameters
import P.Arithmetic.S.SquarefreeFormInstanceSizeBounds
import P.Arithmetic.I.InitialStageConstraintWeightEstimate
import P.Arithmetic.S.StageEstimatesAndWittFormSplitting
import P.Arithmetic.B.BinaryShearsAndBoundedBezoutIdentities
import P.NumberFields.W.WittGraphAndBinaryFormLifting
import P.NumberFields.G.GraphWittFamilyDegreeAndHouseBounds
import P.NumberFields.B.BalancedCoordinatesAndGraphEstimates
import P.NumberFields.S.SecondStageWittNullSpaceMembership
import P.NumberFields.S.SpecializedRadicalBoundParameter
import P.Arithmetic.R.RootAuxiliaryFamilyConstruction
import P.NumberFields.E.ExplicitAbcParametersAndBoundPredicates

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.Poly3 CoordDual

private def abcCoordinateWeight (q r : ℕ) (h o A J c : ℝ) (x : witnessIndex r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem weight_comp_eq_normalized_weight (q r : ℕ) (h o A J c : ℝ) :
    abcCoordinateWeight q r h o A J c ∘ embedSquarefreeConstraint r = normalizedConstraintWeight q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [abcCoordinateWeight, normalizedConstraintWeight, embedSquarefreeConstraint]
  · simp [abcCoordinateWeight, normalizedConstraintWeight, embedSquarefreeConstraint]

private theorem constraint_weight_bounds {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : witnessIndex r → ℝ}
    (ho : 0 ≤ o)
    (hOLeH : o ≤ h) (hA : 0 ≤ A) (hALe14 : A ≤ q * h + o) (hJNonneg : 0 < J) (hIndexJ : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (imported_bound_spec : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : witnessIndex r) :
    ℓ x ≤ abcCoordinateWeight q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      abcCoordinateWeight q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ abcCoordinateWeight q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans hOLeH
  have hMulLower2 : 0 ≤ q * h := mul_nonneg hq hh
  have hKhNonneg : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold abcCoordinateWeight
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJNonneg.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJNonneg]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJNonneg.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJNonneg.ne']
      exact hc
    · rw [div_le_iff₀ hJNonneg]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJNonneg.ne']; exact imported_bound_spec x, ?_, by positivity⟩
    rw [div_le_iff₀ hJNonneg]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem binary_form_bound_of_witt_vanishing {e₀ : ℕ} (he : 1 ≤ e₀) (hWitnessSystem : WitnessSystemExistence) (B : ℕ → ℕ) (s : ℕ)
    (kb2 kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (hAuxFamily : auxiliaryPolynomialFamilyExists q s kb2 kf) (hB : projectiveBoundHolds (fun F _ _ ι κ _ _ => nonzeroWittVanishing F ι κ) e₀
        (kb2 (auxiliaryLength s q n) + 1)
      (max (exponentR2 q n ^ 2 + 11) (kb2 (auxiliaryLength s q n) + 1)) B) :
    binaryFormRadicalBound q (1 / (n + 1)) e₀ (radicalBoundParameter B s kb2 kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy hab
  by_contra hcon
  unfold radicalBoundParameter radicalInstanceSize at hab
  obtain ⟨hgk, -, hKFive, hkBound, hAuxBound, hHomogMonic, hR, hLogBound, hkNotMem⟩ :=
    instance_size_bounds s (kb2 (auxiliaryLength s q n)) (kf (auxiliaryLength s q n)) 1 q n le_rfl hq
  set l := auxiliaryLength s q n
  set m := kb2 l
  set κ := kf l
  set r := exponentR2 q n
  set k := requiredInstanceSize s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * initialNumeratorDegree q s l m + 9 + Q) + Q with hΦ
  set hgt := StatementData.ht ((a : F) / b)
  set N := binaryFormRadical q G a b
  set o := heightThreshold7 q r F H
  obtain ⟨heightFun, hmono, -, hLinearBound, -⟩ := imported_projective_level_bound_properties e₀ F
  have hFinrankGe : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg hFinrankGe]
  have hOneLeLog : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have hODef : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F)) := rfl
  have hOGe : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [hODef]
    linarith
  have hPhiBound := hLinearBound Φ 1 he
  have hPhiCast : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * initialNumeratorDegree q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hNumDegNonneg : (0 : ℝ) ≤ initialNumeratorDegree q s l m := Nat.cast_nonneg _
  have hXAux : (3 * (initialNumeratorDegree q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + logRootDiscriminant F) =
        (3 * (initialNumeratorDegree q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F)) := by
      rw [hPhiCast, hODef]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscriminant F)) :=
      mul_nonneg hQNonneg (by linarith)
    linarith
  have hHeightLe : fieldErrorTerm e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have hONonneg : 0 ≤ o := by linarith
  have hOLeH : o ≤ hgt := (le_mul_of_one_le_left hONonneg (by linarith)).trans hXAux
  have hScaledOLeHeight : (3 * (initialNumeratorDegree q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) hONonneg).trans hXAux
  have hQOLe : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) hONonneg).trans hXAux
  have hHgtPos : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := hWitnessSystem F q r (numeratorPower q m) G H a b hR hG hH hHG hb hy hOLeH
  set G' := shearPolynomial j G
  replace fd : FactorizationDataConditions q r (numeratorPower q m) G' hgt N A o z s₀ n₀ M := fd
  have hGHomog : G'.IsHomogeneous q := (shear_identities (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨target, u₀, w₀, hIsUnit, hBezout, hBezoutAux⟩ :=
      exists_bounded_shear_bezout F q j G o (by omega) hG hsq fd.lead hONonneg fd.logBounds.2.2.2
  set J := heightScale2 1 q m hgt with hIndexJ
  have hJDef : J = 10 * (2 * (numeratorPower q m : ℝ) + 9 * q) * hgt := by
    rw [hIndexJ, heightScale2]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ numeratorPower q m := Nat.cast_nonneg _
  have hKhNonneg : 0 ≤ (numeratorPower q m : ℝ) * hgt := mul_nonneg hK0 hHgtPos.le
  have hMulLower2 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' hHgtPos.le
  have hJNonneg : 0 < J := by rw [hJDef]; positivity
  have hJGe : 8 * (((numeratorPower q m : ℝ) + q + 1) * hgt) ≤ J := by rw [hJDef]; linarith
  have hJGeNinety : 90 * q * hgt ≤ J := by rw [hJDef]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((numeratorPower q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := abcCoordinateWeight q r hgt o A J c
  have hwt := constraint_weight_bounds (K := numeratorPower q m) (ℓ := fun x => logHouse (z x))
      (by omega : 1 ≤ r) hONonneg hOLeH
    fd.range.1 fd.range.2 hJNonneg hJGe fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have hTauComp : τ ∘ embedSquarefreeConstraint r = normalizedConstraintWeight q r hgt o A J (fun _ => c) :=
      weight_comp_eq_normalized_weight q r hgt o A J c
  set γ := stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨hGBase, g1⟩ := initial_stage_weight_bound 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq hHgtPos hONonneg
    (by rw [Nat.cast_one, mul_one]; exact hScaledOLeHeight) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, hGStep⟩ := positive_stage_weight_bound 1 q n s m κ hgt o A (fun _ => c) le_rfl hq hHgtPos hONonneg
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) hONonneg).trans hXAux)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← hTauComp] at hGBase g1 g2 hGStep
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul hR hR
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at hHomogMonic
    omega
  have hC := hB F (witnessIndex r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard hAuxBound)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hWeightLog : ∀ x, logHouse (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have hFamilyProp : ∀ i, hasDegreeAndHeightBound k Q J (auxiliaryPolynomialSystem r (numeratorPower q m) G' s₀ n₀ M i) ∧
      eval z (auxiliaryPolynomialSystem r (numeratorPower q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := graph_witt_family_bounds F q r
        (numeratorPower q m) G' s₀ n₀ M o hR hGHomog hONonneg fd.logBounds.2.2.2 fd.logBounds.1 fd.logBounds.2.1
      fd.logBounds.2.2.1 i
    refine ⟨⟨d1.trans hHomogMonic, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) hQNonneg
    linarith
  have hSmallIdx : ∀ i < 2, stageOrder q s l m κ i ≤ k ∧ z (stageVariable r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ stageOrder q s l m κ i * (logNorm2 (z (stageVariable r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((numeratorPower q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          logNorm2 (z (stageVariable r 0)) := by
        have hHeightExprLe : (numeratorPower q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            logNorm2 (z (.inl 7)) :=
          fd.auxiliary_structure_of_components
        show _ ≤ logNorm2 (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, hGBase,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJNonneg.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ logNorm2 (z (stageVariable r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        hGStep.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJNonneg.le)
            (Nat.cast_nonneg _))⟩
  have hProdNeZero : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * target ≠ 0 := by
    obtain ⟨e1, e2, hExpEqPow2, hPenaltyBound, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) hExpEqPow2) hPenaltyBound)
        fd.lead) hIsUnit
  have hProdLogLe : logNorm2 (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * target) ≤ k * J := by
    have e0 := (log_house_product_and_norm_bounds F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * target) 1).2
    have e1 := (log_house_product_and_norm_bounds F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') target).1
    have e2 := (log_house_product_and_norm_bounds F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have hExpEqPow2 := (log_house_product_and_norm_bounds F (s₀ * n₀ * M) (z (.inl 0))).1
    have hPenaltyBound := (log_house_product_and_norm_bounds F (s₀ * n₀) M).1
    have hSecSpec := (log_house_product_and_norm_bounds F s₀ n₀).1
    have hs0 : logHouse s₀ ≤ o := (le_mul_of_one_le_left (logHouse_nonneg2 _) hr1).trans fd.logBounds.1
    have hLogHouseEvalLe : logHouse (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from ShearAlgebra.eval_zero_one_eq_top_coeff hGHomog]
      exact fd.logBounds.2.2.2 _
    have hNinetyQLe : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have hNineLeSq : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right hNinetyQLe hJNonneg.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left hJGeNinety (by positivity)
    have hNineHgtLe : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right hNineLeSq hHgtPos.le
    have hOPlusOneLe : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.logBounds.2.1, fd.logBounds.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, hHomog, hkp, hHomogSpec2⟩ := hC z (auxiliaryPolynomialSystem r (numeratorPower q m) G' s₀ n₀ M) (stageVariable r)
    (stageOrder q s l m κ) τ γ _ hWeightLog hFamilyProp hSmallIdx hProdNeZero hProdLogLe
  simp only [map_mul, IsUnit.mul_iff] at hHomog
  obtain ⟨⟨⟨⟨⟨us, un⟩, hProdNonneg⟩, ua⟩, hDegEq⟩, hHomogSpec⟩ := hHomog
  obtain ⟨θ, hθ, hThetaSpec⟩ := exists_witt_factorization F p σ q G' target u₀ w₀ (by omega) hGHomog hBezout hDegEq hHomogSpec
  obtain ⟨E, hE⟩ := MonicPolynomialData.second_stage_membership2 q s l m κ r k (hAuxFamily l) (by omega) hR hLogBound le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) hDegEq hθ us un hProdNonneg τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (auxiliaryPolynomialSystem r (numeratorPower q m) G' s₀ n₀ M i)) =
      auxiliaryPolynomialSystem r (numeratorPower q m) (splitBinaryForm (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [map_graph_witt_family, hThetaSpec]
  rw [← hρ] at hE
  exact frobenius_power_eval_ne_zero p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) ua (hHomogSpec2 _ hE)

end ArithmeticCore.NumberFields.ExplicitAbc
