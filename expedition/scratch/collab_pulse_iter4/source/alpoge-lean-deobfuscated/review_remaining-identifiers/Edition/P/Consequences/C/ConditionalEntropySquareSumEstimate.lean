/- Reading edition
Bound conditional entropy when two copies disagree with probability at most κ, where 0 < κ ≤ 1/4. A
predictor with error at most that disagreement probability links the coupling to the entropy estimate.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.C.ConditionalEntropyCrossEntropyBound
public import P.Consequences.R.RestrictedProductMinimumExpectation
public import P.Consequences.P.PredictionFromCoupledDisagreement

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real
open scoped Classical

private theorem log_error_le_of_prob_le_kappa (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (hKappaLeQuarter : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have hOneSubPos : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos hOneSubPos
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb hOneSubPos.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk hLogTwoNonneg
  nlinarith

theorem cond_entropy_bound_of_copy_disagreement : CollisionBoundFromBasics := by
  intro hMain κ hκ hFourthPower3 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hPointwise
  have hμ : (μ₁.abelianProd μ₂).IsProbability := ConditionalEntropyCrossEntropy.prod_is_probability h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.hProb2 E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.hProb2 E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := CouplingPrediction.exists_predictor_error_le_disagreement (μ₁.abelianProd μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.hProb2 (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.hProb2 (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.hProb2 (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.hProb2 (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.hProb2 fun ω' => al ω' = al ω) -
      Real.log (μ₁.hProb2 fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.hProb2 fun ω' => be ω' = be ω) -
      Real.log (μ₂.hProb2 fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have hRLeftNonneg : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have hRRightNonneg : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.hProb2 (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.hProb2 (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.hProb2 (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨ConditionalEntropyCrossEntropy.prob_pos_of_positive_weight μ₁ hw₁ hω hw ⟨rfl, rfl⟩, ConditionalEntropyCrossEntropy.prob_mono6 μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.hProb2 (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.hProb2 (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.hProb2 (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨ConditionalEntropyCrossEntropy.prob_pos_of_positive_weight μ₂ hw₂ hω hw ⟨rfl, rfl⟩, ConditionalEntropyCrossEntropy.prob_mono6 μ₂ hw₂ fun _ h => h.2⟩
  have hProdSupport : ∀ ω ∈ (μ₁.abelianProd μ₂).supp, 0 < (μ₁.abelianProd μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have hINonneg : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := ConditionalEntropyCrossEntropy.cond_entropy_le_cross_entropy (μ₁.abelianProd μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' hOmega hWEq a
    have e := hW ω hω ω' hOmega hWEq
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, hComponentEq⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, hWEq, e1, e2, hComponentEq]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (hRLeftNonneg _ _) (hRRightNonneg _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.abelianProd μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (ConditionalEntropyCrossEntropy.sum_prob_fibre_inter_le_prob μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (ConditionalEntropyCrossEntropy.sum_prob_fibre_inter_le_prob μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold FiniteDistribution.hProb2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (hRLeftNonneg a ω.1)
              (hRRightNonneg (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, hFirstMem8, hFirstBound24, hSecondBound25⟩ := hProdSupport ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (hRRightNonneg _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 hFirstBound24
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have hTermLe : ∀ ω ∈ (μ₁.abelianProd μ₂).supp, (μ₁.abelianProd μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.abelianProd μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, hFirstMem8, hFirstBound24, hSecondBound25⟩ := hProdSupport ω hω hw
    rw [hQ]
    by_cases hxEq7 : x ω.1 = m (W ω)
    · simp only [hxEq7, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [hxEq7, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 hFirstBound24
    obtain ⟨hPos, hLeCap⟩ := hpos₂ ω.2 hFirstMem8 hSecondBound25
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have hR2Pos : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos hPos (hPos.trans_le hLeCap)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have hLogR2 : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div hPos.ne' (hPos.trans_le hLeCap).ne', hj]; ring
    have hsum := add_pos hr1 hR2Pos
    have hLogAvg : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have hLogR1Le := Real.log_le_log hr1 (le_add_of_nonneg_right hR2Pos.le)
    have hLogR2Le := Real.log_le_log hR2Pos (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [hLogAvg]; linarith
  set p := (μ₁.abelianProd μ₂).hProb2 fun ω => x ω.1 ≠ m (W ω) with hpDef
  have hsplit : ∑ ω ∈ (μ₁.abelianProd μ₂).supp, (μ₁.abelianProd μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.abelianProd μ₂).supp, (μ₁.abelianProd μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.abelianProd μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.abelianProd μ₂).w ω else 0 := by
      simp only [hpDef, FiniteDistribution.hProb2, Finset.sum_filter]
    have e : ∀ ω, (μ₁.abelianProd μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.abelianProd μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.abelianProd μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.abelianProd μ₂).w ω else 0) +
        (μ₁.abelianProd μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := ProductMinimumBound.expect_min_indicator_le_sqrt_prob μ₁ μ₂ h₁ h₂ i j hINonneg hj0 fun ω => x ω.1 ≠ m (W ω)
  have hExpectI : μ₁.expect2 i = μ₁.condEntropy x al := by
    rw [ConditionalEntropyCrossEntropy.cond_entropy_eq_sum_log_diff2, FiniteDistribution.expect2]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have hExpectJ : μ₂.expect2 j = μ₂.condEntropy y be := by
    rw [ConditionalEntropyCrossEntropy.cond_entropy_eq_sum_log_diff2, FiniteDistribution.expect2]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [hExpectI, hExpectJ, ← hpDef] at hCS
  have hS : 0 ≤ μ₁.condEntropy x al + μ₂.condEntropy y be :=
    add_nonneg (hMain μ₁ x al al h₁).1 (hMain μ₂ y be be h₂).1
  calc (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.abelianProd μ₂).supp, (μ₁.abelianProd μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum hTermLe
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.condEntropy x al + μ₂.condEntropy y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := log_error_le_of_prob_le_kappa p κ _ (hm.trans hPointwise) hκ hFourthPower3 hS

end ArithmeticResults.SumProduct2
