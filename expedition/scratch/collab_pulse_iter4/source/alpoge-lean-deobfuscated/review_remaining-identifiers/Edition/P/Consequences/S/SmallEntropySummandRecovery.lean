/- Reading edition
Constructs conditional weights to bound the entropy of one independent summand given the
sum and both labels when the initial conditional entropies are sufficiently small.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.C.ConditionalModesAndPredictionError

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset Real FiniteDistribution.CrossEntropy FiniteDistribution.ConditionalMode
open scoped Classical

private theorem prod_is_probability2 {Ω₁ Ω₂ : Type} {μ₁ : FiniteDistribution Ω₁} {μ₂ : FiniteDistribution Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) :
    (μ₁.abelianProd μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [FiniteDistribution.abelianProd]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]

private theorem prod_expectation_mul {Ω₁ Ω₂ : Type} (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.abelianProd μ₂).supp, (μ₁.abelianProd μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [FiniteDistribution.abelianProd]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem neg_log_one_sub_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

private theorem le_neg_log_one_sub {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith

private theorem exp_neg_le_one_div {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

private def summandWeight {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem summand_weight_nonneg (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hWitness : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ summandWeight δ u v m₁ m₂ c₁ c₂ s g := by
  unfold summandWeight
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)

private theorem sum_summand_weights_le_one (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hWitness : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, summandWeight δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold summandWeight
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith

private theorem summand_weight_pos (hδ : δ ≤ 1 / 4) (hWitness : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < summandWeight δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold summandWeight
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg

end Kernel

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem neg_log_summand_weight_le (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hWitness : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (summandWeight δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have hNegLogNonneg2 : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have hLogThree3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hNegLogThird : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold summandWeight
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have hyEq12 : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, hyEq12, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := neg_log_one_sub_le_two_mul              (add_nonneg hu hWitness) (by linarith)
      nlinarith
    · have hyEq12 : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, hyEq12, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have hyEq12 : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, hyEq12])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [hNegLogThird]
      split_ifs
      nlinarith
    · have hyEq12 : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, hyEq12, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [hNegLogThird]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith

end Kernel

private theorem small_entropy_error_bound {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (hLEps : L * ε = 7) (hL : 1 ≤ L) (hDeltaPos22 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (hLeft12 : 0 ≤ p₁)
    (hRightNonneg2 : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have hLogThree3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have hDeltaCube2 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have hCrossLe : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ hDeltaPos22
    nlinarith
  have hSumLe56 : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have hpLeH2 : p₂ ≤ H₂ := by nlinarith
  have hSecondTerm : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have hLogCoeffBound : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith

private theorem expectation_indicator_eq_prob {Ω : Type} (μ : FiniteDistribution Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.hProb2 E := by
  rw [FiniteDistribution.hProb2, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp


private theorem prod_expectation_error_terms {Ω₁ Ω₂ : Type} {μ₁ : FiniteDistribution Ω₁} {μ₂ : FiniteDistribution Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability)
    (F₁ negLogLeft A₁ : Ω₁ → ℝ) (negLogRight F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.abelianProd μ₂).supp, (μ₁.abelianProd μ₂).w ω *
      (F₁ ω.1 * negLogRight ω.2 + negLogLeft ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * negLogLeft ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * negLogRight b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * negLogLeft a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * negLogLeft a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := prod_expectation_mul μ₁ μ₂ F₁ negLogRight
  have e2 := prod_expectation_mul μ₁ μ₂ negLogLeft F₂
  have hExpA1 := prod_expectation_mul μ₁ μ₂ A₁ (fun _ => 1)
  have hExpA2 := prod_expectation_mul μ₁ μ₂ (fun _ => 1) A₂
  have hExpLeftE2 := prod_expectation_mul μ₁ μ₂ negLogLeft E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at hExpA1 hExpA2
  rw [← e1, ← e2, ← hExpA1, ← hExpA2, mul_assoc, ← hExpLeftE2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Side
variable {Ω α G : Type} [Nonempty G] (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ

private theorem scaled_rare_nonmode_prob_le_entropy (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if conditionalModeError μ x al (al a) ≤ δ ∧ x a ≠ conditionalMode μ x al (al a) then 1 else 0) ≤
      μ.condEntropy x al := by
  rw [cond_entropy_eq_sum_neg_log_cond_prob μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := conditionalProb_pos_of_weight_pos μ hμ x al ha h0
  have hNegLogNonneg : 0 ≤ -Real.log (conditionalProb μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (conditionalProb_mem_unit_interval μ hμ x al _ _).2; linarith
  unfold conditionalProb at hc hNegLogNonneg
  split_ifs with hE
  · have hcu := conditionalProb_le_error_of_ne_mode μ hμ x al hE.2
    unfold conditionalProb at hcu
    have hLogLe := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at hLogLe
    nlinarith
  · nlinarith

private theorem scaled_large_defect_prob_le_entropy :
    δ * ∑ a ∈ μ.supp, μ.w a * (if conditionalModeError μ x al (al a) ≤ δ then 0 else 1) ≤ μ.condEntropy x al := by
  rw [cond_entropy_eq_sum_neg_log_cond_prob μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := conditionalProb_pos_of_weight_pos μ hμ x al ha h0
  have hNegLogNonneg : 0 ≤ -Real.log (conditionalProb μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (conditionalProb_mem_unit_interval μ hμ x al _ _).2; linarith
  have hAux := conditionalProb_le_one_sub_error μ x al ha
  unfold conditionalProb at hc hNegLogNonneg hAux
  split_ifs with hF
  · nlinarith
  · have hu1 : conditionalModeError μ x al (al a) < 1 := by linarith
    have h1 := le_neg_log_one_sub hu1
    have h2 := Real.log_le_log hc hAux
    nlinarith

private theorem expected_small_defect_cost_eq :
    ∑ a ∈ μ.supp, μ.w a * ((if conditionalModeError μ x al (al a) ≤ δ then 2 * conditionalModeError μ x al (al a) else 0) +
      Real.log 3 * (if conditionalModeError μ x al (al a) ≤ δ ∧ x a ≠ conditionalMode μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if conditionalModeError μ x al (al a) ≤ δ ∧ x a ≠ conditionalMode μ x al (al a) then 1 else 0) := by
  have h := weighted_error_eq_mismatch_prob μ hμ x al (fun a => conditionalModeError μ x al a ≤ δ)
  rw [← expectation_indicator_eq_prob] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if conditionalModeError μ x al (al a) ≤ δ then 2 * conditionalModeError μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if conditionalModeError μ x al (al a) ≤ δ then conditionalModeError μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Side

private theorem cond_entropy_given_sum_le_of_small {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (hEpsLe14 : ε ≤ 1)
    (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (hH₁ : 0 ≤ μ₁.condEntropy x al) (hH₂ : 0 ≤ μ₂.condEntropy y be)
    (hs : μ₁.condEntropy x al + μ₂.condEntropy y be < Real.exp (-21 / ε)) :
    (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.condEntropy x al + μ₂.condEntropy y be) := by
  obtain ⟨L, hL2⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, hDelta⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have hSevenLeL : 7 ≤ L := by rw [hL2, le_div_iff₀ hε0]; linarith
  have hLEps : L * ε = 7 := by rw [hL2]; field_simp
  have hDeltaPos22 : 0 < δ := hDelta ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := exp_neg_le_one_div (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hSevenLeL
    rw [hDelta]; linarith
  have hDeltaCube2 : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [hDelta, ← Real.exp_nat_mul]; congr 1; rw [hL2]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [hDelta, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := exp_neg_le_one_div (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [hL2]; field_simp; ring
    linarith
  have hc₁ := conditionalProb_mem_unit_interval μ₁ h₁ x al
  have hc₂ := conditionalProb_mem_unit_interval μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ conditionalModeError μ₁ x al a := fun a => by have := (hc₁ (conditionalMode μ₁ x al a) a).2; unfold conditionalModeError; linarith
  have hWitness : ∀ b, 0 ≤ conditionalModeError μ₂ y be b := fun b => by have := (hc₂ (conditionalMode μ₂ y be b) b).2; unfold conditionalModeError; linarith
  have hw : ∀ ω ∈ (μ₁.abelianProd μ₂).supp, 0 < (μ₁.abelianProd μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [FiniteDistribution.abelianProd, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := condEntropy_le_crossEntropy (μ₁.abelianProd μ₂) (prod_is_probability2 h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => summandWeight δ (conditionalModeError μ₁ x al p.1) (conditionalModeError μ₂ y be p.2.1) (conditionalMode μ₁ x al p.1) (conditionalMode μ₂ y be p.2.1)
      (fun g => conditionalProb μ₁ x al g p.1) (fun h => conditionalProb μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => summand_weight_nonneg hδ1 (hu _) (hWitness _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => sum_summand_weights_le_one hδ1 (hu _) (hWitness _) (fun g => (hc₁ g _).1)
      (fun T => sum_conditionalProb_le_one μ₁ h₁ x al T _) (fun T => sum_conditionalProb_le_one μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, hRightBound3⟩ := hw ω hω hpos
      exact summand_weight_pos hδ1 (hWitness _) (conditionalProb_pos_of_weight_pos μ₁ h₁ x al h1 hw1) (conditionalProb_pos_of_weight_pos μ₂ h₂ y be h2 hRightBound3)
        (fun hNonzero => conditionalProb_le_error_of_ne_mode μ₁ h₁ x al hNonzero))
  obtain ⟨negLogLeft, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (conditionalProb μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨negLogRight, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (conditionalProb μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if conditionalModeError μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if conditionalModeError μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, hE1⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if conditionalModeError μ₁ x al (al a) ≤ δ ∧ x a ≠ conditionalMode μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, hE2⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if conditionalModeError μ₂ y be (be b) ≤ δ ∧ y b ≠ conditionalMode μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if conditionalModeError μ₁ x al (al a) ≤ δ then 2 * conditionalModeError μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if conditionalModeError μ₂ y be (be b) ≤ δ then 2 * conditionalModeError μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.abelianProd μ₂).w ω *
      (F₁ ω.1 * negLogRight ω.2 + negLogLeft ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * negLogLeft ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((prod_is_probability2 h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, hRightBound3⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := neg_log_summand_weight_le hδ1 (hu _) (hWitness _) (conditionalProb_pos_of_weight_pos μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (conditionalProb_pos_of_weight_pos μ₂ h₂ y be h2 hRightBound3) (hc₂ _ _).2 (fun hNonzero => conditionalProb_le_error_of_ne_mode μ₁ h₁ x al hNonzero)
      (δ := δ) (m₁ := conditionalMode μ₁ x al (al ω.1)) (m₂ := conditionalMode μ₂ y be (be ω.2)) (u := conditionalModeError μ₁ x al (al ω.1))
      (v := conditionalModeError μ₂ y be (be ω.2)) (c₁ := fun g => conditionalProb μ₁ x al g (al ω.1))
      (c₂ := fun h => conditionalProb μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ hE1 hE2 hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [prod_expectation_error_terms h₁ h₂]
    have hp₁ := scaled_rare_nonmode_prob_le_entropy μ₁ h₁ x al hDelta
    have hp₂ := scaled_rare_nonmode_prob_le_entropy μ₂ h₂ y be hDelta
    have hq₁ := scaled_large_defect_prob_le_entropy (δ := δ) μ₁ h₁ x al
    have hq₂ := scaled_large_defect_prob_le_entropy (δ := δ) μ₂ h₂ y be
    have hCostLeft := expected_small_defect_cost_eq (δ := δ) μ₁ h₁ x al
    have hCostRight := expected_small_defect_cost_eq (δ := δ) μ₂ h₂ y be
    have hEntropyLeft := (cond_entropy_eq_sum_neg_log_cond_prob μ₁ h₁.1 x al).symm
    have hEntropyRight := (cond_entropy_eq_sum_neg_log_cond_prob μ₂ h₂.1 y be).symm
    have hLeft12 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [hE1]; dsimp only; split_ifs <;> norm_num)
    have hRightNonneg2 : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [hE2]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ hE1 hE2 hA₁ hA₂
    unfold conditionalProb at *
    rw [hCostLeft, hCostRight, hEntropyLeft, hEntropyRight]
    have key := small_entropy_error_bound hLEps (by linarith) hDeltaPos22 (by linarith) hδ2 hH₁ hH₂ (hDeltaCube2 ▸ hs) hp₁ hp₂ hq₁ hq₂
      hLeft12 hRightNonneg2
    linarith

theorem small_entropy_summand_recovery : SmallEntropyFromBasics := by
  intro hAssump ε hε0 hEpsLe14 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (hAssump (μ₁.abelianProd μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (prod_is_probability2 h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (cond_entropy_given_sum_le_of_small hε0 hEpsLe14 μ₁ μ₂ x al y be h₁ h₂ (hAssump μ₁ x al al h₁).1 (hAssump μ₂ y be be h₂).1 hs)

end ArithmeticResults.SumProduct2
