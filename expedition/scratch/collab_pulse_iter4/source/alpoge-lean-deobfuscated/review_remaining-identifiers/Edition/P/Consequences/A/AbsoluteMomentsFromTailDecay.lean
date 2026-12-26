/- Reading edition
Combines the tail sum formula for integer variables with geometric decay of two-sided tail
functionals to bound the sum of absolute expectations by 26 times the initial scale.
-/

module
public import P.Consequences.C.ConditionalIntegerTailDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.TailDecayMoments
open Finset Real IntegerTailDefinitions
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem prob_eq_sum_label_inter (μ : FiniteDistribution Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.hProb2 E = ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l ∧ E ω) := by
  unfold FiniteDistribution.hProb2
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto

private theorem prob_mono5 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω

private theorem prob_nonneg2 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem le_mul_entropyGauge_div2 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * tailWeight (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have hRatioNonneg : 0 ≤ a / m := div_nonneg ha hm.le
  have hRatioLeOne : a / m ≤ 1 := (div_le_one hm).mpr ham
  have hMulLogNonpos : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos hRatioNonneg hRatioLeOne
  have : m * (a / m) = a := by field_simp
  unfold tailWeight
  nlinarith

private theorem tail_weight_le_one {q : ℝ} (hq : 0 ≤ q) : tailWeight q ≤ 1 := by
  unfold tailWeight
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith

private theorem twoSidedTail_le_two (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    conditionalTailWeight μ X lam R ≤ 2 := by
  have hProbSum : ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) = 1 := by
    have := prob_eq_sum_label_inter μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold FiniteDistribution.hProb2
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) *
      tailWeight (μ.hProb2 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.hProb2 (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := prob_nonneg2 μ hμ (fun ω => lam ω = l)
          have ha := prob_nonneg2 μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (tail_weight_le_one (div_nonneg ha hm)) hm
      _ = 1 := by simpa using hProbSum
  unfold conditionalTailWeight
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]

private theorem abs_tail_prob_le_twoSidedTail (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.hProb2 (fun ω => t < |(X ω : ℝ)|) ≤ conditionalTailWeight μ X lam t := by
  have split : μ.hProb2 (fun ω => t < |(X ω : ℝ)|) =
      μ.hProb2 (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.hProb2 (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold FiniteDistribution.hProb2
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.hProb2 (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.hProb2 (fun ω => lam ω = l) *
        tailWeight (μ.hProb2 (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.hProb2 (fun ω => lam ω = l)) := by
    intro s
    rw [prob_eq_sum_label_inter μ lam]
    refine Finset.sum_le_sum fun l _ => le_mul_entropyGauge_div2 (prob_nonneg2 μ hμ _) ?_
    exact prob_mono5 μ hμ fun ω h => h.1
  rw [split]
  unfold conditionalTailWeight
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))

private theorem abs_int_cast_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem abs_tail_prob_eq_zero_of_bound (μ : FiniteDistribution Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.hProb2 (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold FiniteDistribution.hProb2
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [abs_int_cast_eq_natAbs] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega

private theorem expect_abs_eq_sum_tail_probs (μ : FiniteDistribution Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.expect2 (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.hProb2 (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold FiniteDistribution.expect2 FiniteDistribution.hProb2
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hFilterEq : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, abs_int_cast_eq_natAbs, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [hFilterEq, Finset.card_range, abs_int_cast_eq_natAbs, mul_comm]

private def maxSupportNatAbs (μ : FiniteDistribution Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs

private theorem natAbs_le_maxNatAbs (μ : FiniteDistribution Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ maxSupportNatAbs μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω

theorem exists_zero_combined_tail (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, totalAbsTailProb μ₁ μ₂ X Y T = 0 := by
  refine ⟨maxSupportNatAbs μ₁ X + maxSupportNatAbs μ₂ Y, ?_⟩
  unfold totalAbsTailProb
  rw [abs_tail_prob_eq_zero_of_bound μ₁ X _ fun ω hω => (natAbs_le_maxNatAbs μ₁ X hω).trans (Nat.le_add_right _ _),
    abs_tail_prob_eq_zero_of_bound μ₂ Y _ fun ω hω => (natAbs_le_maxNatAbs μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]

private theorem sum_le_of_fourfold_decay (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (huLeG : ∀ t, u t ≤ g t) (hgInitLe : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using hgInitLe
    | succ n ih =>
      have hle : R₁ ≤ 4 ^ n * R₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have h := decay _ hle
      rw [show 4 ^ (n + 1) * R₁ = 4 * (4 ^ n * R₁) by ring]
      calc g (4 * (4 ^ n * R₁)) ≤ g (4 ^ n * R₁) / 8 := h
        _ ≤ 4 / 8 ^ n / 8 := by linarith
        _ = 4 / 8 ^ (n + 1) := by rw [pow_succ]; field_simp
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc ∑ t ∈ range R₁, u t ≤ ∑ t ∈ range R₁, (2 : ℝ) := Finset.sum_le_sum fun t _ => hu2 t
      _ = 26 * R₁ - 24 * R₁ := by simp; ring
  | succ n ih =>
    have hmono : 4 ^ n * R₁ ≤ 4 ^ (n + 1) * R₁ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [← Finset.sum_range_add_sum_Ico _ hmono]
    have hDyadicSum : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((huLeG _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have hEightPow : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [hEightPow, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith

theorem expect_abs_add_le_of_tail_decay (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → conditionalTailWeight μ₁ X lam (4 * R) + conditionalTailWeight μ₂ Y mu (4 * R) ≤
        (conditionalTailWeight μ₁ X lam R + conditionalTailWeight μ₂ Y mu R) / 8) :
    μ₁.expect2 (fun ω => |(X ω : ℝ)|) + μ₂.expect2 (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := maxSupportNatAbs μ₁ X + maxSupportNatAbs μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (natAbs_le_maxNatAbs μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (natAbs_le_maxNatAbs μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => totalAbsTailProb μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => conditionalTailWeight μ₁ X lam R + conditionalTailWeight μ₂ Y mu R with hg
  have hsum : μ₁.expect2 (fun ω => |(X ω : ℝ)|) + μ₂.expect2 (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [expect_abs_eq_sum_tail_probs μ₁ X T hX, expect_abs_eq_sum_tail_probs μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (prob_nonneg2 μ₁ h₁ _) (prob_nonneg2 μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (prob_mono5 μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (prob_mono5 μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have hProbSum : ∀ (Ω : Type) (μ : FiniteDistribution Ω), μ.IsProbability → ∀ E : Ω → Prop, μ.hProb2 E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.hProb2 E ≤ μ.hProb2 (fun _ => True) := prob_mono5 μ hμ fun _ _ => trivial
      _ = 1 := by unfold FiniteDistribution.hProb2; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := hProbSum _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := hProbSum _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, totalAbsTailProb]
    linarith
  have huLeG : ∀ t, u t ≤ g t := fun t =>
    add_le_add (abs_tail_prob_le_twoSidedTail μ₁ h₁ X lam (Nat.cast_nonneg t))
      (abs_tail_prob_le_twoSidedTail μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have hgInitLe : g R₁ ≤ 4 := by
    have := twoSidedTail_le_two μ₁ h₁ X lam R₁
    have := twoSidedTail_le_two μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have hGDecay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have hBound := sum_le_of_fourfold_decay u g R₁ hanti hu2 huLeG hgInitLe hGDecay T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith

end ArithmeticResults.SumProduct2.TailDecayMoments
