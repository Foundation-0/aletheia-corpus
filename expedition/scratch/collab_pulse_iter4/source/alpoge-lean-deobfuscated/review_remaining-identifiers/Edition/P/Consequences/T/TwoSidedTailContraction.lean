/- Reading edition
Combines one-sided estimates for both signs and coordinates to prove almost sure vanishing
at small initial tail probability and eightfold contraction when the scale quadruples.
-/

module
public import P.Consequences.P.PositiveEventEntropyWithSmallNoise
public import P.Consequences.T.ThresholdEntropySumWithSmallNoise
public import P.Consequences.C.ConditionalTailContractionAndRigidity
public import P.Consequences.N.NoisyThresholdEntropyBound
public import P.Consequences.N.NoisySignEntropyBound
public import P.Consequences.P.ProductMarginalsAndTailBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real IntegerTailDefinitions ConditionalTailDecay ConditionalTailContraction
open scoped Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type}

private lemma prob_nonneg2 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.hProb2 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma prob_mono2 (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.hProb2 E ≤ μ.hProb2 F := by
  unfold FiniteDistribution.hProb2
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma prob_le_add_of_imp_or (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.hProb2 G ≤ μ.hProb2 E + μ.hProb2 F := by
  rw [← BinaryEntropyBounds.prob_and_add_prob_not_and μ E G]
  exact add_le_add (prob_mono2 μ hμ fun ω h' => h'.1)
    (prob_mono2 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)

private lemma prob_eq_one_of_compl_nonpos (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (E : Ω → Prop) (h : μ.hProb2 (fun ω => ¬ E ω) ≤ 0) :
    μ.hProb2 E = 1 := by
  have h0 : 0 ≤ μ.hProb2 (fun ω => ¬ E ω) := prob_nonneg2 μ hμ _
  have hs : μ.hProb2 E + μ.hProb2 (fun ω => ¬ E ω) = 1 := by
    unfold FiniteDistribution.hProb2
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith

private lemma half_conditional_tail_weight_le_cond_entropy (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (c : Ω → δ)
    (hTail10 : ∀ l, 2 * μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.hProb2 fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) *
      tailWeight (μ.hProb2 (fun ω => c ω = l ∧ E ω) / μ.hProb2 (fun ω => c ω = l))) / 2 ≤ μ.condEntropy B c := by
  refine le_trans ?_ (BinaryEntropyBounds.half_avg_gauge_le_condEntropy μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (prob_mono2 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (hTail10 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := prob_nonneg2 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply BinaryEntropyBounds.entropyGauge_mono
  · exact div_nonneg (prob_nonneg2 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (prob_mono2 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (prob_mono2 μ hμ fun ω h => h.2) hm

theorem tail_decay_of_log_loss_bound (hEntropyBasics : EntropyBasics) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ)
    (hFourAux4 : θ ≤ 1 / 4) (hW : LogLossBound ε θ) : OneSidedTailContraction ε θ := by
  have hS := @sum_threshold_condEntropy_le hEntropyBasics ε θ hFourAux4 hW
  intro Ω δ γ μ Z V c W hμ hind hIndep87 hTail10 hnc r R hR hrR hneg hpos
  set T := tailFunctional μ Z c (4 * R) with hTDef2
  set A := tailFunctional μ Z c R with hADef2
  set w := μ.hProb2 (fun ω => (R : ℤ) < V ω) with hwInv
  have hA : 0 ≤ A := tailFunctional_nonneg μ hμ Z c R
  have hw : 0 ≤ w := prob_nonneg2 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hEntropyLower : ∀ j ∈ range R,
      ε * T / 2 < μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have hHalfTailLeCondEntropy : T / 2 ≤ μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      half_conditional_tail_weight_le_cond_entropy μ hμ Z c hTail10 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hHalfTailLeCondEntropy hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind hIndep87 r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have hSumLt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hEntropyLower
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSumLt
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hSumBound44 : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hProdPos9 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith

theorem zero_tail_decay_of_log_loss_bound (additionLawsExistIff : EntropyBasics) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ)
    (hFourAux4 : θ ≤ 1 / 4) (hW : LogLossBound ε θ) : OneSidedZeroTailContraction ε θ := by
  have hS := @positive_condEntropy_le_of_small_noise additionLawsExistIff ε θ hθ hFourAux4 hW
  intro Ω δ γ μ Z V c W hμ hind hIndep87 hTail10 hnc hneg hpos
  set T := tailFunctional μ Z c 0 with hTDef2
  set w := μ.hProb2 (fun ω => 0 < V ω) with hwInv
  have hA : 0 ≤ T := tailFunctional_nonneg μ hμ Z c 0
  have hw : 0 ≤ w := prob_nonneg2 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have affine_height_le_projection_add_const : T / 2 ≤ μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    half_conditional_tail_weight_le_cond_entropy μ hμ Z c hTail10 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have hEntropyLower : ε * T / 2 < μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left affine_height_le_projection_add_const hε.le
      linarith
  have hSumEq : (∑ l ∈ μ.supp.image c, μ.hProb2 (fun ω => c ω = l) *
      tailWeight (μ.hProb2 (fun ω => c ω = l ∧ 0 < Z ω) / μ.hProb2 (fun ω => c ω = l))) = T := by
    rw [hTDef2]
    unfold tailFunctional
    simp only [Int.cast_pos]
  have hSumBound44 := hS μ Z V c W hμ hind hIndep87 hneg hpos (ε * T / 16) (by positivity)
  rw [hSumEq] at hSumBound44
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hProdPos9 : 0 < ε * T := by positivity
  linarith

private lemma cast_lt_abs_of_signed_tail {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'

private lemma conditional_tail_weight_eq_sum_signed_tails (μ : FiniteDistribution Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    conditionalTailWeight μ X lam t =
      tailFunctional μ (fun ω => 1 * X ω) lam t + tailFunctional μ (fun ω => -1 * X ω) lam t := by
  unfold conditionalTailWeight
  rw [Finset.sum_pair (by norm_num)]
  rfl

private lemma signed_tail_probs_le_total_abs_tail_prob (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.abelianProd μ₂).hProb2 (fun ω => s * X ω.1 < -t) ≤ totalAbsTailProb μ₁ μ₂ X Y t ∧
      (μ₁.abelianProd μ₂).hProb2 (fun ω => t < s * X ω.1) ≤ totalAbsTailProb μ₁ μ₂ X Y t) ∧
    ((μ₁.abelianProd μ₂).hProb2 (fun ω => s * Y ω.2 < -t) ≤ totalAbsTailProb μ₁ μ₂ X Y t ∧
      (μ₁.abelianProd μ₂).hProb2 (fun ω => t < s * Y ω.2) ≤ totalAbsTailProb μ₁ μ₂ X Y t) := by
  rw [DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => s * X x < -t), DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂
      (fun x => t < s * X x),
    DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => s * Y y < -t), DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := prob_nonneg2 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := prob_nonneg2 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := prob_mono2 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => cast_lt_abs_of_signed_tail hs (Or.inr h)
  have x₂ := prob_mono2 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => cast_lt_abs_of_signed_tail hs (Or.inl h)
  have y₁ := prob_mono2 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => cast_lt_abs_of_signed_tail hs (Or.inr h)
  have y₂ := prob_mono2 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => cast_lt_abs_of_signed_tail hs (Or.inl h)
  unfold totalAbsTailProb
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma signed_one_sided_hypotheses_left (ε : ℝ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.abelianProd μ₂).hProb2 (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.abelianProd μ₂).hProb2 (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.abelianProd μ₂).hProb2 (fun ω => B (s * Y ω.2))) ∧
    (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.abelianProd μ₂).hProb2 (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.abelianProd μ₂).hProb2 fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hOmegaMem15 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [DisjointDimensionProduct.prod_prob_rectangle μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' hOmegaMem15 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [DisjointDimensionProduct.condEntropy_prod_fst μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ

private lemma signed_one_sided_hypotheses_right (ε : ℝ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.abelianProd μ₂).hProb2 (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.abelianProd μ₂).hProb2 (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.abelianProd μ₂).hProb2 (fun ω => B (s * X ω.1))) ∧
    (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.abelianProd μ₂).hProb2 (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.abelianProd μ₂).hProb2 fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.abelianProd μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hOmegaMem15 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, DisjointDimensionProduct.prod_prob_rectangle μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => B (s * X x)),
      DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' hOmegaMem15 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [DisjointDimensionProduct.condEntropy_prod_snd μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ

private lemma signed_tail_contraction_left {ε θ : ℝ} (hD : OneSidedTailContraction ε θ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : totalAbsTailProb μ₁ μ₂ X Y r ≤ θ) :
    tailFunctional μ₁ (fun x => s * X x) lam (4 * R) ≤
      (tailFunctional μ₁ (fun x => s * X x) lam R + tailFunctional μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := signed_one_sided_hypotheses_left ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := signed_tail_probs_le_total_abs_tail_prob μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.abelianProd μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (DisjointDimensionProduct.prod_is_probability μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [DisjointDimensionProduct.tailFunctional_prod_fst μ₁ μ₂ h₂ (fun x => s * X x) lam,
    DisjointDimensionProduct.tailFunctional_prod_fst μ₁ μ₂ h₂ (fun x => s * X x) lam,
    DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.hProb2 (fun y => (R : ℤ) < s * Y y) ≤ μ₂.hProb2 (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    prob_mono2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := DisjointDimensionProduct.tail_prob_le_tailFunctional μ₂ h₂ (fun y => s * Y y) mu R
  linarith

private lemma signed_tail_contraction_right {ε θ : ℝ} (hD : OneSidedTailContraction ε θ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : totalAbsTailProb μ₁ μ₂ X Y r ≤ θ) :
    tailFunctional μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (tailFunctional μ₂ (fun y => s * Y y) mu R + tailFunctional μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := signed_one_sided_hypotheses_right ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := signed_tail_probs_le_total_abs_tail_prob μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.abelianProd μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (DisjointDimensionProduct.prod_is_probability μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [DisjointDimensionProduct.tailFunctional_prod_snd μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    DisjointDimensionProduct.tailFunctional_prod_snd μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.hProb2 (fun x => (R : ℤ) < s * X x) ≤ μ₁.hProb2 (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    prob_mono2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := DisjointDimensionProduct.tail_prob_le_tailFunctional μ₁ h₁ (fun x => s * X x) lam R
  linarith

private lemma signed_tail_contraction_zero_left {ε θ : ℝ} (hDataZ : OneSidedZeroTailContraction ε θ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : totalAbsTailProb μ₁ μ₂ X Y 0 ≤ θ) :
    tailFunctional μ₁ (fun x => s * X x) lam 0 ≤
      (tailFunctional μ₁ (fun x => s * X x) lam 0 + tailFunctional μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := signed_one_sided_hypotheses_left ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := signed_tail_probs_le_total_abs_tail_prob μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hDataZ (μ₁.abelianProd μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (DisjointDimensionProduct.prod_is_probability μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [DisjointDimensionProduct.tailFunctional_prod_fst μ₁ μ₂ h₂ (fun x => s * X x) lam,
    DisjointDimensionProduct.prod_prob_snd2 μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.hProb2 (fun y => 0 < s * Y y) ≤ μ₂.hProb2 (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    prob_mono2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := DisjointDimensionProduct.tail_prob_le_tailFunctional μ₂ h₂ (fun y => s * Y y) mu 0
  linarith

private lemma signed_tail_contraction_zero_right {ε θ : ℝ} (hDataZ : OneSidedZeroTailContraction ε θ) (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : totalAbsTailProb μ₁ μ₂ X Y 0 ≤ θ) :
    tailFunctional μ₂ (fun y => s * Y y) mu 0 ≤
      (tailFunctional μ₂ (fun y => s * Y y) mu 0 + tailFunctional μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := signed_one_sided_hypotheses_right ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := signed_tail_probs_le_total_abs_tail_prob μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hDataZ (μ₁.abelianProd μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (DisjointDimensionProduct.prod_is_probability μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [DisjointDimensionProduct.tailFunctional_prod_snd μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    DisjointDimensionProduct.prod_prob_fst μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.hProb2 (fun x => 0 < s * X x) ≤ μ₁.hProb2 (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    prob_mono2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := DisjointDimensionProduct.tail_prob_le_tailFunctional μ₁ h₁ (fun x => s * X x) lam 0
  linarith

private lemma prob_eq_zero_eq_one_of_tails_nonpos (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : tailFunctional μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : tailFunctional μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.hProb2 (fun ω => X ω = 0) = 1 := by
  apply prob_eq_one_of_compl_nonpos μ hμ
  have p₁ := DisjointDimensionProduct.tail_prob_le_tailFunctional μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := DisjointDimensionProduct.tail_prob_le_tailFunctional μ hμ (fun ω => -1 * X ω) lam 0
  have := prob_le_add_of_imp_or μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith

theorem vanishing_and_two_sided_tail_decay (additionLawsExistIff : EntropyBasics) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ)
    (hFourAux4 : θ ≤ 1 / 4) (hW : LogLossBound ε θ) :
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    TailContractionHypotheses ε μ₁ μ₂ X lam Y mu W →
    (totalAbsTailProb μ₁ μ₂ X Y 0 ≤ θ → (μ₁.abelianProd μ₂).hProb2 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → totalAbsTailProb μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      conditionalTailWeight μ₁ X lam (4 * R) + conditionalTailWeight μ₂ Y mu (4 * R) ≤
        (conditionalTailWeight μ₁ X lam R + conditionalTailWeight μ₂ Y mu R) / 8 := by
  have hD := @tail_decay_of_log_loss_bound additionLawsExistIff ε hε θ hθ hFourAux4 hW
  have hDataZ := @zero_tail_decay_of_log_loss_bound additionLawsExistIff ε hε θ hθ hFourAux4 hW
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : totalAbsTailProb μ₁ μ₂ X Y 0 ≤ θ := ht
    have a₁ := signed_tail_contraction_zero_left hDataZ μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := signed_tail_contraction_zero_left hDataZ μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := signed_tail_contraction_zero_right hDataZ μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := signed_tail_contraction_zero_right hDataZ μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := tailFunctional_nonneg μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := tailFunctional_nonneg μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := tailFunctional_nonneg μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := tailFunctional_nonneg μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [DisjointDimensionProduct.prod_prob_rectangle μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      prob_eq_zero_eq_one_of_tails_nonpos μ₁ h₁ X lam (by linarith) (by linarith),
      prob_eq_zero_eq_one_of_tails_nonpos μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hThetaLe : θ ≤ θ := le_rfl
    have ht' : totalAbsTailProb μ₁ μ₂ X Y r ≤ θ := ht.trans hThetaLe
    have hrLe : (r : ℝ) ≤ θ * R := hrR.trans (mul_le_mul_of_nonneg_right hThetaLe (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right hFourAux4 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := signed_tail_contraction_left hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hrLe ht'
    have a₂ := signed_tail_contraction_left hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hrLe ht'
    have b₁ := signed_tail_contraction_right hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hrLe ht'
    have b₂ := signed_tail_contraction_right hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hrLe ht'
    have c₁ := tailFunctional_nonneg μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := tailFunctional_nonneg μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := tailFunctional_nonneg μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := tailFunctional_nonneg μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [conditional_tail_weight_eq_sum_signed_tails, conditional_tail_weight_eq_sum_signed_tails, conditional_tail_weight_eq_sum_signed_tails, conditional_tail_weight_eq_sum_signed_tails]
    linarith

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
