/- Reading edition
Identifies inner products of prime power combinations with a symmetric block Gram form and
bounds squared distances using sums of absolute coordinate differences within blocks.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.AuxiliaryLemmas2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma block_min_gram_symm (κ : ℝ) (x y : σ × Fin n) : blockMinGram σ n κ x y = blockMinGram σ n κ y x := by
  unfold blockMinGram
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma block_gram_form_symm (S : PrimePowerApproximationData d n) (a b : σ × Fin n → ℝ) : blockMinGramForm S a b = blockMinGramForm S b a := by
  unfold blockMinGramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [block_min_gram_symm]; ring

lemma block_gram_form_sub_self (S : PrimePowerApproximationData d n) (a b : σ × Fin n → ℝ) :
    blockMinGramForm S (fun x => a x - b x) (fun x => a x - b x) = blockMinGramForm S a a + blockMinGramForm S b b - 2 * blockMinGramForm S a b := by
  have h : blockMinGramForm S (fun x => a x - b x) (fun x => a x - b x) =
      blockMinGramForm S a a - blockMinGramForm S a b - blockMinGramForm S b a + blockMinGramForm S b b := by
    simp only [blockMinGramForm, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, block_gram_form_symm S b a]; ring

lemma inner_self {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : MetricCone.pairing2 x x = MetricCone.norm2 x ^ 2 := by
  unfold MetricCone.pairing2; rw [dist_self]; ring

theorem combination_gram_identities : CombinationGramIdentities := by
  intro A d n S σ _ _ P E a b hP hU
  have hSProp := S.scheme_tensor_admissible P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      MetricCone.pairing2 (S.ζ P E u) (S.ζ P E v) = blockMinGramForm S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => hSProp.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      MetricCone.norm2 (S.ζ P E u) ^ 2 = blockMinGramForm S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, inner_self]
  have hs := block_gram_form_sub_self S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = blockMinGramForm S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold MetricCone.pairing2; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold weightDist; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold weightDist
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold MetricCone.norm2; exact dist_nonneg)]

lemma row (S : PrimePowerApproximationData d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma gram_self_le_sum_sq_block_norms (S : PrimePowerApproximationData d n) (c : σ × Fin n → ℝ) :
    blockMinGramForm S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.kappa_nonneg3
  have step : blockMinGramForm S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold blockMinGramForm
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold blockMinGram
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hMinLe : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hMinLe ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hMinLe hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem gram_dist_sq_le_block_sum : GramDistanceBlockBound := by
  intro A d n S σ _ _ a b
  have key := gram_self_le_sum_sq_block_norms S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.kappa_nonneg3; positivity
  unfold weightDist
  by_cases h0 : 0 ≤ blockMinGramForm S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem gram_identities_of_combined_laws : CombinationGramIdentitiesReduction := fun _ _ => combination_gram_identities
theorem gram_dist_bound_of_combined_laws : GramDistanceBlockBoundReduction := fun _ _ => gram_dist_sq_le_block_sum

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.AuxiliaryLemmas2
