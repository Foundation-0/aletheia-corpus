/- Reading edition
Evaluates order-weight sums as shifted indicators, computes tail filtrations and masses
proportional to κ, and shows the pairing of two order weights equals κ times the sum of
minima.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

variable {n : ℕ} {σ : Type}

private theorem sum_succ_eq_indicator {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sum_order_weight_mul (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (orderIndicator o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_succ_eq_indicator ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [orderIndicator]
  split_ifs <;> simp

private theorem order_weight_tail_eq_indicator (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    tailWeight (fun j : Fin n => orderIndicator o (α, j)) l = if l < o α then 1 else 0 := by
  rw [tailWeight, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [orderIndicator]; split_ifs <;> rfl,
    sum_succ_eq_indicator ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem order_weight_mass (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    GrowthScaleModels.weightedLevelMass n κ (fun j : Fin n => orderIndicator o (α, j)) = o α * κ := by
  rw [GrowthScaleModels.weightedLevelMass, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sum_order_weight_mul o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem order_weight_pairing_eq_sum_min [Fintype σ] [DecidableEq σ] {A : LocalExpansionData} (S : IntervalDimensionModel A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    blockMinGramForm S (fun q => (orderIndicator o q : ℝ)) (fun q => (orderIndicator o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [blockMinGramForm, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (orderIndicator o (α, i) : ℝ) * blockMinGram σ n S.κ (α, i) (β, j) * orderIndicator o' (β, j) =
        (orderIndicator o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [blockMinGram, Ne.symm hβ]) (by simp),
      ← sum_order_weight_mul o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockMinGram, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sum_order_weight_mul o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem order_weight_identities : weightVectorGramStatement := by
  intro A n S σ _ _ o ho
  have hSSpec := S.kappa_nonneg3
  refine ⟨?_, ?_, fun α l => order_weight_tail_eq_indicator o (ho α) l, fun o' ho' => order_weight_pairing_eq_sum_min S ho ho', ?_⟩
  · simp only [hRelation3, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [order_weight_pairing_eq_sum_min S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (orderIndicator o (α, i) : ℝ)).symm,
      sum_order_weight_mul o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [order_weight_tail_eq_indicator o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [order_weight_mass o (ho _), activeTopCount, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
