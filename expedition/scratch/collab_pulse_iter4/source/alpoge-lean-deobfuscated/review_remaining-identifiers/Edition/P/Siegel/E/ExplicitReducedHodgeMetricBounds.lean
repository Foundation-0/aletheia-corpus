/- Reading edition
Writes the Hodge metric and the shifted complex structure in blocks.
An inverse estimate controls their entries at reduced points and
gives a lower bound for the quadratic form of the Hodge metric.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.E.ExplicitInverseWeightedEstimate
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex

variable {g : ℕ}

private lemma hodge_metric_eq_fromBlocks (τ : CoordinateFamily g) :
    extendModuli τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [extendModuli, hcLe2, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma complex_structure_add_shift_eq_fromBlocks (τ : CoordinateFamily g) :
    hcLe2 τ + empty2 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [hcLe2, empty2, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma abs_matrix_mul_apply_le3 {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma dot_mulVec_comm_of_symm {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma block_quadratic_form_complete_square {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [dot_mulVec_comm_of_symm hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := dot_mulVec_comm_of_symm hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    dot_mulVec_comm_of_symm hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def blockMetricConstant (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma block_constant_pos_and_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < blockMetricConstant g c c₁ ∧ c₁⁻¹ ≤ blockMetricConstant g c c₁ ∧ g * c₁⁻¹ ≤ blockMetricConstant g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ blockMetricConstant g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ blockMetricConstant g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ blockMetricConstant g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ blockMetricConstant g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ blockMetricConstant g c c₁ ∧ 2 * c₁⁻¹ ≤ blockMetricConstant g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ blockMetricConstant g c c₁ := by
  have hu := inv_pos.2 hc₁
  have hWitness := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have hInvProdNonneg : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have hGInvNonneg : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have hGSqInvNonneg : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have hCoeffNonneg : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold blockMetricConstant
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma inverse_block_entry_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hYBound32 : ∀ i j, c * |y i j| ≤ d i) (hWLe13 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have hWBound20 : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (hWLe13 i k) (inv_pos.2 hc₁).le
  have hWAbs : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (hWBound20 k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    abs_matrix_mul_apply_le3 (fun k => hx i k) (fun k => hWAbs k j)
  refine ⟨hWBound20, hWAbs, fun i j => ?_, hxW, fun i j => abs_matrix_mul_apply_le3 (fun k => hWBound20 i k)
    (fun k => hx k j), fun i j => abs_matrix_mul_apply_le3 (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (hYBound32 i j) (inv_pos.2 hc).le

private lemma inv_mul_le_of_le_mul_bound {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma metric_block_entry_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hYBound32 : ∀ i j, c * |y i j| ≤ d i) (hWLe13 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (blockMetricConstant g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨hConst9, -, hScaleLe26, hEstimate, hEstimateAlt, -⟩ := block_constant_pos_and_bounds (g := g) hc hc₁
  obtain ⟨hWBound20, -, hWMem, hxW, hWx, hClose5⟩ := inverse_block_entry_bounds hc hc₁ hx hd hYBound32 hWLe13
  have hdPos3 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have hOneLe47 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have hWitness := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact inv_mul_le_of_le_mul_bound hConst9 (inv_pos.2 (hdPos3 i)).le (hWBound20 i j) (block_constant_pos_and_bounds hc hc₁).2.1
  · refine inv_mul_le_of_le_mul_bound hConst9 (inv_pos.2 (hdPos3 i)).le ((hWx i j).trans ?_) hScaleLe26
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := hdPos3 i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine inv_mul_le_of_le_mul_bound hConst9 (hdPos3 i).le ((hxW i j).trans ?_) hEstimate
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hOneLe47 i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine inv_mul_le_of_le_mul_bound hConst9 (hdPos3 i).le ((abs_add_le _ _).trans ?_) hEstimateAlt
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hOneLe47 i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [hWMem i j, hClose5 i j]

private lemma structure_block_entry_le_one {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hYBound32 : ∀ i j, c * |y i j| ≤ d i) (hWLe13 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (blockMetricConstant g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hConst9, -, -, -, -, hSmallBound, hMidBound, hLargeBound, -⟩ := block_constant_pos_and_bounds (g := g) hc hc₁
  obtain ⟨-, hWAbs, -, hxW, hWx, hClose5⟩ := inverse_block_entry_bounds hc hc₁ hx hd hYBound32 hWLe13
  have key : ∀ X, X ≤ blockMetricConstant g c c₁ → (blockMetricConstant g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ hConst9, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have hWitness := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hClose5 i j).trans (by linarith))
  · exact key _ ((hWAbs i j).trans hSmallBound)
  · have hdPos3 : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma metric_block_quadratic_lower_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (hYPos6 : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (hWPos7 : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (blockMetricConstant g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨hConst9, -, -, -, -, -, -, -, hAuxIneq, hFinalIneq⟩ := block_constant_pos_and_bounds (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [block_quadratic_form_complete_square hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hcInvPos := inv_pos.2 hc
  have hdPos3 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have hInvLe : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have hOneLe47 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hya := hWPos7 (a - x *ᵥ b)
  have hyb := hYPos6 b
  generalize he : a - x *ᵥ b = e at hya ⊢
  generalize hInvSum2 : ∑ i, (d i)⁻¹ * e i ^ 2 = invSum at hya
  generalize hSum22 : ∑ i, d i * b i ^ 2 = ShiftedBaseIndex at hyb ⊢
  have hWeightedNonneg : 0 ≤ invSum := hInvSum2 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (hdPos3 i)).le (sq_nonneg _)
  have hWeightedSumNonneg : 0 ≤ ShiftedBaseIndex := hSum22 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hdPos3 i).le (sq_nonneg _)
  have hSumSqLe : ∑ k, b k ^ 2 ≤ c⁻¹ * ShiftedBaseIndex := by
    rw [← hSum22, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (hOneLe47 k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * ShiftedBaseIndex) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * ShiftedBaseIndex) :=
        mul_le_mul hx2 hSumSqLe (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have hWeightedSumLe : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * invSum + g ^ 2 * c⁻¹ ^ 2 / 2 * ShiftedBaseIndex := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * ShiftedBaseIndex) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (hdPos3 i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * ShiftedBaseIndex)) :=
              mul_le_mul (hInvLe i) (hxb i) (sq_nonneg _) hcInvPos.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * ShiftedBaseIndex)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * ShiftedBaseIndex) := by ring
            linarith
      _ = 2 * invSum + g * (g * c⁻¹ ^ 2 / 2 * ShiftedBaseIndex) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hInvSum2, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * invSum + g ^ 2 * c⁻¹ ^ 2 / 2 * ShiftedBaseIndex := by ring
  have hR1 : (blockMetricConstant g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (blockMetricConstant g c c₁)⁻¹ * 2 = c₁ * ((blockMetricConstant g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hConst9, mul_one]; exact hAuxIneq) hc₁.le
      _ = c₁ := mul_one c₁
  have hScaleLe26 : (blockMetricConstant g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (blockMetricConstant g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((blockMetricConstant g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hConst9, mul_one]; exact hFinalIneq) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (blockMetricConstant g c c₁)⁻¹ := inv_nonneg.2 hConst9.le
  generalize (blockMetricConstant g c c₁)⁻¹ = r at hR1 hScaleLe26 hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + ShiftedBaseIndex) ≤ r * (2 * invSum + g ^ 2 * c⁻¹ ^ 2 / 2 * ShiftedBaseIndex + ShiftedBaseIndex) :=
        mul_le_mul_of_nonneg_left (add_le_add hWeightedSumLe le_rfl) hr
    _ = r * 2 * invSum + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * ShiftedBaseIndex := by ring
    _ ≤ c₁ * invSum + c * ShiftedBaseIndex :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 hWeightedNonneg) (mul_le_mul_of_nonneg_right hScaleLe26 hWeightedSumNonneg)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add hya hyb

private lemma reduced_fromBlocks_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : LaurentPoly c y d) (hW : LaurentPoly c₁ W fun i => (d i)⁻¹) :
    LaurentPoly (blockMetricConstant g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
             (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (blockMetricConstant g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hys, -, hYBound32, hYPos6⟩ := hy
  obtain ⟨hWs, -, hWLe13, hWPos7⟩ := hW
  have hdPos3 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, metric_block_entry_bound hc hc₁ hx hd hYBound32 hWLe13,
    metric_block_quadratic_lower_bound hc hc₁ hxs hWs hx hd hYPos6 hWPos7⟩, structure_block_entry_le_one hc hc₁ hx hd hYBound32 hWLe13⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, hys.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (hdPos3 i)
    · exact hdPos3 i

private lemma explicit_metric_bounds_of_inverse_estimate (h1 : ExplicitWeightedInverseBound) : ExplicitReducedMetricBounds := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, hC1Prop, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(blockMetricConstant g c c₁)⁻¹, GrowthBounds.real_le_E_succ_of_abs_le (k := 1) hR (by rw [inv_inv, blockMetricConstant]; have := GrowthBounds.le_E_of_le 1 hκ; have := GrowthBounds.real_le_E_of_le_base 1 hcR; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), inv_pos.2 (block_constant_pos_and_bounds hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨hTauLe, -⟩, hd, hEntryBound, hLow, hTailBound⟩ := hτ
  have hy : LaurentPoly c (τ.map im) fun i => (τ i i).im :=
    ⟨hTauLe.map _, fun i => hc.trans_le (hd i), fun i j => hEntryBound i j, fun m => hLow m⟩
  have hW := (hS1 _ _ hy).2
  rw [hodge_metric_eq_fromBlocks, complex_structure_add_shift_eq_fromBlocks]
  exact reduced_fromBlocks_bounds hc hc₁ (hTauLe.map _) hTailBound hd hy hW

theorem explicit_reduced_metric_bounds : ExplicitReducedMetricBounds :=
  explicit_metric_bounds_of_inverse_estimate explicit_inverse_weighted_estimate

end Siegel2
