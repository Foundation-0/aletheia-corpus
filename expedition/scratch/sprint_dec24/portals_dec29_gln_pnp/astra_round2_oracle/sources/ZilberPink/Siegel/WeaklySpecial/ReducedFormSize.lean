import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.ComparableInverse
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex

variable {g : ℕ}

private lemma siegelQuadForm_eq_fromBlocks (τ : Pt g) :
    qf τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [qf, cx, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma complexStructure_add_nil_eq_fromBlocks (τ : Pt g) :
    cx τ + nil (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [cx, nil, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma abs_mul_apply_le {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma dotProduct_mulVec_of_isSymm {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma quadForm_fromBlocks {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [dotProduct_mulVec_of_isSymm hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := dotProduct_mulVec_of_isSymm hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    dotProduct_mulVec_of_isSymm hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def weightBound (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma le_weightBound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < weightBound g c c₁ ∧ c₁⁻¹ ≤ weightBound g c c₁ ∧ g * c₁⁻¹ ≤ weightBound g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ weightBound g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ weightBound g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ weightBound g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ weightBound g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ weightBound g c c₁ ∧ 2 * c₁⁻¹ ≤ weightBound g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ weightBound g c c₁ := by
  have hu := inv_pos.2 hc₁
  have hv := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t3 : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have t4 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have t5 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have t6 : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold weightBound
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma entry_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hyent : ∀ i j, c * |y i j| ≤ d i) (hWent : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have hWrow : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (hWent i k) (inv_pos.2 hc₁).le
  have hWuni : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (hWrow k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    abs_mul_apply_le (fun k => hx i k) (fun k => hWuni k j)
  refine ⟨hWrow, hWuni, fun i j => ?_, hxW, fun i j => abs_mul_apply_le (fun k => hWrow i k)
    (fun k => hx k j), fun i j => abs_mul_apply_le (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (hyent i j) (inv_pos.2 hc).le

private lemma inv_mul_le_of_le_mul {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma siegelQuadForm_entries_le {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hyent : ∀ i j, c * |y i j| ≤ d i) (hWent : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (weightBound g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨hR0, -, hR2, hR3, hR4, -⟩ := le_weightBound (g := g) hc hc₁
  obtain ⟨hWrow, -, hyrow, hxW, hWx, hxWx⟩ := entry_bounds hc hc₁ hx hd hyent hWent
  have hd0 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have hvd : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have hv := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact inv_mul_le_of_le_mul hR0 (inv_pos.2 (hd0 i)).le (hWrow i j) (le_weightBound hc hc₁).2.1
  · refine inv_mul_le_of_le_mul hR0 (inv_pos.2 (hd0 i)).le ((hWx i j).trans ?_) hR2
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := hd0 i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine inv_mul_le_of_le_mul hR0 (hd0 i).le ((hxW i j).trans ?_) hR3
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hvd i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine inv_mul_le_of_le_mul hR0 (hd0 i).le ((abs_add_le _ _).trans ?_) hR4
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hvd i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [hyrow i j, hxWx i j]

private lemma nil_entries {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hyent : ∀ i j, c * |y i j| ≤ d i) (hWent : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (weightBound g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hR0, -, -, -, -, hR5, hR6, hR7, -⟩ := le_weightBound (g := g) hc hc₁
  obtain ⟨-, hWuni, -, hxW, hWx, hxWx⟩ := entry_bounds hc hc₁ hx hd hyent hWent
  have key : ∀ X, X ≤ weightBound g c c₁ → (weightBound g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ hR0, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have hv := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxWx i j).trans (by linarith))
  · exact key _ ((hWuni i j).trans hR5)
  · have hd0 : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma siegelQuadForm_lower_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (hylow : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (hWlow : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (weightBound g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨hR0, -, -, -, -, -, -, -, hR8, hR9⟩ := le_weightBound (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [quadForm_fromBlocks hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hv0 := inv_pos.2 hc
  have hd0 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have hdv : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have hvd : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hWe := hWlow (a - x *ᵥ b)
  have hyb := hylow b
  generalize he : a - x *ᵥ b = e at hWe ⊢
  generalize hSe : ∑ i, (d i)⁻¹ * e i ^ 2 = Se at hWe
  generalize hSb : ∑ i, d i * b i ^ 2 = Sb at hyb ⊢
  have hSe0 : 0 ≤ Se := hSe ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (hd0 i)).le (sq_nonneg _)
  have hSb0 : 0 ≤ Sb := hSb ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hd0 i).le (sq_nonneg _)
  have hbb : ∑ k, b k ^ 2 ≤ c⁻¹ * Sb := by
    rw [← hSb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (hvd k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * Sb) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * Sb) :=
        mul_le_mul hx2 hbb (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have hSa : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * Se + g ^ 2 * c⁻¹ ^ 2 / 2 * Sb := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * Sb) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (hd0 i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * Sb)) :=
              mul_le_mul (hdv i) (hxb i) (sq_nonneg _) hv0.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * Sb)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * Sb) := by ring
            linarith
      _ = 2 * Se + g * (g * c⁻¹ ^ 2 / 2 * Sb) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSe, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * Se + g ^ 2 * c⁻¹ ^ 2 / 2 * Sb := by ring
  have hR1 : (weightBound g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (weightBound g c c₁)⁻¹ * 2 = c₁ * ((weightBound g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hR0, mul_one]; exact hR8) hc₁.le
      _ = c₁ := mul_one c₁
  have hR2 : (weightBound g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (weightBound g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((weightBound g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hR0, mul_one]; exact hR9) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (weightBound g c c₁)⁻¹ := inv_nonneg.2 hR0.le
  generalize (weightBound g c c₁)⁻¹ = r at hR1 hR2 hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + Sb) ≤ r * (2 * Se + g ^ 2 * c⁻¹ ^ 2 / 2 * Sb + Sb) :=
        mul_le_mul_of_nonneg_left (add_le_add hSa le_rfl) hr
    _ = r * 2 * Se + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * Sb := by ring
    _ ≤ c₁ * Se + c * Sb :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 hSe0) (mul_le_mul_of_nonneg_right hR2 hSb0)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add hWe hyb

private lemma wt_fromBlocks {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : ComparableToWeights c y d) (hW : ComparableToWeights c₁ W fun i => (d i)⁻¹) :
    ComparableToWeights (weightBound g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
                         (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (weightBound g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hys, -, hyent, hylow⟩ := hy
  obtain ⟨hWs, -, hWent, hWlow⟩ := hW
  have hd0 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, siegelQuadForm_entries_le hc hc₁ hx hd hyent hWent,
    siegelQuadForm_lower_bound hc hc₁ hxs hWs hx hd hylow hWlow⟩, nil_entries hc hc₁ hx hd hyent hWent⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, hys.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (hd0 i)
    · exact hd0 i

private lemma s4_of_s1 (h1 : S1) : S4 := by
  intro g c hc
  obtain ⟨c₁, hc₁, hS1⟩ := h1 (Fin g) c hc
  refine ⟨(weightBound g c c₁)⁻¹, inv_pos.2 (le_weightBound hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨hτs, -⟩, hd, hent, hlow, hre⟩ := hτ
  have hy : ComparableToWeights c (τ.map im) fun i => (τ i i).im :=
    ⟨hτs.map _, fun i => hc.trans_le (hd i), fun i j => hent i j, fun m => hlow m⟩
  have hW := (hS1 _ _ hy).2
  rw [siegelQuadForm_eq_fromBlocks, complexStructure_add_nil_eq_fromBlocks]
  exact wt_fromBlocks hc hc₁ (hτs.map _) hre hd hy hW

theorem S4_holds : S4 :=
  s4_of_s1 S1_holds

end SiegelZilberPink
