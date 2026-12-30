import ZilberPink.Shimura.HermitianDomains.KillingForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ShimuraZilberPink.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def pmH (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def plH (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def GradingCondition (H v : 𝔸) : Prop := pmH H * v * (1 - pmH H) = 0 ∧ (1 - plH H) * v * plH H = 0

theorem H_pl (h : H * H * H = H) : H * plH H = -plH H := by
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem mul_projMinus_eq_of_cube (h : H * H * H = H) : H * pmH H = pmH H := by
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem lower (h : H * H * H = H) (e : H * W - W * H = -W) : W * plH H = 0 ∧ pmH H * W = 0 ∧ W ^ 3 = 0 := by
  have k1 : W * plH H = 0 := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have k2 : W * W * H = W * W := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * k1 - k1 * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨k1, ?_, ?_⟩
  · linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * k2 - k2 * W + W * W * e
theorem fil (h : H * H * H = H) (e : H * H' - H' * H = H - H') : pmH H * pmH H' = pmH H ∧ plH H' * plH H = plH H := by
  obtain ⟨k1, k2, -⟩ := lower (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : pmH H * H' = pmH H := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k2 + (2 : ℂ)⁻¹ • h
  have b : H' * plH H = -plH H := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k1 + (2 : ℂ)⁻¹ • h
  generalize pmH H = P at a ⊢
  generalize plH H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem commutator_eq_sub_swap (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem GradingCondition.tr (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : GradingCondition H v) : GradingCondition H' v := by
  obtain ⟨f1, f2⟩ := fil h e
  obtain ⟨f3, f4⟩ := fil h' (commutator_eq_sub_swap e)
  constructor
  · linear_combination (norm := noncomm_ring) pmH H' * k.1 * (1 - pmH H') - f3 * v * (1 - pmH H') - pmH H' * pmH H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - plH H') * k.2 * plH H' - (1 - plH H') * v * f4 - f2 * v * plH H * plH H'
theorem conj_cube_eq (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem projMinus_conj (e : g' * g = 1) : pmH (g * H * g') = g * pmH H * g' := by
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem projPlus_conj (e : g' * g = 1) : plH (g * H * g') = g * plH H * g' := by
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem preserves_filtration_conj_iff (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : GradingCondition (g * H * g') v ↔ GradingCondition H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [GradingCondition, GradingCondition, projMinus_conj e, projPlus_conj e, ← z (pmH H * _ * _), ← z ((1 - plH H) * _ * _)]
  generalize pmH H = P
  generalize plH H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def eq2 (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem eq2_inv {A : 𝔸} (h : A ^ 3 = 0) : eq2 A * eq2 (-A) = 1 := by
  simp only [eq2]
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem eq2_add {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : eq2 (A + B) = eq2 A * eq2 B := by
  simp only [eq2]
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem truncatedExp_mul_eq {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    eq2 A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * eq2 A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [eq2]
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end ShimuraZilberPink.L
