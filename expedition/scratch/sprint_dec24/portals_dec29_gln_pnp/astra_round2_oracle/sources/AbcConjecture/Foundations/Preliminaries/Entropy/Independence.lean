module

public import AbcConjecture.Foundations.HadamardValuedLattices.Entropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.FiniteEntropy₂
variable {Ω α β : Type*} [Fintype Ω]

private theorem prob_congr₆ {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : pr p = pr q :=
  congrArg pr (funext fun ω => propext (h ω))

private theorem prob_pos₂ {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < pr p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem prob_eq_zero {p : Ω → Prop} (h : ∀ ω, ¬p ω) : pr p = 0 := by
  simp [pr, h]

private theorem mean_comp (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, pr (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, pr, div_mul_eq_mul_div]

private theorem sum_prob_eq_one₂ [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, pr (fun ω => Y ω = a) = 1 := by
  simpa using (mean_comp Y (fun _ => 1) hs).symm

private theorem mul_log_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem prob_eq_of_entropy_eq_crossEntropy [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, pr (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < pr (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (prob_eq_zero fun ω e => h (e ▸ hq ω))
  have term := fun a ha => mul_log_le (prob_nonneg₅ fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [H_eq_mean, mean_comp Y (fun a => -Real.log (pr fun ω => Y ω = a)) hs,
    mean_comp Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, pr (fun ω => Y ω = a) * (Real.log (q a) - Real.log (pr fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - pr fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, sum_prob_eq_one₂ Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem indep_of_H_pair {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    pr (fun ω => Y ω = a ∧ Z ω = b) = pr (fun ω => Y ω = a) * pr fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [pr]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have hZ : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have posY : ∀ ω, 0 < pr fun ω' => Y ω' = Y ω := fun ω => prob_pos₂ (ω := ω) rfl
  have posZ : ∀ ω, 0 < pr fun ω' => Z ω' = Z ω := fun ω => prob_pos₂ (ω := ω) rfl
  rw [prob_congr₆ (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine prob_eq_of_entropy_eq_crossEntropy (fun ω => (Y ω, Z ω)) (fun c => pr (fun ω => Y ω = c.1) * pr fun ω => Z ω = c.2)
    (fun ω => mul_pos (posY ω) (posZ ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (hZ ω))
    (fun _ _ => mul_nonneg (prob_nonneg₅ _) (prob_nonneg₅ _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => pr (fun ω => Y ω = a) * pr fun ω => Z ω = b), ← Finset.sum_mul_sum,
      sum_prob_eq_one₂ Y hY, sum_prob_eq_one₂ Z hZ, one_mul]
  · simp only [fun ω => Real.log_mul (posY ω).ne' (posZ ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, H_eq_mean Y, H_eq_mean Z]

end AbcFoundations.FiniteEntropy₂
