module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteEntropy₂
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def pr (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (pr fun ω => Y ω = a)
def condH (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section tools

private theorem uniformProb_nonneg (p : Ω → Prop) : 0 ≤ pr p := by
  unfold pr; positivity

private theorem prob_mono₆ {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : pr p ≤ pr q := by
  classical
  unfold pr
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem uniformProb_le_one (p : Ω → Prop) : pr p ≤ 1 := by
  unfold pr
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem card_pos_of_elem (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem pr_pos {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < pr p := by
  unfold pr
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (card_pos_of_elem ω)
  simpa using h

private theorem prob_self_pos₂ (Y : Ω → α) (ω : Ω) : 0 < pr fun ω' => Y ω' = Y ω :=
  pr_pos (ω := ω) rfl

private theorem prob_not₂ [Nonempty Ω] (p : Ω → Prop) : pr (fun ω => ¬ p ω) = 1 - pr p := by
  classical
  have hN := (card_pos_of_elem (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold pr
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem sum_prob_and (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, pr (fun ω => Y ω = a ∧ p ω) = pr p := by
  classical
  unfold pr
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem sum_prob_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, pr (fun ω => Y ω = a) ≤ 1 := by
  have h := sum_prob_and Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ uniformProb_le_one _

private theorem mean_comp (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, pr (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, pr, div_mul_eq_mul_div]

private theorem mean_ite (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = pr p * x + pr (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, pr, pr,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem mean_const [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (card_pos_of_elem (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem mean_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem H_mean (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (pr fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [mean_comp Y (fun a => -Real.log (pr fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem H_of_isEmpty [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H_mean]

private theorem condEntropy_of_isEmpty [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : condH Y Z = 0 := by
  simp [condH, H_of_isEmpty]

private theorem H_mono {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [H_mean, H_mean]
  exact mean_mono fun ω => neg_le_neg (Real.log_le_log (prob_self_pos₂ Z ω) (prob_mono₆ fun ω' => h ω' ω))

private theorem gibbs (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [H_of_isEmpty]
  have hpt : ∀ ω, -Real.log (pr fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (pr fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (prob_self_pos₂ Y ω))
    rw [Real.log_div (hq ω).ne' (prob_self_pos₂ Y ω).ne'] at h
    linarith
  have hratio : (∑ ω, q (Y ω) / pr fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [mean_comp Y (fun a => q a / pr fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := mean_mono hpt
  rw [← H_mean, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, mean_const] at h
  linarith

private theorem cond_gibbs (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    condH Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have hZ : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := gibbs (fun ω => (Y ω, Z ω)) (fun x => pr (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (prob_self_pos₂ Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨hZ ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (uniformProb_nonneg _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_prob_le_one Z hZ)
      change ∑ a ∈ s b, pr (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (uniformProb_nonneg _) (h1 b))
  have hsplit : ∀ ω, -Real.log (pr (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (pr fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (prob_self_pos₂ Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← H_mean] at h
  rw [condH]
  linarith

private theorem fano_aux (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    condH Y Z ≤ Real.binEntropy (pr fun ω => Y ω ≠ f (Z ω)) +
      (pr fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [condEntropy_of_isEmpty, pr]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := pr fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := uniformProb_nonneg _
  have hε1 : ε ≤ 1 := uniformProb_le_one _
  have hright : pr (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := prob_not₂ _
  have h := cond_gibbs Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (pr_pos (ω := ω) hω) hk
      · exact hright ▸ pr_pos (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 hε1])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hwrong : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have hguess : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right hwrong (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right hguess (sub_nonneg.2 hε1)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [mean_ite, hright, ← hε] at h
  have hlog : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem H_le_log_card_of_mem (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simpa only [H_of_isEmpty] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := gibbs Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [mean_const, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end tools

theorem condEntropy_le₂ (Y : Ω → α) (Z : Ω → β) : condH Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [H_mean]
  exact cond_gibbs Y Z (fun a _ => pr fun ω => Y ω = a) (prob_self_pos₂ Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => uniformProb_nonneg _) fun _ => sum_prob_le_one Y hY
theorem fano [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    condH Y Z ≤ Real.binEntropy (pr fun ω => Y ω ≠ f (Z ω)) +
      (pr fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  fano_aux Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem prob_nonneg₅ (p : Ω → Prop) : 0 ≤ pr p := uniformProb_nonneg p
theorem uniformProb_le_one₂ (p : Ω → Prop) : pr p ≤ 1 := uniformProb_le_one p
theorem H_nonneg (Y : Ω → α) : 0 ≤ H Y := by
  rw [H_mean]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (prob_nonneg₅ _) (uniformProb_le_one₂ _)))
    (Nat.cast_nonneg _)
theorem H_le_of_fun {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  H_mono h
theorem H_congr {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (H_le_of_fun fun ω ω' => (h ω ω').1) (H_le_of_fun fun ω ω' => (h ω ω').2)
theorem H_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, pr (fun ω' => p (e ω')) = pr p := fun p => by
    unfold pr
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [H_mean, H_mean, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem H_le_log_card [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  H_le_log_card_of_mem Y fun _ => Finset.mem_univ _
theorem H_eq_mean (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (pr fun ω' => Y ω' = Y ω)) / Fintype.card Ω := H_mean Y
theorem H_of_unif [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, pr (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [H_mean]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact mean_const _
theorem H_pair_le (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := condEntropy_le₂ Y Z
  rw [condH] at this; linarith
theorem H_pair_of_indep {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, pr (fun ω => Y ω = a ∧ Z ω = b) =
    pr (fun ω => Y ω = a) * pr fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [H_mean, H_mean Y, H_mean Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (prob_self_pos₂ Y ω).ne' (prob_self_pos₂ Z ω).ne', neg_add]
theorem fano' (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    condH Y Z ≤ Real.binEntropy (pr fun ω => Y ω ≠ f (Z ω)) +
      (pr fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := fano_aux Y Z f s hs
end FiniteEntropy₂

end AbcFoundations
