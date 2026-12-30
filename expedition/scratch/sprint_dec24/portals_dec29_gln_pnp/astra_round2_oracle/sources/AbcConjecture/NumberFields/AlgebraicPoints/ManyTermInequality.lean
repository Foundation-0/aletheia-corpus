import AbcConjecture.NumberFields.AlgebraicPoints.ManyTerms.Bound
import AbcConjecture.NumberFields.AlgebraicPoints.ManyTerms.Frames
import AbcConjecture.NumberFields.AlgebraicPoints.ManyTerms.Sizes

noncomputable section
namespace AbcNumberFields.Points
open NumberField Height MvPolynomial Module AbcNumberFields.V AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.EffectiveHeightInequalities (Exceptional)
open AbcVojtaHyperbolicity (tower)

private theorem self_le_tower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem terms_of_quotFrames (E : ℕ → ℕ) (hQ : QuotFrames E) {g n B : ℕ} (hn : n ≤ g) (hgG : g + 2 ≤ B)
    (hEB : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ threshold (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * threshold (E ((g + 2) ^ 2)) F ≤ threshold B F) (x : Fin n → F) :
    Exceptional B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), Charts.logNorm w) +
      finrank ℚ F * threshold B F := by
  by_cases hz : ∃ k, Terms.terms x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, Terms.one_add_sum_ne_zero id, Terms.bounded_one_add_sum (by omega) id, ?_⟩
      simpa [Terms.terms] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, Terms.bounded_X (by omega) i, by simpa [Terms.terms] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨Terms.bounded_one_add_sum (by nlinarith) _, Terms.bounded_one _⟩
      | some i => exact ⟨Terms.bounded_X (by nlinarith) _, Terms.bounded_one _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (Terms.terms x) Terms.termDeriv
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [Terms.terms])
    (fun s k => by
      cases k with
      | none => simp [Terms.termDeriv, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [Terms.termDeriv, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | hall
  · left
    obtain ⟨H, hH0, hHb, hHx⟩ := hE
    exact ⟨H, hH0, Terms.bounded_mono hHb (by omega), hHx⟩
  right
  obtain ⟨a, b, ha, hb, hlow⟩ := Terms.exists_frames x hz
  have hup := hall a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hup
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), Charts.logNorm w
  set d := finrank ℚ F
  set T₀ := threshold (E ((g + 2) ^ 2)) F
  set T := threshold B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => Terms.logNorm_nonneg w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Terms.logHeight₁_le_cons x i
  have hc := Terms.logHeight_cons_le x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with hαdef
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have hαn : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [hαdef, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hαY : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hαn hY)
  have hlog0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hYK : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have hY2 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have hid : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hYK (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [hKdef]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem termsOf : TermsOf := by
  intro hS hQO hF g n hn F _ _ x
  beta_reduce
  have hfour := Terms.four_mul_quotBound_le g
  have hgG : g + 2 ≤ tower 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (self_le_tower 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ threshold (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact terms_of_quotFrames (fun g => tower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (hQO hS _ hF) hn hgG
    (by omega) F hT₀ (Terms.two_log_add_two_threshold_le hS hn F) x

end AbcNumberFields.Points
