import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Descent
import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.GaussMapBound

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open GaussHyp NumberField Height MvPolynomial Module AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Gauss System
open AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.NormalBoundWith
open Fintype (card)

namespace NormalBoundWithOf

theorem error_le (hT : ThresholdLaws) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * threshold (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * threshold (G' n) F := by
  obtain ⟨-, hmono, hge, -, hmul⟩ := hT F
  have hNg : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ threshold (G (4 * (n + 1) ^ 2)) F :=
    (hge _).trans (hmono _ _ (hG.1.1 hNg))
  have h2 : ((2 : ℕ) : ℝ) * threshold (G (4 * (n + 1) ^ 2)) F ≤ threshold (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (add_le_of_good hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := size_le hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have h6 := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end NormalBoundWithOf

open NormalBoundWithOf in
theorem normalBoundWithOf : NormalBoundWithOf := by
  intro hT euler G G' hG quot places homog S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have hsizeN : card (S.Free lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ embed_injective).trans hn
  have hsize : card (S.Free lead ⊕ S.ν) + card (Entry S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (Entry S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [Entry, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have hslice : ∀ i, Bounded (4 * (n + 1) ^ 2) (sliceEq lead i) := fun i => by
    have h0 := bounded_of_small (hρ i) hn
    have h1 := (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (dehom lead) h0
      (bounded_dehom lead)
    exact bounded_mono h1 (by nlinarith)
  have hentry : ∀ k, Bounded (4 * (n + 1) ^ 2) (entryNum lead x k) ∧
      Bounded (4 * (n + 1) ^ 2) (entryDen lead x k) := fun k => by
    have hc : Bounded 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.Free lead ⊕ S.ν) ℤ) := bounded_C (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [entryNum, entryDen, h, ↓reduceIte]
      exact ⟨bounded_mono hc (by omega), bounded_mono (bounded_C (c := 1) (by norm_num)) (by omega)⟩
    · simp only [entryNum, entryDen, h, ↓reduceIte]
      have hm := (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (bounded_dehom lead k.2.1)
      have ha := (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.smallCalculus _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (bounded_dehom lead k.1) hm
      exact ⟨bounded_mono ha (by omega), bounded_mono (bounded_dehom lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, hpl⟩ := places S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.Free lead) S.ν (Entry S) (sliceEq lead) (entryNum lead x) (entryDen lead x)
      hsize hslice hentry F (x ∘ embed lead) (fun s m => v s.1 (embed lead m)) (entryValue x) (entryDeriv x v)
      (tangent_slice hyp hnx) (entry_quot hnx) (entry_deriv hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (le_of_good hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := homog S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (size_le hG n), fun α => (hs.2.2 α).trans (size_le hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frameEntries lead (a w)) (fun w => frameEntries lead (b w)) ha hb
    have heq : frameSum (tangentJac (entryValue x) (entryDeriv x v)) (fun I s => entryValue x (I s))
        (fun w => frameEntries lead (a w)) (fun w => frameEntries lead (b w)) =
        frameSum (S.frameJac lead x v) (S.frameU lead x) a b :=
      rfl
    rw [heq] at hf
    have hT0 : 0 ≤ ∑ b, blockHeight S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ embed lead) l) ≤ n * ∑ b, blockHeight S.β x b := by
      calc _ ≤ ∑ _l : S.Free lead ⊕ S.ν, ∑ b, blockHeight S.β x b :=
            Finset.sum_le_sum fun l _ => logHeight₁_le_sum euler hl hyp hnx _
        _ = card (S.Free lead ⊕ S.ν) * ∑ b, blockHeight S.β x b := by simp
        _ ≤ n * ∑ b, blockHeight S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hsizeN) hT0
    have hfrac : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, blockHeight S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, blockHeight S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have herr := error_le hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
