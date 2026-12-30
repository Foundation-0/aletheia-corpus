import PCurvature.Units.Automata.Words
import Mathlib.Algebra.Ring.GeomSum

namespace PCurvatureTheory.Diag.Borel
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem digits_add {n m a b : ℕ} (ha : a < p ^ n) (hb : b < p ^ m) :
    (digits p (m + n) fun _ : Unit => p ^ n * b + a) = (digits p n fun _ => a) ++ digits p m fun _ => b := by
  rw [← digits_val (_ ++ _), funext (val_append _ _)]
  simp [val_digits fun _ : Unit => ha, val_digits fun _ : Unit => hb, add_comm]

theorem sum_range_mul {A : Type*} [AddCommMonoid A] (f : ℕ → A) (q Q : ℕ) :
    ∑ c ∈ range (q * Q), f c = ∑ b ∈ range Q, ∑ a ∈ range q, f (q * b + a) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem sum_character {K : Type*} [Field K] {q : ℕ} (hq : 1 < q) {x y : K} (hx : x ^ q = x) (hy : y ^ q = y) :
    ∃ c ≤ q, ∑ a ∈ range q, x ^ a * y ^ (q - 1 - a) = c := by
  obtain rfl | h := eq_or_ne x y
  · rw [geom_sum₂_self]
    obtain rfl | h := eq_or_ne x 0
    · exact ⟨0, by simp, by simp [Nat.sub_ne_zero_of_lt hq]⟩
    · exact ⟨q, le_rfl, by simp [pow_sub₀ _ h hq.le, hx, h]⟩
  · exact ⟨1, hq.le, mul_right_cancel₀ (sub_ne_zero.2 h) (by simp [geom_sum₂_mul, hx, hy])⟩

theorem sum_words {n B : ℕ} {F : List (Unit → Fin p) → ℂ_[p]} (h : IsSum n B F) (hn : 0 < n) {α : ℂ_[p]} (hα : α ^ p ^ n = α) :
    ∃ (J : Type) (_ : Fintype J) (ζ : J → ℂ_[p]), Fintype.card J ≤ B * p ^ n ∧ (∀ i, ζ i ^ (2 * p) = 1) ∧
      ∑ a ∈ range (p ^ n), α ^ a * F (digits p n fun _ => a) = ∑ i, ζ i := by
  obtain ⟨J, _, ζ, x, y, hJ, hζ, hxy, hF⟩ := h
  choose c hc e using fun i => sum_character (x := α * x i ()) (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)
    (by rw [mul_pow, hα, (hxy i ()).1]) (hxy i ()).2
  refine ⟨Σ i, Fin (c i), inferInstance, fun i => ζ i.1, ?_, fun i => hζ _, ?_⟩
  · simpa using (sum_le_card_nsmul univ c _ fun i _ => hc i).trans (Nat.mul_le_mul_right _ hJ)
  · simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← e, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [hF _ (length_digits ..), mul_sum]
    exact sum_congr rfl fun i _ => by simp [val_digits fun _ : Unit => mem_range.1 ha]; ring

end PCurvatureTheory.Diag.Borel
