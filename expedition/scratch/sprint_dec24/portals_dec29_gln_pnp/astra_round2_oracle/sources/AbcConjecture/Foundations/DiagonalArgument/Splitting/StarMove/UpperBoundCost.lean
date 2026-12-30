module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting.Star
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D Sy : Type} [Fintype D] [Fintype Sy]

def src (b : Bool) (p : Fin 5) (g : Gd D Sy) : Gd D Sy :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma src_inv (b p) : Function.Involutive (src (D := D) (Sy := Sy) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev SquareLoadData := (ℕ × ℕ) × (Bool → ℕ)
def bc (s : ℕ × ℕ) := min s.1 s.2 / 4
def ld (b : Bool) (s : SquareLoadData) : Fin 5 → ℕ := ![bc s.1 * 4, bc s.1 * 4, s.2 (!b), s.1.1 - bc s.1 * 4, s.1.2 - bc s.1 * 4]
def load (μ : Gd D Sy → SquareLoadData) (b : Bool) (g : Gd D Sy) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else ld b (μ (src b p g)) p : ℕ) : ℝ)
def cost (μ : Gd D Sy → SquareLoadData) (b : Bool) : ℝ := ∑ g, load μ b g ^ 2
def opt (μ : Gd D Sy → SquareLoadData) : Bool := decide (cost μ true < cost μ false)
lemma blockCount_mul_four_le_min (s : ℕ × ℕ) : bc s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma cost_loadSumSq_opt_le (μ : Gd D Sy → SquareLoadData) (b : Bool) : cost μ (opt μ) ≤ cost μ b := by
  by_cases h : cost μ true < cost μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma ineq {c J w s : ℝ} (hJ : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg hJ (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg hJ (sub_nonneg.2 hc), mul_nonneg hJ h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 hJ, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma cost_loadSumSq_true_le (μ : Gd D Sy → SquareLoadData) : 4 * cost μ true ≤ ∑ g, 17 / 2 * ((ld true (μ g) 1 : ℝ) ^ 2 +
    ((ld true (μ g) 2 : ℝ) ^ 2 + 16 * (ld true (μ g) 3 : ℝ) ^ 2) + 16 * (ld true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (src_inv true 2).bijective.sum_comp (fun g => _ + _),
    ← (src_inv true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, cost, load]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, src]
  generalize (ld _ _ 1 : ℝ) = x, (ld _ _ 2 : ℝ) = y, (ld _ _ 3 : ℝ) = u, (ld _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma cost_starMove_loads_le_of_no_heavy_blocks (μ : Gd D Sy → SquareLoadData) (h : ∀ g, ∃ J : ℕ, J ≤ bc (μ g).1 ∧ (μ g).2 true + J = 8 * bc (μ g).1 ∧
    (μ g).2 false = 3 * bc (μ g).1 + 5 * J) : cost μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (Gd D Sy) := by
  have h2 : 316 * cost μ false + 4 * cost μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (cost_loadSumSq_true_le μ) _).trans ?_
    rw [cost, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, j1, j2, j3⟩ := h g
    have j2' : ((μ g).2 true : ℝ) = 8 * bc (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast j2
    have k1 := blockCount_mul_four_le_min (μ g).1
    have k2 : min _ _ < bc (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [load, Fin.sum_univ_five, sd, src, ld, j2', j3]
    generalize bc (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [ineq J.cast_nonneg (Nat.cast_le.2 j1) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (Gd D Sy) := by positivity
  linarith [cost_loadSumSq_opt_le μ false, cost_loadSumSq_opt_le μ true]

def light (s : SquareLoadData) (f : ℕ) : SquareLoadData := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma load_light (μ : Gd D Sy → SquareLoadData) (f : Gd D Sy → ℕ) (b g) :
    load μ b g ≤ load (fun g => light (μ g) (f g)) b g + 5 * f (src b 2 g) := by
  unfold load
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, ld, light] <;> omega
lemma sq_add_le {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma cost_loadSumSq_heavy_le {δ : ℝ} (hδ : 0 < δ) (μ : Gd D Sy → SquareLoadData) (f : Gd D Sy → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ bc (μ g).1 ∧ (μ g).2 true + J = 8 * bc (μ g).1 ∧
      (μ g).2 false = 3 * bc (μ g).1 + 5 * J + 5 * f g) : cost μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (Gd D Sy)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : Gd D Sy → SquareLoadData, μ' = fun g => light (μ g) (f g) := ⟨_, rfl⟩
  have h1 := cost_starMove_loads_le_of_no_heavy_blocks μ' fun g => by
    obtain ⟨J, j1, j2, j3⟩ := h g
    exact ⟨J, by simpa [hμ', light] using j1, by simpa [hμ', light] using j2, by simp [hμ', light, j3]⟩
  have h2 : cost μ (opt μ') ≤ (1 + δ) * cost μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (src_inv (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [cost, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ load_light μ f _ g) 2) ((sq_add_le hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [cost_loadSumSq_opt_le μ (opt μ')]

end
end AbcFoundations.Diagonal.Splitting.Star
