/- Reading edition
Expresses a weighted fourth power through a Wronskian, analyzes coordinate reorderings,
and derives a local valuation bound from an estimate for the corrected fourth power.
-/

import P.Arithmetic.V.ValuationSubringIntegralityLemmas
import P.Arithmetic.Q.QuadrilateralLocalDichotomyStatements

noncomputable section
namespace ArithmeticCore.QuadrilateralBound.WeightedWronskian
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem scale2 {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem le_of_seventh_pow_le {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem cancel_mul_bound {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (scale2 h2 3))

theorem fourth_power_bound_of_seventh_power_bound {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := le_of_seventh_pow_le (cancel_mul_bound (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (scale2 h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (scale2 hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem weighted_fourth_power_le_of_mul_le {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (scale2 hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def firstPairLogDeriv : F := logDeriv2 D (b 0 / b 1)
def differentialForm (c : F) : F :=
  lam D b ^ 2 * firstPairLogDeriv D b + (lam D b * D (firstPairLogDeriv D b) - firstPairLogDeriv D b * D (lam D b)) + c * lam D b * firstPairLogDeriv D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def quadraticCorrection : F := 6 / 7 * lam D b * (firstPairLogDeriv D b + κ) ^ 2
def weightedFourthPower : F := wt b * differentialForm D b 1 ^ 4
def weightedCorrectedFourthPower : F := wt b * (differentialForm D b 1 - quadraticCorrection D b κ) ^ 4
def hNonneg7 : F := lam D b * firstPairLogDeriv D b ^ 2 / 56
def weightedSeventhPower : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (firstPairLogDeriv D b + κ) ^ 7
def blockTestList : List F :=
  [κ, lam D b, (firstPairLogDeriv D b + κ) ^ 7, weightedSeventhPower D b κ, weightedCorrectedFourthPower D b κ, hNonneg7 D b / (differentialForm D b 1 - quadraticCorrection D b κ - hNonneg7 D b)]
def blockPermutation (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def selectedColumn (m : Fin 4) : Fin 4 → F := fun j => b (blockPermutation m j)
def signedKappa (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def tripleWronskian (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def FirstPairBelowLast : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure PairedMaxima (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem reindex_surjective : ∀ m i, ∃ j, blockPermutation m j = i := by decide

theorem valuation_weighted_add_pow_le (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (scale2 h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (scale2 h n))

variable {D w b κ}
theorem log_deriv_div4 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  rw [logDeriv2, logDeriv2, logDeriv2, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem deriv_log_deriv {x : F} (hx : x ≠ 0) : D (logDeriv2 D x) = D (D x) / x - logDeriv2 D x ^ 2 := by
  rw [logDeriv2, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem exists_nonzero_cross_ratio_deriv (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ logDeriv2 D (b i) = logDeriv2 D (b j) := fun i j => by
    rw [← sub_eq_zero (a := logDeriv2 D (b i)), ← log_deriv_div4 (hb i) (hb j), logDeriv2, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, logDeriv2 D (b i) = logDeriv2 D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem scaled_local_value_eq_weighted_fourth (hb : ∀ i, b i ≠ 0) (hLamNe12 : lam D b ≠ 0) : derivativeFourthPowerValue D w b * w (lam D b) ^ 12 =
    w (wt b * differentialForm D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, quadraticCorrection2 D b c = differentialForm D b c / lam D b ^ 3 := fun c => by
    rw [quadraticCorrection2, normalizedLogDerivRatio, D.leibniz_div, differentialForm, firstPairLogDeriv]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [derivativeFourthPowerValue, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem weighted_fourth_eq_wronskian_ratio (hb : ∀ i, b i ≠ 0) : weightedFourthPower D b = tripleWronskian D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : tripleWronskian D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * differentialForm D b 1) := by
    rw [differentialForm, lam, firstPairLogDeriv, log_deriv_div4 (hb 0) (hb 1), log_deriv_div4 (hb 1) (hb 3), map_sub, map_sub, deriv_log_deriv (hb 0), deriv_log_deriv (hb 1), deriv_log_deriv (hb 3), tripleWronskian]
    simp only [logDeriv2]; field_simp; ring
  rw [e, weightedFourthPower, wt]; field_simp

theorem reindex_preserves_sum_and_fourth (s : DiophantineExamples.NondegenerateSolution D b) (m : Fin 4) : (∀ i, selectedColumn b m i ≠ 0) ∧ selectedColumn b m 0 + selectedColumn b m 1 + selectedColumn b m 2 + selectedColumn b m 3 = 0 ∧
    weightedFourthPower D (selectedColumn b m) = weightedFourthPower D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, selectedColumn b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [weighted_fourth_eq_wronskian_ratio n, weighted_fourth_eq_wronskian_ratio s.ne]
  have a1 : tripleWronskian D (b 1) (b 0) (b 3) = -tripleWronskian D (b 0) (b 1) (b 3) := by simp only [tripleWronskian]; ring
  have a2 : tripleWronskian D (b 2) (b 3) (b 1) = tripleWronskian D (b 0) (b 1) (b 3) := by simp only [tripleWronskian, e2, map_neg, map_add]; ring
  have a3 : tripleWronskian D (b 3) (b 2) (b 1) = -tripleWronskian D (b 0) (b 1) (b 3) := by simp only [tripleWronskian, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show tripleWronskian D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show tripleWronskian D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show tripleWronskian D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem valuation_eq_of_add_lt {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem paired_maxima_of_add_lt_sup (s : DiophantineExamples.NondegenerateSolution D b) (h : w (b 0 + b 1) < maxCoordValuation w b) : PairedMaxima w b (maxCoordValuation w b) := by
  have le : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < maxCoordValuation w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨valuation_eq_of_add_lt (le 1) h, valuation_eq_of_add_lt (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨valuation_eq_of_add_lt (le 3) h', valuation_eq_of_add_lt (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (valuation_eq_of_add_lt (le 1) h e.symm), .inl e.symm, .inr (valuation_eq_of_add_lt (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : PairedMaxima w b N)
include h
theorem PairedMaxima.selectedColumn (m : Fin 4) : PairedMaxima w (selectedColumn b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem PairedMaxima.sup_eq2 : maxCoordValuation w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem PairedMaxima.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem PairedMaxima.pair_maxima_of_strict_lt (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem PairedMaxima.all (z : ¬ FirstPairBelowLast w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem PairedMaxima.ordered_block_unique {m m' : Fin 4} (s : w (WeightedWronskian.selectedColumn b m 0) < w (WeightedWronskian.selectedColumn b m 1)) (s' : w (WeightedWronskian.selectedColumn b m' 0) < w (WeightedWronskian.selectedColumn b m' 1)) :
    m = m' := by
  have a := (h.selectedColumn m).pair_maxima_of_strict_lt s
  have a' := (h.selectedColumn m').pair_maxima_of_strict_lt s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem PairedMaxima.reindex_eq_ordered_or_swapped {m : Fin 4} (s : w (WeightedWronskian.selectedColumn b m 0) < w (WeightedWronskian.selectedColumn b m 1)) :
    WeightedWronskian.selectedColumn b m = if w (b 2) = w (b 3) then orderWithinPairs w b else swapPairs3 (orderWithinPairs w b) := by
  have a := (h.selectedColumn m).pair_maxima_of_strict_lt s
  have e := a.2.1.trans a.2.2.symm
  unfold DiophantineExamples.orderWithinPairs
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem pairwise_eq_of_no_strict_reindex (z : ¬ ∃ m, w (selectedColumn b m 0) < w (selectedColumn b m 1)) : orderWithinPairs w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (selectedColumn b m 1) ≤ w (selectedColumn b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold orderWithinPairs
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem PairedMaxima.exists_ordered_coordinate_block {c : Fin 4 → F} (hc : c ∈ [DiophantineExamples.orderWithinPairs w b, swapPairs3 (DiophantineExamples.orderWithinPairs w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (WeightedWronskian.selectedColumn b m 0) < w (WeightedWronskian.selectedColumn b m 1) ∧ c = WeightedWronskian.selectedColumn b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (WeightedWronskian.selectedColumn b m 0) < w (WeightedWronskian.selectedColumn b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.selectedColumn m).pair_maxima_of_strict_lt s
    have e := a.2.1.trans a.2.2.symm
    have r := h.reindex_eq_ordered_or_swapped s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := pairwise_eq_of_no_strict_reindex z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem valuation_seven_and_six_div_seven (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem valuation_div_eq_one_of_eq {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem valuation_div_le_one_of_le {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem strict_reindex_local_properties (s : DiophantineExamples.NondegenerateSolution D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (selectedColumn u m 0) < w (selectedColumn u m 1)) :
    selectedColumn u m ∈ [orderWithinPairs w u, swapPairs3 (orderWithinPairs w u)] ∧ orderedPairBound D w u = derivativeFourthPowerValue D w (selectedColumn u m) ∧ w (lam D (selectedColumn u m)) = L ∧
      LocalRadiusBounds D w δ (selectedColumn u m) Θ := by
  have r := (paired_maxima_of_add_lt_sup s h.2.1).reindex_eq_ordered_or_swapped z
  have n : ∀ i, orderWithinPairs w u i ≠ 0 := fun _ => s.ne _
  unfold orderedPairBound
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, log_deriv_div4 (n 1) (n 3)]
    show w (-logDeriv2 D (orderWithinPairs w u 3 / orderWithinPairs w u 1)) = _
    rw [log_deriv_div4 (n 3) (n 1), neg_sub]

theorem weighted_correction_fourth_power_le (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (weightedSeventhPower D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * quadraticCorrection D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [weightedSeventhPower, map_mul, map_div₀ w (_ * _), map_mul, map_pow, valuation_div_eq_one_of_eq (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, quadraticCorrection, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    valuation_div_eq_one_of_eq (hb 3) e2, valuation_div_eq_one_of_eq (hb 1) e0, (valuation_seven_and_six_div_seven h2).2, one_pow, div_one, one_mul]
  exact fourth_power_bound_of_seventh_power_bound h0 h1 hμ hl h

omit [CharZero F] in
theorem log_deriv_ratio_le_lam (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : PairedMaxima w b N)
    (hBZeroLeBOne : w (b 0) ≤ w (b 1)) (hValFactor : w (b 3) = N) (hLamNe12 : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : LocalRadiusBounds D w δ b Θ) :
    w (logDeriv2 D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, hFineThree, -⟩ := h (hValFactor.trans z.sup_eq2.symm)
  have n0 := hb 0
  have n1 := hb 1
  have hb3 := hb 3
  have hDerivRatio : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, logDeriv2]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * normalizedLogDerivRatio D b := by rw [normalizedLogDerivRatio, logDeriv2]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * normalizedLogDerivRatio D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, hDerivRatio, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at hFineThree
  have a := low (valuation_div_le_one_of_le hBZeroLeBOne) h2.le h1 c1 hFineThree (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [logDeriv2, map_div₀, valuation_div_eq_one_of_eq hb3 ((z.t2.2 hValFactor).trans hValFactor.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (valuation_div_le_one_of_le (hValFactor ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (valuation_div_le_one_of_le hBZeroLeBOne)) a))

theorem local_bound_of_corrected_fourth_bound (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : PairedMaxima w b N) (s : w (b 0) < w (b 1)) (hLNe8 : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : LocalRadiusBounds D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (weightedCorrectedFourthPower D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : derivativeFourthPowerValue D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, hValFactor⟩ := z.pair_maxima_of_strict_lt s
  obtain ⟨c1, -, hFineThree, -, hConclusion⟩ := h (hValFactor.trans z.sup_eq2.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at hConclusion
  have hLamNe12 : lam D b ≠ 0 := fun e => hLNe8 (by rw [← hl, e, map_zero])
  refine cancel_mul_bound (pow_ne_zero 12 hLNe8) ?_
  have e := scaled_local_value_eq_weighted_fourth (w := w) hb hLamNe12
  rw [hl, if_pos s, show differentialForm D b (1 / 7) = differentialForm D b 1 - quadraticCorrection D b κ + 6 / 7 * lam D b * κ * (2 * firstPairLogDeriv D b + κ) by
    simp only [differentialForm, quadraticCorrection]; ring] at e
  rw [map_mul, map_pow] at hFineThree
  refine e.trans_le ((valuation_weighted_add_pow_le w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    valuation_div_eq_one_of_eq (hb 3) (e2.trans hValFactor.symm), (valuation_seven_and_six_div_seven h2).2, one_pow, div_one, hConclusion, hl]
  refine weighted_fourth_power_le_of_mul_le hk ?_
  rw [← map_pow, ← map_mul]
  refine (valuation_weighted_add_pow_le w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * firstPairLogDeriv D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * normalizedLogDerivRatio D b ^ 4)) by
      rw [normalizedLogDerivRatio, firstPairLogDeriv]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (valuation_div_le_one_of_le s.le) h2.le h1 c1 hFineThree (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (valuation_div_le_one_of_le s.le)).trans (scale2 hk 4)

end ArithmeticCore.QuadrilateralBound.WeightedWronskian
