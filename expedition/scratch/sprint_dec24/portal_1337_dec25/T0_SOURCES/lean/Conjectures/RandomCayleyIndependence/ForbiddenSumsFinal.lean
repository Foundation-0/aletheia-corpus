import Conjectures.RandomCayleyIndependence.ForbiddenSumsCore
import Conjectures.RandomCayleyIndependence.Independence
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Forbidden sums: final

The forbidden-sums theorem with an absolute constant, in covering and in independence-number form.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

/-- `L = log₂ (2n)`. -/
noncomputable def Lr (n : ℕ) : ℝ := Real.logb 2 (2 * n)

/-- `E = L^{2/3} (log₂ (2L))^{1/3}`. -/
noncomputable def Er (n : ℕ) : ℝ :=
  Lr n ^ ((2 : ℝ) / 3) * Real.logb 2 (2 * Lr n) ^ ((1 : ℝ) / 3)

lemma Er_cube (n : ℕ) (hL : 0 ≤ Lr n) (hM : 0 ≤ Real.logb 2 (2 * Lr n)) :
    Er n ^ 3 = Lr n ^ 2 * Real.logb 2 (2 * Lr n) := by
  unfold Er
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.logb 2 (2 * Lr n) ^ ((1 : ℝ) / 3)),
    ← Real.rpow_mul hL, ← Real.rpow_mul hM]
  norm_num

theorem forbidden_sums_hit :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] (t : ℕ), 1 ≤ t → t ≤ Nat.card G →
      ∃ T : Finset G, T.card = t ∧ ∀ A : Finset G,
        ((Nat.card G : ℝ) / t) * (2 : ℝ) ^ (C * Er (Nat.card G)) < A.card →
          ∀ g : G, ∃ τ ∈ T, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ g = τ + (u + v) := by
  refine ⟨1800000, by norm_num, ?_⟩
  intro G _ _ t ht1 htn
  classical
  obtain ⟨Y, X, hY, hX, hS⟩ := core_chain G
  set n := Nat.card G with hn
  have hnpos : 0 < n := Nat.card_pos
  set Lg := Nat.log 2 n + 1 with hLg
  have hLg1 : 1 ≤ Lg := by omega
  obtain ⟨hm1, hmLg, hm3, -⟩ := clog_facts Lg hLg1
  set m := Nat.clog 2 (Lg + 1) with hm
  -- real bounds
  have hLgL : (Lg : ℝ) ≤ Lr n := by
    have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
    have h2 : Real.logb 2 (2 * n) = 1 + Real.logb 2 n := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    unfold Lr
    rw [h2]; push_cast [hLg]; linarith
  have hL1 : (1 : ℝ) ≤ Lr n := le_trans (by exact_mod_cast hLg1) hLgL
  have hM1 : (1 : ℝ) ≤ Real.logb 2 (2 * Lr n) := by
    have : Real.logb 2 (2 * Lr n) = 1 + Real.logb 2 (Lr n) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    rw [this]
    have : 0 ≤ Real.logb 2 (Lr n) := Real.logb_nonneg (by norm_num) hL1
    linarith
  have hmM : (m : ℝ) ≤ Real.logb 2 (2 * Lr n) := by
    have h1 : (2 : ℝ) ^ (m - 1) ≤ Lr n := le_trans (by exact_mod_cast hm3) hLgL
    have h2 : ((m - 1 : ℕ) : ℝ) ≤ Real.logb 2 (Lr n) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      rw [Real.rpow_natCast]; exact h1
    have : Real.logb 2 (2 * Lr n) = 1 + Real.logb 2 (Lr n) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    rw [this]
    have h3 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hm1]; push_cast; ring
    linarith
  have hYreal : (Y : ℝ) ≤ 6 * Er n := by
    have h1 : (Y : ℝ) ^ 3 ≤ 64 * (Lg : ℝ) ^ 2 * m := by exact_mod_cast hY
    have h2 : 64 * (Lg : ℝ) ^ 2 * m ≤ 64 * Lr n ^ 2 * Real.logb 2 (2 * Lr n) := by
      gcongr
    have hE0 : 0 ≤ Er n := by
      unfold Er; positivity
    have h3 : (Y : ℝ) ^ 3 ≤ (6 * Er n) ^ 3 := by
      rw [mul_pow, Er_cube n (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (Lr n)) (show (0:ℝ) ≤ Real.logb 2 (2 * Lr n) by linarith)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  have hXreal : (X : ℝ) ≤ 1800000 * Er n := by
    have : (X : ℝ) ≤ 300000 * Y := by exact_mod_cast hX
    linarith
  have hBreal : ((2 : ℕ) ^ X : ℝ) ≤ (2 : ℝ) ^ (1800000 * Er n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hXreal
  -- choose the set
  set B := 2 ^ X with hB
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  set K := n * B / t + 1 with hK
  have hnB : t ≤ n * B := le_trans htn (Nat.le_mul_of_pos_right _ hBpos)
  have hK2 : 2 ≤ K := by
    have : 1 ≤ n * B / t := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega
  obtain ⟨S, hS1, hS2⟩ := hS K hK2
  have hScard : S.card < t := by
    have h1 : n * B < t * K := by
      have := Nat.lt_mul_div_succ (n * B) (show 0 < t by omega)
      simpa [hK, mul_comm] using this
    by_contra hc
    push Not at hc
    have : t * K ≤ S.card * K := Nat.mul_le_mul_right _ hc
    omega
  have hfin : Fintype G := Fintype.ofFinite G
  have htF : t ≤ Fintype.card G := by rw [Fintype.card_eq_nat_card]; exact htn
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hScard.le htF
  refine ⟨T, hTcard, ?_⟩
  intro A hA g
  have hnt : (0 : ℝ) < t := by exact_mod_cast ht1
  have h1 : (n : ℝ) * (B : ℝ) < t * A.card := by
    have h2 : (n : ℝ) * ((2 : ℝ) ^ (1800000 * Er n)) < t * A.card := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hnt] at hA
      linarith
    have h3 : (B : ℝ) ≤ (2 : ℝ) ^ (1800000 * Er n) := by exact_mod_cast hBreal
    have : (0 : ℝ) < n := by exact_mod_cast hnpos
    nlinarith
  have h4 : n * B < A.card * t := by
    have : n * B < t * A.card := by exact_mod_cast h1
    linarith
  have h5 : K ≤ A.card := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < t by omega)).2 h4
    omega
  obtain ⟨u', hu', v', hv', huv, hmem⟩ := hS2 (A.image (fun x => -x)) (by
    rw [Finset.card_image_of_injective _ neg_injective]; exact h5) g
  rw [Finset.mem_image] at hu' hv'
  obtain ⟨u, hu, rfl⟩ := hu'
  obtain ⟨v, hv, rfl⟩ := hv'
  refine ⟨g - (u + v), hST hmem |> fun h => ?_, u, hu, v, hv, fun h => huv (by rw [h]), by abel⟩
  have : -u + -v + g = g - (u + v) := by abel
  rw [← this]; exact hST hmem

/-- **Forbidden sums, independence form.** With the same absolute constant, the sum graph of the
set `T` of forbidden sums has independence number at most `(n/t) 2^{C E}`. -/
theorem forbidden_sums_independence :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (t : ℕ), 1 ≤ t →
      t ≤ Fintype.card G → ∃ T : Finset G, T.card = t ∧ ∀ I : Finset G,
        (RandomCayleyIndependence.sumGraph (fun x => decide (x ∈ T))).IsIndepSet (I : Set G) →
          (I.card : ℝ) ≤ ((Fintype.card G : ℝ) / t) * (2 : ℝ) ^ (C * Er (Fintype.card G)) := by
  obtain ⟨C, hC, h⟩ := forbidden_sums_hit
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ t ht1 htn
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  obtain ⟨T, hT, hT2⟩ := h G t ht1 (by rw [hcard]; exact htn)
  refine ⟨T, hT, ?_⟩
  intro I hI
  by_contra hcon
  push Not at hcon
  rw [hcard] at hT2
  have hcon' : ((Fintype.card G : ℝ) / t) * (2 : ℝ) ^ (C * Er (Fintype.card G)) <
      (I.image (fun x => -x)).card := by
    rw [Finset.card_image_of_injective _ neg_injective]; exact hcon
  obtain ⟨τ, hτ, u', hu', v', hv', huv, he⟩ := hT2 (I.image (fun x => -x)) hcon' 0
  rw [Finset.mem_image] at hu' hv'
  obtain ⟨u, hu, rfl⟩ := hu'
  obtain ⟨v, hv, rfl⟩ := hv'
  have hmem : u + v ∈ T := by
    have : u + v = τ := by
      have h2 : τ + (-u + -v) = 0 := he.symm
      have : τ = u + v := by
        calc τ = τ + (-u + -v) + (u + v) := by abel
          _ = u + v := by rw [h2]; abel
      exact this.symm
    rw [this]; exact hτ
  exact hI hu hv (fun h => huv (by rw [h])) ⟨fun h => huv (by rw [h]), by simpa using hmem⟩

end RandomCayleyIndependence.ForbiddenSums
