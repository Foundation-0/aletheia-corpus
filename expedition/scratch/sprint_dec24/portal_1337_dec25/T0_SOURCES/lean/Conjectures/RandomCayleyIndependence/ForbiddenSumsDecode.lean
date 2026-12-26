import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Forbidden sums: list decoding

The Johnson bound for a code with small pairwise agreement, by Cauchy-Schwarz.
-/
open Finset

namespace RandomCayleyIndependence.ForbiddenSums

/-- The per-coordinate Cauchy-Schwarz inequality behind the Johnson bound. -/
lemma johnson_coord (p : ℕ) [Fact p.Prime] (n : ZMod p → ℝ) (w : ZMod p) :
    (n w - (∑ a, n a) / p) ^ 2 ≤ (1 - 1 / (p : ℝ)) * (∑ a, (n a) ^ 2 - (∑ a, n a) ^ 2 / p) := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hcard : ((univ.erase w).card : ℝ) = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have : 1 ≤ p := by exact_mod_cast (show (1:ℝ) ≤ p by linarith)
    push_cast [this]; ring
  have hsum : ∑ a, n a = n w + ∑ a ∈ univ.erase w, n a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  have hsq : ∑ a, (n a) ^ 2 = (n w) ^ 2 + ∑ a ∈ univ.erase w, (n a) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  have cs := sq_sum_le_card_mul_sum_sq (s := univ.erase w) (f := n)
  rw [hcard] at cs
  set S := ∑ a ∈ univ.erase w, n a
  set T := ∑ a ∈ univ.erase w, (n a) ^ 2
  rw [hsum, hsq]
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have key : (n w - (n w + S) / p) ^ 2 ≤ (1 - 1 / (p : ℝ)) *
      ((n w) ^ 2 + S ^ 2 / (p - 1) - (n w + S) ^ 2 / p) := by
    have : (1 - 1 / (p : ℝ)) * ((n w) ^ 2 + S ^ 2 / (p - 1) - (n w + S) ^ 2 / p)
        = (n w - (n w + S) / p) ^ 2 := by
      field_simp
      ring
    rw [this]
  refine key.trans ?_
  have : S ^ 2 / (p - 1) ≤ T := by
    rw [div_le_iff₀ hp1]; linarith
  have h1 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one hp0]; linarith
  have := mul_le_mul_of_nonneg_left (show (n w) ^ 2 + S ^ 2 / (p - 1) - (n w + S) ^ 2 / p
      ≤ (n w) ^ 2 + T - (n w + S) ^ 2 / p by linarith) h1
  linarith


/-- The real-number core of the Johnson bound. -/
lemma johnson_core (J N p h η Sm Sq : ℝ) (hp : 2 ≤ p) (hJ : 1 ≤ J) (hN : 0 < N) (hh : 0 < h)
    (hη0 : 0 ≤ η) (hη : η ≤ h ^ 2 / 2)
    (hS : J * (1 / p + h) * N < Sm)
    (hCS : (Sm - N * J / p) ^ 2 ≤ N * ((1 - 1 / p) * (Sq - N * J ^ 2 / p)))
    (hSq : Sq ≤ J * N + J * (J - 1) * (1 / p + η) * N) :
    (J + 1) * h ^ 2 < 2 := by
  have hp0 : 0 < p := by linarith
  have hlt : J * h * N < Sm - N * J / p := by
    have : J * (1 / p + h) * N = J * h * N + N * J / p := by field_simp; ring
    linarith
  have hpos : 0 < J * h * N := by positivity
  have h1 : (J * h * N) ^ 2 < (Sm - N * J / p) ^ 2 := by
    apply pow_lt_pow_left₀ hlt hpos.le (by norm_num)
  have hq : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]; linarith
  have h2 : N * ((1 - 1 / p) * (Sq - N * J ^ 2 / p)) ≤
      N * ((1 - 1 / p) * (J * N + J * (J - 1) * (1 / p + η) * N - N * J ^ 2 / p)) := by
    gcongr
  have h3 : J * N + J * (J - 1) * (1 / p + η) * N - N * J ^ 2 / p
      = N * (J * (1 - 1 / p) + J * (J - 1) * η) := by
    field_simp; ring
  rw [h3] at h2
  have h4 : (J * (1 - 1 / p) + J * (J - 1) * η) ≤ J + J * (J - 1) * η := by
    have : 0 ≤ J / p := by positivity
    have : J * (1 - 1 / p) = J - J / p := by ring
    linarith
  have h5 : (1 - 1 / p) * (N * (J * (1 - 1 / p) + J * (J - 1) * η)) ≤
      N * (J + J * (J - 1) * η) := by
    have hnn : 0 ≤ N * (J * (1 - 1 / p) + J * (J - 1) * η) := by
      have : 0 ≤ J * (J - 1) * η := by
        have : 0 ≤ J - 1 := by linarith
        positivity
      have : 0 ≤ J * (1 - 1 / p) := by positivity
      positivity
    have hq1 : 1 - 1 / p ≤ 1 := by linarith [show 0 < 1 / p by positivity]
    calc _ ≤ 1 * (N * (J * (1 - 1 / p) + J * (J - 1) * η)) := by gcongr
      _ ≤ N * (J + J * (J - 1) * η) := by
        rw [one_mul]; gcongr
  have h6 : (J * h * N) ^ 2 < N ^ 2 * (J + J * (J - 1) * η) := by
    nlinarith
  have h7 : J ^ 2 * h ^ 2 < J + J * (J - 1) * η := by
    have : N ^ 2 * (J ^ 2 * h ^ 2) < N ^ 2 * (J + J * (J - 1) * η) := by
      calc N ^ 2 * (J ^ 2 * h ^ 2) = (J * h * N) ^ 2 := by ring
        _ < _ := h6
    exact lt_of_mul_lt_mul_left this (by positivity)
  have h8 : J * (J - 1) * η ≤ J * (J - 1) * (h ^ 2 / 2) := by
    have : 0 ≤ J * (J - 1) := by
      have : 0 ≤ J - 1 := by linarith
      positivity
    gcongr
  have hJ0 : 0 < J := by linarith
  have : J * ((J + 1) * h ^ 2) < J * 2 := by nlinarith
  exact lt_of_mul_lt_mul_left this hJ0.le

theorem list_decode {X ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (enc : X → ι → ZMod p) (η h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ h ^ 2 / 2)
    (hdist : ∀ x x', x ≠ x' →
      ((univ.filter fun u => enc x u = enc x' u).card : ℝ) ≤ (1 / p + η) * Fintype.card ι)
    (W : ι → ZMod p) (M : Finset X)
    (hM : ∀ x ∈ M, (1 / p + h) * Fintype.card ι
      < ((univ.filter fun u => enc x u = W u).card : ℝ)) :
    ((M.card : ℝ) + 1) * h ^ 2 < 2 := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
    nlinarith
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hJ : (1 : ℝ) ≤ M.card := by exact_mod_cast hne.card_pos
  obtain ⟨x0, hx0⟩ := hne
  have hN : (0 : ℝ) < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · exfalso
      have h1 := hM x0 hx0
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
      simp at h1
    · exact_mod_cast h0
  let n : ι → ZMod p → ℝ := fun u a => ((M.filter fun x => enc x u = a).card : ℝ)
  have hnsum : ∀ u, ∑ a, n u a = (M.card : ℝ) := by
    intro u
    have := Finset.card_eq_sum_card_fiberwise (s := M) (t := (univ : Finset (ZMod p)))
      (f := fun x => enc x u) (fun x _ => Finset.mem_univ _)
    rw [this]
    push_cast
    rfl
  have step1 : ∑ u, n u (W u) = ∑ x ∈ M, ((univ.filter fun u => enc x u = W u).card : ℝ) := by
    simp only [n, Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have step2 : ∑ u, ∑ a, (n u a) ^ 2 ≤ M.card * Fintype.card ι
      + M.card * (M.card - 1) * (1 / p + η) * Fintype.card ι := by
    have h1 : ∀ u a, (n u a) ^ 2 = ∑ x ∈ M, ∑ x' ∈ M,
        (if enc x u = a then (1 : ℝ) else 0) * (if enc x' u = a then 1 else 0) := by
      intro u a
      simp only [n, Finset.card_filter]
      push_cast
      rw [sq, Finset.sum_mul_sum]
    have h3 : ∀ x x' u, ∑ a : ZMod p, (if enc x u = a then (1 : ℝ) else 0) *
        (if enc x' u = a then 1 else 0) = if enc x u = enc x' u then 1 else 0 := by
      intro x x' u
      by_cases h : enc x u = enc x' u
      · simp [h]
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : enc x u = a
        · have : enc x' u ≠ a := fun h' => h (ha.trans h'.symm)
          simp [this]
        · simp [ha]
    have h2 : ∑ u, ∑ a, (n u a) ^ 2 = ∑ x ∈ M, ∑ x' ∈ M,
        ((univ.filter fun u => enc x u = enc x' u).card : ℝ) := by
      have e1 : ∀ u, ∑ a, (n u a) ^ 2 = ∑ x ∈ M, ∑ x' ∈ M,
          (if enc x u = enc x' u then (1 : ℝ) else 0) := by
        intro u
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        exact h3 x x' u
      simp_rw [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [h2]
    have h4 : ∀ x ∈ M, ∑ x' ∈ M, ((univ.filter fun u => enc x u = enc x' u).card : ℝ)
        ≤ Fintype.card ι + (M.card - 1) * ((1 / p + η) * Fintype.card ι) := by
      intro x hx
      have : ∑ x' ∈ M, ((univ.filter fun u => enc x u = enc x' u).card : ℝ)
          ≤ ∑ x' ∈ M, (if x' = x then (Fintype.card ι : ℝ) else (1 / p + η) * Fintype.card ι) := by
        refine Finset.sum_le_sum fun x' _ => ?_
        by_cases h : x' = x
        · simp only [h, ↓reduceIte]
          have := Finset.card_filter_le (univ : Finset ι) (fun _ => True)
          rw [Finset.card_univ] at this
          exact_mod_cast this
        · simp only [h, ↓reduceIte]
          exact hdist x x' (Ne.symm h)
      refine this.trans (le_of_eq ?_)
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have e1 : (M.filter fun x' => x' = x) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hx, rfl⟩
      have e2 : (M.filter fun x' => ¬ x' = x).card = M.card - 1 := by
        have := Finset.card_filter_add_card_filter_not (s := M) (fun x' => x' = x)
        rw [e1, Finset.card_singleton] at this
        omega
      rw [e2, e1, Finset.card_singleton]
      have : ((M.card - 1 : ℕ) : ℝ) = (M.card : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨x, hx⟩))]; simp
      rw [this]; ring
    calc ∑ x ∈ M, ∑ x' ∈ M, ((univ.filter fun u => enc x u = enc x' u).card : ℝ)
        ≤ ∑ x ∈ M, (Fintype.card ι + (M.card - 1) * ((1 / p + η) * Fintype.card ι)) :=
          Finset.sum_le_sum h4
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have step3 : ∀ u, (n u (W u) - (M.card : ℝ) / p) ^ 2 ≤ (1 - 1 / (p : ℝ)) *
      (∑ a, (n u a) ^ 2 - (M.card : ℝ) ^ 2 / p) := by
    intro u
    have := johnson_coord p (n u) (W u)
    rwa [hnsum u] at this
  have hS : (M.card : ℝ) * (1 / p + h) * Fintype.card ι < ∑ u, n u (W u) := by
    rw [step1]
    calc (M.card : ℝ) * (1 / p + h) * Fintype.card ι
        = ∑ x ∈ M, (1 / p + h) * Fintype.card ι := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < _ := Finset.sum_lt_sum_of_nonempty ⟨x0, hx0⟩ hM
  have hCS : (∑ u, n u (W u) - Fintype.card ι * M.card / p) ^ 2 ≤
      Fintype.card ι * ((1 - 1 / (p : ℝ)) * (∑ u, ∑ a, (n u a) ^ 2
        - Fintype.card ι * (M.card : ℝ) ^ 2 / p)) := by
    have e : ∑ u, n u (W u) - Fintype.card ι * M.card / p
        = ∑ u, (n u (W u) - (M.card : ℝ) / p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [e]
    have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι))
      (f := fun u => n u (W u) - (M.card : ℝ) / p)
    rw [Finset.card_univ] at cs
    refine cs.trans ?_
    gcongr
    calc ∑ u, (n u (W u) - (M.card : ℝ) / p) ^ 2
        ≤ ∑ u, ((1 - 1 / (p : ℝ)) * (∑ a, (n u a) ^ 2 - (M.card : ℝ) ^ 2 / p)) :=
          Finset.sum_le_sum fun u _ => step3 u
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]; ring
  exact johnson_core (M.card) (Fintype.card ι) p h η _ _ hp hJ hN hh hη0 hη hS hCS step2

end RandomCayleyIndependence.ForbiddenSums
