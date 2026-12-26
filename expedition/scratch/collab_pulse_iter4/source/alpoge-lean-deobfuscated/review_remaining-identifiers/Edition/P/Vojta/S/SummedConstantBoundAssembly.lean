/- Reading edition
Builds a computable bound from two given constants, multiplying one by a finite range sum
of the other, to establish the stated estimate.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.Vojta.B.BoundedRangeSums

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame
open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

theorem summed_constant_bound_holds : BranchAlternativeReduction := by
  intro pl hPlace ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .real_mul (by fun_prop)
    ((BoundedSums.shift_chain_condition_sum_range_real (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).real_add
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb hEvalAux7 hCbNonneg2 hCbSpec using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => hCbNonneg2 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, hEvalAux7], by positivity, ?_⟩
  clear eA hEvalAux7 hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R hLogNonneg hmo hgen hg h₀ h₁ hodd hBaseBound hRange hR
  obtain ⟨S₀, hS0Sub, hS0Bound⟩ := hCbSpec s F hd b hLogNonneg.points
  have hν : ∀ l, ∃ κ : SpreadIndex g J, R l < 2 * g - 2 → HasAdmissibleGenerators C X g l κ.ν κ.m ∧ κ.rescalingBound ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, hcBound⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν hLogNonneg hmo hgen hg h₀ h₁ hodd hBaseBound hRange
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, logAbsNorm l + logAbsDiscriminant2 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + logAbsDiscriminant2 F + 1) := by
    have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := hRange; simpa using h ∅
    have hCbLeSum : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => hCbNonneg2 s) (Finset.mem_range.2 (by have := hLogNonneg.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.log_abs_norm_pos5 l).le).trans hS0Sub
    have hCbMulLe : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + logAbsDiscriminant2 F + 1) :=
      mul_le_mul hCbLeSum (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce hCbSpec
  intro v l t hvlProp ht e
  have ha : IsCompatible6 v l := ⟨hvlProp, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := hPlace.pole v s r b u
  obtain ⟨p2, hp2Spec⟩ := p2 hvlProp _ (P.prime l).ne_zero (hmo.fin v hvlProp _ (P.prime l) (ha.natCast_lt_one_of_place_lt_one (P.lt l)))
  have hn := P.log_abs_norm_pos5 l
  have hr := P.log_uniformizer_div_prime_nonneg l
  have hFactPos : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.apply_le_one _).1 (by simpa using abs_nat_cast_le_one hvlProp N₀.factorial)
  have hN := Real.log_nonpos hFactPos.le hN1
  have hRDigitNonneg : 0 ≤ R l * logAbsNorm l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.alpha_le_one)) (mul_nonneg zero_le_three κ.z_nonneg)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.ramificationIndex l) := by
    rw [e, PrimeUniformizerData.ramificationIndex, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.place_uniformizer_pos l) (P.place_prime_pos l)), mul_comm]
  have all : logSupDividedDifferenceDet v b u 1 ≤ t * (P.ramificationIndex l + logAbsNorm l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.ramificationIndex l + logAbsNorm l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.place_prime_pos l), up, map_natCast (algebraMap F Qbar)] at this
      rw [this, P.log_uniformizer_div_prime_eq]; congr 1; ring
    have := hp2Spec a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have hMulNonneg := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have hMulNonnegT := mul_nonneg ht.le hRDigitNonneg
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log hFactPos (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases hMem166 : l ∈ S₀
  swap
  · have h1 := hS0Bound l hMem166 v ha
    have h2 := hPlace.unit F P s r b u η v l hLogNonneg.points hmo ha h1
    have h3 : logSupDividedDifferenceDet v b u r ≤ t * P.ramificationIndex l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [dividedDifference4, hπ, (Real.exp_pos _).le]
      · rw [dividedDifference4, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (hvlProp _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := hcBound l (Finset.mem_filter.2 ⟨hMem166, c1, c2⟩)
  obtain ⟨h3, hLogExp⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.natCast_eq_one_of_place_eq_one c2, _, ν l, _, by positivity, h3, hLogExp, ?_⟩
  have h4 : localContribution2 v (up q) = t * logAbsNorm l := by
    rw [localContribution2, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have hAlphaNonneg := mul_nonneg (sub_nonneg.2 (ν l).alpha_le_one) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have hMaxLe : max (t * P.ramificationIndex l) (logSupDividedDifferenceDet v b u 1 - (ν l).α * (t * logAbsNorm l)) ≤ t * P.ramificationIndex l + (1 - (ν l).α) * (t * logAbsNorm l) :=
    max_le (by linarith) (by linarith)
  have hMulLeLeft := mul_le_mul_of_nonneg_left hMaxLe hχ
  rw [SpreadIndex.rescalingBound] at h5
  rw [h4]
  linarith

end ArithmeticCore.Vojta
