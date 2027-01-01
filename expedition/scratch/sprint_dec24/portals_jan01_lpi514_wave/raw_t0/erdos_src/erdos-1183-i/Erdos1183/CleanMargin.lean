import Erdos1183.CleanFast

/-!
A finite price calculation directly from the arithmetic channel.
The slow multiplicity and target length may vary from class to class.
There is no extra factor for the number of classes in the fresh sum.
-/
namespace Erdos1183.Fast.Channel
open Finset
noncomputable section

variable {C : Channel} {q : ℕ}

theorem gain_blocks (hr : 16*C.batches ≤ C.primes) (hq : 64*q ≤ C.primes) :
    C.gain * (2:ℝ)^(8*q) ≤ 1 := by
  have he : (C.gain * (2:ℝ)^(8*q))^8 ≤ 1 := by
    rw [mul_pow,← pow_mul,show 8*q*8 = 64*q by ring]
    refine le_trans ?_ (C.gain_eighth hr)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hq) (by positivity)
  by_contra! hn
  exact (not_lt.mpr he) (one_lt_pow₀ hn (by decide))

theorem Valid.class_price (h : C.Valid) (D : C.Class → ℝ) (s : C.Class → ℕ)
    (budget : ∀ k, D k * C.U k ≤ (2:ℝ)^(s k) * 2^(q+1)) :
    (∑ k, D k * C.A k * (1/2:ℝ)^(s k)) ≤ (2:ℝ)^(q+1) * C.gain := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sum_ratio (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [A,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact (show D k * (C.U k * C.ratio k) ≤ _ from by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (budget k) (h.ratio_nn k)).trans_eq (by ring))

theorem Valid.collect (h : C.Valid) (hr : 16*C.batches ≤ C.primes)
    (hq : 64*q ≤ C.primes) (hq₀ : 0 < q)
    (D : C.Class → ℝ) (s : C.Class → ℕ) (cost : C.Class → ℝ)
    (budget : ∀ k, D k * C.U k ≤ (2:ℝ)^(s k) * 2^(q+1))
    (bound : ∀ k, cost k ≤ (2:ℝ)^(3*q) * (D k * C.A k * (1/2:ℝ)^(s k))) :
    (∑ k, cost k) ≤ (1/2:ℝ)^(3*q) := by
  refine (sum_le_sum (s := univ) (fun k _ => bound k)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.class_price D s budget) (by positivity)).trans ?_
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  have hg : 0 ≤ C.gain := by unfold gain; positivity
  calc
    _ = C.gain * 2^(3*q+(q+1)+3*q) := by rw [pow_add,pow_add]; ring
    _ ≤ C.gain * 2^(8*q) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hg
    _ ≤ 1 := gain_blocks hr hq

theorem Valid.collect_anchored (h : C.Valid) (hr : 16*C.batches ≤ C.primes)
    (hq : 64*q ≤ C.primes) (hq₀ : 0 < q)
    (D : C.Class → ℝ) (s : C.Class → ℕ) (T : C.Class → Finset (ℕ × ℕ))
    (cost factor : C.Class → ℝ)
    (budget : ∀ k, D k * C.U k ≤ (2:ℝ)^(s k) * 2^(q+1)) (hn : ∀ k, 0 ≤ D k)
    (same : ∀ k, ∀ x ∈ T k, C.index x.2 = k)
    (hit : ∀ k, ∃ i : Fin (s k), C.Anchored i (T k))
    (hnn : ∀ k, 0 ≤ factor k)
    (small : ∀ k, factor k * C.anchorLoss (s k) ≤ (2:ℝ)^(3*q))
    (bound : ∀ k, cost k ≤ D k * ((T k).image (C.literal (s k))).card *
      factor k * (1/2:ℝ)^(s k)) :
    (∑ k, cost k) ≤ (1/2:ℝ)^(3*q) := by
  apply h.collect hr hq hq₀ D s cost budget
  intro k
  obtain ⟨i,hi⟩ := hit k
  refine (bound k).trans ?_
  calc
    _ ≤ D k * ((C.anchorLoss (s k):ℝ) * C.A k) * factor k * (1/2:ℝ)^(s k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.anchored k i _ (same k) hi) (hn k)) (hnn k))
        (by positivity)
    _ = factor k * C.anchorLoss (s k) * (D k * C.A k * (1/2:ℝ)^(s k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (small k)
      (mul_nonneg (mul_nonneg (hn k) (h.A_nn k)) (by positivity))

end
end Erdos1183.Fast.Channel
