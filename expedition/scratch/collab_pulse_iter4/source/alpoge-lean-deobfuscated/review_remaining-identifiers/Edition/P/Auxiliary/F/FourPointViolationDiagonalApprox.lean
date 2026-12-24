/- Reading edition
Shows that without a four-point violation, functions admit sign-table approximations with
exponentially many terms, and derives the diagonal approximation hypothesis from the cubic
growth class via dyadic estimates.
-/

module

public import P.Auxiliary.S.SignTableDiagonalApproxHardness
public import P.Auxiliary.D.DyadicApproximationsBySignNetworksPart2
public import P.Auxiliary.A.AsymptoticRestrictionValuationCriterion
public import P.Auxiliary.D.DyadicApproximationConstruction
import P.Auxiliary.P.PairIndicatorTensorPowers
import P.Auxiliary.F.FourfoldSumReindexing

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

private theorem exp_neg_le_inv_two_pow_of_le {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  rw [one_div, ← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open ProductExpansion.CycleContraction in
theorem exists_approx_of_not_violation {O : GrowthClass} (h : ¬ FourPointViolation O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp (η * n) ∧ approxBySignTables n J θ (Real.exp (-C * n)) := by
  obtain ⟨L, hOneLeL, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * Real.log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by push_cast; linarith⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have hEtaDivThreePos : 0 < η / 3 := by positivity
  have H := (GrowthClass.HoldsAbove.scale_transfer_props (cross_pairing_asymp_restricts (Q := Fin (2 ^ L)) h (η / 3) hEtaDivThreePos) (K := 2 * L)
    (by norm_cast; omega)).conj2 (GrowthClass.holdsAbove_const_le O (4 ^ L / (η / 3)))
  show O.HoldsAbove fun C n => ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ approxBySignTables n J θ (Real.exp (-C * n))
  refine H.mono fun C hC n hp θ => ?_
  obtain ⟨⟨ell, hl⟩, hn⟩ := hp
  have hLLeN : L ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    exact_mod_cast this
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have hOneLeNDivL : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).2 hLLeN
  generalize n / L = l at hdm hOneLeNDivL
  generalize n % L = r at hdm hr
  have hLMulEllLeN : L * l ≤ n := by rw [← hdm]; exact Nat.le_add_right _ _
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, hIndexJ, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((cycle_approx_of_signed_dyadic_approx (Fintype.card_fin _) hA).of_equiv_prod e).to_sign_table_approximation hLMulEllLeN
  have hLlLeN : (L : ℝ) * l ≤ n := by exact_mod_cast hLMulEllLeN
  have hln : (l : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
    (by exact_mod_cast hOneLeL : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ hEtaDivThreePos, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 ?_)⟩
  · have hE : Real.exp (η * n) =
        Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE, Fintype.card_fin]
    push_cast
    gcongr
    · exact hIndexJ.trans (Real.exp_le_exp.2 (by gcongr))
    · rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']; norm_num
        _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
        _ ≤ _ := by linarith [Real.add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

theorem hardFineApprox.violation_of_hardFineApprox (h : hardFineApprox) : FourPointViolation GrowthClass.allFunctions := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := exists_approx_of_not_violation hT (η := δ * Real.log 2) (mul_pos hδ (Real.log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, hIndexJ, hI⟩ := H (2 * C + 1) (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]) N
    ((Nat.le_ceil _).trans (by exact_mod_cast hN')) (1 / 2 ^ (C * N))
  refine hN J (hIndexJ.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; ring_nf
  · rw [neg_mul]
    exact exp_neg_le_inv_two_pow_of_le (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

namespace ProductExpansion
open SignedSumProduct

abbrev cubicGrowth : GrowthClass := GrowthClass.polynomialGrowth 3 (by norm_num)

open CycleContraction in
private theorem diagonal_approx_step {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (hIndexJ : J ≤ J')
    (hJ' : J' ≤ 2 ^ n) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : approxBySignTables n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    HasDyadicApproximation (diagonalIndicator2 n)
      (fun t => ∃ p ≤ n, IsSignNetwork (CellSide := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, hTZ⟩ := h
  refine has_dyadic_approx_of_scaled_error (b := 3 * n)
    ⟨0, n.zero_le, by
      convert cycle_contraction_is_sign_network (X := Fin (2 ^ n)) (p := 0) (q := n - 0) fun _ _ _ _ => 0
      funext x; simp [cycleContraction]⟩
    hhi (fun j => cycleContraction (t j).table) (fun j => ⟨_, (t j).hp, cycle_contraction_is_sign_network _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) hlo hz hIndexJ
    (fun x => by simpa only [eval_eq_table_div_pow] using hTZ x)
  · unfold diagonalIndicator2; split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |cycleContraction (t j).table x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (abs_cycle_contraction_le _ _).trans_eq ?_
          simp only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast hIndexJ.trans hJ'
      _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf

theorem main_of_not_violation_cubic (h : ¬ FourPointViolation cubicGrowth) : DiagonalApproximationHypothesis := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := exists_approx_of_not_violation h (η := Real.log 2 / (2 * ρ))
    (div_pos (Real.log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have hRhoLeN : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos hRhoLeN hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have hOneLeCReal : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hOneLeCPrimeReal : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := ha _ (by linarith)
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; exacts [Nat.le_ceil a, by linarith]
      _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by
          nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ), pow_pos (by linarith : (0 : ℝ) < C + C') 3]
      _ ≤ n := hn'
  obtain ⟨J, hIndexJ, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine diagonal_approx_step (Nat.mul_pos (by omega) (by omega)) ?_
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ)) (by nlinarith) (by omega) (hI.mono ?_)
  · have : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (Real.log_pos one_lt_two).le
      nlinarith
    exact_mod_cast hIndexJ.trans this
  · rw [neg_mul]; exact exp_neg_le_inv_two_pow_of_le (by push_cast; nlinarith)

end ProductExpansion

end AuxiliaryTheory
