/- Reading edition
Bounds norms of list products by products of weights, constructs a summable majorant
series with total at most 4^g, and uses quadratic-form lower bounds to prove a theta tail
estimate.
-/

import P.AdditionalResults.C.ControlledAnalyticFunctions
import P.Siegel.A.AnalyticityOfExponentialSums

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.E
open Siegel2 Matrix Complex Filter Topology GrowthBounds.P Finset
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g : ℕ} {v : Point3 g}

def quadraticShiftTerm (L : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) (i j : Fin g) : ℝ := (a i + L * n i) * (a j + L * n j) - a i * a j

theorem change_support_weight_bound (hWitness : v ∈ LevelFunction g) {L : ℝ} (hL : (levelBoundConstant g : ℝ) ^ 4 ≤ L) {a : Fin g → ℝ} (ha : ∀ j, |a j| ≤ 3) (n : Fin g → ℤ) :
    ∃ Z : ℝ, (n ≠ 0 → L ≤ Z) ∧ ∑ i, |(n i : ℝ)| ≤ Z ∧ (∀ j, L * |(n j : ℝ)| * coordFunction v j j ^ 2 ≤ Z ^ 3) ∧
      13 * Z ≤ ∑ i, ∑ j, quadraticShiftTerm L a n i j * coordFunction v i j ∧ ∀ i j, levelBoundConstant g ^ 2 * |quadraticShiftTerm L a n i j| ≤ L ^ 2 * Z ∧
        levelBoundConstant g ^ 2 * (|quadraticShiftTerm L a n i j| * min (coordFunction v i i) (coordFunction v j j) ^ 2) ≤ Z ^ 5 := by
  obtain ⟨hLevelLower3, hLevelUpper3⟩ := level_constant_real_bounds g
  have yp := diag_im_pos hWitness
  have hSymm : ∀ i j, coordFunction v i j = coordFunction v j i := fun i j => congrArg im (sym_symm v i j)
  have hq : ∑ i, coordFunction v i i * (n i : ℝ) ^ 2 ≤ levelBoundConstant g * ∑ i, (n i : ℝ) * ∑ j, coordFunction v i j * n j := by
    by_cases h : (fun i => (n i : ℝ)) = 0
    · simp [show ∀ i, (n i : ℝ) = 0 from congrFun h]
    · exact (hWitness.2.2.1 _ h).le
  obtain ⟨h1, h2, -⟩ := hWitness
  generalize (levelBoundConstant g : ℝ) = ν at *
  generalize coordFunction v = y at *
  have hNuSqBig : 65536 * ν ≤ ν ^ 2 := by nlinarith
  have hNuSqLe : 7 * ν ^ 2 ≤ L := le_trans (by nlinarith) hL
  have L1 : 1 ≤ L := by linarith
  have n1 : ∀ i, |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := fun i => by
    have := Int.le_self_sq |n i|
    rw [sq_abs] at this
    exact_mod_cast this
  have hNSqLe : ∀ i, (n i : ℝ) ^ 2 ≤ ν * y i i * (n i : ℝ) ^ 2 := fun i => le_mul_of_one_le_left (sq_nonneg _) (h1 i).le
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ν * y i i * (n i : ℝ) ^ 2 := ⟨_, rfl⟩
  have hTermLeS : ∀ i, ν * y i i * (n i : ℝ) ^ 2 ≤ S := fun i =>
    hS ▸ single_le_sum (fun i _ => (sq_nonneg _).trans (hNSqLe i)) (mem_univ i)
  have hAbsSumLe : ∑ i, |(n i : ℝ)| ≤ S := hS ▸ sum_le_sum fun i _ => (n1 i).trans (hNSqLe i)
  have S0 : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans hAbsSumLe
  have hSLeLS : S ≤ L * S := le_mul_of_one_le_left S0 L1
  have hNonzeroBound : ∀ i, n i ≠ 0 → L ≤ L * S ∧ y i i ≤ L * S := fun i h => by
    have : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := le_trans (by exact_mod_cast Int.one_le_abs h) (n1 i)
    have b := (le_mul_of_one_le_right (by linarith [h1 i]) this).trans (hTermLeS i)
    exact ⟨le_mul_of_one_le_right (by linarith) ((h1 i).le.trans b), by nlinarith [yp i]⟩
  have hAbsLeS : ∀ i, |(n i : ℝ)| ≤ S := fun i => ((n1 i).trans (hNSqLe i)).trans (hTermLeS i)
  have c1 : ∀ i j, |a i * n j| ≤ 3 * (n j : ℝ) ^ 2 := fun i j =>
    (abs_mul _ _).le.trans (mul_le_mul (ha i) (n1 j) (abs_nonneg _) (by norm_num))
  have hEntryBound : ∀ i j, ν ^ 2 * |quadraticShiftTerm L a n i j| ≤ L ^ 2 * (L * S) := fun i j => by
    have b1 := (hNSqLe i).trans (hTermLeS i)
    have b2 := (hNSqLe j).trans (hTermLeS j)
    have hProdLe24 : |(n i : ℝ) * n j| ≤ S := abs_le.2 ⟨by nlinarith [sq_nonneg ((n i : ℝ) + n j)],
      by nlinarith [sq_nonneg ((n i : ℝ) - n j)]⟩
    have hThreeTermBound : |L * ((n i : ℝ) * n j) + a i * n j + a j * n i| ≤ 7 * (L * S) := (abs_add_three _ _ _).trans (by
      rw [abs_mul L, abs_of_nonneg (by linarith : 0 ≤ L)]
      linarith [c1 i j, c1 j i, mul_le_mul_of_nonneg_left hProdLe24 (by linarith : 0 ≤ L)])
    rw [show quadraticShiftTerm L a n i j = L * (L * ((n i : ℝ) * n j) + a i * n j + a j * n i) by unfold quadraticShiftTerm; ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ L)]
    calc _ ≤ ν ^ 2 * (L * (7 * (L * S))) := by gcongr
      _ = 7 * ν ^ 2 * (L * (L * S)) := by ring
      _ ≤ L * (L * (L * S)) := by gcongr
      _ = _ := by ring
  refine ⟨L * S, fun h => (Function.ne_iff.1 h).elim fun i h => (hNonzeroBound i h).1, hAbsSumLe.trans hSLeLS, fun j => ?_, ?_,
    fun i j => ⟨hEntryBound i j, ?_⟩⟩
  · by_cases h : n j = 0
    · simp only [h, Int.cast_zero, abs_zero, mul_zero, zero_mul]; positivity
    · rw [pow_succ' _ 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hAbsLeS j) (by linarith)) (pow_le_pow_left₀ (yp j).le (hNonzeroBound j h).2 2)
        (sq_nonneg _) (by positivity)
  · have c2 : ∀ i j, -(3 * (ν * y j j * (n j : ℝ) ^ 2)) ≤ a i * n j * y j i := fun i j => neg_le_of_abs_le
      ((abs_mul _ _).le.trans ((mul_le_mul (c1 i j) (h2 j i).le (abs_nonneg _) (by positivity)).trans_eq (by ring)))
    obtain ⟨s, c2, hs⟩ : ∃ s : Fin g → ℝ, (∀ i j, -(3 * s j) ≤ a i * n j * y j i) ∧ ∑ i, s i = S := ⟨_, c2, hS.symm⟩
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum (f := fun j => L * (L * (n i * (y i j * n j)) -
      3 * s j - 3 * s i)) fun j _ => ?_)
    · simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
      simp only [mul_assoc, ← mul_sum] at hS
      generalize ∑ i, (n i : ℝ) * ∑ j, y i j * n j = Q at *
      have hSLeQ : S ≤ ν ^ 2 * Q := hS ▸ (mul_le_mul_of_nonneg_left hq (by linarith)).trans_eq (by ring)
      have hQNonneg : 0 ≤ Q := nonneg_of_mul_nonneg_right (S0.trans hSLeQ) (by positivity)
      have hNuSqSLe : ν ^ 2 * S ≤ L * Q := (mul_le_mul_of_nonneg_left hSLeQ (sq_nonneg ν)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hL hQNonneg))
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hNuSqBig S0, mul_le_mul_of_nonneg_right hLevelUpper3 S0, mul_le_mul_of_nonneg_right hLevelLower3 S0]
    · rw [show quadraticShiftTerm L a n i j * y i j = L * (L * (n i * (y i j * n j)) + a i * n j * y i j + a j * n i * y i j) by
        unfold quadraticShiftTerm; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [hSymm i j ▸ c2 i j, c2 j i]) (by linarith)
  · by_cases h : n i = 0 ∧ n j = 0
    · simp only [quadraticShiftTerm, h.1, h.2, Int.cast_zero, mul_zero, add_zero, sub_self, abs_zero, zero_mul]; positivity
    obtain ⟨b1, b2⟩ : L ≤ L * S ∧ min (y i i) (y j j) ≤ L * S := (not_and_or.1 h).elim
      (fun h => (hNonzeroBound i h).imp_right (min_le_left _ _).trans) fun h => (hNonzeroBound j h).imp_right (min_le_right _ _).trans
    have hProdLe24 := (lt_min (yp i) (yp j)).le
    calc _ = ν ^ 2 * |quadraticShiftTerm L a n i j| * min (y i i) (y j j) ^ 2 := by ring
      _ ≤ L ^ 2 * (L * S) * (L * S) ^ 2 := mul_le_mul (hEntryBound i j) (pow_le_pow_left₀ hProdLe24 b2 2) (sq_nonneg _) (by positivity)
      _ ≤ (L * S) ^ 2 * (L * S) * (L * S) ^ 2 := by gcongr
      _ = _ := by ring

theorem exists_summable_majorant_exp (g : ℕ) : ∃ (Φ : (Fin g → ℤ) → ℝ) (s : ℝ), HasSum Φ s ∧ s ≤ 4 ^ g ∧
    ∀ n, (Real.exp (∑ i, |(n i : ℝ)|))⁻¹ ≤ Φ n := by
  classical
  have h : HasSum (fun k : ℤ => (1 / 2 : ℝ) ^ k.natAbs) (2 + 2 * (1 / 2)) :=
    HasSum.of_nat_of_neg_add_one hasSum_geometric_two (hasSum_geometric_two.mul_right (1 / 2))
  have p : ∀ n : Fin g → ℤ, 0 ≤ ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs := fun n => by positivity
  have b : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs ≤ 4 ^ g := fun s =>
    (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
      (fun n hn => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hn) fun n _ _ => p n).trans
      ((prod_univ_sum _ fun _ (k : ℤ) => (1 / 2 : ℝ) ^ k.natAbs).ge.trans ((Finset.prod_le_prod₀ (g := fun _ => 4)
        (fun _ _ => by positivity) fun _ _ => (sum_le_hasSum _ (fun _ _ => by positivity) h).trans (by norm_num)).trans_eq
          (by simp)))
  refine ⟨_, _, (summable_of_sum_le p b).hasSum, Real.tsum_le_of_sum_le p b, fun n => ?_⟩
  rw [Real.exp_sum, ← prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Real.exp_one_pow, ← inv_pow, one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])) _

theorem list_prod_norm_le {f : Fin g → ℂ} {w : Fin g → ℝ} {E : ℝ} (h : ∀ j, ‖f j‖ ≤ w j * E) (l : List (Fin g)) :
    ‖(l.map f).prod‖ ≤ (l.map w).prod * E ^ l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (norm_mul_le_of_le (h j) ih).trans_eq (by ring)

theorem theta_tail_estimate_proof : ThetaTruncationEstimates := by
  intro g Λ a b l hΛ ha hl v hWitness
  classical
  obtain ⟨hLevelLower3, hLevelUpper3⟩ := level_constant_real_bounds g
  have hL : (levelBoundConstant g : ℝ) ^ 4 ≤ Λ := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans
    (show (levelBoundConstant g : ℝ) ^ 16 ≤ Λ by exact_mod_cast (level_constant_bounds g).2.2.2.trans hΛ)
  have L2 : 2 * (levelBoundConstant g : ℝ) ≤ Λ := le_trans (by nlinarith) ((pow_le_pow_right₀ (by linarith) (show 2 ≤ 4 by norm_num)).trans hL)
  have hLambdaPos : (0 : ℝ) < Λ := by linarith
  choose p hp _ using exists_sym_index (g := g)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin g → ℤ) → Point3 g →L[ℂ] ℂ, ∀ n u, ℓ n u = Real.pi * I * ∑ i, ∑ j, quadraticShiftTerm Λ a n i j * sym u i j :=
    ⟨fun n => (Real.pi * I : ℂ) • ∑ i, ∑ j, (quadraticShiftTerm Λ a n i j : ℂ) • ContinuousLinearMap.proj (p i j),
      fun n u => by simp [fun i j => (hp i j u).1]⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin g → ℤ) → ℂ, ∀ n, c n = (l.map fun j => (Λ * n j : ℂ)).prod *
    exp ((2 * Real.pi * ∑ j, Λ * n j * b j : ℝ) * I) := ⟨_, fun _ => rfl⟩
  have e : ∀ u, scaleChain Λ a b (fun u => (l.map fun j => u j - a j).prod) u / ex ((fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ
      (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) = ∑' n, c n * exp (ℓ n u) := fun u => by
    rw [scaleChain, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    have e1 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j + Λ * n j : ℂ)) -
        (fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j : ℂ)) = ∑ i, ∑ j, quadraticShiftTerm Λ a n i j * sym u i j := by
      simp only [dotProduct, mulVec, mul_sum, ← sum_sub_distrib, quadraticShiftTerm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
    have e2 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ (fun j => (b j : ℂ)) = ∑ j, (a j : ℂ) * b j + ∑ j, (Λ * n j * b j : ℂ) := by
      simp only [dotProduct, add_mul, sum_add_distrib]
    simp only [add_sub_cancel_left, ex, hc, hℓ]
    rw [mul_div_assoc, ← Complex.exp_sub, mul_assoc (List.prod _), ← Complex.exp_add, ← e1, e2]
    congr 2
    push_cast
    ring
  simp only [e]
  have hProdNonneg : 0 ≤ (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod := List.prod_nonneg (by
    simp only [List.forall_mem_map]; intros; positivity)
  obtain ⟨Φ, s, hΦ, hs, hn⟩ := exists_summable_majorant_exp g
  have hEllNormLe : ∀ n u (t : ℝ), 0 ≤ t → (∀ i j, levelBoundConstant g ^ 2 * (|quadraticShiftTerm Λ a n i j| * ‖sym u i j‖) ≤ t) → ‖ℓ n u‖ ≤ t := fun n u t t0 h => by
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_mul Real.pi_le_four (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le (n := fun _ => t / levelBoundConstant g ^ 2) _
      fun j _ => (le_div_iff₀' (by positivity)).2 (by rw [norm_mul, norm_real]; exact h i j)) (norm_nonneg _)
      (by norm_num)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by positivity) hLevelUpper3 2]) t0
  have T : ∀ n, ∃ E, 1 ≤ E ∧ Real.exp ((Λ ^ 2 : ℝ)⁻¹ * ‖ℓ n‖) ≤ E ∧ (∀ Δ, ‖ℓ n Δ‖ ≤ E * normalizedDeviationSum v Δ) ∧ ∀ t : ℝ, 0 ≤ t → (n = 0 → t = 0) →
      t ≤ Λ → ‖c n‖ * Real.exp (ℓ n v).re * E ≤ (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod * (Real.exp t)⁻¹ * Φ n := fun n => by
    obtain ⟨Z, hZMem, hAbsSumLeZ, hRatioBound, hDerivValue, hZAux⟩ := change_support_weight_bound hWitness hL ha n
    have hZNonneg : 0 ≤ Z := (sum_nonneg fun _ _ => abs_nonneg _).trans hAbsSumLeZ
    have hOneLeExp := Real.one_le_exp hZNonneg
    have E2 : Z ≤ Real.exp Z := by linarith [Real.add_one_le_exp Z]
    refine ⟨Real.exp Z ^ 5, one_le_pow₀ hOneLeExp, (Real.exp_le_exp.2 ((inv_mul_le_iff₀ (by positivity)).2
      ((ℓ n).opNorm_le_bound (by positivity) fun u => hEllNormLe n u _ (by positivity) fun i j => (mul_assoc _ _ _).ge.trans
        (mul_le_mul (hZAux i j).1 ((hp i j u).1.symm ▸ norm_le_pi_norm u _) (norm_nonneg _) (by positivity))))).trans
      (le_self_pow₀ hOneLeExp (by norm_num)), fun Δ => hEllNormLe n Δ _ (mul_nonneg (by positivity) (weight_norm_nonneg v Δ)) fun i j => ?_,
      fun t t0 t1 t2 => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hZAux i j).2.trans (pow_le_pow_left₀ hZNonneg E2 5)) (weight_norm_nonneg v Δ))
      rw [mul_assoc, mul_assoc]
      gcongr
      exact sym_norm_le hWitness Δ i j
    have u1 : ‖c n‖ ≤ (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 := by
      rw [hc, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (list_prod_norm_le (fun j => (le_inv_mul_iff₀' (pow_pos (diag_im_pos hWitness j) 2)).2 ?_) l).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hOneLeExp) hl) hProdNonneg)
      rw [norm_mul, norm_natCast, norm_intCast]
      exact (hRatioBound j).trans (pow_le_pow_left₀ hZNonneg E2 3)
    have hExpReLe : Real.exp (ℓ n v).re ≤ (Real.exp Z ^ 13)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp, hℓ, mul_assoc, re_ofReal_mul, I_mul_re]
      simp only [im_sum, im_ofReal_mul]
      change Real.pi * -∑ i, ∑ j, quadraticShiftTerm Λ a n i j * coordFunction v i j ≤ -(13 * Z)
      nlinarith [Real.pi_gt_three]
    have hExpInvLe : (Real.exp Z)⁻¹ ≤ (Real.exp t)⁻¹ := inv_anti₀ (Real.exp_pos t) (Real.exp_le_exp.2
      (if h : n = 0 then (t1 h).le.trans hZNonneg else t2.trans (hZMem h)))
    calc _ ≤ (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 * (Real.exp Z ^ 13)⁻¹ * Real.exp Z ^ 5 := by gcongr
      _ = (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod * (Real.exp Z)⁻¹ * (Real.exp Z)⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        exact (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 hAbsSumLeZ)).trans (hn n)
  choose E t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both using T
  generalize (l.map fun j => (coordFunction v j j ^ 2)⁻¹).prod = W at *
  have hEllZero : ∀ u, ℓ 0 u = 0 := fun u => by simp [hℓ, quadraticShiftTerm]
  have fin : W * (Real.exp Λ)⁻¹ * s ≤ W / Λ := by
    rw [mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Real.exp_pos _)).2 ((le_mul_inv_iff₀ hLambdaPos).2 ?_)) hProdNonneg
    have : (4 : ℝ) ^ g ≤ levelBoundConstant g := by exact_mod_cast (level_constant_bounds g).2.1
    nlinarith [Real.quadratic_le_exp_of_nonneg hLambdaPos.le, mul_le_mul_of_nonneg_right (hs.trans this) hLambdaPos.le,
      mul_le_mul_of_nonneg_right L2 hLambdaPos.le]
  have P0 : ∀ n, 0 ≤ W * (Real.exp Λ)⁻¹ * Φ n := fun n => mul_nonneg (by positivity) (le_trans (by positivity) (hn n))
  have hTermNormLe : ∀ n, ‖c n * exp (ℓ n v)‖ ≤ ‖c n‖ * Real.exp (ℓ n v).re * E n := fun n => by
    rw [norm_mul, norm_exp]; exact le_mul_of_one_le_right (by positivity) (t1 n)
  have hBase := fun n => zilber_pink_of_orthogonal_to_both n 0 le_rfl (fun _ => rfl) hLambdaPos.le
  obtain ⟨m1, hSumBound⟩ := Siegel2.AnalyticUniformization.exp_series_analyticity_proof _ _ c ℓ v ((Λ ^ 2 : ℝ)⁻¹) (by positivity) (.of_nonneg_of_le (fun _ => by positivity)
    (fun n => le_trans (by rw [Real.exp_add, ← mul_assoc]; gcongr; exact t2 n) (hBase n)) (hΦ.summable.mul_left _))
  refine ⟨m1.sub analyticAt_const, ?_, fun Δ => ?_⟩
  · rw [(Summable.of_norm_bounded (hΦ.summable.mul_left _) fun n => (hTermNormLe n).trans (hBase n)).tsum_eq_add_tsum_ite 0,
      show c 0 * exp (ℓ 0 v) = if l = [] then 1 else 0 by rw [hc, hEllZero]; cases l <;> simp, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (hΦ.mul_left _) fun n => ?_).trans fin
    split_ifs with h
    exacts [norm_zero.le.trans (P0 n), (hTermNormLe n).trans (zilber_pink_of_orthogonal_to_both n Λ hLambdaPos.le (fun e => absurd e h) le_rfl)]
  · rw [fderiv_sub_const]
    refine ((hSumBound Δ).norm_le_of_bounded ((hΦ.mul_left _).mul_right (normalizedDeviationSum v Δ)) fun n => ?_).trans
      (mul_le_mul_of_nonneg_right fin (weight_norm_nonneg v Δ))
    by_cases h : n = 0
    · rw [h, hEllZero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (P0 0) (weight_norm_nonneg v Δ)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (zilber_pink_of_orthogonal_to_both n Λ hLambdaPos.le (fun e => absurd e h) le_rfl) (weight_norm_nonneg v Δ))
      rw [mul_right_comm, norm_mul, norm_mul, norm_exp, mul_assoc _ (E n)]
      exact mul_le_mul_of_nonneg_left (hEstimate13 n Δ) (by positivity)

end GrowthBounds.E
