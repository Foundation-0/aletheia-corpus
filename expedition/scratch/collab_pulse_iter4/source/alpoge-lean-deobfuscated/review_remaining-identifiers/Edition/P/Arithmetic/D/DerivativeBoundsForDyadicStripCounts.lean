/- Reading edition
Combines derivative estimates near an affine line with lattice strip bounds to obtain a
dyadic point count of order N^(3/4).
-/

module
public import P.Arithmetic.S.ShiftedRayDerivativeBound
public import P.Arithmetic.T.ThreeQuarterPowerStripEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace ShiftedRayBounds

theorem cast_eval_eq_aeval_real (G : BinaryPolynomial2) (x y : ℚ) :
    ((eval ![x, y] G : ℚ) : ℝ) = aeval ![(x : ℝ), (y : ℝ)] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem cast_val_eq_real_aeval3 (G : BinaryPolynomial2) (z : ℤ × ℤ) : ((val G z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] G := by
  rw [val, ev, cast_eval_eq_aeval_real]
  simp

theorem eval_gap_of_derivative_lower_bound (P : Polynomial ℝ) (x y L : ℝ)
    (hL : ∀ t, min x y ≤ t → t ≤ max x y → L ≤ |P.derivative.eval t|) :
    L * |x - y| ≤ |P.eval x - P.eval y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h | rfl
    · have := this y x (fun t h1 h2 => hL t (by rwa [min_comm]) (by rwa [max_comm])) h
      rwa [abs_sub_comm y x, abs_sub_comm (P.eval y)] at this
    · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hxy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hL' := hL c (by rw [min_eq_left hxy.le]; exact hc.1.le)
    (by rw [max_eq_right hxy.le]; exact hc.2.le)
  have hd' : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
    rw [hd, div_mul_cancel₀ _ hyx.ne']
  rw [abs_sub_comm x y, abs_of_pos hyx, abs_sub_comm, hd', abs_mul, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hL' hyx.le

theorem abs_sub_le_abs_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]


theorem height_and_affine_offset_bounds (f H : BinaryPolynomial2) (k : ℕ) (hk : 1 ≤ k) (a b rayDerivBound sectorWidth c0 e0 derivConst : ℝ) (ha : 0 < a)
    (hWidthPos5 : 0 < sectorWidth) (hc0 : 1 ≤ c0) (he0 : 0 < e0) (hDerivConstGe : 1 ≤ derivConst)
    (hDerivBound15 : ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ rayDerivBound * v ^ k)
    (hDerivLower : ∀ u v : ℝ, |u - a * v| ≤ sectorWidth * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (hch : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (derivConst * budget z ^ (1 / (4 * (k : ℝ)))) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood 1 a (sectorWidth / 2) (c0 + 2 * |b| / sectorWidth))
    (hHNeZero17 : val H z ≠ 0) :
    1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ sectorWidth / 2 * z.2 ∧ budget z ≤ (2 + a + sectorWidth) * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ (derivConst ^ k * 2 ^ k) ^ 4 * (2 + a + sectorWidth) / e0 ^ 4 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        derivConst ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * budget z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |rayDerivBound| * (z.2 : ℝ) ^ k := by
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb : 0 ≤ 2 * |b| / sectorWidth := by positivity
  simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz
  obtain ⟨hOneLeV3, hz2⟩ := hz
  rw [cast_val_eq_real_aeval3]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, (z.1 : ℝ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, (z.2 : ℝ) = V := ⟨_, rfl⟩
  have hBudgetEq : budget z = 1 + |U| + |V| := by rw [budget, hU, hV]
  simp only [hU, hV] at hOneLeV3 hz2 ⊢
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hcZeroLtV : c0 < V := by linarith
  have hbLe : |b| ≤ sectorWidth / 2 * V := by
    have h1 : 2 * |b| / sectorWidth < V := by linarith
    rw [div_lt_iff₀ hWidthPos5] at h1
    linarith
  have hBudgetLe : budget z ≤ (2 + a + sectorWidth) * V := by
    rw [hBudgetEq, abs_of_pos hV0]
    have haVPos : 0 < a * V := by positivity
    have h1 : |U| ≤ a * V + sectorWidth / 2 * V := by
      have := abs_le.1 hOneLeV3
      rw [abs_le]
      constructor <;> nlinarith [this.1, this.2]
    nlinarith
  have hOneLeBudget : 1 ≤ budget z := by rw [hBudgetEq]; linarith [abs_nonneg U, abs_nonneg V]
  have hBudgetNonneg4 : 0 ≤ budget z := by linarith
  have hchain : ∀ i, i ≤ k → |aeval ![U, V] ((pderiv 0)^[i] f)| ≤
      derivConst ^ i * (2 * V) ^ i * budget z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
    intro i hi
    have h := hch z hHNeZero17 i 0
    simp only [Function.iterate_zero, id, add_zero, pow_zero, mul_one, cast_val_eq_real_aeval3, hU, hV] at h
    refine h.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (budget z ^ _), ← Real.rpow_mul hBudgetNonneg4, abs_of_pos hV0]
    have h1 : budget z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) ≤ budget z ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hOneLeBudget ?_
      have : (i : ℝ) ≤ k := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1 + V) ^ i ≤ (2 * V) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h3 : 0 ≤ budget z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) := Real.rpow_nonneg hBudgetNonneg4 _
    have h4 : 0 ≤ derivConst ^ i := by positivity
    calc derivConst ^ i * budget z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) * (1 + V) ^ i * |aeval ![U, V] f|
        ≤ derivConst ^ i * budget z ^ (1 / 4 : ℝ) * (2 * V) ^ i * |aeval ![U, V] f| := by
          gcongr
      _ = _ := by ring
  have hBound := hDerivLower U V (hOneLeV3.trans (by nlinarith)) hcZeroLtV
  refine ⟨hV1, hOneLeV3, hBudgetLe, ?_, ?_⟩
  · have h1 := hBound.trans (hchain k le_rfl)
    have hVkPos : 0 < V ^ k := by positivity
    have h2 : e0 * V ≤ derivConst ^ k * 2 ^ k * budget z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
      rw [mul_pow, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ hVkPos
      linarith
    have hRootPow : (budget z ^ (1 / 4 : ℝ)) ^ 4 = budget z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hBudgetNonneg4]; norm_num
    have h3 : (e0 * V) ^ 4 ≤ (derivConst ^ k * 2 ^ k) ^ 4 * budget z * |aeval ![U, V] f| ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h2 4
      rwa [show (derivConst ^ k * 2 ^ k * budget z ^ (1 / 4 : ℝ) * |aeval ![U, V] f|) ^ 4 =
        (derivConst ^ k * 2 ^ k) ^ 4 * (budget z ^ (1 / 4 : ℝ)) ^ 4 * |aeval ![U, V] f| ^ 4 by ring,
        hRootPow] at this
    have h4 : (e0 * V) ^ 4 ≤ (derivConst ^ k * 2 ^ k) ^ 4 * ((2 + a + sectorWidth) * V) * |aeval ![U, V] f| ^ 4 :=
      h3.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hV0
    linarith
  · have hgk : pderiv 0 ((pderiv 0)^[k - 1] f) = (pderiv 0)^[k] f := by
      rw [← Function.iterate_succ_apply' (pderiv 0), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have hLowerBound46 := eval_gap_of_derivative_lower_bound (horizontalSlice V ((pderiv 0)^[k - 1] f)) U (a * V + b) (e0 * V ^ (k + 1))
      (fun t htMem htLe => by
        rw [derivative_horizontal_slice, hgk, eval_horizontal_slice]
        refine hDerivLower t V ?_ hcZeroLtV
        have l1 : a * V - sectorWidth / 2 * V ≤ t :=
          le_trans (le_min (by linarith [(abs_le.1 hOneLeV3).1]) (by linarith [(abs_le.1 hbLe).1])) htMem
        have htBound : t ≤ a * V + sectorWidth / 2 * V :=
          le_trans htLe (max_le (by linarith [(abs_le.1 hOneLeV3).2]) (by linarith [(abs_le.1 hbLe).2]))
        rw [abs_le]
        constructor <;> nlinarith)
    rw [eval_horizontal_slice, eval_horizontal_slice] at hLowerBound46
    have hg1 := hchain (k - 1) (by omega)
    have hg2 := hDerivBound15 V hV1
    have hCoeffLeAbsMul : rayDerivBound * V ^ k ≤ |rayDerivBound| * V ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [sub_sub]
    refine hLowerBound46.trans ((abs_sub_le_abs_add_abs _ _).trans ?_)
    linarith

theorem quadratic_bound_of_cube_le_fourth {V F K : ℝ} (hF : 0 ≤ F) (h : V ^ 3 ≤ K * F ^ 4) :
    V ≤ max 1 K * (1 + F) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have hKLeMax : K ≤ max 1 K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have h1 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : F ^ 4 ≤ ((1 + F) ^ 2) ^ 3 :=
    calc F ^ 4 ≤ (1 + F) ^ 4 := pow_le_pow_left₀ hF (by linarith) 4
      _ ≤ (1 + F) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + F) ^ 2) ^ 3 := by ring
  have h3 : K * F ^ 4 ≤ (max 1 K * (1 + F) ^ 2) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul (hKLeMax.trans (le_self_pow₀ hM1 (by norm_num))) h2 (by positivity) (by positivity)
  linarith

theorem dyadic_strip_count_three_quarters (f H : BinaryPolynomial2) (k : ℕ) (S : Set (ℚ × ℚ)) (a b PrimeFieldClosure sectorWidth e0 derivConst irrConst stripConst2 cubeConst K1 K2 offsetConst2 A1 : ℝ)
    (e : ℕ) (hWidthPos5 : 0 < sectorWidth) (he0 : 0 < e0) (hDerivConstGe : 1 ≤ derivConst) (hKOnePos : 0 ≤ K1) (hA1 : 0 < A1)
    (he1 : 1 ≤ e) (heLeTwo : e ≤ 2) (hk : 1 ≤ k)
    (hK2 : K2 = derivConst ^ (k - 1) * 2 ^ (k - 1) / e0) (hConst14 : offsetConst2 = |PrimeFieldClosure| / e0)
    (hPointProps4 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
      1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ sectorWidth / 2 * z.2 ∧ budget z ≤ A1 * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ K1 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        derivConst ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * budget z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |PrimeFieldClosure| * (z.2 : ℝ) ^ k)
    (hStrip5 : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ irrConst * (1 + l * (w + w ^ (1 / e : ℝ))))
    (hCs : ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
      1 + B * (2 * (sectorWidth / 2) * B + (2 * (sectorWidth / 2) * B) ^ (1 / e : ℝ)) ≤ stripConst2 * N ^ (3 / 4 : ℝ))
    (hCubeBound21 : ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = 2 * A1 * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + offsetConst2 / B) + (K2 * R * N / B ^ 2 + offsetConst2 / B) ^ (1 / e : ℝ)) ≤
        cubeConst * N ^ (3 / 4 : ℝ))
    (N B : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
      B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) :
    (T.card : ℝ) ≤ max (max 1 K1) (max irrConst 0 * max stripConst2 cubeConst) * N ^ (1 - 1 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have hNThreeQuartersNonneg : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 < B := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, hzMem54⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))) hNThreeQuartersNonneg
  have hB3Le : B ^ 3 ≤ K1 * N ^ 4 := by
    obtain ⟨hs, hHs, hValLeN, hBLeV, -⟩ := hT z0 hzMem54
    obtain ⟨-, -, -, hV3, -⟩ := hPointProps4 z0 hs hHs
    calc B ^ 3 ≤ (z0.2 : ℝ) ^ 3 := pow_le_pow_left₀ hB0.le hBLeV 3
      _ ≤ K1 * |(val f z0 : ℝ)| ^ 4 := hV3
      _ ≤ K1 * N ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hValLeN 4) hKOnePos
  have hStrip : ∀ s w : ℝ, 0 ≤ w → (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w) →
      (T.card : ℝ) ≤ max irrConst 0 * (1 + B * (w + w ^ (1 / e : ℝ))) := by
    intro s w hw hzs
    refine (hStrip5 s B w B T hw hB fun z hz => ⟨hzs z hz, ?_⟩).trans ?_
    · obtain ⟨-, -, -, hBLeV, hV2⟩ := hT z hz
      rw [abs_le]
      constructor <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (mul_nonneg hB0.le (add_nonneg hw (Real.rpow_nonneg hw _))))
  rcases le_or_gt (B ^ 3) N with hCubeLe22 | hlg
  · have h := hStrip 0 (2 * (sectorWidth / 2) * B) (mul_nonneg (by positivity) hB0.le) fun z hz => by
      obtain ⟨hs, hHs, -, -, hV2⟩ := hT z hz
      obtain ⟨-, hOneLeV3, -⟩ := hPointProps4 z hs hHs
      rw [sub_zero]
      exact hOneLeV3.trans (by nlinarith)
    calc (T.card : ℝ)
        ≤ max irrConst 0 * (1 + B * (2 * (sectorWidth / 2) * B + (2 * (sectorWidth / 2) * B) ^ (1 / e : ℝ))) := h
      _ ≤ max irrConst 0 * (stripConst2 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCs B N e hB hN hCubeLe22 he1 heLeTwo) (le_max_right _ _)
      _ ≤ max irrConst 0 * (max stripConst2 cubeConst * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hNThreeQuartersNonneg)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max irrConst 0 * max stripConst2 cubeConst) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNThreeQuartersNonneg
  · have hAB : 0 ≤ 2 * A1 * B := by positivity
    set R : ℝ := (2 * A1 * B) ^ (1 / 4 : ℝ) with hR
    have hRNonneg : 0 ≤ R := Real.rpow_nonneg hAB _
    have hRPowFour : R ^ 4 = 2 * A1 * B := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hAB]; norm_num
    have hKTwoNonneg2 : 0 ≤ K2 := by rw [hK2]; positivity
    have hKThreeNonneg2 : 0 ≤ offsetConst2 := by rw [hConst14]; positivity
    have hw0 : 0 ≤ K2 * R * N / B ^ 2 + offsetConst2 / B := by
      have : 0 ≤ N := by linarith
      positivity
    have h := hStrip b (K2 * R * N / B ^ 2 + offsetConst2 / B) hw0 fun z hz => by
      obtain ⟨hs, hHs, hValLeN, hBLeV, hV2⟩ := hT z hz
      obtain ⟨hV1, -, hBudgetLe, -, hLowerBound46⟩ := hPointProps4 z hs hHs
      have hV0 : 0 < (z.2 : ℝ) := by linarith
      have hBudgetNonneg4 : 0 ≤ budget z := by rw [budget]; positivity
      have hBudgetRootLe : budget z ^ (1 / 4 : ℝ) ≤ R := by
        rw [hR]
        refine Real.rpow_le_rpow hBudgetNonneg4 (hBudgetLe.trans ?_) (by norm_num)
        nlinarith
      have hP : 0 < e0 * (z.2 : ℝ) ^ (k + 1) := by positivity
      refine le_of_mul_le_mul_left (hLowerBound46.trans ?_) hP
      have e1 : e0 * (z.2 : ℝ) ^ (k + 1) * (K2 * R * N / B ^ 2 + offsetConst2 / B) =
          derivConst ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) +
            |PrimeFieldClosure| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) := by
        rw [hK2, hConst14, show (z.2 : ℝ) ^ (k + 1) = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega,
          show (z.2 : ℝ) ^ k = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) by
            rw [← pow_succ]; congr 1; omega, mul_pow]
        field_simp
      rw [e1]
      have hA : 0 ≤ derivConst ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) := by positivity
      have hSqRatioOne : 1 ≤ (z.2 : ℝ) ^ 2 / B ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hB0.le hBLeV 2
      have hOneLeRatio : 1 ≤ (z.2 : ℝ) / B := by rw [one_le_div hB0]; exact hBLeV
      have t1 : derivConst ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * budget z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| ≤
          derivConst ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hBudgetRootLe hA) hValLeN (abs_nonneg _) (mul_nonneg hA hRNonneg)).trans
          (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA hRNonneg) (by linarith)) hSqRatioOne)
      have t2 : |PrimeFieldClosure| * (z.2 : ℝ) ^ k ≤ |PrimeFieldClosure| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) :=
        le_mul_of_one_le_right (by positivity) hOneLeRatio
      linarith
    calc (T.card : ℝ) ≤ max irrConst 0 * (1 + B * ((K2 * R * N / B ^ 2 + offsetConst2 / B) +
          (K2 * R * N / B ^ 2 + offsetConst2 / B) ^ (1 / e : ℝ))) := h
      _ ≤ max irrConst 0 * (cubeConst * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCubeBound21 B N R e hB hN hlg.le hB3Le hRNonneg hRPowFour he1 heLeTwo) (le_max_right _ _)
      _ ≤ max irrConst 0 * (max stripConst2 cubeConst * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hNThreeQuartersNonneg)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max irrConst 0 * max stripConst2 cubeConst) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hNThreeQuartersNonneg

end ShiftedRayBounds

open ShiftedRayBounds in
theorem assemble_irrational_line_count : OddCaseAssembly := by
  intro hChain hDyadicSum hPowLe hIrrApprox f k a hTop ha hirr hRel hk hMult
  have hTopOrder : SupportDegreeBound (2 * k + 1) f := fun m hm => by
    have h := hTop.1 m hm
    simp only [wt, mul_one] at h
    exact_mod_cast h
  have hEq : edgePolynomial f 1 (2 * k + 1) = homogeneousSlice (2 * k + 1) f := by
    unfold edgePolynomial homogeneousSlice
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    simp only [wt, mul_one]
    norm_cast
  have hm' : ((homogeneousSlice (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k := by
    rw [← hEq]; exact hMult
  obtain ⟨b, PrimeFieldClosure, hDerivBound15⟩ := exists_shifted_ray_derivative_bound f k a hk hTopOrder hm'
  obtain ⟨sectorWidth, c0, e0, hWidthPos5, -, hc0, he0, hT⟩ := hPowLe f 1 (2 * k + 1) a hTop one_pos ha
  have hDerivLower : ∀ u v : ℝ, |u - a * v| ≤ sectorWidth * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)| := by
    intro u v h1 h2
    have h := (hT u v (by simpa using h1) h2).1
    rw [hMult] at h
    have hx : ((2 * (k : ℚ) + 1 : ℚ) : ℝ) - (k : ℝ) * ((1 : ℚ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rwa [hx, Real.rpow_natCast] at h
  obtain ⟨H, derivConst, hH, hDerivConstGe, hch⟩ := hChain f (1 / (4 * k)) (by positivity)
  obtain ⟨e, he, he1, heLeTwo⟩ : ∃ e : ℕ, (minpoly ℚ a).natDegree = e + 1 ∧ 1 ≤ e ∧ e ≤ 2 := by
    rcases hRel with h | h
    · exact ⟨1, by rw [h], le_rfl, by norm_num⟩
    · exact ⟨2, by rw [h], by norm_num, le_rfl⟩
  obtain ⟨irrConst, hStrip5⟩ := hIrrApprox a e hirr he
  have hA1 : 0 < 2 + a + sectorWidth := by positivity
  obtain ⟨stripConst2, hCs⟩ := strip_bound_of_cube_le (sectorWidth / 2) (by positivity)
  obtain ⟨cubeConst, hCubeBound21⟩ := strip_bound_of_le_cube ((derivConst ^ k * 2 ^ k) ^ 4 * (2 + a + sectorWidth) / e0 ^ 4) (2 * (2 + a + sectorWidth))
    (derivConst ^ (k - 1) * 2 ^ (k - 1) / e0) (|PrimeFieldClosure| / e0) (by positivity) (by positivity) (by positivity)
  have hPointProps4 := height_and_affine_offset_bounds f H k hk a b PrimeFieldClosure sectorWidth c0 e0 derivConst ha hWidthPos5 hc0 he0 hDerivConstGe hDerivBound15 hDerivLower hch
  have hcb : 0 ≤ 2 * |b| / sectorWidth := by positivity
  refine ⟨sectorWidth / 2, c0 + 2 * |b| / sectorWidth, by positivity, by linarith, ?_⟩
  refine hDyadicSum f H _ (1 / 4) (max (max 1 ((derivConst ^ k * 2 ^ k) ^ 4 * (2 + a + sectorWidth) / e0 ^ 4))
    (max irrConst 0 * max stripConst2 cubeConst)) 2 hH (by norm_num) ?_ ?_
    (dyadic_strip_count_three_quarters f H k _ a b PrimeFieldClosure sectorWidth e0 derivConst irrConst stripConst2 cubeConst _ _ _ _ e hWidthPos5 he0 hDerivConstGe (by positivity) hA1 he1 heLeTwo
      hk rfl rfl hPointProps4 hStrip5 hCs hCubeBound21)
  · intro z hz
    simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_one, Real.rpow_one] at hz
    have : (1 : ℝ) ≤ z.2 := by linarith [hz.2]
    exact_mod_cast this
  · intro z hz hHNeZero17
    obtain ⟨-, -, -, hV3, -⟩ := hPointProps4 z hz hHNeZero17
    rw [Real.rpow_two]
    exact (quadratic_bound_of_cube_le_fourth (abs_nonneg _) hV3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end ArithmeticCore.Deduction2.BinaryValues2
