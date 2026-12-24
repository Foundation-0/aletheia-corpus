/- Reading edition
Combines local valuation estimates, height bounds for cross ratios, and exceptional fibre
counts to derive an integral point estimate from a line counting hypothesis.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.Arithmetic.H.HeightBoundForWeightedZeroOrders
public import P.Arithmetic.H.HeightBoundForWeightedPoleOrders
public import P.Arithmetic.F.FinitePlaceLogarithmsAndPoleOrders
public import P.Arithmetic.P.ProjectiveVanishingOrderOfInverses
public import P.Arithmetic.F.FiniteSupportOfProjectiveVanishingOrders

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open NumberField Height Real Module Polynomial IsDedekindDomain ArithmeticCore.V.Vojta ArithmeticCore.ReciprocalDifferenceHeights ArithmeticCore.ProjectiveVanishingOrders
  ArithmeticResults.Curves2

namespace CrossRatioPointBounds

section Valuation8
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuation_le_one_of_vanishingOrder_eq_zero {c : F} (h : projectiveVanishingOrder v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [projectiveVanishingOrder] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem valuation_eq_one_of_order_zero {c : F} (hc : c ≠ 0) (h : projectiveVanishingOrder v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [projectiveVanishingOrder] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem order_zero_of_valuation_eq_one {c : F} (h : v.valuation F c = 1) : projectiveVanishingOrder v c = 0 := by
  simp [projectiveVanishingOrder, h]

theorem order_pos_of_valuation_lt_one2 {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < projectiveVanishingOrder v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [projectiveVanishingOrder]; omega

theorem valuation_intCast_le_one (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem valuation_eval_le_one2 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem valuation_eval_sub_eval_le {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem valuation_sub_eq_one_of_eq {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (valuation_eval_sub_eval_le v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (valuation_intCast_le_one v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem cross_ratio_quotient_order_pos {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (hValBeta2 : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (hsNeBeta : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (hOrderNe3 : projectiveVanishingOrder v ((s - α) / (s - β)) ≠ 0 ∨ projectiveVanishingOrder v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < projectiveVanishingOrder v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have hSubBetaNe : s - β ≠ 0 := sub_ne_zero.2 hsNeBeta
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have hDiffNe : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := valuation_eval_le_one2 v hr hs
    have hValBeta : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have hValAlpha : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have hValProd := valuation_sub_eq_one_of_eq v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' hValBeta hrs) hpα (by rw [← heq]; ring)
    have hb1 := valuation_sub_eq_one_of_eq v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' hValAlpha hrs) hValBeta2 (by rw [← heq]; ring)
    exfalso
    rcases hOrderNe3 with h | h
    · exact h (order_zero_of_valuation_eq_one v (by rw [map_div₀, hValProd, hb1, div_one]))
    · exact h (order_zero_of_valuation_eq_one v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine order_pos_of_valuation_lt_one2 v (div_ne_zero hDiffNe hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end Valuation8

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

theorem logHeight_intCast_le_of_abs_le_exp {m : ℤ} {J : ℝ} (hIndexJ : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact hIndexJ
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem logHeight_eval_le2 {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem absorb_cross_ratio_height_terms {N J d Q a u : ℝ} (hN : 0 ≤ N) (hIndexJ : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (hDegLog2 : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with hMDef
  have hM : 1 ≤ M := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have hM2LeM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM3LeM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hMJLe : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 hJNonneg
  have hM2JLe : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right hM2LeM3 hJNonneg
  have hM3JLe : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right hM3LeM4 hJNonneg
  have hJLeMJ : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have hNSqLe : N * N ≤ M ^ 2 * J := by nlinarith
  have hNNJLe : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have hQLe : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem logHeight_cross_ratio_le {n d : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : FractionBounds (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨hPairForm, hDegree47, -, hABRel, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogBound28 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have hLogNonneg : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd hLogBound28 hLogNonneg hN
  have hDegLog2 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => logHeight_eval_le2 (hDegree47 i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := logHeight_eval_le2 hABRel hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine logHeight_eval_le2 (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact absorb_cross_ratio_height_terms hN hIndexJ hl hDegLog2 le_rfl hA hu
end EffectiveMixedShimuraModelForm

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem zero_one_points_zero : ArithmeticCore.ReciprocalDifferenceHeights.prependZero (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem zero_one_points_one : ArithmeticCore.ReciprocalDifferenceHeights.prependZero (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem zero_one_points_admissible : IsNormalizedRootConfiguration (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [ArithmeticCore.ReciprocalDifferenceHeights.prependZero]

omit [NumberField F] in
theorem zero_one_product_eq (x : F) : rootDifferenceProduct4 (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [rootDifferenceProduct4, Fin.prod_univ_two, zero_one_points_zero, zero_one_points_one]

theorem zero_one_support_eq (x : F) :
    pointDifferencePlaces (fun _ : Fin 1 => (1 : F)) x = {v | projectiveVanishingOrder v x ≠ 0 ∨ projectiveVanishingOrder v (x - 1) ≠ 0} := by
  ext v
  simp [pointDifferencePlaces, Fin.exists_fin_two, zero_one_points_zero, zero_one_points_one]

theorem zero_one_height_eq {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    reciprocalDifferenceHeight (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, reciprocalDifferenceHeight]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - ArithmeticCore.ReciprocalDifferenceHeights.prependZero (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [zero_one_points_zero, zero_one_points_one] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem support_weight_le_logHeight {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < projectiveVanishingOrder v y) : placeLogNormSum S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v y ≠ 0}.Finite := finite_vanishing_order_support F y hy
  have hSFinite : S.Finite := hfin.subset fun v hWitness => (hS v hWitness).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ logNorm2 v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (projectiveVanishingOrder v y : ℝ) * logNorm2 v) ⊆
      hfin.toFinset := by
    intro v hWitness
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply hWitness
    simp [h]
  have hDataZ := zero_order_sum_le_height_of_pole_bound (pole_order_sum_le_height poslog_eq_pole_order_mul_log_norm) projective_vanishing_order_inv F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hDataZ
  rw [placeLogNormSum, finsum_mem_eq_finite_toFinset_sum _ hSFinite]
  refine le_trans ?_ hDataZ
  calc ∑ v ∈ hSFinite.toFinset, logNorm2 v ≤ ∑ v ∈ hSFinite.toFinset, max 0 (projectiveVanishingOrder v y : ℝ) * logNorm2 v :=
        Finset.sum_le_sum fun v hWitness => by
          have h1 : (1 : ℝ) ≤ projectiveVanishingOrder v y := by exact_mod_cast hS v (by simpa using hWitness)
          nlinarith [le_max_right (0 : ℝ) (projectiveVanishingOrder v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (projectiveVanishingOrder v y : ℝ) * logNorm2 v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hWitness ⊢
            exact (hS v hWitness).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def crossRatioDataList (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem crossRatioDataList_length (p r : F[X]) (α β : F) (n : ℕ) : (crossRatioDataList p r α β n).length = 2 * n + 7 := by
  simp [crossRatioDataList]
  ring

def paddedCrossRatioData (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (crossRatioDataList p r α β n).getD j 0

theorem exists_padded_entry_of_mem {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ crossRatioDataList p r α β n) : ∃ j, paddedCrossRatioData p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [crossRatioDataList_length] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem padded_entry_mem_or_zero {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    paddedCrossRatioData p r α β n m j ∈ crossRatioDataList p r α β n ∨ paddedCrossRatioData p r α β n m j = 0 := by
  simp only [paddedCrossRatioData]
  by_cases h : (j : ℕ) < (crossRatioDataList p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem left_coeff_mem_dataList {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ crossRatioDataList p r α β n := by
  simp only [crossRatioDataList, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem right_coeff_mem_dataList {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ crossRatioDataList p r α β n := by
  simp only [crossRatioDataList, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem cross_ratio_injective {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem growth_poly_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.add_le_iterate 2 n
  have hThousandLe : 1000 ≤ G^[2] n := h.thousand_le_iterate n
  have hPow4Le : (n + 1) ^ 4 ≤ G^[3] n := h.twice_pow_le (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have hScaledPowLe : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.val_prod_le_add (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) hPow4Le
  have hScaledMulLe : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.val_prod_le_add hScaledPowLe (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have hGScaledLe : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.growth_le_step hScaledMulLe
  have hCubeLe : n ^ 3 ≤ G^[3] n := h.twice_pow_le (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have hSixteenCubeLe : 16 * n ^ 3 ≤ G^[4] n := h.val_prod_le_add (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) hCubeLe
  have hProdIterLe : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.val_prod_le_add (h.up hSixteenCubeLe (by norm_num : 4 ≤ 6)) hGScaledLe
  have hnSqLe : n * n ≤ G^[3] n := h.val_prod_le_add (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.val_add_le (h.up hnSqLe (by norm_num : 3 ≤ 7)) hProdIterLe) (by norm_num)

theorem logHeight_dataList_entry_le {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ crossRatioDataList p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hLogBound28 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have hLogNonneg : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd hLogBound28 hLogNonneg hN
  have hDegLog2 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have hHeightEval : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((logHeight_eval_le2 hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [crossRatioDataList, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ hHeightEval α hα
  · exact h ▸ hHeightEval β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem card_exceptional_fibres_le_sq {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (hPMonic3 : P.Monic)
    (hIndexWeightEq : DegreeLe2 P n) (hDataZ : PlanePointsInBox P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with hqDef2
    have hq : q.Monic := hPMonic3.map _
    have hqNe : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hqNe, IsRoot.def, hqDef2, map_evalRingHom_eval, ← hz.2]
      exact (hDataZ z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [hqDef2, hPMonic3.natDegree_map]; exact hIndexWeightEq.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end CrossRatioPointBounds

open CrossRatioPointBounds in
theorem integral_point_bound_of_line (common : CommonZeroBound) (G G' : ℕ → ℕ) (hG : ArithmeticCore.V.Vojta.Lift G G')
    (line : PrimeSupportCountingBound G) : PlaneDataCountingBound G' TwoPoleData := by
  classical
  intro n J P T F _ _ hIndexJ hPMonic3 hirr hIndexWeightEq hDataZ hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, hDegree47, hαβ, hpα, hValBeta2, hpd, hrd, hSα, hSBeta, hCoeffPair, hE, hT⟩ := hD
  have hJNonneg : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hJLe : J ≤ J' := by nlinarith
  have hnPrimeLower : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set goodPoints := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => evalFraction A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have hGoodEval : ∀ z ∈ goodPoints, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ goodPoints, s z ≠ α := fun z hz h => hpα (by
    have := (hGoodEval z hz).2
    rw [h] at this
    simpa using this.symm)
  have hsNeBeta : ∀ z ∈ goodPoints, s z ≠ β := fun z hz h => hValBeta2 (by
    have := (hGoodEval z hz).2
    rw [h] at this
    simpa using this.symm)
  have hFiberCard : ∀ x ∈ goodPoints.image u, (goodPoints.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have hHNe : H ≠ 0 := sub_ne_zero.2 (hDegree47 c)
    have hPDegPos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have hHDegLt : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 hPDegPos)
    have hCoeffDeg : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H hPMonic3 hirr hIndexWeightEq hHNe hHDegLt hCoeffDeg
    have hsub : (↑(goodPoints.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨hzFilt, hzu⟩ := hz
      refine ⟨(hDataZ z (Finset.mem_filter.1 hzFilt).1).2, ?_⟩
      have hsEq : s z = c := cross_ratio_injective hαβ (hsNeBeta z hzFilt) (hsNeBeta z₀ hz₀) hzu
      have hB0 := (hGoodEval z hzFilt).1
      have hWitness : evalFraction A B z = c := hsEq
      unfold evalFraction at hWitness
      rw [div_eq_iff hB0] at hWitness
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, hWitness]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := goodPoints.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := paddedCrossRatioData p r α β n n'
  have hCoeffEstimate := logHeight_dataList_entry_le hIndexJ hF.1 hpd (fun i => (hCoeffPair i).1) (fun i => (hCoeffPair i).2) hSα hSBeta
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (paddedCrossRatioData p r α β n n' j) ≤ J'
    rcases padded_entry_mem_or_zero (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact hCoeffEstimate _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, rootDifferenceProduct4 ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      placeLogNormSum (pointDifferencePlaces ρ x \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀ ∪ coordinatePrimeSupport w)) ≤ reciprocalDifferenceHeight ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have hSubBetaNe : s z - β ≠ 0 := sub_ne_zero.2 (hsNeBeta z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa hSubBetaNe
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq hSubBetaNe).1 h
      linear_combination -this)
    refine ⟨by rw [zero_one_product_eq]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (hDataZ z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) hJNonneg
      exact logHeight_cross_ratio_le hIndexJ hF.1 hIndexWeightEq.1 hAB hSα hSBeta ((logHeight_intCast_le_of_abs_le_exp hJNonneg (hzb 0)).trans hd)
        ((logHeight_intCast_le_of_abs_le_exp hJNonneg (hzb 1)).trans hd)
    · rw [zero_one_height_eq hu0 hu1]
      refine (support_weight_le_logHeight (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v hWitness => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, hvVal⟩ := hWitness
      rw [zero_one_support_eq] at hvm
      have hvw : v ∉ coordinatePrimeSupport w := fun h => hvVal (Or.inr h)
      have hValZero : ∀ c ∈ crossRatioDataList p r α β n, projectiveVanishingOrder v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := exists_padded_entry_of_mem hnPrimeLower hc
        by_contra h
        exact hvw ⟨j, by show projectiveVanishingOrder v (paddedCrossRatioData p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuation_le_one_of_vanishingOrder_eq_zero v (hValZero _ (left_coeff_mem_dataList hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact valuation_le_one_of_vanishingOrder_eq_zero v (hValZero _ (right_coeff_mem_dataList hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact cross_ratio_quotient_order_pos v (z 0) hp hr (valuation_le_one_of_vanishingOrder_eq_zero v (hValZero α (by simp [crossRatioDataList])))
        (valuation_le_one_of_vanishingOrder_eq_zero v (hValZero β (by simp [crossRatioDataList])))
        (valuation_eq_one_of_order_zero v (sub_ne_zero.2 hαβ) (hValZero _ (by simp [crossRatioDataList])))
        (valuation_eq_one_of_order_zero v hpα (hValZero _ (by simp [crossRatioDataList])))
        (valuation_eq_one_of_order_zero v hValBeta2 (hValZero _ (by simp [crossRatioDataList]))) (hsα z hz) (hsNeBeta z hz) (hGoodEval z hz).2 hvm
  have hLine := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans hJLe⟩ (hIndexJ.trans hJLe)
    zero_one_points_admissible (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := card_exceptional_fibres_le_sq E hPMonic3 hIndexWeightEq hDataZ hE
  have h2 : goodPoints.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ hFiberCard
  have hsplit : (T.filter fun z => z 0 ∈ E).card + goodPoints.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have hExpLe : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have hnPrimeCast : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [hnPrimeCast, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hExpGe : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hIterBound := growth_poly_le_lift hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have hCastLe : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast hIterBound
  push_cast at hCastLe
  have hCoeffNonneg : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact hLine.trans (mul_le_mul_of_nonneg_left hExpLe (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right hCastLe (exp_pos _).le

end ArithmeticResults.IntegralPointCounting
