/- Reading edition
Derives height bounds for rectangle matrices, scaled columns, and matrix factors, then
combines them to control the coordinates of paired torsion evaluations.
-/

import P.Arithmetic.R.RelativeHeightInequalityAndDescent
import P.Arithmetic.N.NonsingularColumnsAndUnindexedBetaSums

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.UniformExplicitBoundsForm.LocalModelEstimates RectanglePlaceMatrixConditions
open StatementData (ht)
open Fintype (card)

namespace TorsionCoordinateHeightBound
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero : ht (0 : F) = 0 := by simp [ht]

theorem ht_one : ht (1 : F) = 0 := by simp [ht]

theorem ht_inv (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem ht_neg (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← ht_inv y]
  exact ht_mul_le x y⁻¹

theorem ht_add_le (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem ht_sum_le6 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ht_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := ht_add_le (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem ht_zpow_le (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [ht_pow]
  · simp [ht_inv, ht_pow]

theorem ht_nat_cast_le14 (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [ht_zero]
  | succ n ih =>
    push_cast
    have := ht_add_le (n : F) 1
    rw [ht_one] at this
    linarith

theorem ht_int_cast_le_nat_abs (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using ht_nat_cast_le14 (F := F) m
  · simpa [ht_neg] using ht_nat_cast_le14 (F := F) m

theorem ht_nat_cast_le_log6 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using int_cast_place_le_one w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have hWitness (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, hWitness, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem pos_log_max_one {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem ht_le_of_place_bounds {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (pos_log_max_one (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← ht_inv u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem ten_iterates_growth_bounds (hF : GrowthIterationProperties) (g : ℕ) :
    1000 ≤ (baseGrowth 0)^[10] g ∧ g ≤ (baseGrowth 0)^[10] g ∧ importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ (baseGrowth 0)^[10] g ∧
      ((baseGrowth 0)^[10] g) ^ 16 ≤ importedProjectiveLevelBound 0 2 g := by
  obtain ⟨hGrowth, -, hDistEq⟩ := hF 0
  obtain ⟨hmono, heightBoundPow, hmul, -⟩ := hDistEq (baseGrowth 0) hGrowth
  have hQ : ∀ i j, i ≤ j → (baseGrowth 0)^[i] g ≤ (baseGrowth 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (baseGrowth 0)^[i] g → x ^ 2 ≤ (baseGrowth 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have hLarge12 : 1000 ≤ (baseGrowth 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have hCubeLe : (g + 1) ^ 3 ≤ (baseGrowth 0)^[1] g := by
    refine heightBoundPow 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ (baseGrowth 0)^[10] g := by
    calc importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) = (baseGrowth 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (baseGrowth 0)^[9] ((baseGrowth 0)^[1] g) := hmono _ _ _ _ le_rfl hCubeLe
      _ = (baseGrowth 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨hLarge12.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have hSq := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((baseGrowth 0)^[10] g) ^ 16 = (((((baseGrowth 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact hSq.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem ceil_div_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem matrix_factor_entry_heights_le (hQ : QuotientHeightBound (importedProjectiveLevelBound 0 1)) (hFactor38 : TriangularFactorization) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((reductionPair M τ).1 l i) ≤ importedProjectiveLevelBound 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((reductionPair M τ).2 i k) ≤ importedProjectiveLevelBound 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ importedProjectiveLevelBound 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, QuotOfSize2 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ importedProjectiveLevelBound 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have hNonneg : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have hHtBound : ∀ x : F, ht x ≤ B → ht x ≤ importedProjectiveLevelBound 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG hNonneg))
  unfold reductionPair
  split_ifs with h
  · obtain ⟨Y, B', hYSpec⟩ := hFactor38 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      PivotedFactorizationConditions M τ p.1 p.2) ⟨(Y, B'), hYSpec⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => hHtBound _ (hM l i), fun i k => hHtBound _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [ht_one, ht_zero, hB]

theorem rectangle_matrix_entry_ht_le {ι : Type} [Fintype ι] [DecidableEq ι] {κ : RectangleRepresentation ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (hShape4 : κ.IsAdmissible12 W) (a b : ι) : ht (rectanglePlaceMatrix κ u a b) ≤ ht u + 2 * W := by
  have hu0 := ht_nonneg u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (ht_int_cast_le_nat_abs _).trans (by exact_mod_cast hShape4.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hHtZeroOne : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [ht_zero, ht_one] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := update_col_mul_column_inverse (Int.cast_ne_zero.2 (hShape4.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, columnUpdateInverse,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [ht_div_le u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [ht_div_le (-(κ.e a : F)) (κ.e κ.i₀ : F), ht_neg (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact hHtZeroOne _ (by split_ifs <;> simp)
  · simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.one_apply]
    exact hHtZeroOne _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem log_scale_bounds (d : HeightSetup F s r) (hIndexJ : 0 ≤ d.J) (hOneLe55 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.logScale5 ∧ d.logScale5 ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg hIndexJ (by linarith)
  have hDivLe : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self hIndexJ hOneLe55
  have hpos : 0 < d.scale_transfer_props := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.scale_transfer_props : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold HeightSetup.scale_transfer_props
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold HeightSetup.logScale5
  calc Real.log d.scale_transfer_props ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem scale_power_ht_le (d : HeightSetup F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (hLambdaNonneg : 0 ≤ Λ) (hS : 0 ≤ d.logScale5) :
    ht (d.inverseScale2 b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logScale5 := by
  have hLogNonneg64 : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [HeightSetup.inverseScale2, Bool.false_eq_true, ↓reduceIte, one_pow, ht_one]
    linarith
  · simp only [HeightSetup.inverseScale2, ↓reduceIte]
    rw [ht_pow, ht_inv]
    have hHtLogScale : ht (d.scale_transfer_props : F) ≤ d.logScale5 := ht_nat_cast_le_log6 (F := F) d.scale_transfer_props
    have hSizeLog : (d.size j k : ℝ) * d.logScale5 ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logScale5 := by
      unfold HeightSetup.size
      split_ifs with h
      · refine (ceil_div_mul_le_add (add_nonneg (le_max_right _ _) hLogNonneg64) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) hLambdaNonneg
        linarith
      · exact (ceil_div_mul_le_add hLogNonneg64 hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.scale_transfer_props : F) ≤ d.size j k * d.logScale5 :=
          mul_le_mul_of_nonneg_left hHtLogScale (Nat.cast_nonneg _)
      _ ≤ _ := hSizeLog

theorem column_choice_entry_ht_le (d : HeightSetup F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.eventual_base_mem π j l k) ≤ B := by
  unfold HeightSetup.eventual_base_mem
  split_ifs
  · exact hν _ _
  · rwa [ht_one]
  · rwa [ht_zero]

theorem scaled_chart_matrix_entry_ht_le (d : HeightSetup F s r) (ch : StageChoices s r φ)
    (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (j : ℕ) {ExpansionTermIndex extraIndex errTerm8 : ℝ} (hExtraNonneg2 : 0 ≤ extraIndex)
    (hs : ∀ a b, ht (rectanglePlaceMatrix κ (d.u κ.real) a b) ≤ ExpansionTermIndex) (hν : ∀ l a, ht (d.ν l a) ≤ extraIndex)
    (hWitness : ∀ k, ht (d.inverseScale2 κ.real ^ d.size j k) ≤ errTerm8) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.scaledStageMatrix ch κ j l k) ≤ (s + r) * (ExpansionTermIndex + extraIndex + Real.log 2) + errTerm8 := by
  unfold HeightSetup.scaledStageMatrix
  rw [Matrix.mul_diagonal]
  refine (ht_mul_le _ _).trans (add_le_add ?_ (hWitness k))
  rw [Matrix.mul_apply]
  refine (ht_sum_le6 _ _).trans ?_
  have h : ∑ m, ht (rectanglePlaceMatrix κ (d.u κ.real) l m * d.eventual_base_mem (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (ExpansionTermIndex + extraIndex) := Finset.sum_le_sum fun m _ =>
    (ht_mul_le _ _).trans (add_le_add (hs l m) (column_choice_entry_ht_le d _ j hExtraNonneg2 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem nu_entry_ht_le {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {integerShift : InfinitePlace F → RectangleRepresentation ι} {κ₁ : FinitePlace F → RectangleRepresentation ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : RectangleScalingConditions K D W x J u integerShift κ₁ S)
    (hMin : AdaptedTangentBasisConditions x V (fun w => rectanglePlaceMatrix (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine ht_le_of_place_bounds hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨hShape4, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((rectanglePlaceMatrix (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := update_col_mul_column_inverse
      (Int.cast_ne_zero.2 (hShape4.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : rectanglePlaceMatrix (κ₁ w) (u false) = columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact update_col_one_mul_vec_apply _ _ (fun i =>
          (columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact int_cast_place_le_one w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : rectanglePlaceMatrix (κ₁ w) (u false) = 1 := by simp [rectanglePlaceMatrix, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem thousand_mul_pow_le_succ_pow {N J : ℝ} (hN : 1000 ≤ N) (hIndexJ : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) hIndexJ
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end TorsionCoordinateHeightBound
open TorsionCoordinateHeightBound

theorem torsion_coordinate_height_bound : TorsionCoordinateHeightBound := by
  intro hF hQ hFactor38 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, hDT, -, hKW, -, -, hNatDeg, -, -, hIndexJ, hsum, -, hCastVEq, hPBound, hMin, hL, -⟩ := hP
  obtain ⟨hLarge12, hgEq, hHN, hSizeSpec⟩ := ten_iterates_growth_bounds hF g
  generalize (baseGrowth 0)^[10] g = sizeCeiling at hLarge12 hgEq hHN hSizeSpec
  obtain ⟨N, hNEq⟩ : ∃ N : ℝ, N = sizeCeiling := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [hNEq]; exact_mod_cast hLarge12
  have hNNonneg : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (importedProjectiveLevelBound 0 2 g : ℝ) := by rw [hNEq]; exact_mod_cast hSizeSpec
  have hKLeG : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans hNatDeg)
  have hKN : (d.K : ℝ) ≤ N := by rw [hNEq]; exact_mod_cast hKLeG.trans hgEq
  have hWLeN : (d.W : ℝ) ≤ N := by rw [hNEq]; exact_mod_cast hNatDeg.trans hgEq
  have hnN : (s : ℝ) + r ≤ N := by rw [hNEq]; exact_mod_cast (hK.trans hKLeG).trans hgEq
  have hSRNonneg : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have hHLeN : (importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [hNEq]; exact_mod_cast hHN
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ fieldConstant2 F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold fieldConstant2
    positivity
  have hc1 : 1 ≤ parameterHeight c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => ht_nonneg (c i)
    unfold parameterHeight
    linarith
  have hOneLe : (1 : ℝ) ≤ importedProjectiveLevelBound 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have hHtSumLe : parameterHeight c + fieldConstant2 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) hOneLe) hIndexJ
  have hJ1 : 1 ≤ d.J := by linarith
  have hJNonneg : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ thousand_mul_pow_le_succ_pow hN hJNonneg a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) hJNonneg
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg hNNonneg a) hJNonneg
  have hJLePow : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN hJNonneg)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => ht_nonneg (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (hPBound.1 a).2
    have hMulLe := mul_le_mul_of_nonneg_right hKN hJNonneg
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, hJLePow 1]
  have hVHt : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (hCastVEq a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold parameterHeight at hHtSumLe; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [hJLePow 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg (d.x i)]
    have h1 := mul_le_mul hHLeN hB h0 hNNonneg
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (logTangentMatrix d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := ht_div_le (V b l) (d.x l)
    unfold logTangentMatrix
    linarith [hVHt b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have hLNonneg : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg hJNonneg (Nat.cast_nonneg k)) (hL a).le
  have hLBound2 : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (logTangentMatrix d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have hSumHt : ∑ l, ∑ b, ht (logTangentMatrix d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg hNNonneg (hP0 4)))
    have hPowSix : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, hJLePow 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := nu_entry_ht_le hPBound hMin hLNonneg l a
    linarith [hLBound2 a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have hOneLe55 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := log_scale_bounds d hJNonneg hOneLe55
  have hLogNonneg64 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hWitness : ∀ b, ht (d.inverseScale2 b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [HeightSetup.inverseScale2, Bool.false_eq_true, ↓reduceIte, ht_one]; exact hP0 1
    · simp only [HeightSetup.inverseScale2, ↓reduceIte, ht_inv]
      have := ht_nat_cast_le_log6 (F := F) d.scale_transfer_props
      have : Real.log d.scale_transfer_props = d.logScale5 := rfl
      linarith [hJLePow 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j levelStepCount, ht (d.inverseScale2 b ^ d.size j levelStepCount) ≤ N ^ 8 * d.J := by
    intro b j levelStepCount
    have h := scale_power_ht_le d b j levelStepCount hLBound2 (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ hSRNonneg hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (hLogNonneg64.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), hJLePow 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (rectanglePlaceMatrix (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := rectangle_matrix_entry_ht_le (hPBound.1 (ch.shape f).real).1 (hC.1 f) a b
    have hTwoW : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right hWLeN hJNonneg
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l levelStepCount, ht (d.scaledStageMatrix ch (ch.shape f) j l levelStepCount) ≤ N ^ 10 * d.J := by
    intro f j l levelStepCount
    have h := scaled_chart_matrix_entry_ht_le d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l levelStepCount
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), hJLePow 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, hLogTwoNonneg]) hNNonneg
    have hPowNine : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.stageFactorization ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i levelStepCount, ht ((d.stageFactorization ch f j).2 i levelStepCount) ≤ N ^ 14 * d.J := by
    intro f j
    have h := matrix_factor_entry_heights_le hQ hFactor38 (d.scaledStageMatrix ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (importedProjectiveLevelBound 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ hHLeN
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (baseGrowth 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN hSRNonneg hNNonneg) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg hNNonneg hNNonneg)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (importedProjectiveLevelBound 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [hJLePow 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 hNNonneg
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold HeightSetup.stageFactorization
    exact ⟨fun l i => (h.1 l i).trans hB, fun i levelStepCount => (h.2 i levelStepCount).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ importedProjectiveLevelBound 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG hJNonneg))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun levelStepCount => key 8 (by norm_num) _ (hν l levelStepCount)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (hWitness a)⟩, fun j f i => ?_⟩
  have hShape4 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := ht_mul_le (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := ht_zpow_le (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast hShape4.1 l) hWLeN
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (ht_nonneg _) hNNonneg
    have hPowThree : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, Sum.elim_inl, Sum.elim_inr]
    refine (ht_div_le _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, ht_one]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [ht_zero]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [ht_zero]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3] using hWitness (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [Wiring.variableAssignment, HeightSetup.exists_routing, HeightSetup.evaluationData3] using (hfac f _).2 q.1 q.2

end ArithmeticCore.FixedDegree2
