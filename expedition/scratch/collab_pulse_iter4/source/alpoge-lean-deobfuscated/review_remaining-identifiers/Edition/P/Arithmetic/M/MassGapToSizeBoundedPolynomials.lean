/- Reading edition
Proves the uniform weighted mass estimate, derives auxiliary polynomials for Witt matrices
and specializes to three matrices of size two to obtain nonzero size bounded polynomials.
-/

import P.Arithmetic.W.WeightedMassGapAndWittAuxiliaries
import P.CoordinateModels.S.SectorMatrixVanishingOrder

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.params5.MassGapToSizeBounds
open ArithmeticCore.E.params5
open WittAuxiliary WittAuxiliary.Count2

theorem uniform_power_four_mass_gap : UniformPowerFourMassGap := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold powerFourBound at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have hFourPowEq : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hSizeNonneg2 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with hDef9
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [hDef9, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hzPos : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hzLtOne : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hzPos.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hzLtOne two_ne_zero
  have hSqPowEqHalf : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFNeTop⟩ := mass_ne_zero_ne_top (n := n) (m := m) hp hx1
  set F := mass2 (n := n) (m := m) (z ^ 2) (linearSlotWeight p) (fun _ => True) with hFEq5
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
      (fun a => a.wt (copyWeight p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := scaled_mass_bound_of_pow_eq_half (l := l) hp hSqPowEqHalf hT i
    apply le_of_two_pow_mul_le l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, hFourPowEq]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * mass2 (m := m) (z ^ 2) (linearSlotWeight p) (fun a => a.wt (copyWeight p i) < l * T))
        = 2 ^ (l + b) * mass2 (m := m) (z ^ 2) (linearSlotWeight p) (fun a => a.wt (copyWeight p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => a.wt (copyWeight p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i)) ≤ 2 * F := by
    intro i
    have hu := two_pow_mul_mass_bound (u := h + c') hp hz h4.le i
    apply le_of_two_pow_mul_le h
    have hmono := mass_mono (m := m) (z ^ 2) (linearSlotWeight p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i))
      (B := fun a => 2 * (h + c') * T < a.wt (copyWeight p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i)))
        = 2 ^ (h + c') * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => 2 * (h + c') * T < a.wt (copyWeight p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, hFourPowEq, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have hMassTermBound : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * mass2 (m := m) (z ^ 2) (tailSlotWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := pole_mass_bound (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := mass_mono (m := m) (z ^ 2) (tailSlotWeight p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (copyTailWeight p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (copyTailWeight p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := mass2 (m := m) (z ^ 2) (tailSlotWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (copyTailWeight p i0)) with hS
    have hScaledSumLeMass : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply le_of_two_pow_mul_le (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * mass2 (m := m) (z ^ 2) (tailSlotWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (copyTailWeight p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass2 (m := m) (z ^ 2) (linearSlotWeight p)
      (fun a => a.wt (copyWeight p i) < l * T)) ≤ F := by
    apply le_of_two_pow_mul_le b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => a.wt (copyWeight p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => a.wt (copyWeight p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass2 (m := m) (z ^ 2) (linearSlotWeight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i))) ≤ F := by
    apply le_of_two_pow_mul_le c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have hMassSumBound : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass2 (m := m) (z ^ 2) (tailSlotWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0))) ≤ F := by
    apply le_of_two_pow_mul_le c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass2 (m := m) (z ^ 2)
          (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * mass2 (m := m) (z ^ 2)
          (tailSlotWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => hMassTermBound e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [tsum_half_pow_sum]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) hMassSumBound
  have hThreeMulLtFourMul : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFNeTop (by norm_num)
  by_contra hNonzero
  push Not at hNonzero
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => a.wt (copyWeight p i) < l * T)
        + ∑ i : Fin n, mass2 (m := m) (z ^ 2) (linearSlotWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (copyWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass2 (m := m) (z ^ 2) (tailSlotWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (copyTailWeight p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd hThreeMulLtFourMul (not_lt.2 this)

end ArithmeticCore.E.params5.MassGapToSizeBounds

end

end

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.params5.MassGapToSizeBounds
open ArithmeticCore.E.params5

open WittAuxiliary WittAuxiliary.AuxPolyConstruction in
theorem matrix_auxiliary_of_mass_gap : MatrixAuxiliaryOfMassGap := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_solution_of_mass_lt (A := WittMultiIndex n m) (C := Option (Fin q) × Constraint2 p n m l c T)
    (k := k) (fun a => a.wt (linearSlotWeight p)) (fun cc => level2 p n m l c T cc.2) hx0 hx1
    (by rw [tsum_constraint_weights]; simpa [mass2] using hx)
    (fun cc a' => constraintMatrix p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => constraint_weight_le_of_ne_zero _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * constraintMatrix p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨polyOfCoeffs u, polyOfCoeffs_ne_zero hu0, polyOfCoeffs_supported u, ?_, fun b i => upper_bound_of_constraints (hsome b) i,
    fun b e i0 i => chart_eval_slot_weight_ge (B' b) e i0 i (weighted_order_of_constraints (hsome b) i),
    fun b e i0 => pole_bound_of_constraints (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (polyOfCoeffs_supported u) hd
  have hWeightLe24 : ∀ i, a.wt (copyWeight p i) ≤ (l + c) * T := fun i => by
    have := upper_bound_of_constraints hnone i (copyIndex a) (by rwa [arithmeticAction_one_apply, ev_witt_variables])
    rwa [weight_copyIndex] at this
  rw [weight_copyIndex, wt_slotVectorWeight_eq_sum]
  calc ∑ i, a.wt (copyWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hWeightLe24 i
    _ = n * ((l + c) * T) := by simp

open AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem size_bounded_of_matrix_auxiliary : SizeBoundedOfMatrixAuxiliary := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (SectorVanishing.sectorMatrix (WittVector p K))
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hSizeNonneg2 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_auxiliary_space_iff.2 ⟨fun i => mem_weightAtMost_iff.2 fun a ha => ?_, ?_⟩⟩
  · have hWeightLe24 := hP.up 0 i
    rw [show SectorVanishing.sectorMatrix (WittVector p K) 0 = 1 from rfl, WittAuxiliary.arithmeticAction_one_apply, WittAuxiliary.ev_witt_variables] at hWeightLe24
    have hinj : Function.Injective fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hWeightLe24 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [SectorVanishing.indexWeight_indicator_single, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he hMem
    refine mem_local_jet_space_iff.2 fun I a ha => ?_
    have h := SectorVanishing.vanishing_order_le_exponent hP v (Nat.not_dvd_of_pos_of_lt he (hMem.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hSizeNonneg2 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [SectorVanishing.indexWeight_constantDepth, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end ArithmeticCore.E.params5.MassGapToSizeBounds

end

end
