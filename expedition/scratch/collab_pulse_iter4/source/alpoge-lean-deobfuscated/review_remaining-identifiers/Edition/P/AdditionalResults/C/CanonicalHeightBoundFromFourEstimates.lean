/- Reading edition
Combines numerical growth bounds, two height estimates, and a sum of products estimate for
injective placements to derive the stated canonical height bound.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.N.NonarchimedeanRowSpanEstimates
set_option autoImplicit false

open CanonicalHeights2 CanonicalHeights2.P.NonarchimedeanRowSpans Matrix in
theorem CanonicalHeights2.P.height_bound_of_growth_and_placement (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (size2 : CanonicalHeights2.LocalToGlobalHeightBound) (sum_product_of_injective_placement : CanonicalHeights2.CoordinateDenominatorBound) : CanonicalHeights2.SpanCongruenceBound := by
  classical
  intro α ι _ k R H Y fd hFinDim H0 hY
  obtain ⟨M, d0, m1, hMSpec⟩ := exists_invertible_row_span_extension Y
  have hHeightSub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), (∀ j, y j = 0 ∨ ∃ i, y j = x i) → ht y ≤ ht x := fun x y h =>
    (hk _ _ x y).2.2.2.2.2.1 fun j => (h j).imp_right fun ⟨i, e⟩ => ⟨i, 1, IsOfFinOrder.one, e.trans (one_mul _).symm⟩
  have hHeightZeroOne : ∀ {κ : Type} [Fintype κ] (y : κ → Q), (∀ j, y j = 0 ∨ y j = 1) → ht y ≤ 0 := fun y h => by
    have e := (hk _ _ y y).2.2.2.2.1 0
    rw [Nat.cast_zero, zero_mul] at e
    exact (hHeightSub (tensorPower 0 y) y fun j => (h j).imp_right fun q => ⟨Fin.elim0, q.trans (Fin.prod_univ_zero _).symm⟩).trans e.le
  have row : ∀ s, Support2 k (M s) ∧ ht (one2 (M s)) ≤ H := fun s => by
    obtain ⟨a, e⟩ | ⟨l, e⟩ := m1 s <;> rw [e]
    · exact hY a
    · have : ∀ i, (Pi.single l 1 : ι → Q) i = 0 ∨ (Pi.single l 1 : ι → Q) i = 1 := fun i => by rw [Pi.single_apply]; split <;> simp
      refine ⟨fun i => (this i).elim (fun q => by rw [q]; exact zero_mem k) fun q => by rw [q]; exact one_mem k, (hHeightZeroOne _ ?_).trans H0⟩
      rintro (_ | i)
      exacts [.inr rfl, this i]
  have hHeightRows : ∀ S : Finset ι, ht (one2 fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) ≤ S.card * H := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine (hHeightZeroOne _ ?_).trans (by simp)
      rintro (_ | p)
      exacts [.inr rfl, .inl (by simp [one2])]
    | insert s S n ih =>
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]
      refine (hHeightSub (one2 (Sum.elim (fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) (M s))) _ ?_).trans (((hk _ _ _ _).2.2.2.2.2.2.1).trans (add_le_add ih (row s).2))
      rintro (_ | p)
      · exact .inr ⟨none, rfl⟩
      · by_cases e : p.1 = s
        · exact .inr ⟨some (.inr p.2), by simp [one2, e]⟩
        · exact .inr ⟨some (.inl p), by simp [one2, e]⟩
  have h1 : ht (one2 fun p : ι × ι => M p.1 p.2) ≤ Fintype.card ι * H := by simpa using hHeightRows Finset.univ
  have h2 := size2 _ _ _ (one2 fun _ : Unit => M.det⁻¹) (one2 fun p : ι × ι => M p.1 p.2) (fun _ : Unit => 1) M.det 1 (Fintype.card ι) (Fintype.card ι).factorial d0
    (fun e => one_ne_zero (congrFun e none)) (fun e => one_ne_zero (congrFun e ())) (Nat.factorial_pos _) fun v => by
      have le : ∀ o, v (one2 (fun p : ι × ι => M p.1 p.2) o) ≤ localSupNorm v (one2 fun p : ι × ι => M p.1 p.2) := fun o =>
        le_ciSup (f := fun o => v (one2 (fun p : ι × ι => M p.1 p.2) o)) (Finite.bddAbove_range _) o
      have l1 : 1 ≤ localSupNorm v (one2 fun p : ι × ι => M p.1 p.2) := (map_one v).ge.trans (le none)
      have hEntryLe : ∀ i j, v (M i j) ≤ localSupNorm v (one2 fun p : ι × ι => M p.1 p.2) := fun i j => le (some (i, j))
      have e : localSupNorm v (fun _ : Unit => (1 : Q)) = 1 := by simp [localSupNorm]
      generalize localSupNorm v (one2 fun p : ι × ι => M p.1 p.2) = m at l1 hEntryLe
      have hOneLeWt : 1 ≤ wt v (Fintype.card ι).factorial := by
        unfold wt
        split
        exacts [le_rfl, Nat.one_le_cast.2 (Nat.factorial_pos _)]
      have hDetLe : v M.det ≤ wt v (Fintype.card ι).factorial * m ^ Fintype.card ι := by
        unfold wt
        split
        · rw [one_mul]; exact abs_det_le_pow_of_entry_bound ‹_› M (zero_le_one.trans l1) hEntryLe
        · exact (det_le hEntryLe).trans (nsmul_eq_mul _ _).le
      rw [pow_one, e, mul_one, ← le_div_iff₀' (v.pos d0)]
      refine ciSup_le ?_
      rintro (_ | _) <;> rw [le_div_iff₀' (v.pos d0), ← v.map_mul]
      · exact (congrArg v (mul_one _)).le.trans hDetLe
      · exact ((congrArg v (mul_inv_cancel₀ d0)).trans (map_one v)).le.trans (one_le_mul_of_one_le_of_one_le hOneLeWt (one_le_pow₀ l1))
  have h3 := hHeightZeroOne (fun _ : Unit => (1 : Q)) fun _ => .inr rfl
  have h4 := (hk _ _ (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹).2.2.2.2.2.2.1
  have h5 := Real.log_le_self (Nat.cast_nonneg (Fintype.card ι).factorial)
  have hFactorialLe := (add_sq_add_factorial_le_factorial_add_two hFinDim).trans ((Nat.factorial_le (Nat.le_self_pow (by positivity) _)).trans (slot_degree_growth_bounds.2.2.1 0 R (R + 2) (le_trans (by omega) (slot_degree_growth_bounds.2.1 0 R))))
  rw [zero_add] at hFactorialLe
  generalize slotDegree 1 R = W at hFactorialLe ⊢
  obtain ⟨N, n0, n1, hNSpec⟩ := sum_product_of_injective_placement _ k (Sum.elim (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹) fd (by
    rintro (p | _)
    exacts [(row _).1 _, inv_mem (det_mem_of_entries_mem2 k M fun i j => (row i).1 j)])
  refine ⟨N, n0, n1.trans ?_, fun v hValBound e i j h y m hEntryBound => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
    have h7 : (Fintype.card ι : ℝ) + Fintype.card ι * Fintype.card ι + (Fintype.card ι).factorial ≤ W := by exact_mod_cast hFactorialLe
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ (Fintype.card ι).factorial := Nat.cast_nonneg _
    rw [Nat.cast_one, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_right h7 H0, mul_nonneg c1 H0, mul_nonneg c0 c0]
  · obtain ⟨c, rfl, hc⟩ := hMSpec y m
    have t := hNSpec v hValBound e
    refine valuation_vec_mul_sub_lt_sup hValBound M d0 (fun i j => t (.inl (i, j))) (t (.inr ())) c i j (fun s n => ?_) hEntryBound
    obtain ⟨a, q⟩ := hc s n
    rw [q]
    exact h a fun l => q ▸ t (.inl (s, l))
