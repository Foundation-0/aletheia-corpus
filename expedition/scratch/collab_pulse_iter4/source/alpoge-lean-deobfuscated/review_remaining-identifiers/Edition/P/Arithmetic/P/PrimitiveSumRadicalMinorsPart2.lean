/- Reading edition
Defines the augmented point with one plus the coordinate sum and explicit tangent vectors,
computes its minors, and bounds its height by place-local minor contributions minus
supporting place norms.
-/

import P.Arithmetic.M.MinorBoundQuotientStatementsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2.TowerAndLinearFormBounds
open NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Vojta (Bounded2 Exceptional2 IsTangentData tangentLogMinor)
open Fintype (card)

def pairing_radical_bound {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def omitIndex2 {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def sumCoordDerivative {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem det_omit_index_eq_one2 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (sumCoordDerivative s (omitIndex2 k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (sumCoordDerivative s (omitIndex2 none t) : F)) = 1 := by
      ext s t
      simp [sumCoordDerivative, omitIndex2, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (sumCoordDerivative s (omitIndex2 (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [sumCoordDerivative, omitIndex2, Matrix.mul_apply]
        · simp [sumCoordDerivative, omitIndex2, Matrix.mul_apply, hs]
      · simp [sumCoordDerivative, omitIndex2, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

theorem tangent_log_minor_omit_index {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : tangentLogMinor z sumCoordDerivative (omitIndex2 k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => sumCoordDerivative s (omitIndex2 k t) / z (omitIndex2 k t)) =
      (Matrix.of fun s t : Fin n => (sumCoordDerivative s (omitIndex2 k t) : F)) *
        Matrix.diagonal fun t => (z (omitIndex2 k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [tangentLogMinor, hM, Matrix.det_mul, det_omit_index_eq_one2, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [omitIndex2, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (omitIndex2 (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [omitIndex2]
      · exact Finset.prod_congr rfl fun t ht => by simp [omitIndex2, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

theorem log_height_eq_zero_of_zero_one_neg_one {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have hyNeZero : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have hSupOne : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq hyNeZero]
  simp [hSupOne]

def sumCoordInverseCoeff {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem log_height_cons_one_le_log_height_sum_coords {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (pairing_radical_bound x) := by
  have hA : logHeight (sumCoordInverseCoeff (F := F) n) = 0 := by
    refine log_height_eq_zero_of_zero_one_neg_one _ (fun e => ?_) (0, none) (by simp [sumCoordInverseCoeff])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [sumCoordInverseCoeff, hj]
    · by_cases hj : j = 0
      · simp [sumCoordInverseCoeff, hj]
      · by_cases h : j = i.succ <;> simp [sumCoordInverseCoeff, hj, h]
  have hy : (fun j => ∑ k, sumCoordInverseCoeff n (j, k) * pairing_radical_bound x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [sumCoordInverseCoeff, pairing_radical_bound, Fintype.sum_option]
    | succ i => simp [sumCoordInverseCoeff, pairing_radical_bound, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (sumCoordInverseCoeff (F := F) n) (pairing_radical_bound x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem log_norm_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ importedCharts.logNorm2 w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem finite_nonunit_places_of_sum_coords {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, pairing_radical_bound x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem exists_minors_with_log_norm_sum_bound {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, pairing_radical_bound x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, tangentLogMinor (pairing_radical_bound x) sumCoordDerivative (a w) ≠ 0) ∧ (∀ w, tangentLogMinor (pairing_radical_bound x) sumCoordDerivative (b w) ≠ 0) ∧
      logHeight (pairing_radical_bound x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        importedCharts.logNorm2 w ≤ placeLogSum (tangentLogMinor (pairing_radical_bound x) sumCoordDerivative) (fun I s => pairing_radical_bound x (I s)) a b := by
  set z := pairing_radical_bound x with hDef9
  set P := ∏ k, z k with hPDef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with hJDef2
  have hJNeZero : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, tangentLogMinor z sumCoordDerivative (omitIndex2 k) = J k := tangent_log_minor_omit_index z hz
  choose selectedPoint hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw hWeightAux2 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => omitIndex2 (selectedPoint v), fun w => omitIndex2 (kw w), fun v => by rw [hJ']; exact hJNeZero _,
    fun w => by rw [hJ']; exact hJNeZero _, ?_⟩
  have hfin := finite_nonunit_places_of_sum_coords x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), importedCharts.logNorm2 w =
      ∑ w ∈ S, importedCharts.logNorm2 w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have hzUnitOutside : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have hJSupOne : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [hPDef, map_prod]; exact Finset.prod_eq_one fun k _ => hzUnitOutside w hw k
    simp [hJDef2, map_div₀, hzUnitOutside w hw, hwP]
  have hInfSupPos : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (hJNeZero none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have hFinSupPos : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (hJNeZero none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have hJEq : J = P⁻¹ • z := funext fun k => by simp [hJDef2, div_eq_inv_mul]
    have hJNe : J ≠ 0 := fun h => hJNeZero none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← hJEq, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hJNe, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hInfSupPos v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (hFinSupPos w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (hInfSupPos v).ne'), Real.log_prod (fun w _ => (hFinSupPos w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra hwAux4
      exact hw (hJSupOne w hwAux4)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ importedCharts.logNorm2 w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, importedCharts.logNorm2 w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra hwAux4
      exact hw (by simp [hJSupOne w hwAux4, hc0 w hwAux4])
  rw [placeLogSum]
  simp only [hJ', hkv, hWeightAux2]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact log_norm_nonneg w
  · simp [hzUnitOutside w hw]

theorem log_height_coord_le_log_height_cons_one2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end ArithmeticCore.PointBounds2.TowerAndLinearFormBounds
