import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements

noncomputable section
namespace AbcNumberFields.Points.Terms
open NumberField Height MvPolynomial Module AbcNumberFields.V AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded Exceptional Tangent tangentJac)
open Fintype (card)

def terms {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def omitFrame {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def termDeriv {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem det_termDeriv_omitFrame {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (termDeriv s (omitFrame k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (termDeriv s (omitFrame none t) : F)) = 1 := by
      ext s t
      simp [termDeriv, omitFrame, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (termDeriv s (omitFrame (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [termDeriv, omitFrame, Matrix.mul_apply]
        · simp [termDeriv, omitFrame, Matrix.mul_apply, hs]
      · simp [termDeriv, omitFrame, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

theorem tangentJac_omitFrame {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : tangentJac z termDeriv (omitFrame k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => termDeriv s (omitFrame k t) / z (omitFrame k t)) =
      (Matrix.of fun s t : Fin n => (termDeriv s (omitFrame k t) : F)) *
        Matrix.diagonal fun t => (z (omitFrame k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [tangentJac, hM, Matrix.det_mul, det_termDeriv_omitFrame, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [omitFrame, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (omitFrame (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [omitFrame]
      · exact Finset.prod_congr rfl fun t ht => by simp [omitFrame, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

theorem logHeight_eq_zero_of_signs {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have hne : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have hv : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq hne]
  simp [hv]

def coordsOfTerms {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem logHeight_cons_le {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (terms x) := by
  have hA : logHeight (coordsOfTerms (F := F) n) = 0 := by
    refine logHeight_eq_zero_of_signs _ (fun e => ?_) (0, none) (by simp [coordsOfTerms])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [coordsOfTerms, hj]
    · by_cases hj : j = 0
      · simp [coordsOfTerms, hj]
      · by_cases h : j = i.succ <;> simp [coordsOfTerms, hj, h]
  have hy : (fun j => ∑ k, coordsOfTerms n (j, k) * terms x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [coordsOfTerms, terms, Fintype.sum_option]
    | succ i => simp [coordsOfTerms, terms, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (coordsOfTerms (F := F) n) (terms x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem logNorm_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ Charts.logNorm w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem finite_bad {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, terms x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem exists_frames {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, terms x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, tangentJac (terms x) termDeriv (a w) ≠ 0) ∧ (∀ w, tangentJac (terms x) termDeriv (b w) ≠ 0) ∧
      logHeight (terms x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Charts.logNorm w ≤ frameSum (tangentJac (terms x) termDeriv) (fun I s => terms x (I s)) a b := by
  set z := terms x with hzdef
  set P := ∏ k, z k with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with hJdef
  have hJ : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, tangentJac z termDeriv (omitFrame k) = J k := tangentJac_omitFrame z hz
  choose kv hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw hkw using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => omitFrame (kv v), fun w => omitFrame (kw w), fun v => by rw [hJ']; exact hJ _,
    fun w => by rw [hJ']; exact hJ _, ?_⟩
  have hfin := finite_bad x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), Charts.logNorm w =
      ∑ w ∈ S, Charts.logNorm w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have hgood : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have hsup1 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [hPdef, map_prod]; exact Finset.prod_eq_one fun k _ => hgood w hw k
    simp [hJdef, map_div₀, hgood w hw, hwP]
  have hpos_inf : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (hJ none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have hpos_fin : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (hJ none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have hJz : J = P⁻¹ • z := funext fun k => by simp [hJdef, div_eq_inv_mul]
    have hJ0 : J ≠ 0 := fun h => hJ none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← hJz, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hJ0, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hpos_inf v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (hpos_fin w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (hpos_inf v).ne'), Real.log_prod (fun w _ => (hpos_fin w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra hwS
      exact hw (hsup1 w hwS)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ Charts.logNorm w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, Charts.logNorm w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra hwS
      exact hw (by simp [hsup1 w hwS, hc0 w hwS])
  rw [frameSum]
  simp only [hJ', hkv, hkw]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact logNorm_nonneg w
  · simp [hgood w hw]

theorem logHeight₁_le_cons {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end AbcNumberFields.Points.Terms
