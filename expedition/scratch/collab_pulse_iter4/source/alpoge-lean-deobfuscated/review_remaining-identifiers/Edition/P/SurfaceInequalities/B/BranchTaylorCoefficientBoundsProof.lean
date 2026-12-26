/- Reading edition
Develops order calculus for places, counts arithmetic progression hits on branch points,
and expresses Taylor values as bounded trace sums to derive coefficient bounds near branch
points.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace branch_taylor_bound_step_holds

variable {K : Type} [Field K] [Algebra Qbar K]

theorem order_zero13 (P : Place5 Qbar K) : P.order3 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place5.order3, P.R.zero_mem, h0]

variable [IsCurveFunctionField Qbar K]

theorem order_one15 (L : FunctionFieldInputs) (P : Place5 Qbar K) : P.order3 1 = 0 := by
  have := L.existence3 Qbar K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem bounded_mul67 (L : FunctionFieldInputs) {P : Place5 Qbar K} {m n : ℤ} {a c : K} (ha : P.OrderAtLeast3 m a)
    (hc : P.OrderAtLeast3 n c) : P.OrderAtLeast3 (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.existence3 Qbar K P a c a0 c0]
  omega

theorem upper_tail_zero_of_mem (L : FunctionFieldInputs) {P : Place5 Qbar K} {a : K} (h : a ∈ P.R) : P.OrderAtLeast3 0 a :=
  (L.hMemIff Qbar K P a).mp h

theorem mem_R_of_upperTail_zero (L : FunctionFieldInputs) {P : Place5 Qbar K} {a : K} (h : P.OrderAtLeast3 0 a) : a ∈ P.R :=
  (L.hMemIff Qbar K P a).mpr h

theorem upper_tail_pow (L : FunctionFieldInputs) {P : Place5 Qbar K} {n : ℤ} {a : K} (ha : P.OrderAtLeast3 n a) (m : ℕ) :
    P.OrderAtLeast3 (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [order_one15 L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact bounded_mul67 L ih ha

theorem bounded_neg7 (L : FunctionFieldInputs) {P : Place5 Qbar K} {n : ℤ} {a : K} (ha : P.OrderAtLeast3 n a) :
    P.OrderAtLeast3 n (-a) := by
  have h1 : P.OrderAtLeast3 0 (-1 : K) := upper_tail_zero_of_mem L (P.R.neg_mem _ P.R.one_mem)
  have := bounded_mul67 L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem bounded_sub8 (L : FunctionFieldInputs) {P : Place5 Qbar K} {n : ℤ} {a c : K} (ha : P.OrderAtLeast3 n a)
    (hc : P.OrderAtLeast3 n c) : P.OrderAtLeast3 n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.dualSpan Qbar K P n a (-c) ha (bounded_neg7 L hc)

theorem val_eq_measure (L : FunctionFieldInputs) {P : Place5 Qbar K} {a : K} {c : Qbar}
    (h : P.OrderAtLeast3 1 (a - algebraMap Qbar K c)) : P.val a = c := by
  have hex : ∃ c : Qbar, P.OrderAtLeast3 1 (a - algebraMap Qbar K c) := ⟨c, h⟩
  have hValEq2 : P.val a = Classical.choose hex := by
    unfold Place5.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [hValEq2]
  by_contra hNonzero
  have hd := bounded_sub8 L hs h
  have e : a - algebraMap Qbar K (Classical.choose hex) - (a - algebraMap Qbar K c) =
      algebraMap Qbar K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm hNonzero)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap Qbar K).injective).mp h0)
  · rw [L.valZero Qbar K P _ hne'] at h1
    omega

theorem valuation_algebraMap_eq_one3 (L : FunctionFieldInputs) (P : Place5 Qbar K) (c : Qbar) :
    P.val (algebraMap Qbar K c) = c :=
  val_eq_measure L (by left; simp)

theorem val_mul50 (L : FunctionFieldInputs) {P : Place5 Qbar K} {a c : K} (ha : P.OrderAtLeast3 0 a) (hc : P.OrderAtLeast3 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply val_eq_measure L
  have h1 := L.valMul Qbar K P a ha
  have h2 := L.valMul Qbar K P c hc
  have hk : P.OrderAtLeast3 0 (algebraMap Qbar K (P.val a)) := upper_tail_zero_of_mem L (P.algebraMapMem _)
  have e : a * c - algebraMap Qbar K (P.val a * P.val c) =
      (a - algebraMap Qbar K (P.val a)) * c +
        algebraMap Qbar K (P.val a) * (c - algebraMap Qbar K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.dualSpan Qbar K P 1
  · have := bounded_mul67 L h1 hc
    rwa [add_zero] at this
  · have := bounded_mul67 L hk h2
    rwa [zero_add] at this

theorem upperTail_zero_pow (L : FunctionFieldInputs) {P : Place5 Qbar K} {a : K} (ha : P.OrderAtLeast3 0 a) (m : ℕ) :
    P.OrderAtLeast3 0 (a ^ m) :=
  upper_tail_zero_of_mem L (pow_mem (mem_R_of_upperTail_zero L ha) m)

theorem val_pow2 (L : FunctionFieldInputs) {P : Place5 Qbar K} {a : K} (ha : P.OrderAtLeast3 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using valuation_algebraMap_eq_one3 L P 1
  | succ m ih => rw [pow_succ, val_mul50 L (upperTail_zero_pow L ha m) ha, ih, pow_succ]

theorem val_prod (L : FunctionFieldInputs) {P : Place5 Qbar K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.OrderAtLeast3 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using valuation_algebraMap_eq_one3 L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      val_mul50 L (hf a) (upper_tail_zero_of_mem L (prod_mem fun i _ => mem_R_of_upperTail_zero L (hf i))), ih]

theorem upperTail_branchPoly (L : FunctionFieldInputs) (hV : Val.BoxEstimates) {X : Frame Qbar K} {s : ℕ} {b : Fin s → Qbar}
    (hB : GoodReductionData X b) (y : Place5 Qbar K) (hy : y.OrderAtLeast3 0 X.x) : y.OrderAtLeast3 (X.K y) (exists_conjugating X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.exists_order_set_card_eq_finrank Qbar K X s b hB
  have hc := L.valMul Qbar K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap Qbar K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (mem_R_of_upperTail_zero L hy) (y.algebraMapMem _)
  have hProdTail : ∀ S : Finset (Fin s), y.OrderAtLeast3 0 (∏ l ∈ S, (X.x - algebraMap Qbar K (b l))) :=
    fun S => upper_tail_zero_of_mem L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, hIndex⟩ := hcb
    unfold exists_conjugating
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.OrderAtLeast3 (X.K y) (X.x - algebraMap Qbar K (b i0)) := by
      rw [hIndex]
      by_cases h0 : X.x - algebraMap Qbar K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := bounded_mul67 L h1 (hProdTail (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact hProdTail Finset.univ

theorem upperTail_zero_scaled_section (L : FunctionFieldInputs) (hV : Val.BoxEstimates) {X : Frame Qbar K} {s : ℕ} {b : Fin s → Qbar}
    (hB : GoodReductionData X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : Place5 Qbar K)
    (hy : y.OrderAtLeast3 0 X.x) : y.OrderAtLeast3 0 (φ * exists_conjugating X b ^ w) := by
  have h1 : y.OrderAtLeast3 (-((w : ℤ) * X.K y)) φ := by
    have := (L.spaceMono Qbar K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := upper_tail_pow L (upperTail_branchPoly L hV hB y hy) w
  have := bounded_mul67 L h1 h2
  rwa [neg_add_cancel] at this

theorem fiber_card_le_degree (L : FunctionFieldInputs) {X : Frame Qbar K} (hx : Transcendental Qbar X.x) (x0 : Qbar)
    (T : Finset (Place5 Qbar K)) (hT : ∀ y ∈ T, y.OrderAtLeast3 1 (X.x - algebraMap Qbar K x0)) :
    T.card ≤ indexWeight X := by
  have hu0 : X.x - algebraMap Qbar K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have hInvNe : (X.x - algebraMap Qbar K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap Qbar K x0)⁻¹)⁻¹ + algebraMap Qbar K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : Qbar, (X.x - algebraMap Qbar K x0)⁻¹ ≠ algebraMap Qbar K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, hGen⟩ := L.poleDegree Qbar K _ hnc
  have hadj : Qbar⟮(X.x - algebraMap Qbar K x0)⁻¹⟯ = Qbar⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self Qbar X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self Qbar ((X.x - algebraMap Qbar K x0)⁻¹)))
        (IntermediateField.algebraMap_mem Qbar⟮(X.x - algebraMap Qbar K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.finiteSupport2 Qbar K _ hInvNe
  have hPlaceEq : ∀ P : Place5 Qbar K, (ValuedFunctionFields.principalDivisor Qbar (X.x - algebraMap Qbar K x0)⁻¹) P =
      P.order3 (X.x - algebraMap Qbar K x0)⁻¹ := by
    intro P
    unfold ValuedFunctionFields.principalDivisor Divisor2.ofFunctionOrZero
    rw [dif_pos (show (Function.support fun P : Place5 Qbar K =>
      P.order3 (X.x - algebraMap Qbar K x0)⁻¹).Finite from hfin)]
    rfl
  have hJointLe : ∀ y ∈ T, y.order3 (X.x - algebraMap Qbar K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.existence3 Qbar K y _ _ hInvNe hu0
    rw [inv_mul_cancel₀ hu0, order_one15 L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (ValuedFunctionFields.principalDivisor Qbar (X.x - algebraMap Qbar K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, hPlaceEq]
    have := hJointLe y hy
    omega
  have key : (T.card : ℤ) ≤ (ValuedFunctionFields.principalDivisor Qbar (X.x - algebraMap Qbar K x0)⁻¹).poleDegree := by
    unfold Divisor2.poleDegree Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((ValuedFunctionFields.principalDivisor Qbar (X.x - algebraMap Qbar K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [hPlaceEq]
            have := hJointLe y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [hGen] at key
  unfold indexWeight
  rw [← hadj]
  exact_mod_cast key

theorem mul_prod_pow_le_erase_prod_pow {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (hDetNe51 : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (hdLe4 : ∀ l, d l ≤ C * M l) (hMin10 : ∀ l, M i ≤ M l)
    (hMNonneg31 : ∀ l, 0 ≤ M l) (hSmall38 : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have hNonzero : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at hSmall38
  have hProdNonneg : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => hMNonneg31 l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (hDetNe51 m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => hDetNe51 l) (fun l _ => hdLe4 l)
      _ = C ^ (s - 1) * ∏ l ∈ Finset.univ.erase m, M l := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
          by_cases hmi : m = i
          · rw [hmi]
          · rw [← Finset.mul_prod_erase (Finset.univ.erase m) M
              (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase i) M
              (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩), Finset.erase_right_comm]
            exact mul_le_mul_of_nonneg_right (hMin10 m) (Finset.prod_nonneg fun l _ => hMNonneg31 l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => hDetNe51 l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right hSmall38 (pow_nonneg hProdNonneg w)
    _ = _ := one_mul _

theorem card_progression_hits_le {s : ℕ} (b : Fin s → Qbar) (c e : Qbar) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : Qbar) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : Qbar) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : Qbar) * e = (l' : Qbar) * e := add_left_cancel h
          have : (l : Qbar) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem nonarchimedean_sum_le_of_forall_le3 {ι : Type} (v : AbsoluteValue Qbar ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → Qbar) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem exists_fiber_with_power_eval_bounds (L : FunctionFieldInputs) (hV : Val.BoxEstimates) {X : Frame Qbar K} {s : ℕ} {b : Fin s → Qbar}
    (hB : GoodReductionData X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue Qbar ℝ)
    (hSmall38 : CoordinateFamily v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (Place5 Qbar K), T.card ≤ indexWeight X ∧
      (translateWitt X ((φ * exists_conjugating X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * exists_conjugating X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * exists_conjugating X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨hVProp, -, -, hfinite, hO⟩ := hV.exists_order_set_card_eq_finrank Qbar K X s b hB
  have hreg : ∀ y : Place5 Qbar K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 ((φ * exists_conjugating X b ^ w) ^ n) := fun y hy =>
    upperTail_zero_pow L (upperTail_zero_scaled_section L hV hB hφ y hy) n
  have htv := hV.growth6 Qbar K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact fiber_card_le_degree L hVProp _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have hPhiTail : y.OrderAtLeast3 0 φ := by
      have := (L.spaceMono Qbar K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.OrderAtLeast3 0 (X.x - algebraMap Qbar K (b l')) := fun l' =>
      upper_tail_zero_of_mem L (y.R.sub_mem (mem_R_of_upperTail_zero L hy0) (y.algebraMapMem _))
    have hUpperTail : y.OrderAtLeast3 0 (exists_conjugating X b) :=
      upper_tail_zero_of_mem L (prod_mem fun l' _ => mem_R_of_upperTail_zero L (hmem l'))
    have hψ : y.OrderAtLeast3 0 (φ * exists_conjugating X b ^ w) := by
      have := bounded_mul67 L hPhiTail (upperTail_zero_pow L hUpperTail w)
      rwa [add_zero] at this
    have hValSub : ∀ l', y.val (X.x - algebraMap Qbar K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply val_eq_measure L
      have e : X.x - algebraMap Qbar K (b l') - algebraMap Qbar K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap Qbar K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap Qbar K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have hValProd : y.val (exists_conjugating X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold exists_conjugating
      rw [val_prod L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => hValSub l')
    rw [val_pow2 L hψ, val_mul50 L hPhiTail (upperTail_zero_pow L hUpperTail w), val_pow2 L hUpperTail, hValProd, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have hPAuxY := hSmall38 y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at hPAuxY
    refine mul_prod_pow_le_erase_prod_pow (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) hPAuxY
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end branch_taylor_bound_step_holds

theorem branch_taylor_bound_step_holds : BranchTaylorBoundStep := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB hSetup hN hw v φ hφ hSmall38 n hNLarge hnN
  have hfp := (hV.isolation Qbar K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have hDegLe : indexWeight X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (translateWitt X ((φ * exists_conjugating X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : Qbar) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := branch_taylor_bound_step_holds.card_progression_hits_le b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : Qbar) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : Qbar) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : Qbar) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨hIdxNe4, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, hBound98⟩ := branch_taylor_bound_step_holds.exists_fiber_with_power_eval_bounds L hV hB hφ N v hSmall38 n i j l hIdxNe4 hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have hNatCastLe : v (l : Qbar) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : Qbar) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right hNatCastLe (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine branch_taylor_bound_step_holds.nonarchimedean_sum_le_of_forall_le3 v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := hBound98 y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro hCase i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 hCase
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have hProdBound : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [hProdBound] at hg
      have hNZeroNonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have hPowNonneg : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * taylorGaussNorm (⇑v) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) hNZeroNonneg) hPowNonneg
        _ = _ := by ring
    · obtain ⟨hIdxNe4, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, hBound98⟩ := branch_taylor_bound_step_holds.exists_fiber_with_power_eval_bounds L hV hB hφ N v hSmall38 n i j l hIdxNe4 hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), hCase l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast hIdxNe4
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ hBound98).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans hDegLe

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
