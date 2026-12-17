/- Reading edition
Combines product regrouping identities, a floor-division weight inequality and
unit-adjusted coordinates to show that a weighted local expansion of a pluriform is
regular at every valuation ring dominating the chart.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace weighted_expansion_is_regular

open Classical in
theorem prod_eq_prod_pow_card_fiber_of_injective {M α : Type} [CommMonoid M] [Fintype α] {n c : ℕ} (J : α → Fin n)
    (ι : Fin c → Option (Fin n)) (hι : ∀ j j' i, ι j = some i → ι j' = some i → j = j')
    (ψ : Fin c → Fin n → M) :
    ∏ x, (if h : ∃ j, ι j = some (J x) then ψ h.choose (J x) else 1) =
      ∏ j, (ι j).elim 1 fun i => ψ j i ^ Fintype.card {x // J x = i} := by
  have step : ∀ x, (if h : ∃ j, ι j = some (J x) then ψ h.choose (J x) else 1) =
      ∏ j, if ι j = some (J x) then ψ j (J x) else 1 := by
    intro x
    split_ifs with h
    · rw [Finset.prod_eq_single h.choose]
      · rw [if_pos h.choose_spec]
      · intro j _ hj
        rw [if_neg]
        intro hj'
        exact hj (hι _ _ _ hj' h.choose_spec)
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · symm
      apply Finset.prod_eq_one
      intro j _
      rw [if_neg]
      exact fun hj => h ⟨j, hj⟩
  rw [Finset.prod_congr rfl fun x _ => step x, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases ι j with
  | none => simp
  | some i =>
    simp only [Option.elim, Option.some.injEq]
    rw [Finset.prod_congr rfl fun x _ => (show (if i = J x then ψ j (J x) else 1) =
      if J x = i then ψ j i else 1 by
        by_cases h : J x = i
        · rw [if_pos h.symm, if_pos h, h]
        · rw [if_neg (Ne.symm h), if_neg h])]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fintype.card_subtype]

open Classical in
theorem split_power_coordinates_pairs {M : Type} [CommMonoid M] {m p n c : ℕ} (J : Fin m → Fin p → Fin n)
    (ι : Fin c → Option (Fin n)) (hι : ∀ j j' i, ι j = some i → ι j' = some i → j = j')
    (ψ : Fin c → Fin n → M) :
    ∏ e, ∏ a, (if h : ∃ j, ι j = some (J e a) then ψ h.choose (J e a) else 1) =
      ∏ j, (ι j).elim 1 fun i => ψ j i ^ Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} := by
  rw [← prod_eq_prod_pow_card_fiber_of_injective (fun x : Fin m × Fin p => J x.1 x.2) ι hι ψ, Fintype.prod_prod_type]

theorem mul_le_floor_weight_mul {k L w : ℕ} (hw : w ≤ L) : w * k ≤ (k - k * (L - w) / L) * L := by
  have h1 := Nat.div_mul_le_self (k * (L - w)) L
  have h2 : k * (L - w) + k * w = k * L := by rw [← mul_add, Nat.sub_add_cancel hw]
  rw [Nat.sub_mul, mul_comm w k]
  generalize k * (L - w) / L * L = D at h1 ⊢
  generalize k * (L - w) = A at h1 h2 ⊢
  generalize k * w = B at h2 ⊢
  generalize k * L = C at h2 ⊢
  omega

theorem div_prod_pow_level_le_weighted_prod {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n c : ℕ} (ι : Fin c → Option (Fin n))
    (w : Fin n → Γ) (k : Fin n → ℕ) (level : ℕ) (wt : Fin c → ℕ) (hw : ∀ j, wt j ≤ level)
    (hw0 : ∀ j i, ι j = some i → w i ≠ 0) (hw1 : ∀ i, w i ≤ 1) (a : Γ) (ha : a ≤ 1) :
    (a * (∏ j, (ι j).elim 1 fun i => w i ^ k i) /
        ∏ j, (ι j).elim 1 fun i => w i ^ (k i * (level - wt j) / level)) ^ level ≤
      ∏ j, (ι j).elim 1 fun i => (w i ^ wt j) ^ k i := by
  have hf : ∀ j i, k i * (level - wt j) / level ≤ k i := fun j i => by
    rcases Nat.eq_zero_or_pos level with h | h
    · simp [h]
    · exact Nat.div_le_of_le_mul
        (by rw [mul_comm level]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hsplit : (∏ j, (ι j).elim 1 fun i => w i ^ k i) =
      (∏ j, (ι j).elim 1 fun i => w i ^ (k i - k i * (level - wt j) / level)) *
        ∏ j, (ι j).elim 1 fun i => w i ^ (k i * (level - wt j) / level) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases ι j with
    | none => simp
    | some i =>
      simp only [Option.elim]
      rw [← pow_add, Nat.sub_add_cancel (hf j i)]
  have hProdNeZero : (∏ j, (ι j).elim 1 fun i => w i ^ (k i * (level - wt j) / level)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    cases h : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (hw0 j i h)
  rw [hsplit, ← mul_assoc, mul_div_cancel_right₀ _ hProdNeZero, mul_pow, ← Finset.prod_pow]
  refine le_trans (mul_le_mul' (pow_le_one' ha _) (Finset.prod_le_prod' fun j _ => ?_))
    (one_mul _).le
  cases ι j with
  | none => simp
  | some i =>
    simp only [Option.elim]
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right_of_le_one' (hw1 i) (mul_le_floor_weight_mul (hw j))

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def unitShift (O : ValuationSubring K) (y : K) : K := if O.valuation y = 1 then y else 1 + y

theorem unit_shift_valuation_eq_one {O : ValuationSubring K} {y : K} (hy : y ∈ O) :
    O.valuation (unitShift O y) = 1 := by
  unfold unitShift
  split_ifs with h
  · exact h
  · exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne ((O.valuation_le_one_iff y).mpr hy) h)

variable (L) in
theorem unit_shift_deriv_eq (O : ValuationSubring K) (y : K) :
    KaehlerDifferential.D L K (unitShift O y) = KaehlerDifferential.D L K y := by
  unfold unitShift
  split_ifs <;> simp

theorem adapted_equation_and_ne_zero {X : ImportedModel L K} (Δ : WeightedEquationSystem X) {b : Fin (X.M + 1)}
    {q : PrimeSpectrum (X.chart2 b)} {n : ℕ} {z : Fin n → K} {ι : Fin Δ.count → Option (Fin n)}
    (hA : IsNormalCrossingsChart Δ b q z ι) {O : ValuationSubring K} (hO : X.localRing2 b q ⊆ O)
    {j : Fin Δ.count} {i : Fin n} (hj : ι j = some i) :
    Δ.IsNormalizedDivisorEquationValue O j (z i) ∧ z i ≠ 0 := by
  have hIdeal := hA.ideal j
  rw [hj] at hIdeal
  have hz : z i ∈ spanOver (X.localRing2 b q) (chartEquation2 Δ b j) := by
    rw [hIdeal]
    exact ⟨fun _ => 1, fun _ => (localRingSubalgebra q).one_mem, by simp⟩
  have heq : ∀ l, ∃ r ∈ X.localRing2 b q, chartEquation2 Δ b j l = r * z i := by
    intro l
    have h := generator_mem_local_span q (chartEquation2 Δ b j) l
    rw [hIdeal] at h
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c 0, hc 0, by simpa using h⟩
  obtain ⟨l1, hProper⟩ := Δ.proper j
  obtain ⟨maxIndex, -, hMax⟩ := Finset.exists_max_image Finset.univ
    (fun l => O.valuation (chartEquation2 Δ b j l)) ⟨l1, Finset.mem_univ _⟩
  have hxb : X.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (X.x_ne b)
  have hle : O.valuation (z i) ≤ O.valuation (chartEquation2 Δ b j maxIndex) := by
    obtain ⟨c, hc, h⟩ := hz
    rw [h]
    apply Valuation.map_sum_le
    intro l _
    rw [Valuation.map_mul]
    calc _ ≤ 1 * O.valuation (chartEquation2 Δ b j l) :=
          mul_le_mul_left ((O.valuation_le_one_iff _).mpr (hO (hc l))) _
      _ ≤ _ := by rw [one_mul]; exact hMax l (Finset.mem_univ _)
  have hValLe : O.valuation (chartEquation2 Δ b j maxIndex) ≤ O.valuation (z i) := by
    obtain ⟨r, hr, h⟩ := heq maxIndex
    rw [h, Valuation.map_mul]
    calc _ ≤ 1 * O.valuation (z i) := mul_le_mul_left ((O.valuation_le_one_iff _).mpr (hO hr)) _
      _ = _ := one_mul _
  have e1 : ∀ l, MvPolynomial.aeval X.x (Δ.eqn j l) = chartEquation2 Δ b j l * X.x b ^ Δ.deg j :=
    fun l => by
    unfold chartEquation2
    rw [div_mul_cancel₀ _ hxb]
  refine ⟨⟨b, maxIndex, fun i' => hO (mem_local_ring_of_mem_chart q (coord_ratio_mem_chart X b i')),
    le_antisymm hle hValLe, fun l' => ?_⟩, ?_⟩
  · rw [e1, e1, Valuation.map_mul, Valuation.map_mul]
    exact mul_le_mul_left (hMax l' (Finset.mem_univ _)) _
  · intro h0
    obtain ⟨r, -, h⟩ := heq l1
    apply hProper
    have h' : chartEquation2 Δ b j l1 = 0 := by rw [h, h0, mul_zero]
    unfold chartEquation2 at h'
    exact (div_eq_zero_iff.mp h').resolve_right hxb

open Classical in
theorem term {X : ImportedModel L K} (Δ : WeightedEquationSystem X) {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.chart2 b)}
    {n p m : ℕ} {z : Fin n → K} {ι : Fin Δ.count → Option (Fin n)}
    (hw : ∀ j, Δ.weight j ≤ Δ.level) (hA : IsNormalCrossingsChart Δ b q z ι) {O : ValuationSubring K}
    (hO : X.localRing2 b q ⊆ O) (J : Fin m → Fin p → Fin n) {c : K} (hc : c ∈ O) :
    ∃ (c' : K) (z' : Fin m → Fin p → K) (slotIdx3 : Fin m → Fin p → Option (Fin Δ.count)),
      (∀ e i, (slotIdx3 e i).elim (O.valuation (z' e i) = 1) fun j => Δ.IsNormalizedDivisorEquationValue O j (z' e i) ∨
        (Δ.weight j = 0 ∧ ∃ x, Δ.IsNormalizedDivisorEquationValue O j x ∧ O.valuation x < 1)) ∧
      O.valuation c' ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z' e i) ^ (slotIdx3 e i).elim 0 Δ.weight ∧
      (c' / ∏ e, ∏ i, z' e i) •
          (PiTensorProduct.tprod K fun e => wedgeD2 L p (z' e) : PluriForm2 L K p m) =
        (c / ∏ j, (ι j).elim 1 fun i => z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} *
          (Δ.level - Δ.weight j) / Δ.level)) •
          (PiTensorProduct.tprod K fun e => wedgeD2 L p (z ∘ J e) : PluriForm2 L K p m) := by
  have hZMem : ∀ i, z i ∈ O := fun i =>
    hO (localIdeal_subset_localRing q (hA.parameters ▸ generator_mem_local_span q z i))
  obtain ⟨Z, hZDef⟩ : ∃ Z : Fin m → Fin p → K, Z = fun e a =>
      if ∃ j, ι j = some (J e a) then z (J e a) else unitShift O (z (J e a)) := ⟨_, rfl⟩
  obtain ⟨slotIdx3, hShiftDef⟩ : ∃ slotIdx3 : Fin m → Fin p → Option (Fin Δ.count), slotIdx3 = fun e a =>
      if h : ∃ j, ι j = some (J e a) then some h.choose else none := ⟨_, rfl⟩
  have hValZEq : ∀ e a, O.valuation (Z e a) =
      if h : ∃ j, ι j = some (J e a) then O.valuation (z (J e a)) else 1 := by
    intro e a
    rw [hZDef]
    dsimp only
    split_ifs with h
    · rfl
    · exact unit_shift_valuation_eq_one (hZMem _)
  have hZNeZero : ∀ e a, Z e a ≠ 0 := by
    intro e a
    by_cases h : ∃ j, ι j = some (J e a)
    · rw [hZDef]
      dsimp only
      rw [if_pos h]
      exact (adapted_equation_and_ne_zero Δ hA hO h.choose_spec).2
    · intro h0
      have h1 := hValZEq e a
      rw [dif_neg h, h0, map_zero] at h1
      exact zero_ne_one h1
  have hP : ∏ e, ∏ a, Z e a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun a _ => hZNeZero e a
  refine ⟨c * (∏ e, ∏ a, Z e a) / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    Z, slotIdx3, ?_, ?_, ?_⟩
  · intro e a
    rw [hShiftDef]
    dsimp only
    by_cases h : ∃ j, ι j = some (J e a)
    · rw [dif_pos h]
      have hz : Z e a = z (J e a) := by rw [hZDef]; dsimp only; rw [if_pos h]
      rw [hz]
      exact Or.inl (adapted_equation_and_ne_zero Δ hA hO h.choose_spec).1
    · rw [dif_neg h]
      have h1 := hValZEq e a
      rw [dif_neg h] at h1
      exact h1
  · have hValProd : O.valuation (∏ e, ∏ a, Z e a) = ∏ j, (ι j).elim 1 fun i =>
        O.valuation (z i) ^ Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} := by
      rw [map_prod]
      simp only [map_prod]
      exact (Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => hValZEq e a).trans
        (split_power_coordinates_pairs J ι hA.distinct (fun _ i => O.valuation (z i)))
    have hProdValEq : ∏ e, ∏ a, O.valuation (Z e a) ^ (slotIdx3 e a).elim 0 Δ.weight = ∏ j, (ι j).elim 1
        fun i => (O.valuation (z i) ^ Δ.weight j) ^
          Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} := by
      refine (Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => ?_).trans
        (split_power_coordinates_pairs J ι hA.distinct (fun j i => O.valuation (z i) ^ Δ.weight j))
      rw [hValZEq, hShiftDef]
      dsimp only
      split_ifs with h
      · rfl
      · simp
    have hValProdPow : ∀ F : Fin Δ.count → Fin n → ℕ, O.valuation (∏ j, (ι j).elim 1 fun i => z i ^ F j i) =
        ∏ j, (ι j).elim 1 fun i => O.valuation (z i) ^ F j i := by
      intro F
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases ι j <;> simp
    rw [map_div₀, map_mul, hValProd, hValProdPow, hProdValEq]
    exact div_prod_pow_level_le_weighted_prod ι (fun i => O.valuation (z i)) _ Δ.level Δ.weight hw
      (fun j i h => (Valuation.ne_zero_iff _).mpr (adapted_equation_and_ne_zero Δ hA hO h).2)
      (fun i => (O.valuation_le_one_iff _).mpr (hZMem i)) _ ((O.valuation_le_one_iff _).mpr hc)
  · have hT : (fun e => wedgeD2 L p (Z e)) = fun e => wedgeD2 L p (z ∘ J e) := by
      funext e
      unfold wedgeD2
      congr 1
      funext a
      rw [hZDef]
      dsimp only [Function.comp]
      split_ifs
      · rfl
      · exact unit_shift_deriv_eq L O _
    rw [hT, mul_div_right_comm, mul_div_cancel_right₀ _ hP]

end weighted_expansion_is_regular

theorem weighted_expansion_is_regular : WeightedExpansionIsRegular := by
  intro L K _ _ _ X Δ n p m b q z ι ω O hw hA hT hO
  unfold HasWeightedExpansion at hT
  obtain ⟨c, hc, rfl⟩ := hT
  choose c' z' slotIdx3 h1 h2 h3 using fun J =>
    ArithmeticCore.PluriformRegularity.weighted_expansion_is_regular.term Δ hw hA hO J (hO (hc J))
  let σ := (Fintype.equivFin (Fin m → Fin p → Fin n)).symm
  unfold WeightedEquationSystem.IsAdaptedPluriForm
  refine ⟨_, fun a => c' (σ a), fun a => z' (σ a), fun a => slotIdx3 (σ a), fun a => h1 (σ a),
    fun a => h2 (σ a), ?_⟩
  exact (Finset.sum_congr rfl fun J _ => (h3 J).symm).trans (Equiv.sum_comp σ (fun J =>
    (c' J / ∏ e, ∏ i, z' J e i) •
      (PiTensorProduct.tprod K fun e => wedgeD2 L p (z' J e) : PluriForm2 L K p m))).symm

end ArithmeticCore.PluriformRegularity
