/- Reading edition
Proves the index bounds and injectivity used in layered chains. Combines
the networks for a finite set of digit expansions and controls
rounding of the scaled weights in the rectangle threshold estimate.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace LayeredChainIndexLaws

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem tagged_rows_le_of_tau_le_one {l : ι} (hτ : τ l ≤ 1) : scaledCeiling K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem tagged_rows_bounds {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ scaledCeiling K τ l ∧ scaledCeiling K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ scaledCeiling K τ l ∧
      scaledCeiling K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, tagged_rows_le_of_tau_le_one hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem tagged_rows_eq_succ (l : ι) : ∃ c, scaledCeiling K τ l = c + 1 := ⟨_, rfl⟩

theorem chainIndex_succ_of_le (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem chainIndex_inj_of_le {β β' : SignedDigitExpansion dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    chainIndex K dep β i = chainIndex K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [chainIndex, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [chainIndex] at h
  | _ + 1, 0, _, _, h => by simp [chainIndex] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [chainIndex_succ_of_le β (Nat.le_of_succ_le_succ hi),
        chainIndex_succ_of_le β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem chainIndex_ne_inr_true2 (β β' : SignedDigitExpansion dep) : ∀ i, chainIndex K dep β i ≠ .inr (β', true)
  | 0 => by simp [chainIndex]
  | _ + 1 => by simp [chainIndex]

theorem budget_chainIndex (β : SignedDigitExpansion dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → budget K dep (chainIndex K dep β i) =
    K.offset26 + i * K.L
  | 0, _ => by simp [chainIndex, budget]
  | i + 1, hi => by
    rw [chainIndex_succ_of_le β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem action_chainIndex (hτ : ∀ l, τ l ≤ 1) (β : SignedDigitExpansion dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot β) → action2 K dep τ (chainIndex K dep β i, j) =
        scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [chainIndex_succ_of_le β (Nat.le_of_succ_le_succ (hi.trans (tagged_rows_le_of_tau_le_one (hτ _))))]
    exact if_pos hi

theorem prodA_base_proof (hτ : ∀ l, τ l ≤ 1) (β : SignedDigitExpansion dep) (j : Fin n) :
    initialWeight2 K dep τ (base_proof K dep τ (β, false), j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (scaledCeiling K τ (G.SignedDigitExpansion.slot β)) j := by
  obtain ⟨c, hc⟩ := tagged_rows_eq_succ (K := K) (τ := τ) (G.SignedDigitExpansion.slot β)
  have hcLe : c ≤ K.Q ^ 13 := by
    have := tagged_rows_le_of_tau_le_one (K := K) (hτ (G.SignedDigitExpansion.slot β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show initialWeight2 K dep τ (chainIndex K dep β (scaledCeiling K τ (G.SignedDigitExpansion.slot β)), j) = _
  rw [hc, chainIndex_succ_of_le β hcLe]
  exact if_pos hc.ge

theorem scaled_coord_weight_eq_prefix_weight {o : ℕ} (ho : o < n) (i : ℕ) : (scaledCoordWeight (n := n) o i : Fin n → ℝ≥0) =
    prefixWeight ⟨o, ho⟩ i := by
  funext j
  unfold scaledCoordWeight prefixWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem interlacing_scaled_coord_weight_succ (hS : RectangleRepresentation K dep τ) (β : SignedDigitExpansion dep) (i : ℕ) :
    InterlacingTails (scaledCoordWeight (n := n) (G.SignedDigitExpansion.depth3 β) (i + 1)) (scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i) := by
  have ho : G.SignedDigitExpansion.depth3 β < n := lt_of_lt_of_le β.2 (hS.dep_bounds2 (G.SignedDigitExpansion.slot β)).2
  rw [scaled_coord_weight_eq_prefix_weight ho, scaled_coord_weight_eq_prefix_weight ho]
  exact staircase_succ_dominated _ i

theorem base_proof_injective (hτ : ∀ l, τ l ≤ 1) : Function.Injective (base_proof K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change chainIndex K dep β (scaledCeiling K τ (G.SignedDigitExpansion.slot β)) = chainIndex K dep β' (scaledCeiling K τ (G.SignedDigitExpansion.slot β')) at h
    rw [(chainIndex_inj_of_le (tagged_rows_le_of_tau_le_one (hτ _)) (tagged_rows_le_of_tau_le_one (hτ _)) h).1]
  · exact absurd h (chainIndex_ne_inr_true2 (K := K) β β' (scaledCeiling K τ (G.SignedDigitExpansion.slot β)))
  · exact absurd h.symm (chainIndex_ne_inr_true2 (K := K) β' β (scaledCeiling K τ (G.SignedDigitExpansion.slot β')))
  · change (Sum.inr (β, true) : LayeredIndex K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem extended_endpoint_weight_spec (ω : ι → ℝ≥0) :
    (∀ α j, extendedEndpointWeight K dep τ ω (base_proof K dep τ α, j) = exceptionRateNNReal K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (base_proof K dep τ) → extendedEndpointWeight K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := tagged_rows_eq_succ (K := K) (τ := τ) (G.SignedDigitExpansion.slot β)
      show extendedEndpointWeight K dep τ ω (chainIndex K dep β (scaledCeiling K τ (G.SignedDigitExpansion.slot β)), j) = exceptionRateNNReal K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := base_proof K dep τ) (β, true))).elim

theorem index_card_bounds_of_rectangle (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) :
    Fintype.card (LayeredIndex K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (ChainLayerIndex K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (IsPlaneNorm dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (SignedDigitExpansion dep) * 2 ≤ Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 1) + Fintype.card (SignedDigitExpansion dep) * 2 =
      Fintype.card (SignedDigitExpansion dep) * (K.Q ^ 13 + 3) := by ring
  simp only [LayeredIndex, ChainLayerIndex, IsPlaneNorm, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem scaled_coord_weight_le (o i : ℕ) (j : Fin n) : (scaledCoordWeight o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold scaledCoordWeight
  split_ifs <;> simp

theorem sum_scaled_coord_weight_le (o i : ℕ) : ∑ j : Fin n, (scaledCoordWeight o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (scaledCoordWeight o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => scaled_coord_weight_le o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem sum_scaled_coord_weight_le_three_pow (hN : K.Admissible6) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (scaledCoordWeight o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_scaled_coord_weight_le (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.n_le_Q
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.pow_mono2 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.one_le_lam_pow 13
  linarith

theorem sum_prod_le_card_mul_of_sum_le2 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_active_layer_weight_le (hN : K.Admissible6) (y : ChainLayerIndex K dep) : ∑ j, (activeLayerWeight K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ scaledCeiling K τ (G.SignedDigitExpansion.slot y.1)
  · simp only [activeLayerWeight, if_pos hc]
    exact sum_scaled_coord_weight_le_three_pow hN (Nat.succ_le_of_lt y.2.2)
  · simp only [activeLayerWeight, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_action_le (hN : K.Admissible6) : ∀ x : LayeredIndex K dep, ∑ j, (action2 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_active_layer_weight_le hN y
  | .inr (β, false) => sum_scaled_coord_weight_le_three_pow hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_exception_rate_le (hN : K.Admissible6) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : IsPlaneNorm dep, ∑ j, (exceptionRateNNReal K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
    · simp only [exceptionRateNNReal, if_pos hc]
      exact sum_scaled_coord_weight_le_three_pow hN (tagged_rows_le_of_tau_le_one (hτ _))
    · simp only [exceptionRateNNReal, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem mul_three_pow_le_pow_of_le (hN : K.Admissible6) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_Q]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem of_admissible (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) : LayeredChainIndexLaws K dep τ where
  tagBounds _ := tagged_rows_bounds (hS.tau _)
  chainIndex_inj _ _ _ _ hi hi' h := chainIndex_inj_of_le hi hi' h
  hChainNeInr β β' i := chainIndex_ne_inr_true2 β β' i
  hChainSucc x := chainIndex_succ_of_le x.1 (Nat.le_of_lt_succ x.2.2)
  hLevelStep3 β i hi := budget_chainIndex β i hi
  chainWeight_eq_scaled β i j hi := action_chainIndex hS.tau β i j hi
  hTauSlot β j := prodA_base_proof hS.tau β j
  scaledWeight_interlacing β i := interlacing_scaled_coord_weight_succ hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change IndexIntegrality.int (chainIndex K dep β (scaledCeiling K τ (G.SignedDigitExpansion.slot β))) = false
      cases scaledCeiling K τ (G.SignedDigitExpansion.slot β) <;> rfl
    | (_, true) => rfl⟩
  injective8 := base_proof_injective hS.tau
  weightSpec3 ω := extended_endpoint_weight_spec ω
  card := by
    obtain ⟨h1, h2, h3⟩ := index_card_bounds_of_rectangle hN hS
    have hPowLe : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.Q_lower_bound])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans hPowLe, h2.trans hPowLe, h3.trans hPowLe⟩
  size x := by
    have hzs := hN.xs2
    have hRatioNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.xs2.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.hXAux ≤ K.offset26 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.hXAux ≤ K.offset26 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.L_pos.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.offset26 = K.offset26 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hCardLe77⟩ := index_card_bounds_of_rectangle hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_active_layer_weight_le hN)).trans (mul_three_pow_le_pow_of_le hN hY)
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_action_le hN)).trans (mul_three_pow_le_pow_of_le hN hI)
    · exact (sum_prod_le_card_mul_of_sum_le2 _ _ (sum_exception_rate_le hN hS.tau ω)).trans (mul_three_pow_le_pow_of_le hN hCardLe77)

end LayeredChainIndexLaws

theorem layered_chain_index_reduction : chainIndexLawsStatement := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact LayeredChainIndexLaws.of_admissible hN hS

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem le_smul_step_zero {L : Type*} [CompleteValuedLattice L] (c : ℝ≥0) (x : Filtration2 L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul2, Filtration2.zero_step]
    simp
  · rw [Filtration2.smul_step_of_ne_zero hc, zero_div]
    exact h

private theorem le_box_add_step_zero {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := Filtration2.inf_steps_le_add_step x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sum_fin_indicator_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem weight_insert_of_not_mem {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : SignedDigitExpansion dep → ℝ≥0) (c : SignedDigitExpansion dep) (s : Finset (SignedDigitExpansion dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, hBeta21⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem exists_combined_factor_network {A : LocalExpansionData} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : ValueContext A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → IntegerObservable}
    {w : IsPlaneNorm dep → 𝒜 → A.CoordPolynomial} (hR : RepresentationLaws K F w) (hfr : ∀ P, IsFrameAtPrime P w) (x : SignedDigitExpansion dep → A.M.F)
    (r : SignedDigitExpansion dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.WittRepresentable F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (SignedDigitExpansion dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.WittRepresentable F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (SignedDigitExpansion dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [Filtration2.zero_step]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.WittRepresentable F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [weight_insert_of_not_mem (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_box_add_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_abs_scaled_weight_sub_floor_le_one {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : SignedDigitExpansion dep → ℝ≥0) (α : IsPlaneNorm dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_fin_indicator_le_one n (G.SignedDigitExpansion.depth3 α.1))
  obtain ⟨β, hBeta21⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem rectangle_threshold_reduction : RectangleThresholdReduction := by
  intro hSlopeAux hInitialInput hFirstConsequence hStageInput hStageReduction hSecondConsequence A n ι _ _ K dep τ a hN hS V t ht
  have hInit := hInitialInput K dep τ hN hS
  have hR : RepresentationLaws K a.F (K.indexedBlockRow (IsPlaneNorm dep)) := hFirstConsequence K hN a.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hw : ∀ P, IsFrameAtPrime P (K.indexedBlockRow (IsPlaneNorm dep)) := ((hStageInput K).1 (IsPlaneNorm dep)).frame
  have hCardLe77 : Fintype.card (IsPlaneNorm dep) ≤ K.Q ^ 15 := hInit.card.2.2
  have hCardSignedLe : Fintype.card (SignedDigitExpansion dep) ≤ K.Q ^ 15 := by
    have h := hCardLe77
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hNEq8
  have hN1 : 1 ≤ N := hN.one_le_Q_pow 20
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNAddTwoLe : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.hundred_mul_pow_le_pow_nat (i := 20) (j := 21) (by norm_num)
    omega
  have hCardMulLe2 : (Fintype.card (SignedDigitExpansion dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (SignedDigitExpansion dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.hundred_mul_pow_le_pow_nat (i := 15) (j := 16) (by norm_num)
      have := hN.one_le_Q_pow 15
      omega
    calc (Fintype.card (SignedDigitExpansion dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hNAddTwoLe
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num)
  have hCardMulLePow : Fintype.card (SignedDigitExpansion dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardMulLe2.trans (Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num)))
  let r : SignedDigitExpansion dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNPos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.invLogPow 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hYDist⟩ := exists_combined_factor_network hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.invLogPow 60) (hN.errorBound_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hCardMulLePow)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 t) (V.x 0 t) (K.invLogPow 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have hSmul := hR.smul _ _ _ _ _ N hxt
    have hScaled : K.S.StructuralData a.F ((10 : ℕ) * K.π) :=
      ((hStageReduction K hN).2 a.F a.finiteBlockFiltration a.hCoordFamily hCardLe77).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (hSecondConsequence K hN a.F _ _ _ _ _ _ _ _ _ _ _ hScaled hSmul hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (hSlopeAux K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : IsPlaneNorm dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (sum_abs_scaled_weight_sub_floor_le_one N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hCardLe77
    set u := K.invLogPow 10 with hu
    have hu1 : 1 ≤ u := hN.one_le_invLogPow (by norm_num)
    have hLamEq : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.Q_pow_mul_invLogPow (a := 10) (i := 0) (j := 10) rfl, ValueContext.Admissible6.invLogPow_zero]
    have hWeightLe : weightDist K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : weightDist K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.n_mul_kappa_le2
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : IsPlaneNorm dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hLamEq]
        have hQ := hN.qpow_pos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hNMulInv : (N : ℝ) * K.invLogPow 60 = K.invLogPow 40 := by
      rw [hNEq8, Nat.cast_pow]
      exact hN.Q_pow_mul_invLogPow (a := 20) rfl
    have hQPowMul : (K.Q : ℝ) ^ 15 * K.invLogPow 40 = K.invLogPow 25 := hN.Q_pow_mul_invLogPow (a := 15) rfl
    have hCardReal : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardSignedLe
    have hE : ((Finset.univ : Finset (SignedDigitExpansion dep)).card : ℝ) * (N * K.invLogPow 60 + 1) ≤
        K.invLogPow 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hNMulInv, ← hQPowMul]
      have := mul_le_mul_of_nonneg_right hCardReal (by linarith [hN.errorBound_pos 40] : (0 : ℝ) ≤ K.invLogPow 40 + 1)
      linarith
    have hInvFortyLe : K.invLogPow 40 ≤ u := hN.errorBound_antitone (by norm_num)
    have hInvTwentyFiveLe : K.invLogPow 25 ≤ u := hN.errorBound_antitone (by norm_num)
    have hOneLeQPow : 1 ≤ (K.Q : ℝ) ^ 15 := hN.one_le_lam_pow 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_mul_pow_le_pow (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_mul_pow_le_pow (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDistLe : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hOneLeQPow
      have hDistTri : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          weightDist K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.invLogPow 60 + ((Finset.univ : Finset (SignedDigitExpansion dep)).card : ℝ) * (N * K.invLogPow 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hNMulInv] at hDistTri
      rw [hNMulInv] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNPos]
    have hNEq : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hNEq8, Nat.cast_pow]
    rw [hNEq]
    exact hDistLe
  ·
    refine le_smul_step_zero _ _ (hYDist S fun b _ => ?_)
    have h := hS' b
    have hValStep : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.level2 0 (Pi.single b 1) 0) := by
      change A.actOnSub (a.mv 0) _ = _
      rw [a.actOn_zero]
      exact A.act2.one Unit _
    rw [hValStep] at h
    have hl : (0 : ℝ) ≤ (V.level2 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.joinShiftedUnit 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
