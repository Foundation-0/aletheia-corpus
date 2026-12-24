/- Reading edition
Combines local estimates, number field order and height formulas, polynomial bounds and a
monotonicity hypothesis to derive the stated arithmetic estimate.
-/

import P.Arithmetic.E.ExplicitAbcPlaceThresholds
import P.Arithmetic.C.CombinedLocalHeightSumBounds

open scoped BigOperators
open Classical
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

open PeriodCoverReduction AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem height_estimate_of_local_bounds : PeriodCoverReduction := by
  intro h2 hloc hcc hfin hinf hsum hBounds hHeights hmono F _ _ x θ a b r hr hb hθ hTheta2 hineq
  have hTwoLe : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ primeDivisors a b habc ↔ a * b * (a + b) ∈ v.asIdeal := mem_primeDivisors a b habc
  have hSum := hsum F x θ a b (primeDivisors a b habc) (top a b) (orderExcess a b) (low a b) hb hS
    (fun v _ => ⟨order_le_order_top a b v, valuation_top_eq_add_excess a b v⟩) (low_le a b)
  dsimp only at hSum
  obtain ⟨A1, A2, hA1Bound, hA2Bound, hAPos⟩ := hSum
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hMassNonneg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have hbNe : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have hSumNe : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have hValLe : ∀ v, ∀ i, primeMultiplicity2 v (![a, b, a + b] i) ≤ primeMultiplicity2 v (a * b * (a + b)) := by
    intro v i
    rw [order_mul11 v (mul_ne_zero ha0 hbNe) hSumNe, order_mul11 v ha0 hbNe]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, orderExcess a b v ≤ primeMultiplicity2 v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (hValLe v _)
  have hExcessNonneg : 0 ≤ ∑ v ∈ primeDivisors a b habc, (orderExcess a b v : ℝ) * mass2 v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hMassNonneg v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have hExcessLe : ∑ v ∈ primeDivisors a b habc, (orderExcess a b v : ℝ) * mass2 v ≤
        ∑ v ∈ primeDivisors a b habc, (primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (hMassNonneg v)
    have h1 : (finrank ℚ F : ℝ) * (3 * StatementData.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := power_pos2 r (by omega)
  have hk := fifty_mul_power_mul_factor_le_cutoff r (by omega)
  have hThetaNonneg : 0 ≤ θ := le_trans (logHouse_nonneg2 a) hb.le.1
  choose t ht using exists_growth_function2 hcc hTwoLe hfin hinf hb h4 (primeDivisors a b habc) hS
  refine ⟨⟨θ, lossWeight r, trivialAbelianVariety a b t, (fun f => f.constraintPolynomial), (fun f => f.lead ^ power2 r),
      (fun f => power2 r * f.leadWeight), (fun f ψ => ∏ s, f.tripleForm s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.formWeight s), use hcc hTwoLe θ a b (primeDivisors a b habc) t,
      primeDivisors a b habc, weightLevelSet hcc hTwoLe a b, up hcc hTwoLe θ a b t, (fun v => .inr (low a b v)),
      infinitePlaceDefect hcc hTwoLe θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, linear_bound_le_cutoff r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (hBounds r (power2 r) (representationSize r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨constant_jet_of_mem_different_radical h2 hloc hb.mem.1, by simpa [trivialAbelianVariety, lossWeight] using hb.le.1⟩
      · exact ⟨constant_jet_of_mem_different_radical h2 hloc hb.mem.2, by simpa [trivialAbelianVariety, lossWeight] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [trivialAbelianVariety, lossWeight] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(hBounds r (power2 r) (representationSize r) f hT hk).2.1, ?_⟩
    rw [aeval_eq_local_of_rename_fixed a b t f (rename_relationPoly f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(hBounds r (power2 r) (representationSize r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (aeval_lead_ne_zero θ a b t (ht f).1)
    · rw [map_pow]
      calc logHouse (aeval (trivialAbelianVariety a b t) f.lead ^ power2 r) ≤ power2 r * logHouse (aeval (trivialAbelianVariety a b t) f.lead) := log_house_pow_le10 _ _
        _ ≤ power2 r * (f.leadWeight * θ) := by gcongr; exact log_house_aeval_lead_le θ a b t (ht f).1 hThetaNonneg
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(hBounds r (power2 r) (representationSize r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (logHouse_prod_le_sum2 _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, aeval_eq_local_of_rename_fixed a b t f (rename_tripleForm2 f s)]
    refine (log_house_pow_le10 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v hWitness ψ hψ
    show _ ∈ v.asIdeal ^ ⌈placeThreshold hcc hTwoLe θ a b t (weightLevelSet hcc hTwoLe a b v) (.inl v)⌉₊
    generalize hf : weightLevelSet hcc hTwoLe a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨hWitness, hf⟩
    have hNonzero : ∀ s, aeval (localAssignment a b (t f)) (f.tripleForm s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply mem_ideal_pow_of_le_order
    have heq : aeval (trivialAbelianVariety a b t) (∏ s, f.tripleForm s ^ (ψ s : ℕ)) =
        ∏ s, aeval (localAssignment a b (t f)) (f.tripleForm s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aeval_eq_local_of_rename_fixed a b t f (rename_tripleForm2 f s)]
    rw [heq, order_prod2 v _ _ (fun s => pow_ne_zero _ (hNonzero s))]
    simp only [order_pow5 v (hNonzero _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (infinitePlaceDefect hcc hTwoLe θ a b t v + _) ≤ _
    unfold infinitePlaceDefect
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have hNonzero : ∀ s, ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (hNonzero s)
    have heq : aeval (trivialAbelianVariety a b t) (∏ s, RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (localAssignment a b (t (.inr j))) (RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aeval_eq_local_of_rename_fixed a b t _ (rename_tripleForm2 _ s)]
    have hlead : RelationIndex3.lead (Sum.inr j : RelationIndex3 r) = RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) 5 := by
      simp [RelationIndex3.lead, RelationIndex3.scaleParameter, RelationIndex3.shift, RelationIndex3.e, RelationIndex3.tripleForm]
    have heq' : aeval (trivialAbelianVariety a b t) (RelationIndex3.lead (Sum.inr j : RelationIndex3 r) ^ power2 r) =
        aeval (localAssignment a b (t (.inr j))) (RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) 5) ^ power2 r := by
      rw [map_pow, aeval_eq_local_of_rename_fixed a b t _ (rename_lead _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have hLogEq : ∀ s, Real.log (v ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.tripleForm (Sum.inr j : RelationIndex3 r) s) : 𝓞 F) : F)) =
        RelationIndex3.formWeight (Sum.inr j : RelationIndex3 r) s * θ - placeOrders θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [hLogEq]
    have hlo : RelationIndex3.leadOrder (Sum.inr j : RelationIndex3 r) (placeOrders θ a b t (.inr j) (.inr v)) = placeOrders θ a b t (.inr j) (.inr v) 5 := by
      simp [RelationIndex3.leadOrder, RelationIndex3.e]
    have hCastEq : (RelationIndex3.leadWeight (Sum.inr j : RelationIndex3 r) : ℝ) = RelationIndex3.formWeight (Sum.inr j : RelationIndex3 r) 5 := by
      simp [RelationIndex3.leadWeight, RelationIndex3.shift, RelationIndex3.e, RelationIndex3.formWeight, RelationIndex3.lossWeight]
    rw [hlo]
    push_cast
    rw [hCastEq]
    have h2 : ∑ s, (ψ s : ℝ) * (RelationIndex3.formWeight (Sum.inr j : RelationIndex3 r) s * θ - placeOrders θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * RelationIndex3.formWeight (Sum.inr j : RelationIndex3 r) s) * θ - ∑ s, (ψ s : ℝ) * placeOrders θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : logRootDiscriminant F ≤ θ := by
      have h := hb.le.2.2.2
      unfold taylorJetHeightBound at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact combined_local_height_sum_le _ hMassNonneg (fun v => by positivity) (low_log_deficit_nonneg hcc hTwoLe θ a b _ t ht)
      (fun v hWitness => up_le_mul_order_add_weight hcc hTwoLe θ a b _ t ht v hWitness (one_le_order_of_mem_prime v habc ((hS v).1 hWitness)) (hex v))
      (abs_infinite_threshold_excess_le hcc hTwoLe θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) hA1Bound hAPos hR h4
      (by exact_mod_cast power_pos2 r (by omega)) (by positivity) hd.le (power_quadratic_le_cube r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (low_log_deficit_nonneg hcc hTwoLe θ a b _ t ht v)
    have hT' : (power2 r : ℝ) = 100000 * r := by unfold power2; push_cast; ring
    have hF := Finset.sum_le_sum fun v hWitness => mul_le_mul_of_nonneg_right
      (finite_threshold_excess_lower_bound hcc hTwoLe θ a b (primeDivisors a b habc) t ht v hWitness) (hMassNonneg v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (infinite_threshold_excess_lower_bound hcc hTwoLe θ a b (primeDivisors a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ primeDivisors a b habc, (chosenTransferCost hcc hTwoLe a b v : ℝ) * mass2 v ≤
        r * ∑ v ∈ primeDivisors a b habc, ((min (orderExcess a b v) 1 : ℕ) : ℝ) * mass2 v +
        (r + 2) * ∑ v ∈ primeDivisors a b habc, (differentOrder v : ℝ) * mass2 v + ∑ v ∈ primeDivisors a b habc, (orderExcess a b v : ℝ) * mass2 v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ primeDivisors a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (chosen_scale_spec hcc hTwoLe a b v).2.2 : (r : ℝ) * (chosenTransferCost hcc hTwoLe a b v : ℝ) ≤
          r * ((min (orderExcess a b v) 1 : ℕ) : ℝ) + (r + 2) * (differentOrder v : ℝ) + (orderExcess a b v : ℝ)) (hMassNonneg v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set weightSum := ∑ v ∈ primeDivisors a b habc, (orderExcess a b v : ℝ) * mass2 v with hBlockDef
    set weightedOrderSum := ∑ v ∈ primeDivisors a b habc, (primeMultiplicity2 v (![b, a, a] (top a b v)) : ℝ) * mass2 v with hJointDef
    set SL := ∑ v ∈ primeDivisors a b habc, (chosenTransferCost hcc hTwoLe a b v : ℝ) * mass2 v with hSLDef
    set valSum := ∑ v ∈ primeDivisors a b habc, (primeMultiplicity2 v (a * b * (a + b)) : ℝ) * mass2 v with hProdDef2
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with hPPDef
    have G := abc_height_linear_combination r (finrank ℚ F) (StatementData.ht x) θ (StatementData.logarithmicRadical2 x) (logRootDiscriminant F) _ _ _ _ _ _ _ hr' hd hθ hTheta2 hineq
      hExcessNonneg hP hL hA2Bound hAPos A1 A2 hA1Bound
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value weightSum weightedOrderSum SL valSum PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P hPMem hP
    have hPower := combined_span_mono r (by omega)
    have hPowLtP : power2 r * degreeBound14 r < p := by have := power_mul_factor_add_one_le_cutoff r (by omega); omega
    have hp2 : p ≠ 2 := by have := power_mul_factor_add_one_le_cutoff r (by omega); unfold power2 at this hPowLtP; omega
    have hPMem2 : P ∈ weightAtMost p _ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 3 := by
      have h3 := (hHeights p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := exponent_lt_cutoff r (by omega) (.inr 0 : RelationIndex3 r); omega) (hPMem 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := pow_mem_weight_le hPMem2 (power2 r)
      rw [mem_weightAtMost_iff] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (power2 r : ℝ) * 3 ≤ representationSize r := by exact_mod_cast (by
          have hThreeLe : 3 ≤ degreeBound14 r := by unfold degreeBound14; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := power_mul_factor_add_one_le_cutoff r (by omega)
          have := Nat.mul_le_mul_left (power2 r) hThreeLe
          omega : power2 r * 3 ≤ representationSize r)
      exact_mod_cast this
    · have hO := hHeights p r f {w : IndexSet F // IsSelectedPlace hcc hTwoLe a b (primeDivisors a b habc) f w}
        (fun w => placeOrders θ a b t f w.1) (fun w => adjustedPlaceThreshold hcc hTwoLe θ a b t f w.1) (B f.tripleIndex) (A f.tripleIndex) hp2
        (by have := exponent_lt_cutoff r (by omega) f; omega) (hPMem _) (fun w => order_conditions_at_selected_place hcc hTwoLe θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (Constraint r) (RelationIndex3 r) {w : IndexSet F // IsSelectedPlace hcc hTwoLe a b (primeDivisors a b habc) f w} (lossWeight r)
        (fun f => f.constraintPolynomial) f.tripleForm f.formWeight (fun w => placeOrders θ a b t f w.1) (degreeBound14 r) (power2 r) (representationSize r)
        (250000 * r + 1 + power2 r * f.leadWeight) (f.leadWeight + 5 / 2 + 1 / (2 * p))
        (fun w => f.leadOrder (placeOrders θ a b t f w.1) + adjustedPlaceThreshold hcc hTwoLe θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * placeOrders θ a b t f w.1 1) f.lead P (use hcc hTwoLe θ a b (primeDivisors a b habc) t f)
        (fun w s => (order_conditions_at_selected_place hcc hTwoLe θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (hBounds r (power2 r) (representationSize r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ hPower ?_
      · have hp' : (power2 r : ℝ) < p := by exact_mod_cast hPowLtP.trans_le' (Nat.le_mul_of_pos_right _ (by unfold degreeBound14; positivity))
        have h1 : (power2 r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ power2 r)])]; linarith
        have hT' : (power2 r : ℝ) = 100000 * r := by unfold power2; push_cast; ring
        have e1 : (power2 r : ℝ) * (f.leadWeight + 5 / 2 + 1 / (2 * p)) =
            power2 r * f.leadWeight + 250000    * r + power2 r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have hNonneg := (order_conditions_at_selected_place hcc hTwoLe θ a b _ t ht f w hw).nonneg 1
        have hp' : (power2 r : ℝ) ≤ p := by
          exact_mod_cast (hPowLtP.trans_le' (Nat.le_mul_of_pos_right _ (by unfold degreeBound14; positivity))).le
        have hPowPos : (0 : ℝ) < power2 r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * power2 r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (power2 r : ℝ) * ((1 / 2 - 1 / (2 * power2 r)) * placeOrders θ a b t f w 1) ≤
            power2 r * ((1 / 2 - 1 / (2 * p)) * placeOrders θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hNonneg) hPowPos.le
        unfold placeThreshold
        simp only at h
        nlinarith [key, h]

end ArithmeticCore.Flat.ExplicitAbc
