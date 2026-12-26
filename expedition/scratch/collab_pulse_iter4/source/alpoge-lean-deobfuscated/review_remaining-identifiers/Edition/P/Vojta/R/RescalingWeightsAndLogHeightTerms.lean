/- Reading edition
Proves positivity, range and integrality facts for admissible rescaling weights, then
shows several weighted log height terms, including Euler characteristic multiples and
regulator terms, are log-ratio definable.
-/

import P.Vojta.R.RectangleParameterLogHeights

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData MatrixRatioRules
open BogomolovMiyaokaYauTheory.HasDefinableGraph (weightedMaxMinor distortionFactor weightedCramerRatio)

namespace LogHeightCombination

section

variable {g J : ℕ} (κ : SpreadIndex g J)

theorem m_pos2 (j : ℕ) : 0 < κ.m j := by
  unfold SpreadIndex.m
  split_ifs <;> omega

theorem m_le_succ (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold SpreadIndex.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem alpha_mem_unitInterval : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold SpreadIndex.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem alpha_scaled_eq_int : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold SpreadIndex.α
  push_cast
  field_simp

theorem abs_three_z_le : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := alpha_mem_unitInterval κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast m_pos2 κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, SpreadIndex.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem exists_int_scaled_three_z : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (m_pos2 κ i) (m_le_succ κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (m_pos2 κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := alpha_scaled_eq_int κ
  push_cast at h' ⊢
  rw [← h, ← h', SpreadIndex.z]
  ring

end

variable {P : Type} [HasSize P] {V : P → Type} (al : AlgebraicClosureRules) (hAtom2 : RatioClosureRules) (tr : LogRatioClosureRules) (mm : matrixHeightRatioRules) (hExtra5 : weightRatioRule)
  {S : P → AuxiliaryParameters2}

include al mm hExtra5 in
theorem weighted_pair_definable {r s M w : P → ℕ} (hr : ShiftChainCondition r) (hs : ShiftChainCondition s) (hM : ShiftChainCondition M) (hw : ShiftChainCondition w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (IsRatioOfValuationSuprema V fun π τ => weightedMaxMinor τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      IsRatioOfValuationSuprema V fun π τ => distortionFactor τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (IsAdmissible8.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      hExtra5 _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem logRatio_int_smul {f} {c : P → ℝ} (hf : IsLogRatioDefinable V f) (hc : ShiftChainCondition c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    IsLogRatioDefinable V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem logRatio_euler_smul {f} (hS : ShiftChainCondition S) (hf : IsLogRatioDefinable V f) : IsLogRatioDefinable V fun π τ => (2 * (S π).g - 2) * f π τ :=
  logRatio_int_smul tr hf (((ShiftChainCondition.const 2).real_mul (shift_chain_condition_g hS).nat_cast_real).real_sub (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, AuxiliaryCoordinates2 (V π) (S π)) (hS : ShiftChainCondition S)

include al hAtom2 tr hS

theorem regulator_term_definable {n : P → ℕ} (hn : ShiftChainCondition n) :
    IsLogRatioDefinable V fun π τ => logSupDividedDifferenceDet τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (hAtom2.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => dividedDifference4 ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (IsAdmissible8.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : ShiftChainCondition fun π => (q π : ℕ) := (hn.comp hρ).of_le2 fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := IsAdmissible8.fin ((htu2 hS).comp hρ)
  refine (hAtom2.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => dividedDifference4 ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((IsAdmissible8.fin hq).arrow2 (IsAdmissible8.fin ((param_r_bounded hS).comp hρ))).abelianProd ((IsAdmissible8.fin hq).arrow2 (fs.abelianProd fs)))
    fun _ _ ρ' hRhoMap σ => hAtom2.atom (al.det (hq.comp hRhoMap) fun _ _ hEntry _ j => ?_)).1
  simp only [Matrix.of_apply, dividedDifference4, AuxiliaryCoordinates2.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm hExtra5

theorem weight_term_definable {J : P → ℕ} (hIndexJ : ShiftChainCondition J) (x : ∀ π, Fin (S π).g × SpreadIndex (S π).g (J π)) :
    IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).candidateWeight (J π) τ.v (x π) := by
  have h1 := regulator_term_definable al hAtom2 tr z hS (ShiftChainCondition.const 1)
  have h2 := regulator_term_definable al hAtom2 tr z hS (param_r_bounded hS)
  have hShiftAdd := hIndexJ.add (ShiftChainCondition.const 1)
  have d {w : P → ℕ} (hw : ShiftChainCondition w) (A) :=
    (weighted_pair_definable al mm hExtra5 (dim_bounded hS hw) (htu2 hS) (param_M_bounded hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := double_threshold_log_ratio al hAtom2 tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : IsLogRatioDefinable V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (hAtom2.mul (hAtom2.mul (hAtom2.mul (hAtom2.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (param_n0_bounded hS) fun π => ((z π).c (x π).1).B)) (d (param_n1_bounded hS) fun π => ((z π).c (x π).1).C))
      (d (shift_chain_condition_weight_pred hS) fun π => ((z π).c (x π).1).D)) (d (index_succ_bounded hS) fun π => ((z π).c (x π).1).E))
  have hTrace : IsLogRatioDefinable V fun π τ => localContribution2 τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (hAtom2.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have hAlphaSmul := tr.smul (c := fun π => (x π).2.α) _ hTrace ((ShiftChainCondition.const 1).of_abs_le3 fun π =>
    abs_le.2 ⟨by linarith [(alpha_mem_unitInterval (x π).2).1], (alpha_mem_unitInterval _).2⟩) hShiftAdd fun π => ⟨by omega, _, alpha_scaled_eq_int _⟩
  have hZSmul := tr.smul (c := fun π => 3 * (x π).2.z) _ hTrace
    (((ShiftChainCondition.const 3).mul (dim_bounded hS (.const 2))).nat_cast_real.of_abs_le3 fun π => abs_three_z_le _)
    ((hShiftAdd.pow (.const 2)).mul hShiftAdd.factorial2) fun π => ⟨by positivity, exists_int_scaled_three_z _⟩
  have hDetBound := thickening_log_ratio al hAtom2 tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) hShiftAdd
    fun π => m_le_succ _
  exact tr.add (tr.add (logRatio_euler_smul tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 hAlphaSmul)) h2) h1)) hZSmul)
    (logRatio_int_smul tr (tr.add c2 hDetBound) (shift_chain_condition_A hS).nat_cast_real fun π => ⟨(S π).A, by simp⟩)

theorem total_weight_definable {J : P → ℕ} (hIndexJ : ShiftChainCondition J) : IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).minWeight2 (J π) τ.v :=
  have d := dim_bounded hS (ShiftChainCondition.const 2)
  tr.min (logRatio_euler_smul tr hS (regulator_term_definable al hAtom2 tr z hS (param_r_bounded hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).candidateWeight (J π) τ.v x)
      ((IsAdmissible8.fin (shift_chain_condition_g hS)).abelianProd ((IsAdmissible8.fin (d.add (.const 1))).abelianProd
        (((IsAdmissible8.fin d).arrow2 (IsAdmissible8.fin (hIndexJ.add (.const 1)))).abelianProd (IsAdmissible8.fin (hIndexJ.add (.const 2))))))
      fun _ _ ρ hρ x => weight_term_definable al hAtom2 tr mm hExtra5 (fun π => z (ρ π)) (hS.comp hρ) (hIndexJ.comp hρ) x)

end LogHeightCombination

open LogHeightCombination in
theorem log_height_combination : layoutRuleStatement := fun al hAtom2 tr mm hExtra5 _ _ _ S z _ hS hIndexJ =>
  tr.sub (tr.add
    (logRatio_int_smul tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (total_weight_definable al hAtom2 tr mm hExtra5 z hS hIndexJ)
      (((shift_chain_condition_m hS).nat_cast_real.real_mul ((shift_chain_condition_m hS).nat_cast_real.real_sub (.const 1))).real_div_const 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (weighted_pair_definable al mm hExtra5 (dim_bounded hS (shift_chain_condition_m hS)) (htu2 hS) (param_Mprime_bounded hS) (shift_chain_condition_m hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).xiPrime3).1))
    (tr.log (weighted_pair_definable al mm hExtra5 (shift_chain_condition_g hS) (htu2 hS) (param_M1_bounded hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end ArithmeticCore.Vojta
