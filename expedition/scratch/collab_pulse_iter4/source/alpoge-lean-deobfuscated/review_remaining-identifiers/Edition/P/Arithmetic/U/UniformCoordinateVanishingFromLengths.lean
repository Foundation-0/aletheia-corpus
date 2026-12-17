/- Reading edition
Combines lower bounds on atom thresholds, admissibility of vertex weights and explicit
scale estimates to derive a coordinate vanishing criterion from good prime length
witnesses.
-/

import P.Arithmetic.G.GridExtensionLengthEstimates
import P.PolynomialCriteria.A.AmplifiedCoordinateVanishingBound
import P.Arithmetic.W.WellFormedRuleComponentBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial PrimeBounds ArithmeticCore.E ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable [Size2] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem every_atom_threshold_stage_rule_K (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ errorThreshold2 k s) (x : RuleParameters ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))))
    (hP : P.everyAtom (atomThresholdAtLeast a)) : ((stageRule2 κ n x i P).K (.inl ())).everyAtom (atomThresholdAtLeast a) := by
  have h0 := StageExpressionBounds.complex_equality_nonneg (s := s) hk
  have two : a ≤ 2 * errorThreshold2 k s := by linarith
  refine (LatticeExpression.everyAtom_supList ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold stageGridConstraint
  refine (LatticeExpression.everyAtom_supList ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem prefixExpression_atoms_above2 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ errorThreshold2 k s) (x : RuleParameters ι φ s k) :
    ∀ j : ℕ, (stageExpression2 κ n x j).everyAtom (atomThresholdAtLeast a)
  | 0 => ha
  | j + 1 => by
    rw [StageExpressionBounds.stageExpression_succ]
    split_ifs with h
    · exact ⟨prefixExpression_atoms_above2 hk ha x j, every_atom_threshold_stage_rule_K hk ha x ⟨j, h⟩ _ (prefixExpression_atoms_above2 hk ha x j)⟩
    · exact prefixExpression_atoms_above2 hk ha x j

theorem tuple_vertex_weights_admissible (hk : 1 ≤ k) (he : 0 ≤ e) (hErrorBound : (2 * s + 8) * e ≤ errorThreshold2 k s) (x : RuleParameters ι φ s k) :
    rulesWeightAdmissible (ruleSystem ι κ φ n s k x) (vertexError e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ errorThreshold2 k s := le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) hErrorBound
  obtain ⟨h₁, h₂⟩ := stage_vertex_error_bounds (ι := ι) (B := vertexInputBound ι n s k) he i
  have one : (1 : ℝ) ≤ Size2.sz k := by exact_mod_cast (show 1 ≤ Size2.sz k by have := Size2.hundred_le_lam k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans (by linarith [StageExpressionBounds.complex_equality_le_one (s := s) hk]) one), two,
    every_atom_threshold_stage_rule_K hk two x i _ (prefixExpression_atoms_above2 hk two x i)⟩

theorem stage_length_bound_of_grid_span2 (span : hTwoLeC) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : ScaleBounds3 ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ}
    {len : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) → LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Size2.sz k < p) (hN : (Size2.sz k : ℝ) ≤ N) (hCubeLe15 : N ^ 3 ≤ p) (hy : IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (hErrorBound : (2 * s + 8) * e ≤ errorThreshold2 k s)
    (attachUnit : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / errorThreshold2 k s) ≤ Size2.sz k)
    (additionLawsExistIff : AdmissibleLength p (coordinateDepth ι κ φ n s) N e (Size2.sz k) y' len) {x : RuleParameters ι φ s k}
    {dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (hDimPos : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (hGap2 : DegreeBalance x dq)
    (hR : satisfiesRuleBounds (ruleSystem ι κ φ n s k x) (vertexError e) len dp (2 * e) (1 / (Size2.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hConstantCase2 : ApproximatesRuleData x g τ γ) : wittVanishingCondition n s k p z ρ u g τ γ := by
  intro F hF
  by_contra hNonzero
  obtain ⟨i, hi, G, hG, hGSpec⟩ := exists_stage_eval_ne_zero_of_null p _ τ γ _ _ s F hF hNonzero
  have hk : 1 ≤ k := hn.trans_le hnk
  have hNPos : 0 < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)) hN
  have three : 3 * e ≤ errorThreshold2 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) hErrorBound
  let i' : Fin s := ⟨i, hi⟩
  have hMain := final_assembly_holds translated_monotone_statement_holds weighted_rule_statement_holds copied_substitution_weight_bounds substitution_statement_holds frobenius_power_statement_holds constant_tuple_expression_membership ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' hConstantCase2
    (fun c => (hρ c).1) hu hp hN hCubeLe15 hy i' (fun _ => G) (fun _ => hG)
  have hEvY : ev (PrimeFieldClosure p) (coordinateDepth ι κ φ n s) (integerWittPoint p (PrimeFieldClosure p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [eval_copy_index_of_mod_eq p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hGSpec
  obtain ⟨-, ok, short, -⟩ := LiftedConstraints.isWindowWeight.rule_component_bounds_of_wellFormed _ ((tuple_rule_systems_well_formed ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := additionLawsExistIff.lower (.inr (.inl i')) (stageSlots2 κ i') _ (leftConstraintExpr κ n x i') _ ⟨_, StageExpressionBounds.unit_mem_cover i'⟩
    (stage_vertex_error_bounds (ι := ι) (B := vertexInputBound ι n s k) he i').1 ok short hEvY fun R hR => hMain R
      (mem_indicator_and_unit_weight_of_below3 p _ (stageSlots2 (ι := ι) (φ := φ) κ i') hNPos.le (three.trans (complex_equality_le_stage_error hL.pos _)) hR).1
      (mem_indicator_and_unit_weight_of_below3 p _ (stageSlots2 (ι := ι) (φ := φ) κ i') hNPos.le (three.trans (complex_equality_le_tail_offset_bound k s _)) hR).2
  exact low.not_gt (stage_vanishing_of_near_integer span hL hk hn hρ hu hp hNPos hy he hErrorBound attachUnit additionLawsExistIff hDimPos hGap2 hR i')

theorem coordinate_vanishing_of_good_prime_length (span : hTwoLeC) {Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : ScaleBounds3 ι κ φ n s k) (he : 0 ≤ e)
    (hErrorBound : (2 * s + 8) * e ≤ errorThreshold2 k s) (attachUnit : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / errorThreshold2 k s) ≤ Size2.sz k)
    (hF : ∀ x : RuleParameters ι φ s k, (ruleSystem ι κ φ n s k x).WellFormed → (∀ l, (ruleSystem ι κ φ n s k x).τ l ≤ 1) →
      rulesWeightAdmissible (ruleSystem ι κ φ n s k x) (vertexError e) e → goodPrimeLength (ruleSystem ι κ φ n s k x) (vertexError e) e Q Q) :
    coordinateVanishingCriterion ι κ φ n s k ((Q + 1) * Size2.sz k) ((Q + 1) * Size2.sz k) := by
  intro J pl w g τ γ M hBoundLeJ hτ hGammaSpec hM hMSpec
  have hs := hL.le
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := tuple_rule_systems_well_formed ι κ φ n s k hι hκ hφ hn hnk hL
  have hOneLeSize : 1 ≤ Size2.sz k := le_trans hOneLeK hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hOneLeSize) hBoundLeJ
  obtain ⟨x, hA, hG, -⟩ := weight_selection_statement_holds ι φ s k hι hφ hOneLeK hs g τ γ (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hGammaSpec j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hGammaSpec j hj).1 f).2.2.2]⟩, (hGammaSpec j hj).2.2.1, (hGammaSpec j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((ruleSystem ι κ φ n s k x).k : ℝ) * J :=
    hMSpec.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  have hQLeJ : (Q : ℝ) ≤ J := by
    refine le_trans ?_ hBoundLeJ
    exact_mod_cast (show Q ≤ (Q + 1) * Size2.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hOneLeSize))
  obtain ⟨q, hq, hqProp, hqBound, hqRel⟩ := hF x (hwf x) (tuple_weights_at_most_one ι κ φ n s k x hOneLeK) (tuple_vertex_weights_admissible hOneLeK he hErrorBound x) J hQLeJ M hM hM'
  refine ⟨q, hq, hqProp, hqBound, ?_⟩
  intro y ex ρ hy2 hρ hRhoSpec
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hkLe, hCubeLe15, hPrimeSpec⟩ := hqRel _ _
    (combined_height_bound2 integer_polynomial_eval_height_bound ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x hBoundLeJ hτ
      (fun j hj => ⟨(hGammaSpec j hj).1, (hGammaSpec j hj).2.1⟩) hqProp hy2 (fun i => (hρ i).1) hRhoSpec hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hzRel⟩ := relations_pow_dvd_eval ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) hRhoSpec hz
  obtain ⟨len, additionLawsExistIff, rules⟩ := hPrimeSpec _ hrep
  exact stage_length_bound_of_grid_span2 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hzRel c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hOneLeK) hkp hkLe hCubeLe15 (fun _ _ => Int.ModEq.refl _) he hErrorBound attachUnit additionLawsExistIff
    (dq := fun i f => integerLogHeight (w i f) / J) (fun _ _ => rfl) hG rules hA

end ArithmeticCore.ConstantTuple2.CoordinateVanishing

namespace ArithmeticCore.PrimeBounds
open ConstantTuple2 ConstantTuple2.CoordinateVanishing
open ConstantTuple2.Sized2 (quartic_sum_le_two_mul_add_two_pow_four geometric_factor_le_pow)

theorem mul_inv_le_of_le {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (inputScale s k : ℝ)) ≤ errorThreshold2 k s := by
  have q := quartic_sum_le_two_mul_add_two_pow_four k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 := Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ inputScale s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by rw [inputScale, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [theta_eq_inv_nat k s hk, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by unfold inputScale; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem combined_error_le_geometric {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / errorThreshold2 k s) ≤ AbcCriteria.amplificationFactor a s n k := by
  have q := quartic_sum_le_two_mul_add_two_pow_four k
  have hX := geometric_factor_le_pow (s := s) hk le_rfl
  rw [theta_eq_inv_nat k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤ AbcCriteria.amplificationFactor a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize AbcCriteria.amplificationFactor a s n k = R at h
  exact_mod_cast h

theorem lengthToSelectionReduction_holds : lengthToSelectionReduction := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  letI := AbcCriteria.amplifiedSize2 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have hConfig : ScaleBounds3 ι κ φ n s k :=
    AbcCriteria.scale_bounds_of_power_size hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (PolynomialElimination.gridBound (Fintype.card ι) n (depthScaleCeiling k s)) (dimensionDepthBound (Fintype.card ι) n (depthScaleCeiling k s)))
  have four : 4 ≤ inputScale s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine coordinate_vanishing_of_good_prime_length (AbcCriteria.amplified_grid_extension a s n hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hConfig
    (by positivity) (mul_inv_le_of_le hk hs) (combined_error_le_geometric hk a s n)
    fun x wf hτ sp => hF _ _ ((2 * s + 3) * a) (inputScale s k) wf hτ ?_ four sp
  show Fintype.card (AuxiliaryBounds ι κ φ s) ≤ _
  exact AbcCriteria.card_field_construction_le hι hκ hφ ha

end ArithmeticCore.PrimeBounds
