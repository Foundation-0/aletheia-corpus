/- Reading edition
Collects null-space filtration facts, evaluation under congruent points, threshold and
margin bounds, coordinate counts and positive truncated dimension, then combines relative
gain estimates to establish the Witt vanishing condition.
-/

import P.Arithmetic.I.InertiaArgumentStepStatementsPart2
import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
import P.CoordinateModels.W.WittPolynomialEvaluationAndDerivatives
import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks
import P.CoordinateModels.W.WittCoordinateVariableCoefficients

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem null_succ_eq_sup_stage_submodule3 (p : ℕ) [Fact p.Prime] (r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U (j + 1) = null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U j ⊔ stageSubmodule p n k r τ γ U j :=
  rfl

theorem exists_stage_eval_ne_zero_of_null (p : ℕ) [Fact p.Prime] (r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) (w : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p)) :
    ∀ (j : ℕ) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n), F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U j →
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ stageSubmodule p n k r τ γ U i, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNonzero => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNonzero (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNonzero => by
    rw [null_succ_eq_sup_stage_submodule3] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hNonneg6 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNonzero (by rw [map_add, h, hNonneg6, add_zero])
      obtain ⟨i, hi, G, hG, hRank6⟩ := exists_stage_eval_ne_zero_of_null p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hRank6⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hNonneg6⟩

theorem eval_copy_index_of_mod_eq (p : ℕ) [Fact p.Prime] (y : AuxiliaryBounds ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) (copyIndex (κ := κ) (φ := φ) (s := s) p n F) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F := by
  unfold copyIndex ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_integer_family_of_mod_eq (p := p) (S := PrimeCoordinates.PrimeFieldClosure p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact AdditionPullback.truncate_eq_iff_coeff.1 ht v.1.2 v.2

private theorem coordinate_depth_le_n2 (hn : 0 < n) (l : AuxiliaryBounds ι κ φ s) : coordinateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | leftCase | rightCase | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem auxiliary_offset_nonneg2 (k s j : ℕ) : 0 ≤ growthScale k s j := by
  unfold growthScale quadraticFactor hEvalAux7
  split_ifs
  · exact le_rfl
  · positivity

theorem epsilon_nonneg (k : ℕ) : 0 ≤ hEvalAux7 k := by
  unfold hEvalAux7; positivity

theorem complex_equality_le_stage_error {k s : ℕ} (hθ : 0 < errorThreshold2 k s) (j : ℕ) : errorThreshold2 k s ≤ stageError k s j := by
  unfold stageError
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem complex_equality_le_tail_offset_bound (k s j : ℕ) : errorThreshold2 k s ≤ tailOffsetBound k s j := by
  unfold tailOffsetBound
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => auxiliary_offset_nonneg2 k s i))
  unfold quadraticFactor; positivity

theorem stage_growth_factor_mono2 {k s i j : ℕ} (hij : i ≤ j) : baseSet2 k s i ≤ baseSet2 k s j := by
  unfold baseSet2
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (auxiliary_offset_nonneg2 k s 1) (epsilon_nonneg k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * hEvalAux7 k) := div_nonneg (sq_nonneg _) (by have := epsilon_nonneg k; positivity)
  linarith

private theorem sz_cast_pos (k : ℕ) : (0 : ℝ) < Size2.sz k := by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem stage_slots_last_eq_univ2 (hs : 0 < s) : stageSlots2 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | leftCase | rightCase | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := rightCase.1.isLt; simp only; omega)
  · trivial


theorem card_witt_coord_idx_le3 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (CoordIndex (coordinateDepth ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : CoordIndex (coordinateDepth ι κ φ n s) ≃ Σ l, Fin (coordinateDepth ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, coordinateDepth, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_truncated_dual_pos2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N := by
    rw [mem_weight_lt_iff]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [indexWeight] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_indicator_and_unit_weight_of_below3 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : CoordPolynomial K dep} (hR : R ∈ weightBelow p dep K 1 (θ * N)) :
    R ∈ weightAtMost p dep K (indicatorWeight2 T) (μ * N) ∧ R ∈ weightAtMost p dep K 1 (μ * N) := by
  have hThetaMulLe : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_weightAtMost_iff]
    intro a ha
    have h1 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
      indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith [(mem_weight_lt_iff.1 hR) a ha]
  · rw [mem_weightAtMost_iff]
    intro a ha
    linarith [(mem_weight_lt_iff.1 hR) a ha]
end count

section IndexSection2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem integer_witt_point_congr_of_near_integer2 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ)
    (hc : IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ stageSlots2 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ n s l] := by
  intro l hl
  have key : vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) l = vertexInput (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | leftCase | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [vertexInput, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (coordinate_depth_le_n2 hn l)) h

theorem witt_vanishing_from_stage_bounds2 : WittVanishingFromStageBounds := by
  intro h1 hOneAux h1f h2 hGrowth hAux ι κ φ _ _ _ n s k hι hκ hφ hEnergyNonneg hnk hLocalBound z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    hCubeLe15 hcong hDimPos hGap2 hRuleCount hConstantCase2 F hF
  by_contra hNonzero
  obtain ⟨i, hi, G, hG, hRank6⟩ := exists_stage_eval_ne_zero_of_null p _ τ γ _ _ s F hF hNonzero
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hLocalBound.le
  have hθ := hLocalBound.pos
  have hCount := hLocalBound.count
  have hSizeLower : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size2.sz k := by
    have := Size2.hundred_le_lam k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNPos : 0 < N := lt_of_lt_of_le (sz_cast_pos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiLeL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have hGrowthApp := hGrowth ι κ φ n s k hι hκ hφ hEnergyNonneg hnk hLocalBound z ρ u g τ γ x p N y' hConstantCase2 (fun c => (hρ c).1) hu hp hN hCubeLe15
    hcong i' (fun _ => G) (fun _ => hG)
  have hEvalAtL : ev (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inr (.inl L))))
      (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [eval_copy_index_of_mod_eq p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hRank6
  have hE := hOneAux p (coordinateDepth ι κ φ n s) N y' (.inr (.inl L)) (errorThreshold2 k s) (leftConstraintExpr κ n x i')
    (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := φ) (s := s) p n G) hEvalAtL hθ
    (fun R hR => hGrowthApp R
      (mem_indicator_and_unit_weight_of_below3 p _ (stageSlots2 (ι := ι) (φ := φ) κ i') hNPos.le (complex_equality_le_stage_error hθ _) hR).1
      (mem_indicator_and_unit_weight_of_below3 p _ (stageSlots2 (ι := ι) (φ := φ) κ i') hNPos.le (complex_equality_le_tail_offset_bound k s _) hR).2)
  have hL : (LatticeExpression.atom (Constraint.t (.inr (.inl L)) Finset.univ (errorThreshold2 k s)) :
      LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) = stageConstraint κ n L := by
    simp only [stageConstraint, L, stage_slots_last_eq_univ2 hs]
  rw [hL] at hE
  have hAuxApp := hAux h1 h1f h2 ι κ φ n s k hι hκ hφ hEnergyNonneg hnk hLocalBound z ρ u x p N y' dp dq hρ hu hp hN hCubeLe15 hcong
    hDimPos hGap2 hRuleCount i'
  have hStageLeLast : expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i') ≤ expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n L) := by
    have hsub : stageSlots2 (ι := ι) (φ := φ) κ i' ⊆ stageSlots2 (ι := ι) (φ := φ) κ L := by
      rw [show stageSlots2 (ι := ι) (φ := φ) κ L = Finset.univ from stage_slots_last_eq_univ2 hs]; exact Finset.subset_univ _
    have hCoordComparison := h1f p (coordinateDepth ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (stageSlots2 (ι := ι) (φ := φ) κ i') (stageSlots2 (ι := ι) (φ := φ) κ L)
      (errorThreshold2 k s * N) (integer_witt_point_congr_of_near_integer2 p hEnergyNonneg z ρ u y' hcong i' L hiLeL) hsub
    exact fun Q hQ => hCoordComparison hQ
  have hStageComparison := h1 p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n L) (stageConstraint κ n i') (leftConstraintExpr κ n x i')
  have hAppliedBound := hStageComparison.2.2.2.2.1 hStageLeLast
  have hPowerBound := hStageComparison.2.2.2.2.2.1
  have hcard := card_witt_coord_idx_le3 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (CoordIndex (coordinateDepth ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hSizeLower)).trans hN
  have hR := scaled_dual_finrank_le_weight_lt (p := p) (dep := coordinateDepth ι κ φ n s) (K := PrimeCoordinates.PrimeFieldClosure p) hθ hNPos hb
  have hD := finrank_truncated_dual_pos2 p (coordinateDepth ι κ φ n s) hNPos
  have hHalfPowCardLe : (errorThreshold2 k s / 2) ^ Fintype.card (CoordIndex (coordinateDepth ι κ φ n s)) ≤
      (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (weightBelow p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (errorThreshold2 k s * N)) : ℝ) /
        Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hRatioLe : baseSet2 k s (i' : ℕ) / (Size2.sz k : ℝ) ≤ baseSet2 k s s / (Size2.sz k : ℝ) :=
    div_le_div_of_nonneg_right (stage_growth_factor_mono2 (by simp only [i']; omega)) (sz_cast_pos k).le
  linarith
end IndexSection2

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
