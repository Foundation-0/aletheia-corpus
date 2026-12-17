/- Reading edition
Uses fourth-power identities to extend algebraicity of normalized level-two theta values
to even levels under a parity hypothesis and factors theta characteristics for scalar
diagonal periods.
-/

import P.Periods.T.ThetaHeightAtDivisionPoints

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

theorem algebraic_of_fourth_power_relations {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem exists_theta_fourth_power_expansion (h : CellAssignment Ω) : ∃ c : LayeredIndex ν 2 → ℂ,
    (∀ x, Fintype.card (LayeredIndex ν 2) * thetaChar Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * trivialAbelianVariety 2 Ω x b) ∧
      ∀ b, c b * thetaChar Ω (point2 b) = ∑ d : LayeredIndex ν 2,
        ex (-2 * sym (point2 b) (localShiftPoint (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * thetaChar Ω (point2 d) ^ 4) := by
  have holomorphic : IsHolomorphicAtIdentity Ω 1 fun x => thetaChar Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using four_theta_product_holomorphic h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using projection_eq_smul_translate_theta (m := 2) h even_two holomorphic fun l => funext fun x => by
    rw [translateWitt, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, theta_lattice_shift h, ← ex_intCast,
      ← ex_add, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_int_mul, ← ex_add,
      ex_eq_of_sub_even (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero, one_mul]
    rw [sym_smul_left, sym_smul_right]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sum_projections_eq_card_smul (m := 2) (F := fun x => thetaChar Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => theta_const_eq_translate h x b ▸ congrFun (hc b) x))
  · simpa [P, S, translateWitt, sym_zero_right, ex_zero, torsionPoint_eq_inv_smul] using (congrFun (hc b) 0).symm

theorem algebraic_even_theta_of_level_two (h : CellAssignment Ω) {κ : ℂ} (hKappaNe6 : κ ≠ 0) (alg : ∀ d : LayeredIndex ν 2, IsAlgebraic ℚ (thetaChar Ω (point2 d) / κ))
    (odd : ∀ b : LayeredIndex ν 2, thetaChar Ω (point2 b) = 0 → ∀ x, trivialAbelianVariety 2 Ω (-x) b = -trivialAbelianVariety 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : LayeredIndex ν M) : IsAlgebraic ℚ (thetaNullValue M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := exists_theta_fourth_power_expansion h
  have card : (Fintype.card (LayeredIndex ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * thetaChar Ω (point2 b) / κ ^ 4 / (thetaChar Ω (point2 b) / κ) / ((2 * Fintype.card (LayeredIndex ν 2) : ℕ) : ℂ)
  have hAlgebraic : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using isAlgebraic_ex_sym_of_isRat (isRat_torsionPoint b) (isRat_latticePoint (up d)) (-2))
        (IsAlgebraic.mul (by simpa using isAlgebraic_ex_rat ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← ex_int_mul]
      simpa using isAlgebraic_ex_rat (n * (1 / M ^ (2 : ℕ)))
  refine algebraic_of_fourth_power_relations (α := LayeredIndex ν 2 ⊕ LayeredIndex ν 2) (y := fun r => thetaNullValue M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using theta_division_eq_phase_mul_value h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using theta_division_eq_phase_mul_value h M₀ hM ((-2 : ℤ) • up r)
  rw [scaledShiftPoint, latticePoint_zsmul, smul_comm, ← torsionPoint_eq_inv_smul] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • point2 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • point2 r))
  rw [smul_neg, thetaChar_neg] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => hAlgebraic b _) fun b => hAlgebraic b _, ?_⟩
  have e : (thetaNullValue M Ω r / κ) ^ 4 = (Fintype.card (LayeredIndex ν 2) * thetaChar Ω (point2 r) ^ 4 + Fintype.card (LayeredIndex ν 2) * thetaChar Ω (point2 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (LayeredIndex ν 2))) := by
    rw [thetaNullValue]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : thetaChar Ω (point2 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem siegel_scalar_diagonal [Finite ν] {τ : ℂ} (h : 0 < τ.im) : CellAssignment (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem theta_diagonal_eq_const_mul_prod {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, thetaChar (diagonal fun _ => τ) a =
    c * ∏ i, thetaChar (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := siegel_scalar_diagonal (ν := Unit) h
  have h₂ := siegel_scalar_diagonal (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.uniqueness2 (IsHolomorphicAtIdentity.abelianProd h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.holomorphic) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, remaining_condition, hcLe2, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (localShiftPoint l) = localShiftPoint (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [translateWitt, map_add, e, theta_lattice_shift h₁, ← ex_intCast, ← ex_add, Finset.prod_mul_distrib, ← ex_sum,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (localShiftPoint l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.thetaChar_ne_zero
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end PeriodLatticeRealization
