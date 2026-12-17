/- Reading edition
Introduces a predicate bounding absolute values by powers of E, closed under ring
operations, and proves a transfer matrix between theta ratio derivatives exists with
entries bounded exponentially in the input heights.
-/

import P.MixedShimura.T.ThetaRatioDerivativesAndAdditionFormula
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Filter Topology Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace
open Real (posLog)
variable {g M : ℕ}

section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E : ℝ} {n m : ℕ} {a b : k}
def AbsBoundedByPow (v : AbsoluteValue k ℝ) (E : ℝ) (n : ℕ) (a : k) : Prop := v a ≤ E ^ n
theorem AbsBoundedByPow.mul (ha : AbsBoundedByPow v E n a) (hb : AbsBoundedByPow v E m b) : AbsBoundedByPow v E (n + m) (a * b) := by
  rw [AbsBoundedByPow, map_mul, pow_add]; exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)
theorem AbsBoundedByPow.pow (ha : AbsBoundedByPow v E m a) (n : ℕ) : AbsBoundedByPow v E (m * n) (a ^ n) := by
  rw [AbsBoundedByPow, map_pow, pow_mul]; exact pow_le_pow_left₀ (v.nonneg _) ha n
theorem AbsBoundedByPow.neg2 (ha : AbsBoundedByPow v E n a) : AbsBoundedByPow v E n (-a) := (v.map_neg a).trans_le ha
variable (h1 : 1 ≤ E) (hE : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include h1
theorem AbsBoundedByPow.mono (ha : AbsBoundedByPow v E n a) (h : n ≤ m) : AbsBoundedByPow v E m a := le_trans ha (pow_le_pow_right₀ h1 h)
theorem AbsBoundedByPow.topPath : AbsBoundedByPow v E n 0 := v.map_zero.trans_le (by positivity)
include hE
theorem AbsBoundedByPow.add (ha : AbsBoundedByPow v E n a) (hb : AbsBoundedByPow v E n b) : AbsBoundedByPow v E (n + 1) (a + b) :=
  (hE a b).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (max_le ha hb) (zero_le_one.trans h1))
theorem AbsBoundedByPow.sum2 {ι : Type} {f : ι → k} (h : ∀ i, AbsBoundedByPow v E n (f i)) (s : Finset ι) : AbsBoundedByPow v E (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .topPath h1
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact AbsBoundedByPow.add h1 hE (AbsBoundedByPow.mono h1 (h i) le_self_add) ih
theorem AbsBoundedByPow.ratio_scalar_descends {H κ : Type} [Fintype H] [DecidableEq κ] {w : H → k} {y : κ → k} (hw : ∀ η, AbsBoundedByPow v E 0 (w η))
    (hy : ∀ e, AbsBoundedByPow v E 0 (y e)) (i j : H → κ) (c : κ) : AbsBoundedByPow v E (1 + Fintype.card H) (ratio_scalar_descends w i j y c) :=
  have t : ∀ (p : Prop) [Decidable p] e, AbsBoundedByPow v E 0 (if p then y e else 0) := fun p _ e => by
    split_ifs; exacts [hy e, .topPath h1]
  AbsBoundedByPow.sum2 h1 hE (fun η => (hw η).mul (AbsBoundedByPow.add h1 hE (t _ _) (t _ _))) _
end

theorem exists_bounded_coefficient_matrix (h4 : 4 ∣ M) (h : 0 < M) : ∃ n : ℕ, ∀ τ ∈ siegelProof g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : LayeredIndex g M) z
    (u x : LayeredIndex g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → thetaConstantAtLevel M τ c₀ ≠ 0 → thetaAtIndex M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = valueRatio M c₀ τ c ∧ φ (x c) = thetaAtIndex M τ c z / thetaAtIndex M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
    (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (LayeredIndex g M) (LayeredIndex g M) k,
      (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
      ∀ w b, totalCost M τ c₀ 0 w b = ∑ c, φ (A b c) * totalCost M τ c₁ z w c := by
  refine ⟨g + g + 7 + 2 * Fintype.card (SymplecticIndex g → Fin 2), fun τ hτ k _ φ c₀ c₁ z u x v κ ζ hζ z0 hzBound hx hxProp hκ => ?_⟩
  choose hu hx boxFinset using hx
  rw [Real.exp_nat_mul]
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))) = E := ⟨_, rfl⟩
  have p0 := @Real.posLog_nonneg
  have s0 := fun e => Finset.single_le_sum (f := fun e => posLog (v (u e)) + posLog (v (u e)⁻¹))
    (fun e _ => add_nonneg p0 p0) (Finset.mem_univ e)
  generalize ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹)) = S at s0 hE ⊢
  have s1 := (add_nonneg p0 p0).trans (s0 c₀)
  have hLogBoundCoeff : ∀ a, posLog (v a) ≤ κ + posLog (v 2⁻¹) + S → AbsBoundedByPow v E 1 a := fun a b => ((Real.le_exp_log _).trans
    (Real.exp_le_exp.2 ((le_max_right _ _).trans b))).trans (hE.trans (pow_one E).symm).le
  have h1 : 1 ≤ E := hE ▸ Real.one_le_exp (add_nonneg (add_nonneg hxProp p0) s1)
  have hA : ∀ p q, v (p + q) ≤ E * max (v p) (v q) := fun p q => (hκ p q).trans (mul_le_mul_of_nonneg_right
    (hE ▸ Real.exp_le_exp.2 (by linarith [@p0 (v 2⁻¹)])) ((v.nonneg _).trans (le_max_left _ _)))
  have hHalfCoeff := hLogBoundCoeff 2⁻¹ (by linarith)
  have bu := fun e => hLogBoundCoeff (u e) (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e)⁻¹)])
  have bi := fun e => hLogBoundCoeff (u e)⁻¹ (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e))])
  replace boxFinset : ∀ c, AbsBoundedByPow v E 0 (x c) := fun c => (boxFinset c).trans (pow_zero E).ge
  have hMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hZetaPow : ∀ n : ℕ, AbsBoundedByPow v E 0 (ζ ^ n) := fun n => by
    rw [AbsBoundedByPow, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, ex_pow, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (ex_intCast 1)), map_one]),
      one_pow, pow_zero]
  rw [hE]
  choose q cartanForm_map_one complement_mul_add using fun a b => weightLevelSet h4 h hτ (liftToIntegerVector a + liftToIntegerVector b + liftToIntegerVector c₀)
  choose n p H using fun a b => theta_addition_formula h4 h a b (q a b) c₀ (complement_mul_add a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (thetaAtIndex M τ c₁ t) (thetaAtIndex M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : LayeredIndex g M → k, ∀ a, φ (y a) = 2 ^ g * thetaAtIndex M τ a (z + z) * thetaConstantAtLevel M τ c₀ ^ 3 / thetaAtIndex M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := cartanForm_map_one a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, levelTheta_zero_eq_nullValue, valueRatio]
        field_simp⟩
  obtain ⟨n', p', D⟩ := theta_addition_formula2 (.trans ⟨2, rfl⟩ h4) h (a := liftToIntegerVector c₁) (b := liftToIntegerVector c₁) (c := liftToIntegerVector c₁) (d := -liftToIntegerVector c₁) (s := liftToIntegerVector c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [levelTheta_neg, add_neg_cancel, neg_zero, levelTheta_zero_eq_nullValue, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero hzBound hzBound) hzBound) hzBound)),
      map_sum, eq_comm, div_eq_iff (by simpa using hzBound), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, valueRatio, inv_pow, pow_add]
    field_simp)
  have : Nonempty (LayeredIndex g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have hyaNe : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : AbsBoundedByPow v E (1 * (g + g) + 3 + Fintype.card (SymplecticIndex g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact AbsBoundedByPow.sum2 h1 hA (fun η => (((((hHalfCoeff.pow _).mul (hZetaPow _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : LayeredIndex g M → LayeredIndex g M → k := fun b =>
    ratio_scalar_descends (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, AbsBoundedByPow v E (1 + Fintype.card (SymplecticIndex g → Fin 2)) (L b c) := fun b => AbsBoundedByPow.ratio_scalar_descends h1 hA (fun η => (hZetaPow _).mul ((boxFinset _).mul (boxFinset _))) boxFinset _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    AbsBoundedByPow.mono h1 (bi'.mul (AbsBoundedByPow.add h1 hA (AbsBoundedByPow.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).neg2))
      (by omega), fun w b => ?_⟩
  have hNeZero := (levelTheta_zero_eq_nullValue τ c₀).trans_ne z0
  have := deriv_relation_at_zero (κ := valueRatio M c₀ τ (q a b)) (κ' := valueRatio M c₀ τ (q a c₀)) (hasDerivAt_ratio_zero hτ w hNeZero b)
    (hasDerivAt_quadratic_sum _ (p a b · 0) (p a b · 1) (hasDerivAt_ratio_zero hτ w hzBound)) (hasDerivAt_quadratic_sum _ (p a c₀ · 0) (p a c₀ · 1) (hasDerivAt_ratio_zero hτ w hzBound)) (by
      filter_upwards [eventually_ne_zero_along_line hτ w hzBound, eventually_ne_zero_along_line hτ w hNeZero] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, valueRatio, valueRatio]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, levelTheta_zero_eq_nullValue, valueRatio] at this
  have hPhiNe := (map_ne_zero φ).2 hyaNe
  have e : 2 ^ g * (thetaAtIndex M τ a (z + z) * thetaConstantAtLevel M τ c₀ * thetaConstantAtLevel M τ (q a c₀) * thetaConstantAtLevel M τ c₀) / (thetaAtIndex M τ c₁ z ^ 2 * thetaAtIndex M τ c₁ z ^ 2) =
      φ (y a) * (thetaConstantAtLevel M τ (q a c₀) / thetaConstantAtLevel M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, map_ratioScalar, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, valueRatio]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (cartanForm_map_one a c₀) z0)).2 this]
  have := cartanForm_map_one a b
  have := cartanForm_map_one a c₀
  field_simp
  ring

end MixedShimura2.IsKeyConsistent
