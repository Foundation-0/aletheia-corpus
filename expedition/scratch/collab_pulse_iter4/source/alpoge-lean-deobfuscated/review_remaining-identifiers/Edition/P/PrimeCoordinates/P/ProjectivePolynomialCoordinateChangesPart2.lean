/- Reading edition
Defines substitution by invertible two by two matrices and proves that source and target
coordinate changes preserve coprimality and pair degree while transporting evaluations and
local scores.
-/

module
public import P.PrimeCoordinates.H.HomogeneousProjectivePolynomialEvaluationPart2

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FunctionEstimates

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sub2 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  tripleForm D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem nat_degree_sub_le (D : ℕ) (q : k[X]) : (sub2 γ D q).natDegree ≤ D :=
  nat_degree_triple_form_linear_le D q natDegree_linear_le natDegree_linear_le

theorem triple_form_substitution (D : ℕ) (q : k[X]) (x y : A) : tripleForm D (sub2 γ D q) x y =
    tripleForm D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [sub2, triple_form_comp_linear _ _ natDegree_linear_le natDegree_linear_le, triple_form_linear, triple_form_linear]

theorem sub_sub2 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : sub2 γ' D (sub2 γ D q) = sub2 (γ * γ') D q := by
  rw [sub2, triple_form_substitution, sub2]
  congr 1 <;> simp only [Polynomial.algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem sub_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub2 1 D q = q := by
  simpa [sub2] using triple_form_X_one hq

theorem sub_inv_sub {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub2 γ⁻¹ D (sub2 γ D q) = q := by
  rw [sub_sub2, mul_inv_cancel, sub_one hq]

theorem sub_zero2 (D : ℕ) : sub2 γ D 0 = 0 := by
  show tripleForm D 0 _ _ = 0
  simpa using triple_form_sub D (0 : k[X]) 0 (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

theorem sub_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub2 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← sub_inv_sub γ hq, h, sub_zero2], fun h => h ▸ sub_zero2 γ D⟩

theorem sub_mul2 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    sub2 γ (D + E) (p * q) = sub2 γ D p * sub2 γ E q := triple_form_mul hp hq _ _

theorem sub_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : sub2 γ n (L ^ n) = sub2 γ 1 L ^ n :=
  triple_form_linear_pow hL n _ _

private theorem sub_add2 (D : ℕ) (p q : k[X]) : sub2 γ D (p + q) = sub2 γ D p + sub2 γ D q :=
  linear_form_add _ _ _ _ _

theorem target_polynomial_sub (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetPolynomial l (sub2 γ D f) (sub2 γ D g) = sub2 γ D (targetPolynomial l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [targetPolynomial, sub2, triple_form_sub, triple_form_const_mul, Polynomial.algebraMap_eq]

private theorem det_fin_two_ne_zero : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem matrix_mul_coords_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra! H
  refine h.elim (fun hx => hx ?_) fun hy => hy ?_
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * x = 0 by
      linear_combination γ 1 1 * H.1 - γ 0 1 * H.2)).resolve_left (det_fin_two_ne_zero γ)
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * y = 0 by
      linear_combination γ 0 0 * H.2 - γ 1 0 * H.1)).resolve_left (det_fin_two_ne_zero γ)

theorem projective_coords_ne_zero (s : OnePoint k) : projectiveNumerator s ≠ 0 ∨ projectiveDenominator s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [projectiveNumerator, projectiveDenominator]

variable [DecidableEq k]

theorem smul_eq_ratio_coords (s : OnePoint k) :
    γ • s = projectiveRatio (γ 1 0 * projectiveNumerator s + γ 1 1 * projectiveDenominator s) (γ 0 0 * projectiveNumerator s + γ 0 1 * projectiveDenominator s) := by
  induction s using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, projectiveRatio, projectiveNumerator, projectiveDenominator]
  | coe v => simp [OnePoint.smul_some_eq_ite, projectiveRatio, projectiveNumerator, projectiveDenominator]

theorem smul_ratio {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • projectiveRatio x y = projectiveRatio (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_scale_projective_coordinates h
  rw [smul_eq_ratio_coords]
  refine (ratio_mul_left_cancel hc _ _).symm.trans (congrArg₂ projectiveRatio ?_ ?_)
  · linear_combination -(γ 1 0) * hy - γ 1 1 * hx
  · linear_combination -(γ 0 0) * hy - γ 0 1 * hx

theorem exists_scale_val_sub (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (sub2 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := exists_scale_projective_coordinates (matrix_mul_coords_ne_zero γ (projective_coords_ne_zero s)).symm
  refine ⟨c, hc, fun D q => ?_⟩
  rw [smul_eq_ratio_coords]
  unfold val
  rw [triple_form_substitution, ← triple_form_scale, ← ha, ← hb]
  simp

theorem sub_point_linear_smul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ sub2 γ 1 (ratio_scalar_descends (γ • b)) = C c * ratio_scalar_descends b := by
  obtain ⟨c', -, hc'⟩ := exists_scale_val_sub γ b
  obtain ⟨c, hc⟩ := eq_const_mul_point_linear_of_val_zero (nat_degree_sub_le γ 1 _) (by rw [hc', val_point_linear_self, mul_zero])
  refine ⟨c, fun h0 => point_polynomial_ne_zero (γ • b) ?_, hc⟩
  rwa [h0, C_0, zero_mul, FunctionEstimates.sub_eq_zero_iff γ (natDegree_linear_le_one _)] at hc

theorem vanishing_order_le_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder (γ • b) D q ≤ projectiveVanishingOrder b D (sub2 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_vanishing_order_iff_factorization hq h₀).1 le_rfl
  generalize projectiveVanishingOrder (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := sub_point_linear_smul γ b
  subst hD hqr
  refine (le_vanishing_order_iff_factorization (nat_degree_sub_le γ _ _) (mt (FunctionEstimates.sub_eq_zero_iff γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * sub2 γ E r, rfl, (natDegree_C_mul_le _ _).trans (nat_degree_sub_le γ E r), ?_⟩
  rw [sub_mul2 γ (nat_degree_linear_pow_le (natDegree_linear_le_one _) m) hr, sub_linear_pow γ (natDegree_linear_le_one _),
    hc, mul_pow, ← C_pow]
  ring

theorem vanishing_order_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder b D (sub2 γ D q) = projectiveVanishingOrder (γ • b) D q := by
  have := vanishing_order_le_sub γ⁻¹ (γ • b) (nat_degree_sub_le γ D q) (mt (FunctionEstimates.sub_eq_zero_iff γ hq).1 h₀)
  rw [inv_smul_smul, sub_inv_sub γ hq] at this
  exact le_antisymm this (vanishing_order_le_sub γ b hq h₀)

theorem val_sub_ne_zero_or_of_coprime {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (pairDegree f g) (sub2 γ (pairDegree f g) f) s ≠ 0 ∨ val (pairDegree f g) (sub2 γ (pairDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hWitness⟩ := exists_scale_val_sub γ s
  simpa [hWitness, hc] using val_ne_zero_or_of_coprime h (γ • s)

theorem pair_degree_sub {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) = pairDegree f g :=
  pair_degree_eq_of_val_infty_ne_zero (nat_degree_sub_le γ _ f) (nat_degree_sub_le γ _ g) (val_sub_ne_zero_or_of_coprime γ h OnePoint.infty)

omit [DecidableEq k] in
private theorem coprime_of_coprime_linear_combination {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem coprime_sub {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨c, hc0, hc⟩ := sub_point_linear_smul γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hc
  change sub2 γ 1 1 = _ at hc
  have h1 := sub_linear_pow γ (L := 1) (by simp) (max a.natDegree b.natDegree + pairDegree f g)
  rw [one_pow, hc, ← hab, sub_add2, sub_mul2 γ (le_max_left _ _) (nat_degree_left_le_pair_degree2 f g),
    sub_mul2 γ (le_max_right _ _) (nat_degree_right_le_pair_degree2 f g)] at h1
  refine coprime_of_coprime_linear_combination h1 ((val_sub_ne_zero_or_of_coprime γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
    intro hWitness <;>
    exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
      (coprime_point_linear_of_val_ne_zero (nat_degree_sub_le γ _ _) hWitness)).pow_left

omit [DecidableEq k] in
theorem nat_degree_target_polynomial_le2 (l : OnePoint k) (f g : k[X]) : (targetPolynomial l f g).natDegree ≤ pairDegree f g := by
  induction l using OnePoint.rec with
  | infty => exact nat_degree_left_le_pair_degree2 f g
  | coe v => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (nat_degree_right_le_pair_degree2 f g)
      ((natDegree_C_mul_le _ _).trans (nat_degree_left_le_pair_degree2 f g)))

theorem local_pair_score_sub (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localPairScore a b l (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) = localPairScore a (γ • b) l f g := by
  simp only [localPairScore, pair_degree_sub γ h, target_polynomial_sub, FunctionEstimates.sub_eq_zero_iff γ (nat_degree_target_polynomial_le2 l f g)]
  by_cases h0 : targetPolynomial l f g = 0 <;> simp [h0, vanishing_order_sub γ b (nat_degree_target_polynomial_le2 l f g)]

theorem projective_pair_eval_sub {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectivePairEval (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) s = projectivePairEval f g (γ • s) := by
  obtain ⟨c, hc, hWitness⟩ := exists_scale_val_sub γ s
  rw [projective_pair_eval_eq_ratio, projective_pair_eval_eq_ratio, pair_degree_sub γ h, hWitness, hWitness, ratio_mul_left_cancel (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem val_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, linear_form_add, triple_form_const_mul]

omit [DecidableEq k] in
theorem nat_degree_linear_combination_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ pairDegree f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (nat_degree_right_le_pair_degree2 f g))
    ((natDegree_C_mul_le _ _).trans (nat_degree_left_le_pair_degree2 f g)))

omit [DecidableEq k] in
theorem pair_degree_target_change {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = pairDegree f g :=
  pair_degree_eq_of_val_infty_ne_zero (nat_degree_linear_combination_le _ _ f g) (nat_degree_linear_combination_le _ _ f g) (by
    simpa only [val_linear_combination] using (matrix_mul_coords_ne_zero γ (val_ne_zero_or_of_coprime h OnePoint.infty).symm).symm)

omit [DecidableEq k] in
theorem coprime_target_change {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨a, b, hab⟩ := h
  set d := γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0
  have e : C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ (det_fin_two_ne_zero γ), C_1]
  refine ⟨C d⁻¹ * (C (γ 0 0) * a - C (γ 0 1) * b), C d⁻¹ * (C (γ 1 1) * b - C (γ 1 0) * a), ?_⟩
  linear_combination (C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0))) * hab + e

theorem target_polynomial_change_eq_const_mul (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    targetPolynomial (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * targetPolynomial l f g := by
  obtain ⟨c, hc, h⟩ := sub_point_linear_smul γ l
  have := triple_form_substitution γ 1 (ratio_scalar_descends (γ • l)) g f
  rw [h, triple_form_const_mul] at this
  simp only [Polynomial.algebraMap_eq] at this
  exact ⟨c, hc, by rw [target_polynomial_eq_triple_form, target_polynomial_eq_triple_form]; exact this.symm⟩

theorem local_pair_score_target_change (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localPairScore a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = localPairScore a b l f g := by
  obtain ⟨c, hc, hl⟩ := target_polynomial_change_eq_const_mul γ l f g
  simp [localPairScore, pair_degree_target_change γ h, hl, vanishing_order_const_mul _ _ hc, hc]

theorem projective_pair_eval_target_change {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectivePairEval (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • projectivePairEval f g s := by
  rw [projective_pair_eval_eq_ratio, projective_pair_eval_eq_ratio, pair_degree_target_change γ h, val_linear_combination, val_linear_combination, smul_ratio γ (val_ne_zero_or_of_coprime h s)]

end AuxiliaryTheory.PrimeCoordinates.FunctionEstimates
