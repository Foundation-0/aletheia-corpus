/- Reading edition
Constructs equal polynomial values at distinct lattice points for polynomials affine in
one variable and transfers collision and boundedness arguments through origin-preserving
automorphisms.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2
namespace LatticeObstructions
open MvPolynomial
open scoped Polynomial

theorem exists_scaled_eval_diff_multiple (p : ℚ[X]) : ∃ L : ℤ, 0 < L ∧ ∀ x y : ℤ, ∃ k : ℤ,
    (L : ℚ) * (p.eval (x : ℚ) - p.eval (y : ℚ)) = ((x : ℚ) - y) * k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L₁, h₁, hp⟩ := hp
    obtain ⟨L₂, h₂, hq⟩ := hq
    refine ⟨L₁ * L₂, mul_pos h₁ h₂, fun x y => ?_⟩
    obtain ⟨k₁, hk₁⟩ := hp x y
    obtain ⟨k₂, hk₂⟩ := hq x y
    refine ⟨L₂ * k₁ + L₁ * k₂, ?_⟩
    simp only [Polynomial.eval_add]
    push_cast
    linear_combination (L₂ : ℚ) * hk₁ + (L₁ : ℚ) * hk₂
  | monomial n r =>
    refine ⟨r.den, by exact_mod_cast r.den_pos, fun x y => ?_⟩
    obtain ⟨j, hj⟩ := sub_dvd_pow_sub_pow x y n
    refine ⟨r.num * j, ?_⟩
    have hj' : (x : ℚ) ^ n - (y : ℚ) ^ n = ((x : ℚ) - y) * j := by exact_mod_cast hj
    have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
    simp only [Polynomial.eval_monomial]
    push_cast
    linear_combination (r.num : ℚ) * hj' + ((x : ℚ) ^ n - (y : ℚ) ^ n) * hr

theorem eventually_eval_product_pos {a : ℚ[X]} (ha : a ≠ 0) :
    ∃ R : ℚ, ∀ x y : ℚ, R ≤ x → R ≤ y → 0 < a.eval x * a.eval y := by
  rcases le_or_gt a.degree 0 with hd | hd
  · have hC := Polynomial.eq_C_of_degree_le_zero hd
    have hr : a.coeff 0 ≠ 0 := by
      intro h
      exact ha (by rw [hC, h, map_zero])
    refine ⟨0, fun x y _ _ => ?_⟩
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]
    exact mul_self_pos.2 hr
  · rcases le_or_gt 0 a.leadingCoeff with hl | hl
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atTop_of_leadingCoeff_nonneg hd hl).eventually_gt_atTop 0)
      exact ⟨R, fun x y hx hy => mul_pos (hR x hx) (hR y hy)⟩
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atBot_of_leadingCoeff_nonpos hd hl.le).eventually_lt_atBot 0)
      exact ⟨R, fun x y hx hy => mul_pos_of_neg_of_neg (hR x hx) (hR y hy)⟩

theorem exists_pos_int_eq_mul_int {r : ℚ} (hr : r ≠ 0) : ∃ D m : ℤ, 0 < D ∧ (D : ℚ) = r * m := by
  have hn : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have hq : r * r.den = r.num := Rat.mul_den_eq_num r
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-r.num, -(r.den : ℤ), by omega, ?_⟩
    push_cast
    linear_combination hq
  · exact ⟨r.num, r.den, h, by push_cast; linear_combination -hq⟩

theorem exists_int_affine_lt {κ : ℚ} (hκ : κ ≠ 0) (e b : ℚ) : ∃ T : ℤ, κ * T + e < b := by
  obtain ⟨n, hn⟩ := exists_int_gt ((|e| + |b|) / |κ|)
  have hk : 0 < |κ| := abs_pos.2 hκ
  have hn' : |e| + |b| < n * |κ| := (div_lt_iff₀ hk).1 hn
  have he := le_abs_self e
  have hb := neg_abs_le b
  rcases lt_or_gt_of_ne hκ with h | h
  · rw [abs_of_neg h] at hn'
    exact ⟨n, by linarith⟩
  · rw [abs_of_pos h] at hn'
    exact ⟨-n, by push_cast; linarith⟩

theorem exists_pos_int_multiple_gt {M : ℤ} (hM : 0 < M) (q : ℚ) : ∃ n : ℤ, 0 < n ∧ q < (M : ℚ) * n := by
  obtain ⟨n, hn⟩ := exists_int_gt |q|
  have h0 : (0 : ℚ) < n := lt_of_le_of_lt (abs_nonneg q) hn
  have h1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  refine ⟨n, by exact_mod_cast h0, ?_⟩
  nlinarith [le_abs_self q]


theorem exists_affine_lattice_collision (a g : ℚ[X]) {M : ℤ} (hM : 0 < M) (c₀ : ℚ) (P : ℚ → ℚ → Prop)
    (hP : ∀ c, c₀ < c → ∃ t₀, ∀ t, t₀ < t → P t c) :
    ∃ T X T' X' : ℤ, (T, X) ≠ (T', X') ∧ P ((M : ℚ) * T) ((M : ℚ) * X) ∧
      P ((M : ℚ) * T') ((M : ℚ) * X') ∧
      (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) =
        (M : ℚ) * T' * a.eval ((M : ℚ) * X') + g.eval ((M : ℚ) * X') := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  by_cases ha : a = 0
  · obtain ⟨X, -, hX⟩ := exists_pos_int_multiple_gt hM c₀
    obtain ⟨t₀, ht⟩ := hP _ hX
    obtain ⟨T, -, hT⟩ := exists_pos_int_multiple_gt hM t₀
    refine ⟨T, X, T + 1, X, by simp, ht _ hT, ht _ (by push_cast; nlinarith), by simp [ha]⟩
  obtain ⟨R, hR⟩ := eventually_eval_product_pos ha
  obtain ⟨scaleA, hScaleAPos, hda⟩ := exists_scaled_eval_diff_multiple a
  obtain ⟨scaleG, hScaleGPos, hScaledDiffG⟩ := exists_scaled_eval_diff_multiple g
  obtain ⟨X, -, hX⟩ := exists_pos_int_multiple_gt hM (max c₀ R)
  have hCutoffLtMX : c₀ < (M : ℚ) * X := lt_of_le_of_lt (le_max_left _ _) hX
  have hXR : R ≤ (M : ℚ) * X := (le_max_right _ _).trans hX.le
  have hac : a.eval ((M : ℚ) * X) ≠ 0 := (mul_self_pos.1 (hR _ _ hXR hXR))
  obtain ⟨D₀, m, hDenPos9, hDenEq2⟩ := exists_pos_int_eq_mul_int hac
  set X' : ℤ := X + scaleA * scaleG * D₀ with hX'
  have hpos : 0 < scaleA * scaleG * D₀ := by positivity
  have hDenomProdPos : (0 : ℚ) < (scaleA : ℚ) * scaleG * D₀ := by exact_mod_cast hpos
  have hMXLeMXPrime : (M : ℚ) * X ≤ (M : ℚ) * X' := by
    rw [hX']; push_cast; nlinarith
  obtain ⟨k, hk⟩ := hda (M * X') (M * X)
  obtain ⟨k', hk'⟩ := hScaledDiffG (M * X') (M * X)
  push_cast [hX'] at hk hk'
  have hScaleACastNeZero : (scaleA : ℚ) ≠ 0 := by exact_mod_cast hScaleAPos.ne'
  have hScaleGCastNeZero : (scaleG : ℚ) ≠ 0 := by exact_mod_cast hScaleGPos.ne'
  set ρ : ℤ := 1 + M * scaleG * m * k with hρ
  have ha' : a.eval ((M : ℚ) * X') = a.eval ((M : ℚ) * X) * ρ := by
    apply mul_left_cancel₀ hScaleACastNeZero
    rw [hρ, hX']; push_cast
    linear_combination hk + ((M : ℚ) * scaleA * scaleG * k) * hDenEq2
  have hg' : g.eval ((M : ℚ) * X') =
      g.eval ((M : ℚ) * X) + M * scaleA * a.eval ((M : ℚ) * X) * m * k' := by
    apply mul_left_cancel₀ hScaleGCastNeZero
    rw [hX']; push_cast
    linear_combination hk' + ((M : ℚ) * scaleA * scaleG * k') * hDenEq2
  have hRhoPos : 0 < ρ := by
    have h := hR _ _ hXR (hXR.trans hMXLeMXPrime)
    rw [ha'] at h
    have h2 : (0 : ℚ) < (ρ : ℚ) := by
      by_contra hle
      have hle' := not_lt.1 hle
      nlinarith [mul_self_pos.2 hac]
    exact_mod_cast h2
  obtain ⟨t₀, ht⟩ := hP _ hCutoffLtMX
  obtain ⟨t₀', ht'⟩ := hP _ (lt_of_lt_of_le hCutoffLtMX hMXLeMXPrime)
  obtain ⟨n₁, hn₁, h₁⟩ := exists_pos_int_multiple_gt hM t₀'
  obtain ⟨n₂, hn₂, h₂⟩ := exists_pos_int_multiple_gt hM t₀
  set s : ℤ := scaleA * m * k' with hs
  set T' : ℤ := n₁ + n₂ + |s| with hT'
  have hNOneLeTPrime : n₁ ≤ T' := by have := abs_nonneg s; omega
  have hNTwoBound : n₂ ≤ T' * ρ + s := by
    have h1 : T' ≤ T' * ρ := by nlinarith [abs_nonneg s]
    have h2 := neg_abs_le s
    omega
  refine ⟨T' * ρ + s, X, T', X', ?_, ht _ ?_, ht' _ ?_, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · have : (n₂ : ℚ) ≤ ((T' * ρ + s : ℤ) : ℚ) := by exact_mod_cast hNTwoBound
    nlinarith
  · have : (n₁ : ℚ) ≤ (T' : ℚ) := by exact_mod_cast hNOneLeTPrime
    nlinarith
  · rw [ha', hg', hs]
    push_cast
    ring

theorem eval_aeval_variable (x : Fin 2 → ℚ) (i : Fin 2) (p : ℚ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (X i : BinaryPolynomial2) p) = p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp [Polynomial.aeval_monomial]

theorem exists_affine_first_variable_eval {F : BinaryPolynomial2} (hF : F.degreeOf 0 ≤ 1) :
    ∃ a g : ℚ[X], ∀ t c : ℚ, ev F (t, c) = t * a.eval c + g.eval c := by
  classical
  refine ⟨∑ m ∈ F.support.filter (fun m => m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    ∑ m ∈ F.support.filter (fun m => ¬ m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    fun t c => ?_⟩
  simp only [ev, MvPolynomial.eval_eq', Fin.prod_univ_two, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m => m 0 = 1)]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.1 hm).2]
    simp
    ring
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := MvPolynomial.monomial_le_degreeOf 0 (Finset.mem_filter.1 hm).1
    have h2 := (Finset.mem_filter.1 hm).2
    have h3 : m 0 = 0 := by omega
    rw [h3]
    simp

theorem exists_injective_scaled_lattice_param (hT : CoordinateChangeTransport) {σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2} (h0 : automorphismPointMap σ 0 = 0) (f : BinaryPolynomial2) :
    ∃ M : ℤ, 0 < M ∧ ∃ W : ℤ → ℤ → ℤ × ℤ,
      (∀ T X T' X', W T X = W T' X' → T = T' ∧ X = X') ∧ ∀ T X : ℤ,
      automorphismPointMap σ ((M : ℚ) * T, (M : ℚ) * X) = (((W T X).1 : ℚ), ((W T X).2 : ℚ)) ∧
      val f (W T X) = ev (σ f) ((M : ℚ) * T, (M : ℚ) * X) := by
  obtain ⟨transform, hbij, hExistsScale, -⟩ := hT σ f ∅ h0
  obtain ⟨M, hM, hM'⟩ := hExistsScale 1 one_pos
  have hw : ∀ T X : ℤ, ∃ w : ℤ × ℤ,
      automorphismPointMap σ ((M : ℚ) * T, (M : ℚ) * X) = ((w.1 : ℚ), (w.2 : ℚ)) := by
    intro T X
    obtain ⟨w, -, -, hw⟩ := hM' (M * T, M * X) (dvd_mul_right _ _) (dvd_mul_right _ _)
    push_cast at hw
    exact ⟨w, hw⟩
  choose W hW using hw
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨M, hM, W, fun T X T' X' h => ?_, fun T X => ⟨hW T X, ?_⟩⟩
  · have h2 := hbij.1 ((hW T X).trans
      ((congrArg (fun w : ℤ × ℤ => ((w.1 : ℚ), (w.2 : ℚ))) h).trans (hW T' X').symm))
    simp only [Prod.mk.injEq, mul_right_inj' hMq, Int.cast_inj] at h2
    exact h2
  · rw [transform, hW]
    rfl

theorem line_family_not_injective (hT : CoordinateChangeTransport) : LineFamilyNotInjective := by
  rintro f S ⟨σ, c₀, h0, hSpec106, hS⟩ hinj
  obtain ⟨M, hM, W, hWInj, hW⟩ := exists_injective_scaled_lattice_param hT h0 f
  obtain ⟨a, g, hEvalEq79⟩ := exists_affine_first_variable_eval hSpec106
  obtain ⟨T, X, T', X', hWitnessCond, h1, h2, heq⟩ :=
    exists_affine_lattice_collision a g hM c₀ (fun t c => automorphismPointMap σ (t, c) ∈ S) hS
  apply hWitnessCond
  have h := hWInj _ _ _ _ (hinj (x₁ := W T X) (x₂ := W T' X') (by
      change _ ∈ S
      rw [← (hW T X).1]
      exact h1) (by
      change _ ∈ S
      rw [← (hW T' X').1]
      exact h2) (by
      rw [(hW T X).2, (hW T' X').2, hEvalEq79, hEvalEq79]
      exact heq))
  rw [h.1, h.2]

theorem line_family_bounded_below_case (hT : CoordinateChangeTransport) : LineFamilyBoundedBelow := by
  rintro f S ⟨σ, c₀, h0, hSpec106, -⟩ ⟨b, hb⟩
  obtain ⟨M, hM, W, -, hW⟩ := exists_injective_scaled_lattice_param hT h0 f
  obtain ⟨a, g, hEvalEq79⟩ := exists_affine_first_variable_eval hSpec106
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hEvalLowerBound : ∀ T X : ℤ, b ≤ (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) := by
    intro T X
    rw [← hEvalEq79, ← (hW T X).2]
    exact hb ⟨_, rfl⟩
  have ha : a = 0 := by
    by_contra ha
    have hX : ∃ X : ℤ, a.eval ((M : ℚ) * X) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply ha
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (f := fun X : ℤ => (M : ℚ) * X) ?_ h
      intro X Y hXY
      simpa [hMq.ne'] using hXY
    obtain ⟨X, hX⟩ := hX
    obtain ⟨T, hT'⟩ := exists_int_affine_lt (mul_ne_zero hMq.ne' hX) (g.eval ((M : ℚ) * X)) b
    have := hEvalLowerBound T X
    linarith
  have hSigmaFEq : σ f = Polynomial.aeval (X 1 : BinaryPolynomial2) g := by
    apply MvPolynomial.funext
    intro x
    have hx : (![x 0, x 1] : Fin 2 → ℚ) = x := by
      ext i
      fin_cases i <;> rfl
    rw [eval_aeval_variable]
    have := hEvalEq79 (x 0) (x 1)
    simp only [ev, hx, ha, Polynomial.eval_zero, mul_zero, zero_add] at this
    exact this
  have hf : f = Polynomial.aeval (σ.symm (X 1)) g := by
    rw [Polynomial.aeval_algHom_apply, ← hSigmaFEq, AlgEquiv.symm_apply_apply]
  rcases le_or_gt 2 g.natDegree with hd | hd
  · exact Or.inl ⟨g, σ.symm (X 1), hd, hf⟩
  have hg := Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hd)
  have h1 : g.coeff 1 = 0 := by
    by_contra h1
    obtain ⟨X, hX⟩ := exists_int_affine_lt (mul_ne_zero h1 hMq.ne') (g.coeff 0) b
    have := hEvalLowerBound 0 X
    rw [hg] at this
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this
    linarith
  rw [h1, map_zero, zero_mul, zero_add] at hg
  refine Or.inr ⟨0, 0, -1, 0, g.coeff 0, fun h => ?_, ?_⟩
  · have := h.nonneg
    norm_num at this
  · rw [hf, hg, Polynomial.aeval_C]
    simp [MvPolynomial.algebraMap_eq]

theorem separated_quadratic_not_injective (hT : CoordinateChangeTransport) : QuadraticFormNotInjective := by
  rintro f ⟨σ, c, b, g, h0, hσ⟩ hinj
  obtain ⟨M, hM, W, hWInj, hW⟩ := exists_injective_scaled_lattice_param hT h0 f
  have hValWEq : ∀ T X : ℤ, val f (W T X) =
      c * ((M : ℚ) * X) ^ 2 + b * ((M : ℚ) * X) + g.eval ((M : ℚ) * T) := by
    intro T X
    rw [(hW T X).2, hσ]
    simp [ev, eval_aeval_variable]
  by_cases hb : b = 0
  · have h := (hWInj 0 1 0 (-1) (hinj (by rw [hValWEq, hValWEq, hb]; ring))).2
    norm_num at h
  obtain ⟨L, hL, hd⟩ := exists_scaled_eval_diff_multiple g
  obtain ⟨D₀, m, hDenPos9, hDenEq2⟩ := exists_pos_int_eq_mul_int (mul_ne_zero two_ne_zero hb)
  obtain ⟨k, hk⟩ := hd (M * (L * D₀)) 0
  have hLRatNeZero : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast at hk
  have hg : g.eval ((M : ℚ) * (L * D₀)) = g.eval 0 + 2 * b * M * m * k := by
    apply mul_left_cancel₀ hLRatNeZero
    linear_combination hk + ((M : ℚ) * L * k) * hDenEq2
  have h := (hWInj (L * D₀) (-(m * k)) 0 (m * k) (hinj (by
    rw [hValWEq, hValWEq]
    push_cast
    rw [hg, mul_zero]
    ring))).1
  have : 0 < L * D₀ := by positivity
  omega

end LatticeObstructions

theorem assemble_lattice_obstructions : ExceptionalFormConsequences := fun hT =>
  ⟨LatticeObstructions.line_family_not_injective hT, LatticeObstructions.line_family_bounded_below_case hT, LatticeObstructions.separated_quadratic_not_injective hT⟩
end ArithmeticCore.Deduction2.BinaryValues2
