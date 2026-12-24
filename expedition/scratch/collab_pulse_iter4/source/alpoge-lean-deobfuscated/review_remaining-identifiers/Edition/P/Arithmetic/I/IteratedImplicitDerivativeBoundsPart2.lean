/- Reading edition
Expresses iterated derivatives of an implicitly defined algebraic function via explicit
integer polynomials built from partial derivatives, and bounds their degrees and
coefficient sizes.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
namespace IteratedDerivatives
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties

variable {n : ℕ}

private theorem aeval_option_eq {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o => o.elim x y) H = (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem pderiv_none_eq_derivative {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Derivation.leibniz, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul, pderiv_X, Pi.single_apply] <;> ring

private theorem derivation_aeval_option {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : Fin n → K)
    (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0) (P : MvPolynomial (Option (Fin n)) ℤ) :
    D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P) * D y +
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv (some i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (a : K) = 0 := by
      have h' := D.map_algebraMap (a : ℚ)
      simpa only [eq_ratCast, Rat.cast_intCast] using h'
    simp [algebraMap_int_eq, eq_intCast, h]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    cases o with
    | none =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X none : MvPolynomial (Option (Fin n)) ℤ) = y := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      simp <;> ring
    | some j =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X (some j) : MvPolynomial (Option (Fin n)) ℤ) = z j := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hz j]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp <;> ring
      · simp [hij, Ne.symm hij] <;> ring

private def implicitDeriv (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n)
    (P : MvPolynomial (Option (Fin n)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  pderiv (some i) P * pderiv none H - pderiv none P * pderiv (some i) H

private def iteratedDerivPoly (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n) :
    ℕ → MvPolynomial (Option (Fin n)) ℤ
  | 0 => X none
  | k + 1 => pderiv none H * implicitDeriv H i (iteratedDerivPoly H i k) -
      C (2 * k : ℤ) * iteratedDerivPoly H i k * implicitDeriv H i (pderiv none H)

private theorem implicit_derivative_eq {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) *
        D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (implicitDeriv H i P) := by
  have h0 := derivation_aeval_option D z y i hz H
  rw [hH, map_zero] at h0
  rw [derivation_aeval_option D z y i hz P, implicitDeriv, map_sub, map_mul, map_mul]
  linear_combination (-(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P))) * h0

private theorem mul_derivation_pow {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (q : K) (m : ℕ) :
    q * D (q ^ m) = m * q ^ m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination q * ih

private theorem pderiv_pow_mul_iterated_deriv_eq_aeval {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (k : ℕ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D^[k] y =
      aeval (fun o : Option (Fin n) => o.elim y z) (iteratedDerivPoly H i k) := by
  induction k with
  | zero => simp [iteratedDerivPoly]
  | succ k ih =>
    have e1 := implicit_derivative_eq D z y i hz hH (iteratedDerivPoly H i k)
    have e2 := implicit_derivative_eq D z y i hz hH (pderiv none H)
    have hDerivPowEq := mul_derivation_pow D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) (2 * k)
    have hDerivEq : D (aeval (fun o : Option (Fin n) => o.elim y z) (iteratedDerivPoly H i k)) =
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D (D^[k] y) +
          D^[k] y * D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k)) := by
      rw [← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Function.iterate_succ_apply', iteratedDerivPoly, map_sub, map_mul, map_mul, map_mul, ← e1, ← e2,
      aeval_C]
    simp only [algebraMap_int_eq, eq_intCast] at *
    push_cast at *
    rw [← ih] at hDerivEq ⊢
    linear_combination -(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) ^ 2 * hDerivEq -
      (D^[k] y) * (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) * hDerivPowEq

private theorem degree_size_of_bounded {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R)) : R.totalDegree ≤ 2 * g ∧ coeffNatAbsSum5 R ≤ 2 ^ (2 * g) := by
  set q := optionEquivLeft ℤ σ R
  rw [eq_sum_option_equiv_left_coeff_mul_pow R]
  have hValLe7 : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        coeffNatAbsSum5 (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := bounded_rename25 (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (coeff_norm_mul_le6 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, coeff_norm_monomial7, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := val_sum_le_log_card _ _ hValLe7
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem implicit_deriv_bounds {H P : MvPolynomial (Option (Fin n)) ℤ} {g a M : ℕ} (i : Fin n)
    (hDeriv37 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ coeffNatAbsSum5 (pderiv o H) ≤ 2 ^ (4 * g))
    (ha : P.totalDegree ≤ a) (hM : coeffNatAbsSum5 P ≤ M) :
    (implicitDeriv H i P).totalDegree ≤ a + 2 * g ∧
      coeffNatAbsSum5 (implicitDeriv H i P) ≤ 2 * (a * M * 2 ^ (4 * g)) := by
  have hp : ∀ o, (pderiv o P).totalDegree ≤ a ∧ coeffNatAbsSum5 (pderiv o P) ≤ a * M := fun o =>
    ⟨(total_degree_pderiv_le P o).trans ha, (coeff_norm_pderiv_le3 P o).trans (Nat.mul_le_mul ha hM)⟩
  have hValLe7 : ∀ o o', (pderiv o P * pderiv o' H).totalDegree ≤ a + 2 * g ∧
      coeffNatAbsSum5 (pderiv o P * pderiv o' H) ≤ a * M * 2 ^ (4 * g) := fun o o' =>
    ⟨(totalDegree_mul _ _).trans (add_le_add (hp o).1 (hDeriv37 o').1),
      (coeff_norm_mul_le6 _ _).trans (Nat.mul_le_mul (hp o).2 (hDeriv37 o').2)⟩
  unfold implicitDeriv
  rw [sub_eq_add_neg]
  refine ⟨(totalDegree_add _ _).trans (max_le (hValLe7 _ _).1 ((totalDegree_neg _).le.trans (hValLe7 _ _).1)),
    (coeff_norm_add_le10 _ _).trans ?_⟩
  rw [coeff_norm_neg8]
  have h1 := (hValLe7 (some i) none).2
  have h2 := (hValLe7 none (some i)).2
  omega

private theorem iterated_deriv_poly_bounds {H : MvPolynomial (Option (Fin n)) ℤ} {g : ℕ} (i : Fin n)
    (hDeriv37 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ coeffNatAbsSum5 (pderiv o H) ≤ 2 ^ (4 * g)) (k : ℕ) :
    (iteratedDerivPoly H i k).totalDegree ≤ 1 + 4 * g * k ∧
      coeffNatAbsSum5 (iteratedDerivPoly H i k) ≤ 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) := by
  induction k with
  | zero => simp [iteratedDerivPoly, X, coeff_norm_monomial7]
  | succ k ih =>
    obtain ⟨ha, hM⟩ := ih
    obtain ⟨hDegBound, hn1⟩ := implicit_deriv_bounds i hDeriv37 ha hM
    obtain ⟨hDegBoundNone, hn2⟩ := implicit_deriv_bounds i hDeriv37 (hDeriv37 none).1 (hDeriv37 none).2
    have hOneLePow : 1 ≤ 2 ^ (4 * g) := Nat.one_le_two_pow
    have hC : coeffNatAbsSum5 (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) = 2 * k := by
      rw [C_apply, coeff_norm_monomial7]; omega
    have hDegConst : (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ).totalDegree = 0 := totalDegree_C _
    rw [iteratedDerivPoly, sub_eq_add_neg]
    constructor
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have := (hDeriv37 none).1
        nlinarith
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have h3 := (totalDegree_mul (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) (iteratedDerivPoly H i k))
        nlinarith
    · have hN := (coeff_norm_add_le10 _ _).trans (add_le_add ((coeff_norm_mul_le6 _ _).trans
        (Nat.mul_le_mul (hDeriv37 none).2 hn1)) ((coeff_norm_neg8 _).le.trans ((coeff_norm_mul_le6 _ _).trans
          (Nat.mul_le_mul ((coeff_norm_mul_le6 _ _).trans (Nat.mul_le_mul hC.le hM)) hn2))))
      refine hN.trans ?_
      have hE : 2 + 16 * g * k ≤ 2 ^ (2 + 16 * g * k) := Nat.lt_two_pow_self.le
      have hPowMul : 2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g) = 2 ^ (12 * g) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 2 ^ (4 * g) * (2 * ((1 + 4 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (4 * g))) +
            2 * k * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 * (2 * g * 2 ^ (4 * g) * 2 ^ (4 * g)))
          = (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 ^ (4 * g) * 2 ^ (4 * g)) := by
            ring
        _ ≤ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) *
            (2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hOneLePow)
        _ ≤ 2 ^ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (12 * g) := by
            rw [hPowMul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
        _ = 2 ^ (2 + 16 * g * k + (k * (12 * g + 2) + 16 * g * k ^ 2) + 12 * g) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ ((k + 1) * (12 * g + 2) + 16 * g * (k + 1) ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end IteratedDerivatives

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties IteratedDerivatives in
theorem iterated_derivative_bounds : IteratedDerivatives := by
  intro K _ _ n g k z D i y W hD hgen hW
  have hz : ∀ j, D i (z j) = if i = j then 1 else 0 := hD i
  set H := (optionEquivLeft ℤ (Fin n)).symm W with hHDef
  have hOptionEq : optionEquivLeft ℤ (Fin n) H = W := by simp [hHDef]
  have hEvalEq : ∀ P, aeval (fun o : Option (Fin n) => o.elim y z) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval z).toRingHom y := aeval_option_eq z y
  have hEvalZero : aeval (fun o : Option (Fin n) => o.elim y z) H = 0 := by
    rw [hEvalEq, hOptionEq]; exact hgen.2.1
  have hQ : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) = evalRelation z y W.derivative := by
    rw [hEvalEq, pderiv_none_eq_derivative, hOptionEq]; rfl
  have hDerivNeZero : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ≠ 0 := hQ ▸ hgen.2.2.1
  have hCoeffBound := degree_size_of_bounded (R := H) (hOptionEq ▸ hW)
  have hDeriv37 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ coeffNatAbsSum5 (pderiv o H) ≤ 2 ^ (4 * g) := fun o =>
    ⟨(total_degree_pderiv_le H o).trans hCoeffBound.1, (coeff_norm_pderiv_le3 H o).trans (by
      calc H.totalDegree * coeffNatAbsSum5 H ≤ 2 ^ (2 * g) * 2 ^ (2 * g) :=
            Nat.mul_le_mul (hCoeffBound.1.trans Nat.lt_two_pow_self.le) hCoeffBound.2
        _ = 2 ^ (4 * g) := by rw [← pow_add]; ring_nf)⟩
  have hQb : Bounded2 (4 * g) (pderiv none H) := ⟨(hDeriv37 none).1.trans (by omega), (hDeriv37 none).2⟩
  have hB : 8 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧ 1 + 4 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧
      k * (12 * g + 2) + 16 * g * k ^ 2 ≤ 30 * (g + k + 1) ^ 3 := by
    obtain ⟨s, hs⟩ : ∃ s, s = g + k + 1 := ⟨_, rfl⟩
    rw [← hs]
    have hg : g ≤ s := by omega
    have hk : k ≤ s := by omega
    have h1 : 1 ≤ s := by omega
    have hgk : g * k ≤ s * s := Nat.mul_le_mul hg hk
    have hMulSqLeCube : g * k ^ 2 ≤ s * s * s := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hg hk) hk
    have hss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ h1
    have hsq : s ≤ s * s := Nat.le_mul_of_pos_right _ h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hn1, hn2⟩ := iterated_deriv_poly_bounds (n := n) i hDeriv37 k
  refine ⟨⟨iteratedDerivPoly H i k, pderiv none H ^ (2 * k), ⟨hn1.trans hB.2.1,
    hn2.trans (Nat.pow_le_pow_right (by norm_num) hB.2.2)⟩, polynomial_bound_mono (by nlinarith [hB.1]) (bounded_pow hQb (2 * k)),
    by rw [map_pow]; exact pow_ne_zero _ hDerivNeZero, by rw [map_pow]; exact pderiv_pow_mul_iterated_deriv_eq_aeval (D i) z y i hz hEvalZero k⟩,
    ⟨pderiv none H, 1, hQb, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [hQ]⟩⟩

end ArithmeticCore.ProofSteps
