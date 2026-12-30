import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace IsogenyEstimate.M.MatrixSeries

open MvPolynomial IsogenyEstimate IsogenyEstimate.M Finset

section
variable (k : Type) [CommRing k]

theorem e_X (i : Fin 5) : e k (X i) = ![0, 0, VariableP k ^ 2 - VariableQ k, 4 * (VariableP k * VariableQ k - VariableR k),
    6 * (VariableP k * VariableR k - VariableQ k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem h_X (i : Fin 5) : h k (X i) = ![0, 0, 2 * VariableP k, 4 * VariableQ k, 6 * VariableR k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem ff_X_eq (i : Fin 5) : ff k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [ff, pderiv_X, Pi.single_apply]

theorem e_X' (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, VariableP, VariableQ, VariableR]

theorem h_X' (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, VariableP, VariableQ, VariableR]

theorem ff_X_eq_vec (i : Fin 5) : ff k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [ff, pderiv_X]

theorem D_X' (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact D_l k
  · exact D_a k
  · exact D_P k
  · exact D_Q k
  · exact D_R k

theorem derivation_ofNat_eq_zero₂ (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : FiveVariablePolynomialRing k) = 0 := by
  rw [← Nat.cast_ofNat (R := FiveVariablePolynomialRing k)]
  exact δ.map_natCast _

theorem d2 (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) : δ 2 = 0 := derivation_ofNat_eq_zero₂ k δ 2
theorem d4 (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) : δ 4 = 0 := derivation_ofNat_eq_zero₂ k δ 4
theorem d6 (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) : δ 6 = 0 := derivation_ofNat_eq_zero₂ k δ 6

end

noncomputable def Bit (i : ℕ) : Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing ℚ) := (BracketMatrixGeneric ℚ).map ((D ℚ)^[i])

theorem map_derivation_matrix_mul (P Q : Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem map_derivation_matrix_sum (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem map_derivation_matrix_nsmul (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem Bit_succ (i : ℕ) : (Bit i).map (D ℚ) = Bit (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [Bit, Matrix.map_apply, Function.iterate_succ_apply']

theorem connectionMatrixSeq_succ_eq (n : ℕ) :
    ConnectionMatrixSeq (n + 1) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (Bit ij.1 * ConnectionMatrixSeq ij.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [ConnectionMatrixSeq, Bit, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => Bit i * ConnectionMatrixSeq j) n]
    show (ConnectionMatrixSeq (n + 1)).map (D ℚ) + ConnectionMatrixSeq (n + 1) * BracketMatrixGeneric ℚ = _
    rw [ih, map_derivation_matrix_sum, Finset.sum_mul]
    simp only [map_derivation_matrix_nsmul, map_derivation_matrix_mul, Bit_succ, smul_mul_assoc, ConnectionMatrixSeq]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem fac_w (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : FiveVariablePolynomialRing ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, fac_w]

theorem succ_scale (n : ℕ) (z : FiveVariablePolynomialRing ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : FiveVariablePolynomialRing ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : FiveVariablePolynomialRing ℚ) + 1) = algebraMap ℚ (FiveVariablePolynomialRing ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem matrix_series_aux (k : Fin 3) (x : FiveVariablePolynomialRing ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, BracketMatrixGeneric ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = cY ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = cY ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_X', h_X', ff_X_eq_vec, D_X', d2, d4, d6, cY, VariableA, VariableL, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * VariableA ℚ * e ℚ x + 2 * cY ℚ * ff ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * VariableA ℚ) • e ℚ + (2 * cY ℚ) • ff ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_X', h_X', ff_X_eq_vec, D_X', d2, d4, d6, cY, VariableA, VariableL, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (ff ℚ x) - ff ℚ (D ℚ x) = -(VariableA ℚ * h ℚ x) := by
    have key : ⁅D ℚ, ff ℚ⁆ = (-(VariableA ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [e_X', h_X', ff_X_eq_vec, D_X', d2, d4, d6, cY, VariableA, VariableL, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, BracketMatrixGeneric, BracketMatrix, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem VDn (b : FiveVariablePolynomialRing ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • (ConnectionMatrixSeq ij.1 m k * (D ℚ)^[ij.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [ConnectionMatrixSeq, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ ij ∈ antidiagonal (n + 1),
        (n + 1).choose ij.1 • (ConnectionMatrixSeq ij.1 m k * (D ℚ)^[ij.2] (V ℚ m b)) =
        ∑ ij ∈ antidiagonal n, n.choose ij.1 • (ConnectionMatrixSeq ij.1 m k * (D ℚ)^[ij.2 + 1] (V ℚ m b)) +
        ∑ ij ∈ antidiagonal n, n.choose ij.2 • (ConnectionMatrixSeq (ij.1 + 1) m k * (D ℚ)^[ij.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => ConnectionMatrixSeq i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', matrix_series_aux, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [ConnectionMatrixSeq, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end IsogenyEstimate.M.MatrixSeries

namespace IsogenyEstimate.M

open MvPolynomial IsogenyEstimate Finset IsogenyEstimate.M.MatrixSeries

theorem M1a_holds : M1a := by
  intro k _ b
  have key : ⁅D k, e k⁆ = cY k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_X', h_X', ff_X_eq_vec, D_X', d2, d4, d6, cY, VariableA, VariableL, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem M1b_holds : M1b := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * VariableA k) • e k + (2 * cY k) • ff k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_X', h_X', ff_X_eq_vec, D_X', d2, d4, d6, cY, VariableA, VariableL, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem M1c_holds : M1c := by
  intro k _ b
  have key : ⁅D k, ff k⁆ = (-(VariableA k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [e_X', h_X', ff_X_eq_vec, D_X', d2, d4, d6, cY, VariableA, VariableL, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem M1d_holds : M1d := by
  intro k _
  simp only [VectorFieldMatrix, V, indexPQR, Matrix.det_fin_three, Matrix.of_apply]
  simp [e_X, h_X, ff_X_eq, D2]
  ring

theorem M1e_holds : M1e := by
  intro k _
  have hl := D_l k
  have ha := D_a k
  simp only [r0, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : FiveVariablePolynomialRing k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : FiveVariablePolynomialRing k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem M1f_holds : M1f := by
  unfold M1f
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Psi, Matrix.of_apply, coefficientwiseDerivation,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, ConnectionMatrixSeq]
  rw [succ_scale]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem M1g_holds : M1g := by
  unfold M1g
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [Psi, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, ExpDerivationSeries,
    Matrix.map_apply]
  rw [succ_scale, connectionMatrixSeq_succ_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, Bit,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem M1h_holds : M1h := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [coefficientwiseDerivation, ExpDerivationSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, Psi,
    Matrix.of_apply, Derivation.map_smul]
  rw [VDn b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem M1i_holds : M1i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Psi, ConnectionMatrixSeq]
  · simp [Psi, ConnectionMatrixSeq, BracketMatrixGeneric, BracketMatrix]
  · simp [Psi, ConnectionMatrixSeq, BracketMatrixGeneric, BracketMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : FiveVariablePolynomialRing ℚ) * 2 = 1 := by
      rw [show (2 : FiveVariablePolynomialRing ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (VariableA ℚ ^ 2) * this

theorem M1_holds : M1 :=
  ⟨M1a_holds, M1b_holds, M1c_holds, M1d_holds, M1e_holds, M1f_holds, M1g_holds, M1h_holds,
    M1i_holds⟩

end IsogenyEstimate.M
