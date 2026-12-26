/- Reading edition
Assembles conjugation estimates, finiteness of bounded trace forms over integer matrices,
and congruence properties of conjugation matrices to derive the algebraic integer Galois
statement from the listed inputs.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix
variable {g : ℕ}

private theorem val_mul_val_inv (c : SubFamily g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem inv_val_mul (c : SubFamily g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem toR_mul3 (x y : MatrixFamily g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem intToRat_mul3 (x y : MatrixFamily g ℤ) : intToRat (x * y) = intToRat x * intToRat y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem to_real_cast_mul (x y : MatrixFamily g ℤ) : toR (intToRat (x * y)) = toR (intToRat x) * toR (intToRat y) := by
  rw [intToRat_mul3, toR_mul3]

private theorem exists_int_multiple (z : MatrixFamily g ℚ) : ∃ (D : ℕ) (w : MatrixFamily g ℤ), 0 < D ∧ intToRat w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [intToRat, hw]⟩

private theorem finite_trace_sublevel {P : MatrixFamily g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : MatrixFamily g ℤ | (toR (intToRat w) * (P⁻¹ * (toR (intToRat w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : MatrixFamily g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : SymplecticIndex g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have hUOrth : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : MatrixFamily g ℝ := diagonal s * Uᵀ with hR
  set basisMat : MatrixFamily g ℝ := U * diagonal (fun i => (s i)⁻¹) with hRAux4
  have hRBasis : R * basisMat = 1 := by
    rw [hR, hRAux4, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUOrth, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have hBasisR : basisMat * R = 1 := by
    rw [hR, hRAux4, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have hRTR : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have hPInv : P⁻¹ = basisMat * basisMatᵀ := by
    apply inv_eq_right_inv
    rw [← hRTR, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRBasis, Matrix.one_mul, ← transpose_mul,
      hBasisR, transpose_one]
  clear_value R basisMat
  have hQ : ∀ W : MatrixFamily g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * basisMat) * (R * W * basisMat)ᵀ).trace := by
    intro W
    rw [hPInv, ← hRTR, transpose_mul, transpose_mul]
    have e1 : W * (basisMat * basisMatᵀ * Wᵀ * (Rᵀ * R)) = (W * (basisMat * basisMatᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * basisMat * (basisMatᵀ * (Wᵀ * Rᵀ)) = R * (W * (basisMat * basisMatᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : MatrixFamily g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have hTraceSq : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [hTraceSq]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set rowBound : SymplecticIndex g → SymplecticIndex g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |basisMat i a| * |R b j| with hBounded3
  refine (Set.finite_Icc (fun i j => -⌈rowBound i j⌉) (fun i j => ⌈rowBound i j⌉) :
    (Set.Icc _ _ : Set (SymplecticIndex g → SymplecticIndex g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (intToRat w) with hW
  set X := R * W * basisMat with hX
  have hWDecomp : W = basisMat * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBasisR, Matrix.one_mul, Matrix.mul_assoc,
      hBasisR, Matrix.mul_one]
  have hTraceLe : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have hAbsBound : ∀ i j, |(w i j : ℝ)| ≤ rowBound i j := by
    intro i j
    have hCastEq : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [hCastEq, hWDecomp]
    simp only [mul_apply]
    calc |∑ b, (∑ a, basisMat i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, basisMat i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |basisMat i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = rowBound i j := by
          rw [hBounded3]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (hAbsBound i j)).1
    have : -(⌈rowBound i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (hAbsBound i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem conjMatrix_congr_one (β : SubFamily g) (h : CongruentMod 4 β.1 1 ∨ CongruentMod 4 β.1 (-1)) (p q : SymplecticIndex g × SymplecticIndex g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => β.1 p.1 q.1 * (β⁻¹ : SubFamily g).1 q.2 p.2) - 1) p q := by
  have hCongrMod : ∀ A B : MatrixFamily g ℤ, CongruentMod 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using hCongrMod _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [hCongrMod _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : SubFamily g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (inv_val_mul β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : SubFamily g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : SubFamily g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : MatrixFamily g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : MatrixFamily g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨hqLeft, hqRight⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = hqLeft <;> by_cases h2 : p2 = hqRight
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem mulVec_conj (β : SubFamily g) (m : MatrixFamily g ℤ) :
    (Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => β.1 p.1 q.1 * (β⁻¹ : SubFamily g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem conjMatrix_pow_mulVec (β : SubFamily g) (w : MatrixFamily g ℤ) (n : ℕ) :
    (Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => β.1 p.1 q.1 * (β⁻¹ : SubFamily g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_conj, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem hodgeMetric_action (hL2 : GramDeterminantBounds) (β : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    extendModuli (act2 β.1 τ) = (toR (intToRat (β⁻¹).1))ᵀ * extendModuli τ * toR (intToRat (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have hToRInv : toR (intToRat β.1) * toR (intToRat (β⁻¹).1) = 1 := by
    rw [← to_real_cast_mul, val_mul_val_inv]; simp [toR, intToRat]
  have hinv : (toR (intToRat β.1))⁻¹ = toR (intToRat (β⁻¹).1) := Matrix.inv_eq_right_inv hToRInv
  have hSympMat : (toR (intToRat β.1))ᵀ * J (Fin g) ℝ * toR (intToRat β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (intToRat m)) (SymplecticGroup.mem_iff'.1 β.2)
    have hIndexJ : toR (intToRat (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (intToRat β.1ᵀ) = (toR (intToRat β.1))ᵀ := by simp [toR, intToRat, Matrix.transpose_map]
    simpa only [to_real_cast_mul, hIndexJ, hT] using h'
  have hIndexJ : J (Fin g) ℝ * toR (intToRat β.1) = (toR (intToRat (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (intToRat β.1)
        = (toR (intToRat β.1) * toR (intToRat (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (intToRat β.1) := by
          rw [hToRInv, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (intToRat (β⁻¹).1))ᵀ * ((toR (intToRat β.1))ᵀ * J (Fin g) ℝ * toR (intToRat β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (intToRat (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [hSympMat]
  rw [extendModuli, extendModuli, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (intToRat β.1) * hcLe2 τ * toR (intToRat (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (intToRat β.1) * hcLe2 τ * toR (intToRat (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hIndexJ]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem conj_commutes_of_duplication {𝔩 : Lie g} {β : SubFamily g} (h : HasBoundedDuplicationModel (intToRat β.1) 𝔩 𝔩) {W : MatrixFamily g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : MatrixFamily g ℚ) (hA : A ∈ 𝔩) :
    toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1) * toR A = toR A * (toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1)) := by
  have hMulInv : intToRat β.1 * intToRat (β⁻¹).1 = 1 := by rw [← intToRat_mul3, val_mul_val_inv]; simp [intToRat]
  have hA' : intToRat (β⁻¹).1 * A * intToRat β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv hMulInv]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul, Matrix.mul_assoc, hMulInv, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [toR_mul3] at hc
  have hR1 : toR (intToRat β.1) * toR (intToRat (β⁻¹).1) = 1 := by rw [← toR_mul3, hMulInv]; simp [toR]
  calc toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1) * toR A
      = toR (intToRat β.1) * (W * (toR (intToRat (β⁻¹).1) * toR A * toR (intToRat β.1))) * toR (intToRat (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (intToRat β.1) * (toR (intToRat (β⁻¹).1) * toR A * toR (intToRat β.1) * W) * toR (intToRat (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem trace_conj_transpose_eq (hOneLeL4 : coefficientNorm2) (hL2 : GramDeterminantBounds) (hSchemeBound : CentralizerTransposeConstancy) {𝔩 : Lie g} {τ : CoordinateFamily g} {β : SubFamily g}
    (hN : TorsionMatrixCompatibility 𝔩 τ) (hActMem3 : act2 β.1 τ ∈ lieLocus 𝔩 τ) {W : MatrixFamily g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1) * toR A =
      toR A * (toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1))) :
    (toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1) * ((extendModuli τ)⁻¹ *
      (toR (intToRat β.1) * W * toR (intToRat (β⁻¹).1))ᵀ * extendModuli τ)).trace = (W * ((extendModuli τ)⁻¹ * Wᵀ * extendModuli τ)).trace := by
  have hMemAct := (hSchemeBound g 𝔩 τ _ hN hW).2 _ hActMem3
  rw [hodgeMetric_action hL2 β hN.1] at hMemAct
  set B := toR (intToRat β.1) with hB
  set invMat := toR (intToRat (β⁻¹).1) with hBi
  set P := extendModuli τ with hP
  have hR1 : B * invMat = 1 := by rw [hB, hBi, ← to_real_cast_mul, val_mul_val_inv]; simp [toR, intToRat]
  have hLeftInv : invMat * B = 1 := by rw [hB, hBi, ← to_real_cast_mul, inv_val_mul]; simp [toR, intToRat]
  have hTransInv : Bᵀ * invMatᵀ = 1 := by rw [← Matrix.transpose_mul, hLeftInv, Matrix.transpose_one]
  have hDetUnit : IsUnit P.det := by rw [((hOneLeL4 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have hPInvMul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hDetUnit
  have hinv : (invMatᵀ * P * invMat)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (invMatᵀ * P * invMat) = B * (P⁻¹ * (Bᵀ * invMatᵀ) * P) * invMat := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTransInv, Matrix.mul_one, hPInvMul, Matrix.mul_one, hR1]
  rw [hinv] at hMemAct
  rw [← hMemAct]
  have hCancelLeft : ∀ M : MatrixFamily g ℝ, invMat * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hLeftInv, Matrix.one_mul]
  have hCancelTrans : ∀ M : MatrixFamily g ℝ, Bᵀ * (invMatᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hTransInv, Matrix.one_mul]
  have key : B * W * invMat * (B * P⁻¹ * Bᵀ * (B * W * invMat)ᵀ * (invMatᵀ * P * invMat)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * invMat := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hCancelLeft, hCancelTrans]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hLeftInv, Matrix.one_mul]

theorem AnalyticInputs2.algebraic_integer_galois_of_inputs : coefficientNorm2 → GramDeterminantBounds → hCoordBounds → SubvarietyBasicProperties → MinimalLieDomainProperties → LieDomainTransportByIsomorphism → CentralizerTransposeConstancy → LevelFourPeriodicVectorsFixed → hTwoLeC := by
  intro hOneLeL4 hL2 _ _ hCongr hTwelveLe hSchemeBound hMulVec g 𝔩 τ β hT hws
  have hα : intToRat β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ siegelProof g := hT.1.1
  have hact : act2 β.1 = rationalSymplecticAction (intToRat β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨liePrime, hCAux⟩ := (hTwelveLe g _ hα).1 𝔩
  obtain ⟨-, -, hRest⟩ := (hTwelveLe g _ hα).2.2 𝔩 liePrime hCAux
  obtain ⟨-, hT', -, hTSpec, -⟩ := hRest τ hτ
  have hT'' := hT' hT
  have hSetEq : lieLocus liePrime (rationalSymplecticAction (intToRat β.1) τ) = lieLocus 𝔩 τ := by rw [← hTSpec, ← hact, hws]
  have h1 : 𝔩 ≤ liePrime := ((hCongr g 𝔩 τ).2 hT).2.2 liePrime _ hT''.1 hSetEq.ge
  have h2 : liePrime ≤ 𝔩 := ((hCongr g liePrime _).2 hT'').2.2 𝔩 τ hT.1 hSetEq.le
  have hBetaSelf : HasBoundedDuplicationModel (intToRat β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at hCAux
  refine ⟨hBetaSelf, fun hβ z hz => ?_⟩
  have hTauMem : τ ∈ lieLocus 𝔩 τ := ⟨hτ, by simp⟩
  have hActMem3 : act2 β.1 τ ∈ lieLocus 𝔩 τ := hws ▸ ⟨τ, hTauMem, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := exists_int_multiple z
  have hwc : ∀ A ∈ 𝔩, toR (intToRat w) * toR A = toR A * toR (intToRat w) := by
    intro A hA
    rw [← toR_mul3, ← toR_mul3, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : MatrixFamily g ℝ → ℝ := fun W => (W * ((extendModuli τ)⁻¹ * Wᵀ * extendModuli τ)).trace with hQ
  set f : ℕ → MatrixFamily g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have hCommute : ∀ n, (∀ A ∈ 𝔩, toR (intToRat (f n)) * toR A = toR A * toR (intToRat (f n))) ∧
      Q (toR (intToRat (f n))) = Q (toR (intToRat w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have hfSucc : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := conj_commutes_of_duplication hBetaSelf ih.1
      rw [hfSucc, to_real_cast_mul, to_real_cast_mul]
      exact ⟨hc, (trace_conj_transpose_eq hOneLeL4 hL2 hSchemeBound hT.1 hActMem3 hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : MatrixFamily g ℤ | Q (toR (intToRat w')) ≤ Q (toR (intToRat w))}) (fun n => (hCommute n).2.le)
    (finite_trace_sublevel ((hOneLeL4 g).1 τ hτ).2.2.1 _)
  have hConjInj : ∀ (c : SubFamily g) (x y : MatrixFamily g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, inv_val_mul, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply hConjInj (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have hFix := conjMatrix_pow_mulVec β w (b - a)
  rw [hfix] at hFix
  have hMulVecApp := hMulVec (SymplecticIndex g × SymplecticIndex g) _ (fun p => w p.1 p.2) (b - a) (conjMatrix_congr_one β hβ)
    (Nat.sub_pos_of_lt hab) hFix
  rw [← pow_one (Matrix.of _), conjMatrix_pow_mulVec, pow_one] at hMulVecApp
  have hConjFix : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun hMulVecApp (i, j)
  have hBetaComm : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [inv_val_mul, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, hConjFix]
  have hq := congrArg intToRat hBetaComm
  rw [intToRat_mul3, intToRat_mul3, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end Siegel2
