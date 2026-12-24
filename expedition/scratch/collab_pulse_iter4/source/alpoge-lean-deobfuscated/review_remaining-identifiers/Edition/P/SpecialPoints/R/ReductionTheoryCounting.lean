/- Reading edition
Combines reduction-theory bounds, integer matrix entry, trace, determinant and adjugate
estimates, and counting of residue tables to classify reduction matrices into congruence
classes with explicit Ackermann-type bounds.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.O.OrbitTransitivityDischarge
import P.Siegel.D.DominanceClosurePropertiesOfForms

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 PureShimura2.Datum2 PureShimura2.L PureShimura2.R Matrix
open Siegel2 (intMatrixToReal2 LaurentPoly)
open scoped Kronecker

theorem reduced_mono {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : LaurentPoly c Q χ) (l : c' ≤ c) : LaurentPoly c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem conj_entry_bound_of_reduced (haStep : ConjugatedMatrixEntryBound) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : ScaleAtLeast65536 R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : LaurentPoly (1 / R) ((intMatrixToReal2 P)ᵀ * Q * intMatrixToReal2 P) χ)
    (d : Q.det ≠ 0) (s : (intMatrixToReal2 Y)ᵀ * Q = Q * intMatrixToReal2 Y) (h0 : 0 < ν) (t : (intMatrixToReal2 Y * intMatrixToReal2 Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  haStep κ R B c Q (intMatrixToReal2 Y) (intMatrixToReal2 P) (intMatrixToReal2 P') (P' * Y * P) χ ν
    (by rw [← intCastMatrix_mul, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [intCastMatrix_mul, intCastMatrix_mul]) w d s h0 t i j

theorem A_mono_right {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem exists_reduction_basis (hGrowth13 : HasAckermannReduction) {D : Datum2} {R b : ℕ} (s : isBoundedDatum D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.IntegralChangeOfBasis P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := hGrowth13 D.n R s.1 s.2.1.1 (D.twistedKillingForm y) (PrimeFiltrationFamily.twisted_killing_posDef hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (Setup6.standardProductBasis (j := 1) s.1))
  exact ⟨P, hy, χ, reduced_mono w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem base_point_reduced {D : Datum2} {b₁ b : ℕ} (z : QuadraticFormGrowthBounds D b₁) (b1 : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (exists_injective_family_of_distinct_fibers : 0 < b) :
    D.IntegralChangeOfBasis 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨hOneLeZ2, dvd_of_hat_eq_zero, hBaseEq8⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : IntGL D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have hBPos : (0 : ℝ) < b := by exact_mod_cast exists_injective_family_of_distinct_fibers
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have hOneLeB3 : (1 : ℝ) ≤ b₁ := by exact_mod_cast b1
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(PrimeFiltrationFamily.twisted_killing_posDef hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ hBPos, mul_one]
    have := dvd_of_hat_eq_zero i j
    nlinarith
  · have q0 := hOneLeZ2 m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have cartanForm_map_one : 0 ≤ m ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ hBPos]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR cartanForm_map_one,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) cartanForm_map_one]


theorem gl_det_ne_zero {n : ℕ} (P : IntGL n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (cast_integral_matrix_inv_products (R := ℝ) P).1

theorem reductions_differ_bounded (haStep : ConjugatedMatrixEntryBound) {D : Datum2} {R b : ℕ} (s : isBoundedDatum D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.IntegralChangeOfBasis P (1 / R) y → D.IntegralChangeOfBasis P' (1 / R) y → CellAssignment b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have hTwoRCondition : ScaleAtLeast65536 (2 * R) := by have := s.1; unfold ScaleAtLeast65536 at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have hRPos : (0 : ℝ) < R := by have := s.1; unfold ScaleAtLeast65536 at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have hComparison := ((Siegel2.dominance_closure_properties (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have hReciprocalBound := reduced_mono hComparison (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le hRPos (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set pInvReal := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set pPrimeInvReal := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.twistedKillingForm y
  have hAMulInv : a * pInvReal = 1 := (cast_integral_matrix_inv_products (R := ℝ) P).1
  have hAPrimeMulInv : a' * pPrimeInvReal = 1 := (cast_integral_matrix_inv_products (R := ℝ) P').1
  have e1 : ∀ X, pPrimeInvRealᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, hAPrimeMulInv, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (pInvReal * X) = X := fun X => by rw [← Matrix.mul_assoc, hAMulInv, Matrix.one_mul]
  have e3 : ∀ X, pInvRealᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, hAMulInv, transpose_one, Matrix.one_mul]
  have hAPrimeCancel : ∀ X, a' * (pPrimeInvReal * X) = X := fun X => by rw [← Matrix.mul_assoc, hAPrimeMulInv, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = pInvReal * a' := cast_integral_matrix_mul _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = pPrimeInvReal * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact cast_integral_matrix_mul _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with hGap7
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with hHAux
  have hGHOne : G * H = 1 := (cast_integral_matrix_inv_products (R := ℝ) (P⁻¹ * P')).1
  have hHGOne : H * G = 1 := (cast_integral_matrix_inv_products (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have hCastYBlocks : intMatrixToReal2 Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [intMatrixToReal2, Y, G, H]
  have t1 : intMatrixToReal2 (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have hBlockDetNeZero : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (PrimeFiltrationFamily.twisted_killing_posDef hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (gl_det_ne_zero P) m0) (gl_det_ne_zero P)) (mul_ne_zero (mul_ne_zero (gl_det_ne_zero P') m0) (gl_det_ne_zero P'))
  have sa' : (intMatrixToReal2 Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * intMatrixToReal2 Y := by
    rw [hCastYBlocks, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, e3, hAPrimeCancel]
  have tr : (intMatrixToReal2 Y * intMatrixToReal2 Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [hCastYBlocks, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hGHOne, hHGOne, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := conj_entry_bound_of_reduced haStep hTwoRCondition c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact hReciprocalBound) hBlockDetNeZero sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem abs_mul_entry_le2 {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem abs_trace_le {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem abs_det_le {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem abs_adjugate_le {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine abs_det_le fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem structure_constants_bounded (haStep : ConjugatedMatrixEntryBound) {D : Datum2} {R : ℕ} (s : isBoundedDatum D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : IntGL D.n) y, D.IntegralChangeOfBasis P (1 / R) y → ∀ i j, |(P⁻¹.1 * mulSpec D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have hSBound := s.2.1.2
  have hOneLeR : (1 : ℝ) ≤ R := by have := s.1; unfold ScaleAtLeast65536 at this; exact_mod_cast (show 1 ≤ R by omega)
  have hCastKillingMatrix : intMatrixToReal2 (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℝ := by ext; simp [intMatrixToReal2, killingMatrix2]
  have hCastKronecker : ∀ X : SquareMatrix D.n ℤ, intMatrixToReal2 (X ⊗ₖ X) = intMatrixToReal2 X ⊗ₖ intMatrixToReal2 X := fun X => by ext; simp [intMatrixToReal2]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := hSBound
  have hk : ∀ i j, |killingMatrix2 D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact abs_trace_le (fun a b => abs_mul_entry_le2 (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set killingEntryBound := D.n * (D.n * (R * R)) with heAux4
  have hKillingTensorEntryBound : ∀ i j, |(killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ) i j| ≤ (killingEntryBound * killingEntryBound + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (killingMatrix2 D.L ℤ i.1 j.1), abs_nonneg (killingMatrix2 D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (killingEntryBound * killingEntryBound + 1) ^ (D.n * D.n) with heBound
  have hCardProd3 : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det| ≤ eK := by have := abs_det_le hKillingTensorEntryBound; rwa [hCardProd3] at this
  have hK' : ∀ i j, |(killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := abs_adjugate_le hKillingTensorEntryBound (by omega) i j; rwa [hCardProd3] at this
  have hB : ∀ i j, |mulSpec D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(mulSpec D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, hKPrimeBound, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (killingMatrix2 D.L ℝ ⊗ₖ killingMatrix2 D.L ℝ) * intMatrixToReal2 K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det, adjugate (killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ), by
      have : (killingMatrix2 D.L ℤ).det ≠ 0 := fun e => killing_det_ne_zero (R := ℝ) D.mem (by rw [← hCastKillingMatrix, intMatrixToReal2, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← hCastKillingMatrix, ← hCastKronecker, ← intCastMatrix_mul, mul_adjugate]
      generalize (killingMatrix2 D.L ℤ ⊗ₖ killingMatrix2 D.L ℤ).det = e
      ext a b; simp only [intMatrixToReal2, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (mulSpec D.L ℤ)ᵀ) i j| ≤ e1 := abs_mul_entry_le2 (by rw [hCardProd3]) hKK' hBt
  set e2 := D.n * (e1 * killingEntryBound) with hESq
  have h2 : ∀ i j, |(K' * (mulSpec D.L ℤ)ᵀ * killingMatrix2 D.L ℤ) i j| ≤ e2 := abs_mul_entry_le2 (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (mulSpec D.L ℤ)ᵀ * killingMatrix2 D.L ℤ)) (d • mulSpec D.L ℤ) 0 := ⟨_, rfl⟩
  have hAbEntryBound : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul hKPrimeBound (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have hIndexCard : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, hCardProd3, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have hAbsTraceSqLeT : |(intMatrixToReal2 Ab * intMatrixToReal2 Ab).trace| ≤ (T : ℝ) := by
    have t1 := abs_trace_le (abs_mul_entry_le2 (c := D.n * D.n + D.n) (le_of_eq hIndexCard) hAbEntryBound hAbEntryBound) (le_of_eq hIndexCard)
    have t2 : (intMatrixToReal2 Ab * intMatrixToReal2 Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← intCastMatrix_mul]; simp [intMatrixToReal2, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have hMulTSuccLeA : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have hrZeroCond : R ≤ A 0 R := le_rfl
    have cartanForm_map_one : R * R ≤ A 1 R := Setup6.segmentProfile B hrZeroCond hrZeroCond
    have complement_mul_add : D.n * (R * R) ≤ A 2 R := Setup6.segmentProfile B (Setup6.up n0) cartanForm_map_one
    have theta_structure_properties : killingEntryBound ≤ A 3 R := Setup6.segmentProfile B (Setup6.up n0) complement_mul_add
    have hSqBound12 : killingEntryBound * killingEntryBound ≤ A 4 R := Setup6.segmentProfile B theta_structure_properties theta_structure_properties
    have hEntrySqAddOneLeA : killingEntryBound * killingEntryBound + 1 ≤ A 5 R := Setup6.ad B hSqBound12 (Setup6.constantLift B (by decide))
    have hNSqLe5 : D.n * D.n ≤ A 1 R := Setup6.segmentProfile B n0 n0
    have hEntryBoundPowLeA : (killingEntryBound * killingEntryBound + 1) ^ (D.n * D.n) ≤ A 6 R := Setup6.scale2 B hEntrySqAddOneLeA (Setup6.up hNSqLe5)
    have hFactorialLeA : (D.n * D.n).factorial ≤ A 6 R := Setup6.toPoint2 B (Setup6.up hNSqLe5)
    have hEKLeA : eK ≤ A 7 R := Setup6.segmentProfile B hFactorialLeA hEntryBoundPowLeA
    have hEKMulRLeA : eK * R ≤ A 8 R := Setup6.segmentProfile B hEKLeA (Setup6.up hrZeroCond)
    have hEOneLeA : e1 ≤ A 9 R := Setup6.segmentProfile B (Setup6.up hNSqLe5) hEKMulRLeA
    have hEOneMulEntryBoundLeA : e1 * killingEntryBound ≤ A 10 R := Setup6.segmentProfile B hEOneLeA (Setup6.up theta_structure_properties)
    have hETwoLeA : e2 ≤ A 11 R := Setup6.segmentProfile B (Setup6.up n0) hEOneMulEntryBoundLeA
    have hELeA : e ≤ A 12 R := Setup6.ad B hETwoLeA (Setup6.up hEKMulRLeA)
    have hESqLeA : e * e ≤ A 13 R := Setup6.segmentProfile B hELeA hELeA
    have qc : D.n * D.n + D.n ≤ A 2 R := Setup6.ad B hNSqLe5 (Setup6.up n0)
    have hCardMulESqLeA : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := Setup6.segmentProfile B (Setup6.up qc) hESqLeA
    have hTBound4 : T ≤ A 15 R := Setup6.segmentProfile B (Setup6.up qc) hCardMulESqLeA
    have hTAddOneLeA : T + 1 ≤ A 16 R := Setup6.ad B hTBound4 (Setup6.constantLift B (by decide))
    have hTwoMulRSqLeA : 2 * R ^ 2 ≤ A 2 R := Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (Setup6.scale2 B hrZeroCond (Setup6.constantLift B (by decide)))
    have auxWidth : A 1 (2 * R ^ 2) ≤ A 3 R := (A_mono_right hTwoMulRSqLeA).trans_eq Setup6.A_comp_eq_add
    exact Setup6.segmentProfile B (Setup6.up auxWidth) hTAddOneLeA

  have hTwoMulRSqCondition : ScaleAtLeast65536 (2 * R ^ 2) := by unfold ScaleAtLeast65536 at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [hIndexCard]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), hMulTSuccLeA, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have hrZeroCond : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le hrZeroCond (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos hrZeroCond 2) (by push_cast; nlinarith)
  have p := PrimeFiltrationFamily.mem_period_points_of_mem_domain hy
  have hChiBound := ((Siegel2.dominance_closure_properties _ _ _ _ χ hc w).2 _ χ w).1
  have hChiComparison := ((Siegel2.dominance_closure_properties _ _ _ _ _ m0 ((Siegel2.dominance_closure_properties _ Unit _ _ _ (pow_pos hc 2) hChiBound).1 _ m0 (min_le_right _ _))).2 _ χ
    ((Siegel2.dominance_closure_properties _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.twistedKillingForm y = -((twistMatrix D.L y)ᵀ * killingMatrix2 D.L ℝ) := by rw [twist_transpose_killing p]; rfl
  have hTwistedKillingSymm : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef hy).1
  have a1 : ((d : ℝ) • mulSpec D.L ℝ)ᵀ * D.twistedKillingForm y = (D.twistedKillingForm y ⊗ₖ D.twistedKillingForm y) * -(intMatrixToReal2 K' * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ) := by
    rw [q, show ∀ X : SquareMatrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (intMatrixToReal2 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (mulSpec D.L ℝ), ← isHom_iff_structureMatrix.1 (isAut_involution p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (conj_entry_bound_of_reduced haStep hTwoMulRSqCondition cc (fromBlocks (D.twistedKillingForm y ⊗ₖ D.twistedKillingForm y) 0 0 (D.twistedKillingForm y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show intMatrixToReal2 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (intMatrixToReal2 P.1 ⊗ₖ intMatrixToReal2 P.1) 0 0 (intMatrixToReal2 P.1) by
        ext (a | a) (b | b) <;> simp [intMatrixToReal2]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, intMatrixToReal2] using reduced_mono hChiComparison low) (by
      have := (PrimeFiltrationFamily.twisted_killing_posDef hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, hTwistedKillingSymm, transpose_transpose] at a2
      rw [show intMatrixToReal2 Ab = fromBlocks 0 (-(intMatrixToReal2 K' * (mulSpec D.L ℝ)ᵀ * killingMatrix2 D.L ℝ)) ((d : ℝ) • mulSpec D.L ℝ) 0 by
        rw [hA, ← hCastKillingMatrix]; ext (a | a) (b | b) <;> simp [intMatrixToReal2, mulSpec, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (hAbsTraceSqLeT.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem card_bounded_tables {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem card_zmod_matrices {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem counting_bound_le {n R N M b b₁ : ℕ} (B : ScaleAtLeast65536 R) (nR : n ≤ R) (hN : N ≤ A 17 R) (hMLe17 : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := Setup6.segmentProfile B (Setup6.constantLift B (by decide)) hN
  have cartanForm_map_one : 2 * N + 1 ≤ A 19 R := Setup6.ad B q0 (Setup6.constantLift B (by decide))
  have hNSqLe5 : n * n ≤ A 1 R := Setup6.segmentProfile B n0 n0
  have complement_mul_add : (2 * N + 1) ^ (n * n) ≤ A 20 R := Setup6.scale2 B cartanForm_map_one (Setup6.up hNSqLe5)
  have theta_structure_properties : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := Setup6.scale2 B complement_mul_add (Setup6.up n0)
  have hMPowLeA : M ^ n ≤ A 1 R := Setup6.scale2 B (hMLe17 : M ≤ A 0 R) n0
  have hTensorBound : (M ^ n) ^ n ≤ A 2 R := Setup6.scale2 B hMPowLeA (Setup6.up n0)
  have hSqBound12 := Setup6.segmentProfile B theta_structure_properties (Setup6.up hTensorBound : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ hSqBound12
    _ ≤ b := l

theorem exists_congruence_classifier (haStep : ConjugatedMatrixEntryBound) {D : Datum2} {R b b₁ : ℕ} (s : isBoundedDatum D R) (traceOrthogonalCenter : FiniteSameValueFiber D b₁) (l : A 22 R * b₁ ≤ b) (exists_injective_family_of_distinct_fibers : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : IntGL D.n → Fin b,
      ∀ P P' y y', D.IntegralChangeOfBasis P (1 / R) y → D.IntegralChangeOfBasis P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.level2 M := by
  intro M m0 hMLe17
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := structure_constants_bounded haStep s
  obtain ⟨β, hβ⟩ : ∃ β : IntGL D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * mulSpec D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → harm D.L (a * c⁻¹).1 := fun a c e => isHom_iff_structureMatrix.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, hBetaQEq, hQEqOfBetaEq⟩ : ∃ Q : IntGL D.n → IntGL D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, harm D.L (intMatrixToReal2 (Q P * P⁻¹).1) := fun P => isHom_intMatrixToReal (hm _ _ (hBetaQEq P))
  choose Y z hOneLeZ2 dvd_of_hat_eq_zero hBaseEq8 using fun P => orbitTransitivity_holds _ _ _ D.mem _ ((h1 P).periodPoints2 (cast_integral_matrix_inv_products _).1 D.mem)
  have hComponentTransfer := fun P => (hBaseEq8 P).symm ▸ exp_ad_mem_hermitianDomain (Y P) (mem_connectedComponentIn (hOneLeZ2 P))
  have starMap : ∀ P y, D.IntegralChangeOfBasis P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : IntGL D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have hFibreFinite : {z ∈ periodPoints2 D.L | twistMatrix D.L z = twistMatrix D.L D.y₀}.Finite := finite_fiber2 D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let residueMatrices : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (hFibreFinite.toFinset ×ˢ residueMatrices)
  have mem : ∀ P y, D.IntegralChangeOfBasis P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (starMap P y h i j)), Finset.mem_product.2 ⟨hFibreFinite.mem_toFinset.2 ⟨hOneLeZ2 P, dvd_of_hat_eq_zero P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have hCardTLeB : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := card_bounded_tables
    have c2 : hFibreFinite.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ hFibreFinite]; exact traceOrthogonalCenter
    have hCardResidueMatrices : residueMatrices.card = (M ^ D.n) ^ D.n := card_zmod_matrices
    simp only [T, Finset.card_product, c1, hCardResidueMatrices]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (counting_bound_le s.1 s.2.1.1 hN hMLe17 l)
  let f : IntGL D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE hCardTLeB (T.equivFin ⟨cl P, h⟩) else ⟨0, exists_injective_family_of_distinct_fibers⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, e3⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (cast_integral_matrix_inv_products (R := ℝ) (P' * P⁻¹)).1
  have m : hgZero2 ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := inv_mulVec_mem_domain (h1 P') (cast_integral_matrix_inv_products _).1 D.mem (hComponentTransfer P') (e2 ▸ hComponentTransfer P)
    rw [hQEqOfBetaEq P' P e1.symm] at this
    rwa [mulVec_mulVec, intMatrixToReal2, ← cast_integral_matrix_mul, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have hProductSpec : IsAut2 D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => mulVec_mem_domain_of_translate (isHom_intMatrixToReal a) i D.mem m h) fun v h =>
      ⟨_, inv_mulVec_mem_domain (isHom_intMatrixToReal a) i D.mem m h, by rw [act2, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨hProductSpec, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun e3 p) k)) _

theorem ArithmeticClosedSetReduction {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (hGrowth13 : HasAckermannReduction) (haStep : ConjugatedMatrixEntryBound) (zeroFreeRegion : UniformDedekindZetaZeroFreeRegion F) (sizeBound10 : QuadraticFormGrowthAtPeriodPoints F) : ArithmeticActionClosedSetCriterion (hxPolar F) := by
  intro D R b s l
  have sz : QuadraticFormGrowthBounds D (F R) := sizeBound10 D R (F R) s le_rfl
  have traceOrthogonalCenter : FiniteSameValueFiber D (F R) := zeroFreeRegion D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have hRLeFR : R ≤ F R := J.le_ground_apply g R
  have hFRCondition : ScaleAtLeast65536 (F R) := le_trans B hRLeFR
  have hALeB : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (Setup6.nat_le_iterate_of_bound g h).trans l
  have exists_injective_family_of_distinct_fibers : 0 < b := lt_of_lt_of_le (by decide) ((Setup6.constantLift hFRCondition (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (hALeB 0 (by decide)))
  refine ⟨exists_reduction_basis hGrowth13 s ?_, base_point_reduced sz (le_trans (by decide) hFRCondition) ?_ exists_injective_family_of_distinct_fibers, reductions_differ_bounded haStep s ?_, exists_congruence_classifier haStep s traceOrthogonalCenter ?_ exists_injective_family_of_distinct_fibers⟩
  · exact (A_mono_right hRLeFR).trans (hALeB 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans hRLeFR
    have hFRLeABase : F R ≤ A 0 (F R) := le_rfl
    have cartanForm_map_one : 1 + F R ≤ A 1 (F R) := Setup6.ad hFRCondition (Setup6.constantLift hFRCondition (by decide)) hFRLeABase
    have complement_mul_add : (1 + F R) ^ 2 ≤ A 2 (F R) := Setup6.scale2 hFRCondition cartanForm_map_one (Setup6.constantLift hFRCondition (by decide))
    have theta_structure_properties : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := Setup6.segmentProfile hFRCondition (Setup6.up hFRLeABase) complement_mul_add
    exact (Setup6.segmentProfile hFRCondition (Setup6.up n0) theta_structure_properties).trans (hALeB 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := Setup6.segmentProfile hFRCondition (Setup6.constantLift hFRCondition (by decide)) hRLeFR
    have auxWidth : A 1 (2 * R) ≤ A 2 (F R) := (A_mono_right q0).trans_eq Setup6.A_comp_eq_add
    have hNSqLe5 : 2 * D.n + 1 ≤ A 2 (F R) := Setup6.ad hFRCondition (Setup6.segmentProfile hFRCondition (Setup6.constantLift hFRCondition (by decide)) (nR.trans hRLeFR)) (Setup6.constantLift hFRCondition (by decide))
    exact (Setup6.segmentProfile hFRCondition auxWidth hNSqLe5).trans (hALeB 3 (by decide))
  · exact (Setup6.segmentProfile hFRCondition (A_mono_right hRLeFR : A 22 R ≤ A 22 (F R)) (Setup6.standardProductBasis le_rfl : F R ≤ A 22 (F R))).trans (hALeB 23 (by decide))

end PureShimuraBounds2.ValuationMatrixBounds
