/- Reading edition
Expresses modular theta coordinates as evaluated coefficients, records casts of the
standard symplectic matrix, and shows exponentials of rationals with denominator dividing
N are N-th roots of unity.
-/

import P.MixedShimura.T.ThetaValueBoundsAndSymplecticForms
import P.MixedShimura.T.ThetaLatticeDecompositionAndMajorants

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 MixedShimura2.MixedArithmeticBounds MixedShimura2.MixedArithmeticBounds.I
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open ThetaMatrixArithmetic (survives augmentedCoords twistedTranslate)
variable {g r : ℕ}

lemma coord_eq_evalCoeffs (E : Ext) (M : ℕ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (k : PreservesUpper g r M) :
    co M T k = thetaFourierTerm T (survives M fun i => ((k.2 i : ℕ) : ℤ)) (pairSupportIndicator k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, thetaFourierTerm, eval2]
  simp only [← pairIndicator_cast_eq, Rat.cast_intCast]
  congr 2
lemma toR_J2 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma cast_J2 : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
lemma symplectic_shift_cocycle (τ : CoordinateFamily g) (x y z : SymplecticIndex g → ℝ) {γ : MatrixFamily g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-symplecticPairing2 (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * twistedTranslate (-J (Fin g) ℤ) x (ThetaAndLieBounds.realOrder τ) (z + y) =
      ex ((-symplecticPairing2 x z / 2 : ℝ) : ℂ) * lowerTail τ (x + z) y := by
  have : symplecticPairing2 (γ *ᵥ z) (γ *ᵥ y) = symplecticPairing2 z y := by
    rw [symplecticPairing2, symplecticPairing2, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, thetaTranslate_eq_lowerTail, lower_tail_eq_ex_mul, lower_tail_eq_ex_mul, sympForm_add_right2, sympForm_add_left2, ← add_assoc, ← mul_assoc, ← mul_assoc, ← Siegel2.ValuationGaloisDescent.ex_add,
    ← Siegel2.ValuationGaloisDescent.ex_add]
  congr 2; push_cast; ring
lemma exp_div_pow_eq_one {N q : ℕ} (h : q ∣ N) (hPos13 : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, Siegel2.ValuationGaloisDescent.ex_intCast, pow_mul, zpow_pow_eq_one n (Siegel2.ValuationGaloisDescent.isPrimitiveRoot_ex_inv (left_ne_zero_of_mul hPos13)).pow_eq_one, one_pow]

theorem quadraticForm3 : PointedDifferentialAlgebra.TransformHeightReduction := by
  intro E h0 h1 equivC hPeriod scaleChain dg g
  refine PointedDifferentialAlgebra.frobenius_data_mono (extensionCandidates E h0 h1 hPeriod scaleChain dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((PointedDifferentialAlgebra.pairConsistencyIndicator.const (2 * M)).mul (PointedDifferentialAlgebra.pairConsistencyIndicator.id2.pow 2)).add PointedDifferentialAlgebra.pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow c).add
    (((PointedDifferentialAlgebra.pairConsistencyIndicator.const (c * (r ^ 2 + 1))).mul (PointedDifferentialAlgebra.pairConsistencyIndicator.const (C + 1 + Fintype.card (PreservesUpper g r M)))).add
      ((PointedDifferentialAlgebra.pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.mul PointedDifferentialAlgebra.pairConsistencyIndicator.id2).pow (Fintype.card (SymplecticIndex g))))
  refine ⟨c₁, fun T k α D hTSpec hAlphaSpec ⟨hDPos, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.zero_add_shift_eq_mixed_add_zero.2.1 g r).1 ℚ).1 α).1 hAlphaSpec
  have hT := hTSpec.1
  have hτ : tau2 T ∈ siegelProof g := hT.2
  obtain ⟨eT, hETSpec, -⟩ := (E.zero_add_shift_eq_mixed_add_zero.2.2.1 g r).1 T hT
  have e' := ((E.zero_add_shift_eq_mixed_add_zero.2.2.1 g r).2.1 _ hτ (lowerUnit T) _ hETSpec).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', hTransformSpec, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, hMSpec, -⟩ := (E.zero_add_shift_eq_mixed_add_zero.2.2.1 g r).2.1 _ hτ' (toR γ * lowerUnit T + realMatrix b)
    (hSignSq T + local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T))) (hETSpec.add (IsSymm.map
    ((hs.map _).add ((((E.zero_add_shift_eq_mixed_add_zero.1 g r).1 ℝ 0 0 0 0 0 (realMatrix b) (toR γ * lowerUnit T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have hDRatNeZero : (D : ℚ) ≠ 0 := by exact_mod_cast hDPos.ne'
  have hDRealNeZero : (D : ℝ) ≠ 0 := by exact_mod_cast hDPos.ne'
  have en : ∀ p q, jacobiBlockMatrix γ b s (e3 g r p) (e3 g r q) = A (e3 g r p) (e3 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (e3 g r p)) (e3 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hDRatNeZero]
  let A₀ : MatrixFamily g ℤ := of fun i j => A (e3 g r (.inl i)) (e3 g r (.inl j))
  let B : MixedShimura2.IsPowerProductForm g r ℤ := of fun i j => A (e3 g r (.inl i)) (e3 g r (.inr (.inr j)))
  let S : ReducedFourVertexData r ℤ := of fun i j => A (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j)))
  have a0 : intToRat A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [jacobiBlockMatrix, matrixBlock, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ hDRatNeZero]; rfl
  have hRealBEntryEqDiv : ∀ i j, realMatrix b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [jacobiBlockMatrix, matrixBlock, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [realMatrix, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, intQuadraticForm (local_rules (realMatrix s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : realMatrix s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((realMatrix b)ᵀ * J (Fin g) ℝ * realMatrix b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [jacobiBlockMatrix, matrixBlock, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← toR_J2, realMatrix, map_apply, this]
      simp only [toR, realMatrix, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := sympForm_antisymm2 (realMatrix b *ᵥ augmentedCoords m) (realMatrix b *ᵥ augmentedCoords m)
    rw [quadExp_localRules, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, quad_form_eq_sympForm,
      show symplecticPairing2 (realMatrix b *ᵥ augmentedCoords m) (realMatrix b *ᵥ augmentedCoords m) = 0 by linarith, smul_zero, add_zero]
    simp only [augmentedCoords, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : MatrixFamily g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have hRatCastEqMapMatrix : ∀ X : MatrixFamily g ℤ, intToRat X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), toR_J2] at this
  have hGammaMulInv : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (intToRat A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have hGammaInvEntry : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : MatrixFamily g ℤ) i j / D := fun i j => by
    have : toR (intToRat (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [hRatCastEqMapMatrix, map_neg, map_mul, map_mul, ← hRatCastEqMapMatrix (J _ _), cast_J2, tr, map_neg, map_mul, map_mul, ← tr (J _ _), toR_J2,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, intToRat, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ hDRealNeZero]
  obtain ⟨σ, n, x, hXSpec, key⟩ := equivC.1 g A₀ D hDPos (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change intToRat _ = intToRat _
      have : intToRat A₀ᵀ = (intToRat A₀)ᵀ := rfl
      rw [hRatCastEqMapMatrix, hRatCastEqMapMatrix, map_mul, map_mul, map_zsmul, ← hRatCastEqMapMatrix, ← hRatCastEqMapMatrix, ← hRatCastEqMapMatrix, this, a0, cast_J2, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, hTransformSpec, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hGammaMulInv))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ hDRealNeZero] at key
  have hPos13 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hThetaNeZero, fd, le, hChainDim, hZAux, hKPrimeSpec, hFibreInterp, ok⟩ := V T k hTSpec (2 * M * D ^ 2) r (Finset.univ.image pairSupportIndicator)
    (Nat.pos_of_ne_zero hPos13) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [pairSupportIndicator]
      · simp only [pairSupportIndicator, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 hMSpec
  obtain ⟨hPairing6, ht⟩ := isAlgebraic_height_le_of_bounded (k := k') h1 hKPrimeSpec (div_ne_zero hXSpec hThetaNeZero) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := exists_rescale_of_dvd (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := exists_rescale_of_dvd (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ pairSupportIndicator p.1)
    rw [← mulVec_rescale_eq B hRealBEntryEqDiv, survives_one2] at e2
    obtain ⟨a₃, e3⟩ := exists_rescale_of_dvd (N := D * (M * D)) ⟨2, by ring⟩ hPos13 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← mulVec_rescale_eq _ hGammaInvEntry] at e3
    have hSumEqGammaMulVec : survives (M * D) a₁ + survives (M * D) a₂ = toR γ *ᵥ survives (2 * M * D ^ 2) a₃ := by
      rw [← e3, mulVec_mulVec, hGammaMulInv, one_mulVec, scaledChar_add]
    choose x' hx using fun m => exists_rescale_of_dvd (N := 2 * D ^ 2) ⟨M, by ring⟩ hPos13 (x m)
    have sh := lowerTail_shift_factor (rationalSymplecticAction γ (tau2 T)) (survives (M * D) a₁) (realMatrix b) (toR γ * lowerUnit T) (hSignSq T + local_rules (realMatrix s)) (pairSupportIndicator p.1)
    rw [e2, hSumEqGammaMulVec, lower_tail_eq_ex_mul _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, quadExp_add (hSignSq T) (local_rules (realMatrix s)), add_div, s0,
      Siegel2.ValuationGaloisDescent.ex_add] at sh
    have fin : σ / ϑ * co M (rationalSymplecticAction (jacobiBlockMatrix γ b s) T) p = ∑ m, ex ((-symplecticPairing2 (survives (M * D) a₁) (survives (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((pairSupportIndicator p.1 ⬝ᵥ S *ᵥ pairSupportIndicator p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-symplecticPairing2 (survives (2 * M * D ^ 2) (x' m)) (survives (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (thetaFourierTerm T (survives (2 * M * D ^ 2) (x' m + a₃)) (pairSupportIndicator p.1) / ϑ)))) := by
      have hShiftEq : local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)) =
          local_rules (realMatrix s) + local_rules ((2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [coord_eq_evalCoeffs E M m', thetaFourierTerm, t1, t2, hMSpec, e1, hShiftEq, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have hMulPhaseEq := congrArg (· * (ex ((-symplecticPairing2 (survives (M * D) a₁) (survives (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-symplecticPairing2 (toR γ *ᵥ survives (2 * M * D ^ 2) a₃) (toR γ *ᵥ lowerUnit T *ᵥ augmentedCoords (pairSupportIndicator p.1)) / 2 : ℝ) : ℂ) *
        (ex (intQuadraticForm (hSignSq T) (pairSupportIndicator p.1) / 2) * ex ((pairSupportIndicator p.1 ⬝ᵥ S *ᵥ pairSupportIndicator p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (survives (2 * M * D ^ 2) a₃ + lowerUnit T *ᵥ augmentedCoords (pairSupportIndicator p.1)))
      simp only [Finset.sum_mul] at hMulPhaseEq
      refine Eq.trans (by ring) (hMulPhaseEq.trans (Finset.sum_congr rfl fun m _ => ?_))
      have hIdem4 : MixedShimura2.hIdem4 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := symplectic_shift_cocycle (tau2 T) (survives (2 * M * D ^ 2) (x' m)) (lowerUnit T *ᵥ augmentedCoords (pairSupportIndicator p.1)) (survives (2 * M * D ^ 2) a₃) g2
      rw [hIdem4, hx, thetaFourierTerm, scaledChar_add, ← intQuadraticForm]
      linear_combination (ex ((-symplecticPairing2 (survives (M * D) a₁) (survives (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (intQuadraticForm (hSignSq T) (pairSupportIndicator p.1) / 2) * ex ((pairSupportIndicator p.1 ⬝ᵥ S *ᵥ pairSupportIndicator p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact withinBounds.sum2 _ fun m => withinBounds.exists_root_of_pow_eq N2 hZAux (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, exp_halfForm_pow_eq_one (by positivity),
        one_pow]) (withinBounds.exists_root_of_pow_eq N2 hZAux (exp_div_pow_eq_one ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (withinBounds.exists_root_of_pow_eq N2 hZAux
          (exp_div_pow_eq_one ⟨M ^ 2, by ring⟩ N2 _) (withinBounds.exists_root_of_pow_eq N2 hZAux (exp_halfForm_pow_eq_one hPos13 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := hTSpec.2.1
  obtain ⟨al, hAlSpec⟩ := bounded_annihilators_of_field_coordinates h0 (ne T hT) hTSpec.2.2.2
  have p0 := height_nonneg_of_annihilated h0 al
  have p1 := height_roots_le_card_mul h0 h1 al hAlSpec
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hBoundAtDAddTwo := (b₁ (D + 2) (by linarith)).2
  have hScaledDPowLe : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have hFunctionCardLe : ((Finset.univ : Finset (SymplecticIndex g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (SymplecticIndex g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht hBoundAtDAddTwo
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hBoundAtDAddTwo
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (PreservesUpper g r M) := Nat.cast_nonneg _
  have hCardBoundNonneg : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (SymplecticIndex g) := by positivity
  have hScaledPowNonneg : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, hChainDim.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le hTSpec.2.2.1, hPairing6⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := hScaledDPowLe.trans (le_trans (le_add_of_nonneg_right (by positivity)) hBoundAtDAddTwo)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hBoundAtDAddTwo (by linarith))
    have := mul_le_mul_of_nonneg_left (hFibreInterp.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg hCardBoundNonneg p0, mul_nonneg hScaledPowNonneg p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 hCardNonneg]

end MixedShimura2.ValuationGaloisDescent
