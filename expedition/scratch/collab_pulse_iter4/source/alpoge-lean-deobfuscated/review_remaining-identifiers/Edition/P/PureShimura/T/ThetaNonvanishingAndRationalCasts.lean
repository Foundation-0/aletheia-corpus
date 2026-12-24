/- Reading edition
Records multiplicativity of rational-to-complex matrix casts, clears denominators of
rational matrices, and shows some theta constant of given level is nonzero at every Siegel
point.
-/

import P.PureShimura.T.ThetaValueAlgebraicBounds
import P.PureShimura.T.ThetaPeriodMapFrameworkStatements
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent
import P.Siegel.G.GaloisLiftsOfSiegelThetaValues
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints hiding hMem8 realSquareMatrix matrixCentralizer
open W (IsBoundedAlgebraic HasBoundedRepresentative)
open W.CramerKernelSpan
variable {g : ℕ} {τ : CoordinateFamily g} {s : ℂ} {B : ℝ}

theorem exists_lagrangian_reduction (A : MatrixFamily g ℤ) {K : ℤ} (hK : K ≠ 0) (h : Aᵀ * J (Fin g) ℤ * A = K • J (Fin g) ℤ) :
    ∃ γ : Siegel2.SubFamily g, (γ.1 * A).toBlocks₂₁ = 0 := by
  rw [← fromCols_toCols A] at h ⊢
  generalize A.toCols₁ = V at h ⊢
  generalize A.toCols₂ = W at h ⊢
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, show K • J (Fin g) ℤ = fromBlocks 0 (-K • 1) (K • 1) 0 by
    simp [J, fromBlocks_smul], fromBlocks_inj] at h
  obtain ⟨h1, h2, -⟩ := h
  have h3 : Vᵀ * J (Fin g) ℤ * (J (Fin g) ℤ * (Vᵀ * J (Fin g) ℤ)ᵀ) = 0 := by
    rw [transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc (J _ _), Matrix.mul_neg, J_squared, neg_neg,
      Matrix.one_mul, h1]
  generalize Vᵀ * J (Fin g) ℤ = F at h1 h2 h3
  have hr : Module.finrank ℤ (LinearMap.range F.mulVecLin) = g := by
    refine le_antisymm (by simpa using (LinearMap.range F.mulVecLin).finrank_le) ?_
    have := LinearMap.finrank_le_finrank_of_injective (f := F.mulVecLin.rangeRestrict ∘ₗ W.mulVecLin) fun x y e => by
      have : F *ᵥ W *ᵥ x = F *ᵥ W *ᵥ y := congrArg Subtype.val e
      rw [mulVec_mulVec, mulVec_mulVec, h2, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec] at this
      exact smul_right_injective _ (neg_ne_zero.2 hK) this
    simpa using this
  let d := Module.finBasisOfFinrankEq ℤ _ hr
  let c := d.equivFun.toLinearMap ∘ₗ F.mulVecLin.rangeRestrict
  have hc : Function.Surjective c := d.equivFun.surjective.comp F.mulVecLin.surjective_rangeRestrict
  have hC : ∀ x, LinearMap.toMatrix' c *ᵥ x = c x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have kill : ∀ U : Matrix (SymplecticIndex g) (Fin g) ℤ, F * U = 0 → LinearMap.toMatrix' c * U = 0 := fun U hU => by
    ext i j
    have : F.mulVecLin.rangeRestrict (fun k => U k j) = 0 := Subtype.ext (funext fun l => congrFun (congrFun hU l) j)
    exact congrFun ((hC fun k => U k j).trans ((congrArg d.equivFun this).trans (map_zero _))) i
  choose f hf using fun j => hc (Pi.single j 1)
  have cf : LinearMap.toMatrix' c * (Matrix.of f)ᵀ = 1 := by
    ext i j
    change (LinearMap.toMatrix' c *ᵥ f j) i = _
    rw [hC, hf, one_apply, Pi.single_apply]
  generalize LinearMap.toMatrix' c = C at kill cf
  have tr : ∀ X Y : Matrix (Fin g) (SymplecticIndex g) ℤ, X * J (Fin g) ℤ * Yᵀ = -(Y * J (Fin g) ℤ * Xᵀ)ᵀ := fun X Y => by
    rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have cc : C * J (Fin g) ℤ * Cᵀ = 0 := by
    rw [Matrix.mul_assoc, kill]
    rw [← Matrix.mul_assoc, tr, Matrix.mul_assoc, kill _ h3, transpose_zero, neg_zero]
  obtain ⟨X, hX⟩ : ∃ X, C * J (Fin g) ℤ * Xᵀ = 1 := ⟨Matrix.of f * J (Fin g) ℤ, by
    rw [transpose_mul, J_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc C, Matrix.mul_neg, J_squared, neg_neg, Matrix.mul_one, cf]⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin g) (Fin g) ℤ, X * J (Fin g) ℤ * Xᵀ = T - Tᵀ := by
    have hs := tr X X
    generalize X * J (Fin g) ℤ * Xᵀ = S at hs
    refine ⟨Matrix.of fun i j => if i < j then S i j else 0, ?_⟩
    ext i j
    have h1 : S i j = -S j i := congrFun (congrFun hs i) j
    simp only [Matrix.sub_apply, transpose_apply, of_apply]
    rcases lt_trichotomy i j with a | rfl | a
    · simp [a, a.not_gt]
    · simp; omega
    · simp [a, a.not_gt, h1]
  have c1 : C * J (Fin g) ℤ * (X - T * C)ᵀ = 1 := by
    rw [transpose_sub, Matrix.mul_sub, hX, transpose_mul, ← Matrix.mul_assoc, cc, Matrix.zero_mul, sub_zero]
  refine ⟨⟨fromRows (X - T * C) C, SymplecticGroup.mem_iff.2 ?_⟩, by
    rw [fromRows_mul_fromCols, toBlocks_fromBlocks₂₁, kill _ h1]⟩
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, c1, cc, tr _ C, c1, transpose_one, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc T, Matrix.mul_assoc T, c1, transpose_sub, Matrix.mul_sub, hT, transpose_mul, ← Matrix.mul_assoc, tr X C, hX]
  simp [J]

theorem clear {a b : Type} {N : ℕ} {α : Matrix a b ℚ} (h : ∀ i j, (α i j).den ∣ N) :
    ∃ A : Matrix a b ℤ, A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • α := by
  choose m hm using h
  refine ⟨Matrix.of fun i j => (α i j).num * m i j, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hm i j, map_apply, of_apply]
  push_cast
  rw [← Rat.mul_den_eq_num, smul_eq_mul]
  ring
theorem complexMatrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (C : Matrix b c ℚ) : hMem8 (A * C) = hMem8 A * hMem8 C :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexMatrix_smul {a b : Type} (q : ℚ) (A : Matrix a b ℚ) : hMem8 (q • A) = (q : ℂ) • hMem8 A := by ext; simp [hMem8]
theorem complexMatrix_intCast (A : MatrixFamily g ℤ) : hMem8 (intToRat A) = GaloisActionOnDomainPoints.hMem8 A := by ext; simp [hMem8, intToRat, GaloisActionOnDomainPoints.intToComplex_apply]

theorem embed2 {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ siegelProof g) (s0 : s ≠ 0) (h : everyAtom s B τ)
    {α : MatrixFamily g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      IsBoundedAlgebraic (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => thetaConstantAtLevel M (rationalSymplecticAction α τ) i ^ 2)
        (fun i => ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂).det * thetaConstantAtLevel M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : intToRat A = _⟩ := clear hd
  have sp : ∀ (α : MatrixFamily g ℚ) (A : MatrixFamily g ℤ), α ∈ symplecticGroup (Fin g) ℚ → intToRat A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => intToRat_injective (by
    rw [rat_matrix_mul, rat_matrix_mul, ratCast_transpose, intToRat_smul, intToRat_J, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := exists_lagrangian_reduction A (by positivity) (sp α A hα hA)
  obtain ⟨l1, hRoutingLower, -, hRoutingCount⟩ := gram_bounds g
  have hp := mul_mem (hRoutingLower γ).1 hα
  have hP : intToRat (γ.1 * A) = (N : ℚ) • (intToRat γ.1 * α) := by rw [rat_matrix_mul, hA, mul_smul_comm]
  have ha : α = intToRat γ⁻¹.1 * (intToRat γ.1 * α) := by
    rw [← mul_assoc, ← rat_matrix_mul, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [intToRat]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, intToRat γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have hScaledOrth : ((N : ℂ)⁻¹ • (GaloisActionOnDomainPoints.hMem8 a)ᵀ) * ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 d) = 1 := by
    rw [smul_mul_smul_comm, ← intToComplex_transpose, ← map_mul, ad, GaloisActionOnDomainPoints.complexMatrix_smul, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : hMem8 p = fromBlocks ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 a) ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 b') 0 ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 d) := by
    have := congrArg hMem8 hP
    rw [complexMatrix_smul, complexMatrix_intCast, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [GaloisActionOnDomainPoints.intToComplex_apply]
  have ap : rationalSymplecticAction p τ = ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 a * τ + (N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 b') * ((N : ℂ)⁻¹ • (GaloisActionOnDomainPoints.hMem8 a)ᵀ) := by
    change ((hMem8 p).toBlocks₁₁ * τ + (hMem8 p).toBlocks₁₂) * ((hMem8 p).toBlocks₂₁ * τ + (hMem8 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv hScaledOrth]
    simp
  obtain ⟨p1, -, p2⟩ := (hRoutingCount p hp).2 τ hτ
  have hBlockEq : (hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂ = den δ.1 (rationalSymplecticAction p τ) * ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 d) := by
    rw [ha, complexMatrix_mul, complexMatrix_intCast, ← fromBlocks_toBlocks (GaloisActionOnDomainPoints.hMem8 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hScaledOrth, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := degree_blockSum_ge hτ h hN hM aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, intToComplex_transpose, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, hOneLeZ2, -, dvd_of_hat_eq_zero⟩ := b.mono δ
  obtain ⟨t, t2, hEstimate13⟩ := dvd_of_hat_eq_zero _ p1
  have d0 := ((hRoutingLower δ).2 _ p1).1
  have hDenPos : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [hBlockEq, ha, p2 _ (hRoutingLower δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (rationalSymplecticAction p τ)).det = Δ at *
  have hRNeZero : (R : ℂ) ≠ 0 := by exact_mod_cast hDenPos.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [hRNeZero, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (natPow_isBoundedAlgebraic N g) (isBoundedAlgebraic_of_root_of_unity2 (z := t ^ 2 / Δ * ζ i ^ 2) (n := 8 * M ^ 2) (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, hEstimate13]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), hOneLeZ2, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have hDetLe : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (pow_le_exp_mul2 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (natPow_isBoundedAlgebraic R (2 * g)) (int_isBoundedAlgebraic _ hDetLe)) (pow (h fun j => ((i j : ℕ) : ℚ) / M) 2) using 1
      rw [Sum.elim_inr, show (GaloisActionOnDomainPoints.hMem8 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, thetaConstantAtLevel, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]

theorem exists_theta_ne_zero3 {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hτ : τ ∈ siegelProof g) : ∃ i, thetaConstantAtLevel M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := b.ratIndicator τ hτ
  obtain ⟨i, hi⟩ := Finset.card_pos.1 ((b.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  exact ⟨i, Finset.prod_ne_zero_iff.1 h i hi⟩

theorem exceptionRateNNReal (base : Siegel2.ThetaBaseExistence) : boundedCoordinateWitness := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4, fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', hMPrimeSpec, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : everyAtom (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (ThetaAndLieBounds.theta_standard_rational complex_structure_properties base (ThetaAndLieBounds.dist2 complex_structure_properties)) hτ (by omega) s0 hs
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have hTwoLeBase : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have hExpBound : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (doubleCoverPoly _ 4 hTwoLeBase)
    have h1 := le_self_pow₀ (one_le_two.trans hTwoLeBase) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  refine ⟨⟨Function.ne_iff.2 (exists_theta_ne_zero3 b' hτ), _, s1, fun i => mono (a _) (le_trans ?_ hExpBound)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := embed2 b hM hN hτ s1 a hα hn
    obtain ⟨i, hi⟩ := exists_theta_ne_zero3 b (periodComplexStructure_action gram_bounds hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) hExpBound⟩

theorem zeroShift (base : Siegel2.ThetaBaseExistence) : FrobeniusChoiceStatement := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M)), by have := Fintype.card_pos (α := Equiv.Perm (LayeredIndex g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, hOneLeZ2, -, dvd_of_hat_eq_zero⟩ := b.mono δ
    obtain ⟨t, t2, hEstimate13⟩ := dvd_of_hat_eq_zero _ hτ
    obtain ⟨i, hi⟩ := exists_theta_ne_zero3 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * thetaConstantAtLevel M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * thetaConstantAtLevel M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (hEstimate13 ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, hOneLeZ2, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (LayeredIndex g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, hKappa, v⟩ := (compatibleLift_of_integral_action complex_structure_properties gram_bounds δ hτ (ratIndicator_invariant_of_level_two complex_structure_properties (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero hKappa, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := IsKeyConsistent.exists_shift_of_congruent_one h (IsKeyConsistent.cI2 c)
    have := v M _ (by positivity) dvd_rfl (IsKeyConsistent.cI2 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      IsKeyConsistent.thetaValue_shift_by_level _ _ _ hM, ← IsKeyConsistent.thetaNull_eq_rational, ← IsKeyConsistent.thetaNull_eq_rational, uniformHeightOrSubspace.toFamily2, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), ex_intCast, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ hKappa]

end PureShimura2.SubdataAndModularForms.T
