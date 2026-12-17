/- Reading edition
Extracts from an isogeny between period points an invertible matrix intertwining their
period rows, an integer matrix scaling minors, and a quadratic form comparison bounded by
a cube of the degree.
-/

import P.PureShimura.I.IntegralityOfTracedHeightMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open HasLocalProductExpansion (parameterFiber)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 up toR_intCast2)
open PureShimura2.SubdataAndModularForms.T (clear complexMatrix_smul complexMatrix_intCast)
variable {g : ℕ} {σ σ' : CoordinateFamily g}

open scoped MatrixOrder in
theorem dotProduct_le_trace_mul {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := inner_sq_le_of_posSemidef h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem intCast_map_mul {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = intToComplex F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem isogeny_period_relation (h : σ ∈ siegelProof g) (h' : σ' ∈ siegelProof g) {N : ℕ} {φ : MatrixFamily g ℚ} (i : IsBoundedIsogeny2 N σ σ' φ) : ∃ (Λ : CoordinateFamily g) (F : MatrixFamily g ℤ) (q : ℕ),
    periodGraphQuotient σ' * hMem8 φ = Λ * periodGraphQuotient σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, hOrderAux σ' (F * S) = q ^ g * Λ.det * hOrderAux σ S) ∧ ∀ s,
      |(intMatrixToReal2 F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * hcLe2 σ') *ᵥ (intMatrixToReal2 F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * hcLe2 σ) *ᵥ s| := by
  obtain ⟨hPosDef2, ⟨q, q0, cartanForm_map_one, hq⟩, hInvertible, c⟩ := i
  obtain ⟨F, hF : intToRat F = _⟩ := clear hq
  have r1 : local_rules (toR φ) = hMem8 φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := eq_mul_quotient_of_mul_zero (τ := σ) (Y := periodGraphQuotient σ' * hMem8 φ) (by
    have := congrArg (fun M => periodGraphQuotient σ' * local_rules M * periodGraphInclusion σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (periodGraphQuotient σ'), (norm_charpoly_root_le h').2.2.1, Matrix.mul_assoc _ (local_rules (hcLe2 σ)), (norm_charpoly_root_le h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, cartanForm_map_one, left_ne_zero_of_mul (b := (periodGraphQuotient σ * (hMem8 φ⁻¹ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (hMem8 φ), ← T.complexMatrix_mul, mul_nonsing_inv _ hPosDef2.isUnit,
      ← Siegel2.ThetaAndLieBounds.T.rat_matrix_one, complexMatrix_intCast, map_one, Matrix.one_mul, periodGraphQuotient, fromCols_mul_fromRows]
    simp
  · generalize (periodGraphQuotient σ' * hMem8 φ).toCols₁ = Λ at e
    rw [hOrderAux, hOrderAux, intCast_map_mul, ← complexMatrix_intCast, hF, complexMatrix_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, one_le_I_two, alpha_add_three_le_two_pow_I_two, -⟩ := (complex_structure_properties g).1 σ h
  obtain ⟨-, hSymm, hPosDef, -⟩ := (complex_structure_properties g).1 σ' h'
  have k : ∀ σ ∈ siegelProof g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * hcLe2 σ) *ᵥ s| = s ⬝ᵥ Siegel2.extendModuli σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((complex_structure_properties g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * Siegel2.extendModuli σ' * toR φ = Siegel2.extendModuli σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [Siegel2.extendModuli, Siegel2.extendModuli, ← eq_neg_of_add_eq_zero_left one_le_I_two, ← eq_neg_of_add_eq_zero_left hSymm, conjTranspose_eq_transpose_of_trivial,
      Siegel2.ThetaAndLieBounds.T.toR_mul7, Siegel2.ThetaAndLieBounds.T.toR_mul7, Siegel2.ThetaAndLieBounds.T.toR_mul7, Siegel2.ThetaAndLieBounds.T.toR_J, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((hcLe2 σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := dotProduct_le_trace_mul alpha_add_three_le_two_pow_I_two (hPosDef.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ alpha_add_three_le_two_pow_I_two.det_pos.ne'.isUnit, trace_neg, Siegel2.ThetaAndLieBounds.T.trace_to_real2, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← toR_intCast2, hF, Siegel2.ThetaAndLieBounds.T.toR_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ Siegel2.extendModuli σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ Siegel2.extendModuli σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hInvertible) s0)

theorem weight_basis_assembly : ModularFunctionBounds.thetaRatioBoundOfInputs := fun hRate3 intCast_mulVec_eq hScaledBound is g => by
  obtain ⟨M₀, m0, hScaledBound⟩ := hScaledBound g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, hScaledBound⟩ := hScaledBound M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, intCast_mulVec_eq⟩ := intCast_mulVec_eq n g q
  obtain ⟨depBound, hRate3⟩ := hRate3 n
  obtain ⟨K, e1, e2, hKLarge⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * depBound ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * depBound, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, hLLarge⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 targetFam γ φ y n1 s1 hDegree hB h h' a f f' s i hInvJNonneg hNeZero hMonomialValue => ?_⟩
  have hy : y ∈ IsTrivialOn D (realSquareMatrix l) := ⟨s.1.1, f⟩
  have hy' : act2 γ y ∈ IsTrivialOn D (realSquareMatrix l') := ⟨(spread_bound_preserved_by_action a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((intCast_mulVec_eq D l r τ B n1 s1 hDegree h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, hUSpec⟩ := U s
  obtain ⟨P, hP⟩ := (hRate3 D B n1 s1 hDegree 3 B y s.1).1
  obtain ⟨Λ, F, q₀, one_le_I_two, q0, cartanForm_map_one, hLambdaNonneg, alpha_add_three_le_two_pow_I_two, hFSpec⟩ := isogeny_period_relation (signMatrix h hy) (signMatrix h' hy') i
  have H := hScaledBound _ (signMatrix h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(hUSpec A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 ((hUSpec A' m').2.2 A m)).trans (intMatrixToReal_mul3 _ _))) _ u1).eq,
      by exact_mod_cast (hUSpec A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (signMatrix h hy) _ (signMatrix h' hy') φ B _ Λ (by positivity) i one_le_I_two H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, hTPrimeCond, ht'⟩ := hMonomialValue ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have hTwoLeB : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have hPowBound : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have hPowLeCastPow : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact pow_le_pow_of_le6 hTwoLeB l
  obtain ⟨I, hI⟩ := exists_nonzero_expansion_minor (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, selectByKeyOrder D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (gram_det_ne_zero_and_projection_eq hB hy.1).1
    rw [Matrix.mul_assoc, ← intToComplex_mul_cancel (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := killingMatrix2 D.L ℂ * parameterFiber D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, det_mul_eq_dot_minors] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [selectByKeyOrder, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (stepFamily3 (signMatrix h hy) δ hδ (I j)).1.trans (hPowBound _)
  have w := fun j => (hP (I' j)).trans ((hPowBound _).trans (hPowLeCastPow _ hKLarge))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (hPowLeCastPow _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (castVec_mulVec2 γ.1 (P.1ᵀ (I' j)))).trans (pair_form_invariant_of_congruence a y _)).trans_le (w j)⟩)
  have hRank := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (hFSpec _).trans ((mul_le_pow_add8 hTwoLeB (pow_le_pow_left₀ hBNonneg (by linarith) 3) (v j) (abs_nonneg _)).trans (hPowLeCastPow _ e2)) using 3 <;>
      simp only [intMatrixToReal2, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have hActionMulEq : selectByKeyOrder D B₀ (act2 γ y) (γ.1 * P.1.submatrix id I') * D.idx5 (domainActionMatrix D γ) y = selectByKeyOrder D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := conjugation_invariance hB a hy.1
    rw [selectByKeyOrder, selectByKeyOrder, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, intCast_map_mul,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (killingMatrix2 D.L ℂ),
      Matrix.mul_assoc _ _ (intToComplex γ.1), show (intToComplex γ.1)ᵀ * killingMatrix2 D.L ℂ * intToComplex γ.1 = _ from cast_matrix_preserves_killing (isAut_unipotent_real a)]
  have idx5 := automorphy_factor_ne_zero5 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, alpha_add_three_le_two_pow_I_two] at a1 a2 a3 hRank
  rw [← hActionMulEq] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := hTwoLeB.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (natCast_le_pow_self4 hTwoLeB k).trans (pow_le_pow_of_le6 hTwoLeB l)
  have m₁ : ∀ {z}, IsBoundedAlgebraic ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → IsBoundedAlgebraic (((B + 2) ^ L) ^ 1) z := fun z => W.CramerKernelSpan.mono z
    ((up hTwoLeB (by positivity) (by push_cast; rfl) c₁).trans ((pow_le_pow_of_le6 hTwoLeB f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => isBoundedAlgebraic_pow t (d b (by omega)) (W.CramerKernelSpan.mono (hs i) ((up hTwoLeB (by positivity) ((add_le_add ((up hTwoLeB (by positivity)
    (by push_cast; exact hPowBound _) c₂).trans (pow_le_pow_of_le6 hTwoLeB (Nat.le_succ _))) (x1 _)).trans (two_pow_mono hTwoLeB _)) c₃).trans ((pow_le_pow_of_le6 hTwoLeB f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ idx5) (mul_ne_zero hInvJNonneg (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * selectByKeyOrder D B₀ (act2 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * hOrderAux (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, hTPrimeCond, left_ne_zero_of_mul hI', hI, hLambdaNonneg, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert hInd2 t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (isBoundedAlgebraic_pow t (d b (by omega)) (isBoundedAlgebraic_pow t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 cartanForm_map_one).trans ((x1 0).trans (pow_le_pow_of_le6 hTwoLeB (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, totalVariationDistance, Int.cast_natCast]
    ring
  · convert hInd2 t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (m₁ a1) (m₁ hRank)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, totalVariationDistance, Pi.smul_apply, smul_eq_mul]
    ring

end PureShimura2.SubdataAndModularForms.R
