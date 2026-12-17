/- Reading edition
Proves determinant and cast identities for complex matrices and shows matrices with traced
height bounds have algebraic integer entries, building bounded integral bases for fixed
subspaces.
-/

import P.PureShimura.A.AutomorphyFactorsAndProjectorDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open HasLocalProductExpansion (parameterFiber)
open W (SubFamily)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {B₀ : Frame2 D.L D.y₀}
  {T : ℝ} {σ : CoordinateFamily g}

abbrev algebraicIntegers : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem inner_sq_le_of_posSemidef {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem det_conj_mul_eq (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem intToComplex_mul_cancel (e : P * P' = 1) {M : Matrix ι d ℂ} : intToComplex P * (intToComplex P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem consequence_of_common_and_shared (s : Condition T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    matrixTracedHeight T' 4 ((2 * d ^ 2 : ℂ) • (intToComplex P' * negProj H * intToComplex P)) ∧ matrixTracedHeight T' 4 ((2 * d ^ 2 : ℂ) • (intToComplex P' * posProj H * intToComplex P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : matrixTracedHeight T' 1 _ := fun i j => W.CramerKernelSpan.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : intToComplex P * intToComplex P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → matrixTracedHeight T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    isBoundedAlgebraic_add t (d2.mul t c d2 i j) (hInd2 t (isBoundedAlgebraic_mul t (hint n h) (d2 i j)))
  rw [← negProj_conj e', ← posProj_conj e']
  generalize intToComplex P' * H * intToComplex P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [negProj]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [posProj]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem exists_basis_change_traced_height {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : negProj H = F * ((L * F)⁻¹ * L)) (s : Condition T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ IsSeparatelyHolomorphic genericFiberMap.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      matrixTracedHeight T' 4 (intToComplex P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := consequence_of_common_and_shared s e
  obtain ⟨I, hI⟩ := exists_nonzero_minor7 (L := L * intToComplex P) (F := intToComplex P' * F) (by rwa [Matrix.mul_assoc, intToComplex_mul_cancel e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * intToComplex P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (negProj H * intToComplex P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * intToComplex P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' k1_2 hSecond hTPrimeCond i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((finite_entropy_projector s.1).mul (intToComplex_entries_mem _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (intToComplex P') (negProj H) (intToComplex P) ▸ (k T' k1_2 hSecond hTPrimeCond).1 :) i (I j)
theorem matrixTracedHeight.algebraicIntegers {k : ℕ} {G : Matrix ι d ℂ} (h : matrixTracedHeight T k (intToComplex P' * G)) (e : P * P' = 1) : IsSeparatelyHolomorphic algebraicIntegers G :=
  intToComplex_mul_cancel (M := G) e ▸ (intToComplex_entries_mem _ P).mul fun i j => (h i j).1
theorem pair2 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : matrixTracedHeight T 4 (intToComplex P' * G)) {M : Matrix (Fin e) ι ℂ} (m : matrixTracedHeight T 6 (M * intToComplex P)) : IsBoundedAlgebraic (T ^ 10) (M * G).det := by
  rw [← intToComplex_mul_cancel (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem admissibility_along_disc {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : matrixTracedHeight T 4 (intToComplex P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : IsBoundedAlgebraic (T ^ 19) (Gᴴ * intToComplex K * G).det :=
  hInd2 t (pair2 t c c' p h (by
    convert h.height_bound_of_offdiag.mul t c (matrixTracedHeight.up t (M := intToComplex (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, Siegel2.GaloisActionOnDomainPoints.intToComplex_transpose, ← conjTranspose_intToComplex, ← conjTranspose_mul, intToComplex_mul_cancel p, Matrix.mul_assoc]))
end
theorem killing_matrix_cast_complex : intToComplex (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℂ := rfl
theorem stepFamily3 (h : σ ∈ siegelProof g) (δ : Siegel2.SubFamily g) (b : ∀ i j, |hcLe2 (Siegel2.act2 δ.1 σ) i j| ≤ T) (i : SymplecticIndex g) :
    |(intMatrixToReal2 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * hcLe2 σ) *ᵥ (intMatrixToReal2 δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * hcLe2 σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (intMatrixToReal2 δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨hFirstCond, hSum, hThird, -⟩ := (complex_structure_properties g).1 σ h
  replace hSum : _ = _ := hSum
  have e := congrArg intMatrixToReal2 (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [intMatrixToReal_mul3, intMatrixToReal_mul3, show intMatrixToReal2 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(intMatrixToReal2 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * hcLe2 σ) *ᵥ (intMatrixToReal2 δ⁻¹.1)ᵀ i| ≤ T := by
    change |(intMatrixToReal2 δ⁻¹.1ᵀ * (J (Fin g) ℝ * hcLe2 σ * intMatrixToReal2 δ⁻¹.1)) i i| ≤ T
    rw [show intMatrixToReal2 δ⁻¹.1ᵀ * (J (Fin g) ℝ * hcLe2 σ * intMatrixToReal2 δ⁻¹.1) = J (Fin g) ℝ * hcLe2 (Siegel2.act2 δ.1 σ) by
      rw [Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds δ h]
      linear_combination (norm := noncomm_ring) (e * intMatrixToReal2 δ.1 - intMatrixToReal2 δ⁻¹.1ᵀ * J (Fin g) ℝ * intMatrixToReal_inv_mul δ) * hcLe2 σ * intMatrixToReal2 δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := inner_sq_le_of_posSemidef hThird.posSemidef s (hcLe2 σ *ᵥ (intMatrixToReal2 δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (hcLe2 σ), ← dotProduct_mulVec, mulVec_mulVec, Siegel2.extendModuli, neg_mul, mul_assoc, hFirstCond, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left hSum, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem exists_nonzero_expansion_minor (σ : CoordinateFamily g) (δ : Siegel2.SubFamily g) : ∃ I, hOrderAux σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  exists_nonzero_minor7 (L := periodGraphQuotient σ * intToComplex δ⁻¹.1) (F := intToComplex δ.1 * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)) (by
    rw [Matrix.mul_assoc, intToComplex_mul_cancel (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ), periodGraphQuotient, fromCols_mul_fromRows]; simp)
theorem exists_kernel_basis (h : ApproximableFamily D l r τ B q) {m V R} (z : residualTerm2 l r m V R) (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) {P δ} (k : ReducedPositionData D τ x T P δ)
    (s : Condition T P.1 P⁻¹.1 (iSmulAd D.L (permutationTags x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (hEstimate13 : B + q ≤ T) : ∃ Ξ : SquareMatrix D.n ℂ,
      (∀ ξ, (padded_tensor_map_iff l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : Vec2 D.n ℕ, IsSeparatelyHolomorphic algebraicIntegers (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, matrixTracedHeight T 8 (intToComplex δ.1 * coordinateLinearMap r (Ξᵀ i) * intToComplex δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := consequence_of_common_and_shared s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : intToComplex V * (intToComplex P.1 * ((2 * d ^ 2 : ℂ) • (intToComplex P⁻¹.1 * posProj (iSmulAd D.L (permutationTags x)) * intToComplex P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + padded_tensor_map_iff l) * D.pm x * intToComplex P.1) := by
    rw [mul_smul_comm, mul_assoc, intToComplex_mul_cancel P.mul_inv, ← pm_eq_lowerProj, ← Siegel2.GaloisActionOnDomainPoints.ofReal_realMatrix V, show Siegel2.GaloisActionOnDomainPoints.realSquareMatrix V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + padded_tensor_map_iff l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (intToComplex P⁻¹.1 * posProj (iSmulAd D.L (permutationTags x)) * intToComplex P.1) = Y at a e
  have c := (isIntertwiner h).pm (m := D.mem) (m' := D.mem) x
  have routing_lower_bound := (isIntertwiner h).map_ofReal_mul_inv_eq_one
  have hRel := lowerProj_idempotent (mem_periods_of_mem_domain hx.1)
  rw [hx.2, A.Is.conj_action_eq2] at c
  refine ⟨(2 * m : ℂ) • (intToComplex V * (intToComplex P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • intToComplex P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (intToComplex P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) routing_lower_bound * D.pm x * intToComplex P.1
    · linear_combination (norm := noncomm_ring) (hRel + c * padded_tensor_map_iff l * D.pm x + padded_tensor_map_iff l * D.pm x * routing_lower_bound * D.pm x + padded_tensor_map_iff l * hRel) * intToComplex P.1
  · have hIntegral57 : IsSeparatelyHolomorphic algebraicIntegers (ad D.L ℂ (((m : ℂ) • (intToComplex V * (intToComplex P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((intToComplex_entries_mem algebraicIntegers V).mul ((intToComplex_entries_mem _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, Datum2.e2, ad_smul]
    generalize ad D.L ℂ _ = X at hIntegral57
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = intToComplex 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (intToComplex_entries_mem _ 1 i j) (add_mem (hIntegral57 i j) (hIntegral57 i j))) (add_mem (hIntegral57.mul hIntegral57 i j) (hIntegral57.mul hIntegral57 i j))
  · have y2 : intToComplex δ.1 * coordinateLinearMap r (((2 * m : ℂ) • (intToComplex V * (intToComplex P.1 * Y)))ᵀ i) * intToComplex δ⁻¹.1 =
        ∑ j, (2 * Y j i) • intToComplex (δ.1 * hControl5 R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (intToComplex V * (intToComplex P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • permutationTags ((m : ℝ) • frameZeroSet (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Siegel2.GaloisActionOnDomainPoints.intToComplex_apply, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [permutationTags, frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← map_ofReal_rhoLinear, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← Siegel2.GaloisActionOnDomainPoints.ofReal_realMatrix (hControl5 _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine hInd2 t (isBoundedAlgebraic_sum t (by simpa using t1) fun j =>
      isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (hInd2 t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (abs_le_pow_of_sq_le t ?_)))
    obtain ⟨f1, f2⟩ := z.perm_apply_eq_of_fixes_torsion h hx (P.1ᵀ j)
    obtain ⟨hMem, hFRel⟩ := z.digitIndex h hx f1
    have := k.hA _ hMem u v
    have n0 := domainPairMatrix_nonneg2 hx.1 (frameZeroSet (P.1ᵀ j))
    have n1 := domainPairMatrix_nonneg2 hx.1 (frameZeroSet (V *ᵥ P.1ᵀ j))
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3] at this
    refine this.trans (le_trans ?_ (pow_le_pow_of_le6 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine hFRel.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem reduction_chain (k : ModelDimensionFormula) (gatherAt : Siegel2.AdaptedPolynomialBasis) : BoxColumnHeightAssembly := fun nu hFirst hSecond2 hThird2 hkLe3 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := height_bound_of_coordinate_selection gatherAt nu hFirst hSecond2 sp n g q
  obtain ⟨c₂, st⟩ := main_statement_of_component_inputs hThird2 hkLe3 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, hCLarge⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 k1_2 h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (IsTrivialOn D (realSquareMatrix l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := exists_compatible_forms_of_norm_identity h hB k a C0 e
  obtain ⟨x, hx, Z, hZCond, hZSpec⟩ := st D l r τ B n1 s1 k1_2 h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 k1_2 h
  have g2 := fun y hy => quotient_mul_inclusion3 (conjugateTauMatrix (τ y)) (τ y) ▸ det_sub_conj_ne_zero (signMatrix h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx hZSpec
  obtain ⟨U', hUPrimeDetNeZero, hUPrimeSupplement, hUPrimeSpec⟩ := exists_basis_change_traced_height (gram_det_ne_zero_and_projection_eq hB hx.1).1 ((upperProj_eq D x).symm.trans (gram_det_ne_zero_and_projection_eq hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', hWPrimeDetNeZero, hWPrimeSupplement, hWPrimeSpec⟩ := exists_basis_change_traced_height (g2 x hx) (complex_structure_eq_period_projection (signMatrix h hx)) s2' (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ')
  have c0 : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 w0 => by
    simp [(P.2 y hy).1, u0, w0]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx hUPrimeDetNeZero hWPrimeDetNeZero), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ IsTrivialOn D (realSquareMatrix l) := ⟨s.1.1, f⟩
  have routing_lower_bound : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := hZCond.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have hCastKLeT : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, hEstimate13⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, hUSpec⟩ := exists_basis_change_traced_height (gram_det_ne_zero_and_projection_eq hB hy.1).1 ((upperProj_eq D y).symm.trans (gram_det_ne_zero_and_projection_eq hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, w0, hWidthBound, hRest⟩ := exists_basis_change_traced_height (g2 y hy) (complex_structure_eq_period_projection (signMatrix h hy)) s2 (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ)
  have d1 := hCastKLeT (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := hCastKLeT (Fintype.card (SymplecticIndex g)) (by simp; omega)
  have d3 := hCastKLeT (complexDimension2 D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have hRoutingCountLe := hCastKLeT g (by omega)
  replace hUSpec := hUSpec _ le_rfl t d1
  replace hUPrimeSpec := hUPrimeSpec _ routing_lower_bound t d1
  replace hRest := hRest _ le_rfl t d2
  replace hWPrimeSpec := hWPrimeSpec _ routing_lower_bound t d2
  replace k' := k'.mono (by positivity) routing_lower_bound
  obtain ⟨Ξ, x1, hScaledCZero, hCubicBound⟩ := exists_kernel_basis h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨hScaledNOneLe, hTagCapacity, hFirstIndexCard⟩ => ⟨hScaledNOneLe, hTagCapacity.trans routing_lower_bound, fun i j =>
    PureShimura2.W.CramerKernelSpan.mono (hFirstIndexCard i j) (by rwa [pow_one, pow_one])⟩⟩ t (hCastKLeT _ (by omega)) t2 hEstimate13
  have hFixedVector : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∀ ξ, padded_tensor_map_iff l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : SquareMatrix (complexDimension2 D.L D.y₀) ℂ) (W : CoordinateFamily g)
      (U' : SquareMatrix (complexDimension2 D.L D.y₀) ℂ) (W' : CoordinateFamily g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((parameterFiber D B₀ y * U)ᴴ * intToComplex (killingMatrix2 D.L ℤ) * (D.e2 ξ * (parameterFiber D B₀ x * U'))).det ^ p =
      C * ((periodGraphInclusion (τ y) * W)ᴴ * intToComplex (J (Fin g) ℤ) * ((1 + coordinateLinearMap r ξ) * (periodGraphInclusion (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_conj_mul_eq, det_conj_mul_eq, intToComplex_J, killing_matrix_cast_complex, (periodGraph_adjoint_relations (signMatrix h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [Datum2.e2, ad_zero]
  have p0 := fun y hy => hFixedVector y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have hIntegerMatrixAction : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), IsSeparatelyHolomorphic genericFiberMap.toSubring G →
    IsSeparatelyHolomorphic genericFiberMap.toSubring G' → (Gᴴ * intToComplex K * G').det ∈ genericFiberMap := fun K a b => IsSeparatelyHolomorphic.det ((IsSeparatelyHolomorphic.mul (fun i j => star_mem_conjStable (a j i)) (intToComplex_entries_mem _ K)).mul b)
  have hMatrixTransform : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_conj_mul_eq F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have hkLe3 : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ((periodGraphInclusion (τ y))ᴴ * intToComplex (J (Fin g) ℤ) * periodGraphInclusion (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [intToComplex_J, (periodGraph_adjoint_relations (signMatrix h hy).1).1, quotient_mul_inclusion3]; exact det_sub_conj_pair_ne_zero h hx hy
  have hAbsPairingLe : ∀ y ∈ D.X, ∀ u v, hPolar D y (frameZeroSet u) ≤ T₁ → hPolar D y (frameZeroSet v) ≤ T₁ → |((u ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_le_pow_of_sq_le t ((killing_pairing_intCast u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (mul_le_pow_add8 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (domainPairMatrix_nonneg2 hy _)))
  have hAbsConjJEntryLe : ∀ δ : Siegel2.SubFamily g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have hConjugatedSumEq : ∀ a, intToComplex δ'.1 * (periodGraphInclusion (τ x) * W') + ∑ k, a k • (intToComplex δ'.1 * coordinateLinearMap r (Ξᵀ k) * intToComplex δ'⁻¹.1 * (intToComplex δ'.1 * (periodGraphInclusion (τ x) * W'))) =
      intToComplex δ'.1 * ((1 + coordinateLinearMap r (Ξ *ᵥ a)) * (periodGraphInclusion (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, intToComplex_mul_cancel (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, hDCond, hDSpec⟩ := exists_denominator_bound t (hCastKLeT _ (by simp; omega)) (k := 15) (x := assemble_differential_row_bounds (intToComplex δ'.1 * (periodGraphInclusion (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => assemble_differential_row_bounds (intToComplex δ'.1 * ((1 + coordinateLinearMap r (Ξ *ᵥ fun i => (a i : ℕ))) * (periodGraphInclusion (τ x) * W'))))
    (fun a I => matrixTracedHeight.det t hRoutingCountLe fun i j => by
      rw [← hConjugatedSumEq, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact isBoundedAlgebraic_add t (hInd2 t (hWPrimeSpec _ _)) (isBoundedAlgebraic_sum t d1 fun k => isBoundedAlgebraic_mul t (hInd2 t (hint (k := 1) (a k : ℕ) (by
        simpa using hCastKLeT (a k) (by have := (a k).2; simp at this; omega)))) ((hCubicBound k).mul t d2 (hWPrimeSpec.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (coordinates_fixed h hy hx)
      obtain ⟨Y, hIntegral57, y2⟩ := sigma_equivariant h hy hx
      have hDetYWPrimeNeZero : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_sub_conj_ne_zero (signMatrix h hx))) hWPrimeDetNeZero
      rw [← mul_nonsing_inv_cancel_left _ W hDetYWPrimeNeZero.isUnit, ← Matrix.mul_assoc (periodGraphInclusion _), ← Matrix.mul_assoc (periodGraphInclusion _), ← hIntegral57, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (intToComplex _), minors_mul_eq_det_smul]
      simp only [← hConjugatedSumEq]
      exact Submodule.smul_mem _ _ (exists_bounded_coeffs_det_ne_zero _ _ _))
    fun I => IsSeparatelyHolomorphic.det (S := algebraicIntegers) fun i j => (intToComplex_entries_mem _ _).mul (hRest.algebraicIntegers (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ)) _ _
  obtain ⟨E, hECond, hEProperty, E2⟩ := exists_bounded_algebraic_mul_ratio t (hCastKLeT p (by omega)) (hCastKLeT b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 w0) (c0 x hx hUPrimeDetNeZero hWPrimeDetNeZero)
    ⟨admissibility_along_disc t d1 d3 P₁.mul_inv hUSpec fun i j => hAbsPairingLe y hy.1 _ _ (k₁.hP i) (k₁.hP j), hMatrixTransform (gram_det_ne_zero_and_projection_eq hB hy.1).1 u0 u0, hIntegerMatrixAction _ u1 u1⟩
    ⟨admissibility_along_disc t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hRest (hAbsConjJEntryLe _), hIntegerMatrixAction _ hWidthBound hWidthBound⟩
    (admissibility_along_disc t d1 d3 P'.mul_inv hUPrimeSpec fun i j => hAbsPairingLe x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨admissibility_along_disc t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ') hWPrimeSpec (hAbsConjJEntryLe _), hMatrixTransform (hkLe3 x hx x hx) hWPrimeDetNeZero hWPrimeDetNeZero⟩ ⟨hDCond, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' hUPrimeDetNeZero hUPrimeDetNeZero)
    (fun a => ⟨hFixedVector x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 hUPrimeDetNeZero, IsSeparatelyHolomorphic.det (S := algebraicIntegers) ((IsSeparatelyHolomorphic.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (hUSpec.algebraicIntegers P₁.mul_inv j i)) (intToComplex_entries_mem _ _)).mul ((hScaledCZero _).mul (hUPrimeSpec.algebraicIntegers P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨hIntegerMatrixAction _ u1 hUPrimeSupplement, hIntegerMatrixAction _ hWidthBound hWPrimeSupplement, hMatrixTransform (hkLe3 x hx y hy) w0 hWPrimeDetNeZero⟩) fun s hs => by
      have := hDSpec (s • fun I => ∏ j, ((periodGraphInclusion (τ y) * W)ᴴ * intToComplex (J (Fin g) ℤ) * intToComplex δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← det_mul_eq_dot_minors, Matrix.mul_assoc _ (intToComplex δ'⁻¹.1), intToComplex_mul_cancel (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := exists_nonzero_expansion_minor (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_of_le6 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (stepFamily3 (signMatrix h hy) δ k₁.hIndexJ (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero hECond (pow_ne_zero _ w0), ?_⟩
  rintro (S | S) <;> refine PureShimura2.W.CramerKernelSpan.mono ?_ fin
  · convert isBoundedAlgebraic_mul t E2 (hInd2 t (isBoundedAlgebraic_pow t (hCastKLeT p (by omega)) (pair2 t d1 d3 P₁.mul_inv hUSpec (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * killingMatrix2 D.L ℂ)
      fun i j => hInd2 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, selectByKeyOrder, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (hAbsPairingLe y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, killingMatrix2, Siegel2.GaloisActionOnDomainPoints.intToComplex_apply]
  · convert isBoundedAlgebraic_mul t hEProperty (hInd2 t (isBoundedAlgebraic_pow t (hCastKLeT b (by omega)) (pair2 t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hRest
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => hInd2 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, hOrderAux, ← Matrix.mul_assoc, det_mul _ W, ← (periodGraph_adjoint_relations (signMatrix h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (stepFamily3 (signMatrix h hy) δ k₁.hIndexJ j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, intMatrixToReal2, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← intToComplex_J, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, Siegel2.GaloisActionOnDomainPoints.intToComplex_apply, -Fintype.sum_sum_type]

end PureShimura2.SubdataAndModularForms.R
