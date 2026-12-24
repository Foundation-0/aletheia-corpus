/- Reading edition
Proves symplectic dot product identities, invariance of mixed theta under unipotent lifts,
expresses coordinates through level characteristics and shifted theta values, and factors
mixed theta over block sums to assemble minors.
-/

import P.MixedShimura.M.MixedThetaSeriesFactorization

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2

variable {g r : ℕ}

theorem symplectic_dot_antisymm (x y : SymplecticIndex g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem dot_transpose_mulVec (B : IsPowerProductForm g r ℝ) (m : Fin r → ℝ) (w : SymplecticIndex g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem quad_symplecticPairing (B V : IsPowerProductForm g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ scaledBoxBudget B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [scaledBoxBudget, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dot_transpose_mulVec, dot_transpose_mulVec,
    symplectic_dot_antisymm (V *ᵥ m)]
  ring

theorem lift_mulVec_components (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) (y : SymplecticIndex (g + r) → ℚ) :
    restrictBaseCoordinates (jacobiBlockMatrix 1 b c *ᵥ y) = restrictBaseCoordinates y - b *ᵥ negRightTail y ∧ negRightTail (jacobiBlockMatrix 1 b c *ᵥ y) = negRightTail y ∧ leftTail (jacobiBlockMatrix 1 b c *ᵥ y) =
      leftTail y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ restrictBaseCoordinates y - c *ᵥ negRightTail y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ negRightTail y := by
  have e0 : y ∘ e3 g r = Sum.elim (restrictBaseCoordinates y) (Sum.elim (leftTail y) (-negRightTail y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (jacobiBlockMatrix 1 b c *ᵥ y) ∘ e3 g r = Sum.elim (restrictBaseCoordinates y - b *ᵥ negRightTail y) (Sum.elim (leftTail y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ restrictBaseCoordinates y -
      c *ᵥ negRightTail y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ negRightTail y) (-negRightTail y)) := by
    rw [jacobiBlockMatrix, matrixBlock, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem to_real_one : toR (1 : MatrixFamily g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mixedTheta_lift_invariant (h2 : GramDeterminantBounds) (h3 : MixedCoordinateStatement) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℚ) (b : IsPowerProductForm g r ℚ)
    (c : ReducedFourVertexData r ℚ) (hc : c.IsSymm) (hb : ∀ p q : IsPowerProductForm g r ℝ, (scaledBoxBudget p q).IsSymm) :
    rankStructure (rationalSymplecticAction (jacobiBlockMatrix 1 b c) T) (jacobiBlockMatrix 1 b c *ᵥ y) = rankStructure T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, to_real_one, Matrix.one_mul] at a3
  have hExMulMiddle : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [ex_add, mul_right_comm]
  obtain ⟨hTauCondition, hMatrixCondition, hMatrixBound, hMatrixRelation, -⟩ := (h3 g r).2.1 (tau2 T) hT.2 (lowerUnit T + realMatrix b)
    (hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T)))
    (a2.add (IsSymm.map (A := realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, hVectorRelation⟩ := lift_mulVec_components b c y
  have hRealMatrixJ : realMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [realMatrix, J, one_apply, apply_ite]
  have hIndexMapSubMulVec : ratVecToReal (restrictBaseCoordinates y - b *ᵥ negRightTail y) = ratVecToReal (restrictBaseCoordinates y) - realMatrix b *ᵥ ratVecToReal (negRightTail y) := by
    rw [← ratToReal_mulVec]; funext i; simp [ratVecToReal]
  have hIndexMapQuadExpression : ratVecToReal (leftTail y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ restrictBaseCoordinates y - c *ᵥ negRightTail y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ negRightTail y) =
      ratVecToReal (leftTail y) - (realMatrix b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ ratVecToReal (restrictBaseCoordinates y) - realMatrix c *ᵥ ratVecToReal (negRightTail y) +
        (2 : ℝ)⁻¹ • (realMatrix b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ realMatrix b *ᵥ ratVecToReal (negRightTail y) := by
    rw [← hRealMatrixJ, show (realMatrix b)ᵀ = realMatrix bᵀ from rfl]
    simp only [← ratToReal_mulVec]
    funext i; simp only [ratVecToReal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, mixedTheta_eq_twisted_mul_exp hTauCondition, hMatrixCondition, hMatrixBound, hMatrixRelation, mixedTheta_eq_twisted_mul_exp hT, g1, g2, hVectorRelation, hIndexMapSubMulVec, hIndexMapQuadExpression, lowerTail, lowerTail, add_mulVec, sub_add_add_cancel, hExMulMiddle, hExMulMiddle]
  generalize ratVecToReal (restrictBaseCoordinates y) = x
  generalize ratVecToReal (negRightTail y) = m
  generalize ratVecToReal (leftTail y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - realMatrix b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (lowerUnit T *ᵥ m + realMatrix b *ᵥ m)) +
      (m ⬝ᵥ (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T)) *ᵥ m + m ⬝ᵥ (β - (realMatrix b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - realMatrix c *ᵥ m +
        (2 : ℝ)⁻¹ • (realMatrix b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ realMatrix b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ lowerUnit T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      quad_symplecticPairing, dot_transpose_mulVec, smul_eq_mul]
    linarith [symplectic_dot_antisymm (realMatrix b *ᵥ m) x, symplectic_dot_antisymm (realMatrix b *ᵥ m) (realMatrix b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, of_real_dot_product m, of_real_dot_product m, of_real_dot_product m, realToComplex_mulVec] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def charVector {M : ℕ} (k : PreservesUpper g r M) : SymplecticIndex (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -pairIndicator k.1 j)

theorem coord_eq_mixedTheta {M : ℕ} (T : CoordinateFamily (g + r)) (k : PreservesUpper g r M) : co M T k = rankStructure T (charVector k) := by
  rw [co, charVector]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [pairIndicator]
  · simp only [Fin.addCases_right, pairIndicator, Option.elim]; split_ifs <;> simp

theorem levelCharVector_components {M : ℕ} (k : PreservesUpper g r M) : ratVecToReal (restrictBaseCoordinates (charVector k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ negRightTail (charVector k) = pairIndicator k.1 ∧
    realPeriodCoords (ratVecToReal (leftTail (charVector k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [negRightTail, charVector], funext fun j => by simp [realPeriodCoords, ratVecToReal, leftTail, charVector]⟩
  rintro (i | i)
  · show ((charVector k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [charVector]
  · show ((charVector k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [charVector]

theorem coeff_eq_theta {M : ℕ} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (k : PreservesUpper g r M) : co M T k =
    eval2 M (tau2 T) (lowerUnit T *ᵥ ratVecToReal (pairIndicator k.1)) k.2 * ex (realPeriodCoords (ratVecToReal (pairIndicator k.1)) ⬝ᵥ hSignSq T *ᵥ realPeriodCoords (ratVecToReal (pairIndicator k.1)) / 2) := by
  rw [coord_eq_mixedTheta, mixedTheta_eq_twisted_mul_exp hT, (levelCharVector_components k).1, (levelCharVector_components k).2.1, (levelCharVector_components k).2.2, add_zero]; rfl

theorem coord_eq_shiftedTheta_mul_exp {M : ℕ} {T : CoordinateFamily (g + r)} (hT : T.IsSymm) (k : PreservesUpper g r M) : co M T k =
    shiftedTeich (tau2 T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (traceOrthogonalCenter T *ᵥ realPeriodCoords (ratVecToReal (pairIndicator k.1))) *
      ex (realPeriodCoords (ratVecToReal (pairIndicator k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ realPeriodCoords (ratVecToReal (pairIndicator k.1)) / 2) := by
  rw [coord_eq_mixedTheta, mixedTheta_eq_tsum, tsum_congr (thetaSummand_factor hT _), tsum_mul_right, (levelCharVector_components k).1, (levelCharVector_components k).2.1,
    (levelCharVector_components k).2.2, add_zero]; rfl

theorem levelThetaNull_eq_theta {M : ℕ} (τ : CoordinateFamily g) (c : LayeredIndex g M) : thetaConstantAtLevel M τ c = realOrder τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [thetaConstantAtLevel, GaloisActionOnDomainPoints.epsilon_eq_first_offset_mul_ratio, theta_eq_classicalTheta]
  congr 1
  funext i; simp

theorem theta_at_zero_eq_theta_constants {M : ℕ} (τ : CoordinateFamily g) : eval2 M τ 0 = thetaConstantAtLevel M τ := funext fun c => by
  rw [eval2, lowerTail, levelThetaNull_eq_theta, add_zero]; simp [ex_zero]

theorem coord_none_eq_thetaNull {M : ℕ} {T : CoordinateFamily (g + r)} (hT : T.IsSymm) (c : LayeredIndex g M) : co M T (none, c) = thetaConstantAtLevel M (tau2 T) c := by
  have : realPeriodCoords (ratVecToReal (pairIndicator (none : UpperIndex r))) = 0 := funext fun j => by simp [realPeriodCoords, ratVecToReal, pairIndicator]
  rw [coord_eq_shiftedTheta_mul_exp hT, this, mulVec_zero, zero_dotProduct, zero_div, ex_zero, mul_one, levelThetaNull_eq_theta, theta_eq_shifted_theta_zero]

section Prod
variable {g₁ r₁ : ℕ}

theorem mixedTheta_blockSum {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)} (hs : s ∈ siegelBlockMatrices g₁ r₁) (hT : T ∈ siegelBlockMatrices g r)
    (y : SymplecticIndex ((g₁ + g) + (r₁ + r)) → ℚ) : rankStructure (reindexedBlockDiagonal s T) y =
      rankStructure s (y ∘ Sum.map (blockIndexEquiv g₁ r₁ g r ∘ .inl) (blockIndexEquiv g₁ r₁ g r ∘ .inl)) *
        rankStructure T (y ∘ Sum.map (blockIndexEquiv g₁ r₁ g r ∘ .inr) (blockIndexEquiv g₁ r₁ g r ∘ .inr)) := by
  rw [mixedTheta_eq_tsum, mixedTheta_eq_tsum, mixedTheta_eq_tsum, tsum_mul_tsum_of_summable_norm (summable_norm_thetaSummand2 hs _) (summable_norm_thetaSummand2 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ blockIndexEquiv g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ blockIndexEquiv g₁ r₁ g r ∘ .inl) +
        (u ∘ blockIndexEquiv g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ blockIndexEquiv g₁ r₁ g r ∘ .inr) := fun u v =>
    ((blockIndexEquiv g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : paddedIntSubRight y (Fin.appendEquiv g₁ g n) ∘ blockIndexEquiv g₁ r₁ g r ∘ .inl =
      paddedIntSubRight (y ∘ Sum.map (blockIndexEquiv g₁ r₁ g r ∘ .inl) (blockIndexEquiv g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [blockIndexEquiv]
  have hAppendCompInr : paddedIntSubRight y (Fin.appendEquiv g₁ g n) ∘ blockIndexEquiv g₁ r₁ g r ∘ .inr =
      paddedIntSubRight (y ∘ Sum.map (blockIndexEquiv g₁ r₁ g r ∘ .inr) (blockIndexEquiv g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [blockIndexEquiv]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (reindexedBlockDiagonal s T *ᵥ u) ∘ blockIndexEquiv g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ blockIndexEquiv g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ blockIndexEquiv g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [reindexedBlockDiagonal, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [thetaSummand6, thetaSummand6, thetaSummand6, ← ex_add, d, d (paddedIntSubRight _ _), d (ratVecToReal _), ← Function.comp_assoc (reindexedBlockDiagonal s T *ᵥ _),
    ← Function.comp_assoc (reindexedBlockDiagonal s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← hAppendCompInr]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem index_vector_injective : Function.Injective (pairIndicator : UpperIndex r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, pairIndicator (some p) = pairIndicator (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [pairIndicator, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [pairIndicator] using congrFun h q.1.1
  · simpa [pairIndicator] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have hQRight := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 hQRight
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem exists_restricted_index {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : UpperIndex R) : ∃ o' : UpperIndex r, pairIndicator o' = pairIndicator o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [pairIndicator, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [pairIndicator, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [pairIndicator, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [pairIndicator, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem exists_index_extension_disjoint {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : UpperIndex r) : ∃ o : UpperIndex R, pairIndicator o ∘ f = pairIndicator o' ∧ pairIndicator o ∘ f' = pairIndicator none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [pairIndicator, hf.injective.eq_iff],
      funext fun j => by simp [pairIndicator, hd]⟩

end Prod

theorem infinitesimal_minors_of_inputs (h2 : GramDeterminantBounds) (hA : AnalyticUniformization.ExpSeriesAnalyticity) (h1 : LieBlockAlgebraStatement) (h3 : MixedCoordinateStatement) : hBOne := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), realPeriodCoords (ratVecToReal m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [realPeriodCoords, ratVecToReal]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => mixedTheta_lift_invariant h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, analyticAt_mixedTheta hA hT, fun M k => ⟨?_, coord_none_eq_thetaNull hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (e3 g r).symm) (e3 g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (e3 g r).symm = Y at e ⊢
    rw [mixedTheta_eq_twisted_mul_exp hT, show restrictBaseCoordinates Y = x from funext fun i => e (.inl i), show leftTail Y = b from funext fun j => e (.inr (.inl j)),
      show negRightTail Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [coeff_eq_theta hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ hRho6 using exists_restricted_index s1
    choose ρ₂ hRhoSecond using exists_restricted_index s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [coord_eq_mixedTheta, coord_eq_mixedTheta, coord_eq_mixedTheta, mixedTheta_blockSum hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [charVector, blockIndexEquiv, hRho6, hRhoSecond]
    · obtain ⟨o, hCastAddRestriction, hNatAddRestriction⟩ : ∃ o : UpperIndex (r₁ + r), pairIndicator o ∘ Fin.castAdd r = pairIndicator k₁.1 ∧ pairIndicator o ∘ Fin.natAdd r₁ = pairIndicator k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(exists_index_extension_disjoint s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, exists_index_extension_disjoint s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (index_vector_injective ((hRho6 o).trans hCastAddRestriction)) (funext ?_), Prod.ext (index_vector_injective ((hRhoSecond o).trans hNatAddRestriction)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end MixedShimura2.B
