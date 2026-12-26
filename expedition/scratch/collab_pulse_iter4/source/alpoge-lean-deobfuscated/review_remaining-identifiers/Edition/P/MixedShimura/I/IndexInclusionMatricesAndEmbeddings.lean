/- Reading edition
Develops inclusion matrices attached to index maps and the induced conjugation embedding
of square matrices, proving algebraic rules, symplectic compatibility, entry bounds,
projector commutation and behavior of parabolic elements under these embeddings.
-/

import P.MixedShimura.P.PolynomialBoundsAndArithmeticDescent
import P.MixedShimura.M.MatrixCastsAndLowProjections
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem inclT_mul_eq_submatrix (f : Fin g₀ → Fin g) (A : Matrix (SymplecticIndex g) n R) : (coordinateInclusionMatrix R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [coordinateInclusionMatrix, mul_apply, one_apply]
theorem mul_incl_eq_submatrix (f : Fin g₀ → Fin g) (A : Matrix n (SymplecticIndex g) R) : A * coordinateInclusionMatrix R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [coordinateInclusionMatrix, mul_apply, one_apply]
theorem inclT_mul_incl (hf : Function.Injective f) : (coordinateInclusionMatrix R f)ᵀ * coordinateInclusionMatrix R f = 1 := by
  rw [inclT_mul_eq_submatrix]; exact submatrix_one _ (hf.sumMap hf)
theorem incl_mul_incl (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : coordinateInclusionMatrix R f * coordinateInclusionMatrix R h = coordinateInclusionMatrix R (f ∘ h) := by
  rw [mul_incl_eq_submatrix]; ext a (b | b) <;> rfl
theorem incl_id : coordinateInclusionMatrix R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem inclT_mul_incl_disjoint (d : ∀ a b, f a ≠ h b) : (coordinateInclusionMatrix R f)ᵀ * coordinateInclusionMatrix R h = 0 := by
  rw [inclT_mul_eq_submatrix]; ext (a | a) (b | b) <;> simp [coordinateInclusionMatrix, one_apply, d]
theorem J_mul_incl (f : Fin g₀ → Fin g) : J (Fin g) R * coordinateInclusionMatrix R f = coordinateInclusionMatrix R f * J (Fin g₀) R := by
  have : coordinateInclusionMatrix R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [coordinateInclusionMatrix, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem inclT_mul_J (f : Fin g₀ → Fin g) : (coordinateInclusionMatrix R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (coordinateInclusionMatrix R f)ᵀ := by
  have := congrArg transpose (J_mul_incl (R := R) f)
  simpa [J_transpose] using this
theorem diagonal_mul_incl (d : SymplecticIndex g → R) (f : Fin g₀ → Fin g) : diagonal d * coordinateInclusionMatrix R f = coordinateInclusionMatrix R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [coordinateInclusionMatrix, one_apply, e]
theorem incl_map {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (coordinateInclusionMatrix R f).map φ = coordinateInclusionMatrix S f := by
  ext a b; simp [coordinateInclusionMatrix, one_apply, apply_ite φ]
theorem abs_incl_mul_le (hf : Function.Injective f) {N : ℕ} {B : Matrix (SymplecticIndex g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(coordinateInclusionMatrix ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (coordinateInclusionMatrix ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← inclT_mul_eq_submatrix, ← Matrix.mul_assoc, inclT_mul_incl hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [coordinateInclusionMatrix, mul_apply, one_apply, e]
theorem abs_up_le (hf : Function.Injective f) {N : ℕ} {B : MatrixFamily g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := abs_incl_mul_le hf (B := (coordinateInclusionMatrix ℤ f * B)ᵀ) (fun i j => abs_incl_mul_le hf hB j i) y x
  have e : coordinateInclusionMatrix ℤ f * (coordinateInclusionMatrix ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def upLinear (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : MatrixFamily g₀ R →ₗ[R] MatrixFamily g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem up_add (A B : MatrixFamily g₀ R) : up f (A + B) = up f A + up f B := (upLinear R f).map_add A B
theorem up_sub (A B : MatrixFamily g₀ R) : up f (A - B) = up f A - up f B := (upLinear R f).map_sub A B
theorem up_smul (c : R) (A : MatrixFamily g₀ R) : up f (c • A) = c • up f A := (upLinear R f).map_smul c A
theorem up_zero : up f (0 : MatrixFamily g₀ R) = 0 := (upLinear R f).map_zero
theorem up_mul_up2 (hf : Function.Injective f) (A B : MatrixFamily g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coordinateInclusionMatrix R f)ᵀ, inclT_mul_incl hf, Matrix.one_mul]
theorem up_mul_up_disjoint (d : ∀ a b, f a ≠ h b) (A : MatrixFamily g₀ R) (B : MatrixFamily g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coordinateInclusionMatrix R f)ᵀ, inclT_mul_incl_disjoint d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem transpose_up (A : MatrixFamily g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem up_up (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : MatrixFamily g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← incl_mul_incl, transpose_mul, Matrix.mul_assoc]
theorem up_id (A : MatrixFamily g R) : up id A = A := by simp [up, incl_id]
theorem mul_up_of_intertwines {X : MatrixFamily g R} {Y : MatrixFamily g₀ R} (e : X * coordinateInclusionMatrix R f = coordinateInclusionMatrix R f * Y) (A : MatrixFamily g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem up_mul_eq_up_mul {X : MatrixFamily g R} {Y : MatrixFamily g₀ R} (e : (coordinateInclusionMatrix R f)ᵀ * X = Y * (coordinateInclusionMatrix R f)ᵀ) (A : MatrixFamily g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem map_up {S : Type} [CommRing S] (φ : R →+* S) (A : MatrixFamily g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, incl_map]; rfl
theorem inclT_up_incl (hf : Function.Injective f) (A : MatrixFamily g₀ R) : (coordinateInclusionMatrix R f)ᵀ * up f A * coordinateInclusionMatrix R f = A := by
  simp only [up, Matrix.mul_assoc, inclT_mul_incl hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, inclT_mul_incl hf, Matrix.one_mul]
theorem eq_of_up_eq_up (hf : Function.Injective f) {A B : MatrixFamily g₀ R} (e : up f A = up f B) : A = B := by
  rw [← inclT_up_incl hf A, e, inclT_up_incl hf]
theorem is_symplectic_lie_up {A : MatrixFamily g₀ R} (h : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (up f A) := by
  rw [IsInfinitesimallySymplectic, transpose_up, up_mul_eq_up_mul (inclT_mul_J f), mul_up_of_intertwines (J_mul_incl f), ← up_add, h, up_zero]
theorem reindex_eq_inclusion_mul_mul_transpose (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (SymplecticIndex g₀ ⊕ SymplecticIndex g₁) (SymplecticIndex g₀ ⊕ SymplecticIndex g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (coordinateInclusionMatrix R (e ∘ .inl)) (coordinateInclusionMatrix R (e ∘ .inr)) * X * (fromCols (coordinateInclusionMatrix R (e ∘ .inl)) (coordinateInclusionMatrix R (e ∘ .inr)))ᵀ := by
  have : fromCols (coordinateInclusionMatrix R (e ∘ .inl)) (coordinateInclusionMatrix R (e ∘ .inr)) =
      (1 : MatrixFamily g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem reindex_fromBlocks_eq_up_add (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : MatrixFamily g₀ R) (B : MatrixFamily g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [reindex_eq_inclusion_mul_mul_transpose, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem up_castAdd_add_up_natAdd (a b : ℕ) : up (Fin.castAdd b) (1 : MatrixFamily a R) + up (Fin.natAdd a) (1 : MatrixFamily b R) = 1 :=
  (reindex_fromBlocks_eq_up_add finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem block_sum_eq_up_add_up (A B : MatrixFamily (g + r) R) : left_auxiliary_condition_proof A B = up (Special2.finiteIndex false) A + up (Special2.finiteIndex true) B := reindex_fromBlocks_eq_up_add _ A B
theorem ih_comp_castAdd (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem ih_comp_natAdd (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem ih_id : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem ih_injective (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem finite_index_injective (b : Bool) : Function.Injective (Special2.finiteIndex (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [Special2.finiteIndex] using e
theorem tag_false_ne_tag_true (x y : Fin (g + r)) : Special2.finiteIndex false x ≠ Special2.finiteIndex true y := by simp [Special2.finiteIndex]

def PreservesIndexWeights {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, tailIndicator g r R (h x) = tailIndicator g₁ r₁ R x
theorem controlAssignment_ih (hf : Function.Injective f) : PreservesIndexWeights (ih r f) :=
  ⟨ih_injective hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, tailIndicator]⟩
theorem controlAssignment_tag (b : Bool) : PreservesIndexWeights (g := g + g) (r := r + r) (Special2.finiteIndex (g := g) (r := r) b) :=
  ⟨finite_index_injective b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [Special2.finiteIndex, blockIndexEquiv, tailIndicator]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : PreservesIndexWeights h) (A : MatrixFamily (g₁ + r₁) R)
include H
theorem firstProjector_mul_incl : lowProjection g r R * coordinateInclusionMatrix R h = coordinateInclusionMatrix R h * lowProjection g₁ r₁ R := by
  rw [lowProjection, diagonal_mul_incl, lowProjection]; congr 2; ext (a | a) <;> simp [H.2]
theorem secondProjector_mul_incl : pp g r R * coordinateInclusionMatrix R h = coordinateInclusionMatrix R h * pp g₁ r₁ R := by
  rw [pp, diagonal_mul_incl, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem firstProjector_mul_up : lowProjection g r R * up h A = up h (lowProjection g₁ r₁ R * A) := mul_up_of_intertwines (firstProjector_mul_incl H) A
theorem secondProjector_mul_up : pp g r R * up h A = up h (pp g₁ r₁ R * A) := mul_up_of_intertwines (secondProjector_mul_incl H) A
theorem up_mul_firstProjector : up h A * lowProjection g r R = up h (A * lowProjection g₁ r₁ R) := up_mul_eq_up_mul (by
  simpa [Special2.G.lowProjection_transpose] using congrArg transpose (firstProjector_mul_incl (R := R) H)) A
theorem up_mul_secondProjector : up h A * pp g r R = up h (A * pp g₁ r₁ R) := up_mul_eq_up_mul (by
  simpa [Special2.G.highProjection_transpose] using congrArg transpose (secondProjector_mul_incl (R := R) H)) A
end
theorem projectors_sum_eq_up_one : lowProjection g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [lowProjection, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← up_castAdd_add_up_natAdd g r, mul_add, mul_up_of_intertwines (diagonal_mul_incl _ _),
    mul_up_of_intertwines (diagonal_mul_incl _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← up_zero (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [tailIndicator]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [tailIndicator]
theorem up_extended_inclusion_one (f : Fin g₀ → Fin g) : up (ih r f) (1 : MatrixFamily (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (lowProjection g r R + pp g r R) := by
  rw [← up_castAdd_add_up_natAdd g₀ r, up_add, up_up, up_up, ih_comp_castAdd, ih_comp_natAdd, projectors_sum_eq_up_one]
theorem up_ih_firstProjector (hf : Function.Injective f) : up (ih r f) (lowProjection g₀ r R) = lowProjection g r R := by
  have a : up (ih r f) (lowProjection g₀ r R + pp g₀ r R) = lowProjection g r R + pp g r R := by rw [projectors_sum_eq_up_one, projectors_sum_eq_up_one, up_up, ih_comp_natAdd]
  have := congrArg (· * lowProjection g r R) a
  simpa only [up_mul_firstProjector (controlAssignment_ih hf), add_mul, Special2.G.lowProjection_idem, Special2.G.high_mul_low_eq_zero, add_zero] using this
theorem eigenCondition_up_ih (hf : Function.Injective f) {c : R} {A : MatrixFamily (g₀ + r) R} (h : IsSymplecticLieWithLowScalar c A) : IsSymplecticLieWithLowScalar c (up (ih r f) A) :=
  ⟨is_symplectic_lie_up h.1, by rw [up_mul_firstProjector (controlAssignment_ih hf), h.2, up_smul, up_ih_firstProjector hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : MatrixFamily g R) (v v' : MixedShimura2.IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R)
theorem up_ih_parabolicElement (f : Fin g₀ → Fin g) (c : R) (a : MatrixFamily g₀ R) (v : MixedShimura2.IsPowerProductForm g₀ r R) (S : ReducedFourVertexData r R) :
    up (ih r f) (toSubmodule2 c a v S) = toSubmodule2 c (up f a) (coordinateInclusionMatrix R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (SymplecticIndex G ⊕ SymplecticIndex r) (SymplecticIndex G ⊕ SymplecticIndex r) R), reindex (e3 G r) (e3 G r) X =
      fromCols (coordinateInclusionMatrix R (Fin.castAdd r)) (coordinateInclusionMatrix R (Fin.natAdd G)) * X *
        (fromCols (coordinateInclusionMatrix R (Fin.castAdd r)) (coordinateInclusionMatrix R (Fin.natAdd G)))ᵀ := fun G X => reindex_eq_inclusion_mul_mul_transpose finSumFinEquiv X
  have e : coordinateInclusionMatrix R (ih r f) * fromCols (coordinateInclusionMatrix R (Fin.castAdd r)) (coordinateInclusionMatrix R (Fin.natAdd g₀)) =
      fromCols (coordinateInclusionMatrix R (Fin.castAdd r)) (coordinateInclusionMatrix R (Fin.natAdd g)) * fromBlocks (coordinateInclusionMatrix R f) 0 0 (1 : MatrixFamily r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, incl_mul_incl, incl_mul_incl, incl_mul_incl, ih_comp_castAdd, ih_comp_natAdd]
    simp
  rw [toSubmodule2, toSubmodule2, matrixBlock, matrixBlock, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (coordinateInclusionMatrix R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, inclT_mul_J, up]
theorem blocks_reindex_apply (v' : Matrix (Fin r) (SymplecticIndex g) R) (c d : ReducedFourVertexData r R) (x y) :
    matrixBlock a v v' S c d (e3 g r x) (e3 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem map_to_submodule {K : Type} [Field K] (l : R →+ K) : (toSubmodule2 c a v S).map l = toSubmodule2 (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3 g r).surjective x
  obtain ⟨y, rfl⟩ := (e3 g r).surjective y
  simp only [toSubmodule2, map_apply, blocks_reindex_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem lie_block_one_eq_projection_sub : toSubmodule2 (1 : R) 0 (0 : MixedShimura2.IsPowerProductForm g r R) 0 = pp g r R - lowProjection g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3 g r).surjective x
  obtain ⟨y, rfl⟩ := (e3 g r).surjective y
  simp only [toSubmodule2, blocks_reindex_apply, pp, lowProjection, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, e3, tailIndicator, neg_ite]
def alternatingPairing (R : Type) [Field R] : MixedShimura2.IsPowerProductForm g r R →ₗ[R] MixedShimura2.IsPowerProductForm g r R →ₗ[R] ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem pairing_eq_bilinear_pairing : scaledBoxBudget v v' = alternatingPairing R v v' := rfl
theorem pairing_bilinear_skew : alternatingPairing R v v' = -alternatingPairing R v' v := (neg_sub _ _).symm
theorem alternating_pairing_self : alternatingPairing R v v = 0 := sub_self _
variable (m1 : LieBlockAlgebraStatement)
include m1
theorem lie_block_eq_iff2 : toSubmodule2 c a v S = toSubmodule2 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem to_submodule_add_to_submodule : toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem to_submodule_sub_to_submodule : toSubmodule2 c a v S - toSubmodule2 c' a' v' S' = toSubmodule2 (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem lie_block_zero4 : toSubmodule2 (0 : R) 0 (0 : MixedShimura2.IsPowerProductForm g r R) 0 = 0 := by
  simpa only [sub_self] using (to_submodule_sub_to_submodule (0 : R) 0 0 0 (0 : MixedShimura2.IsPowerProductForm g r R) 0 0 0 m1).symm
theorem smul_to_submodule : c' • toSubmodule2 c a v S = toSubmodule2 (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, lie_block_zero4 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem eigenCondition_parabolicElement (h : IsInfinitesimallySymplectic a) (h' : S.IsSymm) : IsSymplecticLieWithLowScalar (-c) (toSubmodule2 c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right Special2.G.mul_vec_low_iff_mul_low_projection.1
end
end MixedShimura2.PointedDifferentialAlgebra
