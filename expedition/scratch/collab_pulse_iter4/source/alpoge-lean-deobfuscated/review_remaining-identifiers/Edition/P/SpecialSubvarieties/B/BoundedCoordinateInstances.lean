/- Reading edition
Provides instances showing that various explicitly constructed matrices and vectors have
coordinates of controlled height and level, and builds symplectic data with bounded
entries from rational inputs.
-/

import P.SpecialSubvarieties.S.SymplecticBasesFromGrowingSets
import P.SpecialSubvarieties.R.RationalHeightBounds
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations
import P.Shimura.S.SiegelCoordinateEmbeddingOfPeriodDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ShimuraComponentBounds.E
open Matrix PureShimura2 PureShimura2.L MixedShimura3 PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight Filter
open MixedShimura3.S hiding exists_symplectic_basis_of_nondegenerate2 ArithmeticCompatibleForms
open PureShimuraBounds2 (ScaleAtLeast65536 A flagWeightsSatisfy hasBoundedCoords FiniteCoords lexKey realOrder)
open Siegel2 (SymplecticIndex MatrixFamily)
open MixedShimura2 (toSubmodule2 LieBlockAlgebraStatement)
variable {s : Sc} {n m g r i j l R : ℕ} {D : ActionCompatibilityData n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance boundedCoords_cast {x : Vec2 n ℚ} [smallCols ℚ s x j] : smallCols K s (splitting_map K x) (j + 1) := ⟨fun y => (smallCols.embed2 (q := x y.1)).al y.2⟩
instance boundedCoords_map {A : Matrix σ τ ℚ} [smallCols ℚ s A j] : smallCols K s (hqMem3 K A) (j + 1) := .ratCastMatrix
instance finiteness_statement_holds : smallCols K s (2 : SquareMatrix n K) 2 := ⟨one_add_one_eq_two (R := SquareMatrix n K) ▸ degreeBlock s 2⟩
instance boundedCoords_symplecticJ : smallCols ℚ s (J (Fin g) ℚ) 2 := partitionEntropy (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact flagWeightsSatisfy_of_poly s _)
theorem hCompat7 [levelPowerOperator s g i] {c : ℚ} {a : MatrixFamily g ℚ} {v : MixedShimura2.IsPowerProductForm g r ℚ} {S : MixedShimura2.ReducedFourVertexData r ℚ} [smallCols ℚ s c i] [smallCols ℚ s a i] [smallCols ℚ s v i] [smallCols ℚ s S i] :
    PureShimuraBounds2.ReducedFourVertexData (s.affineLineGrading (i + 6)) (toSubmodule2 c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (MixedShimura2.e3 g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (MixedShimura2.e3 g r).surjective y <;>
    simp only [toSubmodule2, MixedShimura2.matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact flagWeightsSatisfy_of_poly s _
variable [u : BoxRow s D.L 0] [smallCols ℚ s D.w 0]
instance boundedCoords_W : smallCols K s (W D K) 4 := ⟨by unfold W; exact degreeBlock s _⟩
instance boundedCoords_transferMatrix : smallCols K s (jNumeratorPoly2 D K) 9 := have := u.dim; ⟨by unfold jNumeratorPoly2; exact degreeBlock s _⟩
instance boundedCoords_grid : smallCols K s (hMulBound6 D K) 9 := have := u.dim; ⟨by unfold hMulBound6; exact degreeBlock s _⟩
instance boundedCoords_binaryPoly : smallCols K s (BinaryPolynomial2 D K) 9 := have := u.dim; ⟨by unfold BinaryPolynomial2; exact degreeBlock s _⟩
instance boundedCoords_productCoeff {χ : Vec2 n ℚ} [smallCols ℚ s χ 0] : smallCols ℚ s (productCoeff D ℚ χ) 15 := have := u.dim; ⟨by unfold productCoeff; exact degreeBlock s _⟩
instance boundedCoords_slotDegree {x : Vec2 n ℚ} [smallCols ℚ s x j] : smallCols ℚ s (slotDegree D ℚ x) (j + 14) := by
  have := u.dim
  have : smallCols ℚ s (D.w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ D.w) 8 := ⟨degreeBlock s _⟩
  have : smallCols ℚ s ((D.w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ D.w)⁻¹ • killingMatrix2 D.L ℚ *ᵥ D.w) 10 := ⟨degreeBlock s _⟩
  exact ⟨by unfold slotDegree; exact degreeBlock s _⟩
instance sectionDefect_mem_lie {α : Type} [FiniteCoords ℝ α] {f : α → Vec2 n ℝ} [h : polyQbar ℝ s f i] [levelPowerOperator s l 0] : IsBoundedDefinable realOrder s (fun _ a => f a ∈ inducedMap D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (IsBoundedDefinable.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem exists_bounded_symplectic_data [levelPowerOperator s r 0] {J₀ : Vec2 n ℝ} (h : IsHodgeGenerator D J₀) (χ : Fin r → Vec2 n ℚ) [smallCols ℚ s χ 0] (p : ∀ j, S.ArithmeticCompatibleForms D J₀ (splitting_map ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : depth4 D g r, k.χ = χ ∧ ∀ j, smallCols ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * productCoeff D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → Vec2 n ℚ) →ₗ[ℚ] (Fin r → Vec2 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ productCoeff D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (productCoeff D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (hMulBound6 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, proj_one_mul_vec_mem_grade_one]
  have hBBounded : ∀ {t x y}, smallCols ℚ s x (t + 20) → smallCols ℚ s y (t + 20) → smallCols ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ degreeBlock s _⟩
  obtain ⟨g, hGSpec, b, hScaledLe, hTagCapacity, hFirstCardLe⟩ := exists_symplectic_basis_of_nondegenerate2 B (fun u v => by
      simp only [hB, pairingForm_dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ad_mul_vec_antisymm, dotProduct_neg])
    (fun t => {x | smallCols ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : smallCols _ _ _ _) y (b : smallCols _ _ _ _) =>
      ⟨have := hBBounded b a; ⟨degreeBlock s _⟩, fun z (c : smallCols _ _ _ _) => have := hBBounded a c; have := hBBounded b c; ⟨degreeBlock s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (projections_of_mem_grade_one (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => Vec2 n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change flagWeightsSatisfy _ (Pi.single (M := fun _ => Vec2 n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact flagWeightsSatisfy_of_poly s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : productCoeff D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (productCoeff D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, pairingForm_dotProduct, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one _)).2.1] at this
        rwa [pairingForm_dotProduct])
      have m' : splitting_map ℝ (v j) ∈ G D ℝ 1 := map_mem_grade (Rat.castHom ℝ) (m j trivial)
      have := pairingForm_dotProduct (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ splitting_map ℝ (v j)) (splitting_map ℝ (v j))
      rw [← ratCast_pairingForm, ratCastMatrix_mulVec_ratCastVec, e, (projections_of_mem_grade_one m').2.1, (projections_of_mem_grade_one (ad_mem_grade_add (j := 0) h.1 m')).2.1, ad_mul_vec_antisymm (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, hFBounded, f1, f2, hFRest⟩ : ∃ F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ, (∀ j, smallCols ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ productCoeff D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (productCoeff D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => partitionEntropy fun a i => (hScaledLe i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((hScaledLe i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← hTagCapacity, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, productCoeff D ℚ (χ j) * hMulBound6 D ℚ = productCoeff D ℚ (χ j) ∧ (hMulBound6 D ℚ)ᵀ * productCoeff D ℚ (χ j) = productCoeff D ℚ (χ j) := fun j =>
    ⟨matrix_ext_of_dot_mul_vec fun u v => by rw [← mulVec_mulVec, pairingForm_dotProduct, pairingForm_dotProduct, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one _)).2.1], matrix_ext_of_dot_mul_vec fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, pairingForm_dotProduct, pairingForm_dotProduct, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one _)).2.1]⟩
  have hJMulNegJ : ∀ M : Matrix (SymplecticIndex g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have hFOrthogonal : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * productCoeff D ℚ (χ j))) = if i = j then hMulBound6 D ℚ else 0 := fun i j => matrix_ext_of_mul_vec fun v => by
    have := congrFun (hFirstCardLe ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * productCoeff D ℚ (χ j))) *ᵥ v) - Pi.single j (hMulBound6 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => Vec2 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, hFRest, mulVec_mulVec, hJMulNegJ, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, hGSpec, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * productCoeff D ℚ (χ j)), F, ?_, hFOrthogonal, fun i j => ?_⟩, rfl, fun j => ⟨hFBounded j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, hFRest, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, hJMulNegJ, ← Matrix.mul_assoc, ← transpose_mul, hFOrthogonal]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem bounded_section_of_symplectic_data [levelPowerOperator s g 0] [levelPowerOperator s r 0] (k : depth4 D g r) [smallCols ℚ s k.χ 0] [∀ j, smallCols ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * productCoeff D ℚ (k.χ j))) (x : Vec2 n ℚ) [smallCols ℚ s x 1] :
    smallCols ℚ s (k.s ℚ x) 30 ∧ PureShimuraBounds2.ReducedFourVertexData (s.affineLineGrading 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, smallCols ℚ s (k.E j) 19 := fun j => ⟨e j ▸ degreeBlock s _⟩
  have : smallCols ℚ s (k.s ℚ x) 30 := ⟨degreeBlock s _ (b := diagonal fun j => 2 * splitting_map ℚ (k.χ j) ⬝ᵥ BinaryPolynomial2 D ℚ *ᵥ x)⟩
  have : smallCols ℚ s (k.v ℚ x) 30 := ⟨degreeBlock s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : smallCols ℚ s (k.a ℚ x) 30 := ⟨degreeBlock s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - slotDegree D ℚ x • 1)⟩
  have : smallCols ℚ s (-slotDegree D ℚ x) 30 := ⟨degreeBlock s _⟩
  have : levelPowerOperator s g 30 := ⟨le_affineLineGrading_of_le s _ _⟩
  exact ⟨inferInstance, hCompat7 (i := 30)⟩
end ShimuraComponentBounds.E
