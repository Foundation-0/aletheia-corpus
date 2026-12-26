/- Reading edition
Builds the block-diagonal algebra map on matrix families and proves it preserves
transposes, positivity, symplectic structure, real spans and theta values, which multiply
across blocks.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.Siegel.R.RiemannThetaSeriesConvergence

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U.BlockDiagonalCompat
open Siegel2 Matrix Complex Siegel2.GaloisActionOnDomainPoints
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def rowSchedule (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem blockMatrix_apply (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    rowSchedule e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem blockMatrix_transpose (A : Fin j → Matrix n n R) : (rowSchedule e R A)ᵀ = rowSchedule e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem map_blockDiagonal {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (rowSchedule e R A).map f = rowSchedule e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem blockMatrix_injective : Function.Injective (rowSchedule e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [blockMatrix_apply] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem inv_blockDiagonal {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (rowSchedule e R A)⁻¹ = rowSchedule e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (rowSchedule e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem dotProduct_block_split (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem dotProduct_blockMatrix_mulVec (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ rowSchedule e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct_block_split e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, dotProduct_block_split e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, blockMatrix_apply, h.symm]) (by simp)]
  simp [dotProduct, mulVec, blockMatrix_apply]
theorem blockMatrix_posDef {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (rowSchedule e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((blockMatrix_transpose e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [dotProduct_blockMatrix_mulVec]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def prodFinEquiv (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : SymplecticIndex g × Fin j ≃ SymplecticIndex (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((prodFinEquiv g j).sumCongr (prodFinEquiv g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → MatrixFamily g R) →ₐ[R] MatrixFamily (j * g) R := rowSchedule (e2 g j) R
theorem shiftedVertexProduct_eq (τ : Fin j → CoordinateFamily g) : shiftedVertexProduct τ = rowSchedule (prodFinEquiv g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem blockMap_fromBlocks (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (rowSchedule (prodFinEquiv g j) R a) (rowSchedule (prodFinEquiv g j) R b) (rowSchedule (prodFinEquiv g j) R c) (rowSchedule (prodFinEquiv g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem blockDiagonal_symplecticForm : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (blockMap_fromBlocks 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem block_infinitesimally_symplectic_iff (A : Fin j → MatrixFamily g R) : IsInfinitesimallySymplectic (φ R A) ↔ ∀ i, IsInfinitesimallySymplectic (A i) := by
  rw [IsInfinitesimallySymplectic, blockMatrix_transpose, ← blockDiagonal_symplecticForm, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (blockMatrix_injective _), funext_iff]; rfl
theorem block_cast_real (A : Fin j → MatrixFamily g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := map_blockDiagonal _ _ Rat.cast_zero A
theorem blockDiagonal_mem_upperHalf {τ : Fin j → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g) : shiftedVertexProduct τ ∈ siegelProof (j * g) :=
  ⟨(blockMatrix_transpose (prodFinEquiv g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [shiftedVertexProduct_eq, map_blockDiagonal _ _ zero_im]; exact blockMatrix_posDef _ fun i => (h i).2⟩
theorem block_real_part_eq {τ : Fin j → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g) : hcLe2 (shiftedVertexProduct τ) = φ ℝ fun i => hcLe2 (τ i) := by
  refine Eq.trans ?_ (blockMap_fromBlocks _ _ _ _).symm
  rw [hcLe2, shiftedVertexProduct_eq, map_blockDiagonal _ _ zero_im, map_blockDiagonal _ _ zero_re, inv_blockDiagonal _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def blockSymplectic (γ : Fin j → SubFamily g) : SubFamily (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← blockDiagonal_symplecticForm, blockMatrix_transpose, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem action_blockDiagonal (hGram3 : GramDeterminantBounds) (γ : Fin j → SubFamily g) {τ : Fin j → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g) :
    act2 (blockSymplectic γ).1 (shiftedVertexProduct τ) = shiftedVertexProduct fun i => act2 (γ i).1 (τ i) := by
  have e : (blockSymplectic γ).1.map (Int.cast : ℤ → ℂ) = _ := (map_blockDiagonal _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (blockMap_fromBlocks _ _ _ _))
  rw [act2, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, shiftedVertexProduct_eq, shiftedVertexProduct_eq]
  simp only [← map_mul, ← map_add]
  rw [inv_blockDiagonal, ← map_mul]
  · rfl
  · exact fun i => (((hGram3 g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem tsum_prod_eq_prod_tsum5 {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem theta_value_block_prod {τ : Fin j → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g) (y : SymplecticIndex (j * g) → ℂ) :
    complexEquality (shiftedVertexProduct τ) y = ∏ i, complexEquality (τ i) (y ∘ Sum.map (certificateBoxes i) (certificateBoxes i)) := by
  refine Eq.trans ?_ (tsum_prod_eq_prod_tsum5 j _ fun i => summable_norm_term2 (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, shiftedVertexProduct_eq, dotProduct_blockMatrix_mulVec, dotProduct_block_split (prodFinEquiv g j), dotProduct_block_split (prodFinEquiv g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem matrixBlock (hGram3 : GramDeterminantBounds) : BlockDiagonalCompat := fun _ _ => ⟨fun _ h => ⟨blockDiagonal_mem_upperHalf h, fun M c => by
    simp only [thetaConstantAtLevel, epsilon_eq_first_offset_mul_ratio]; exact theta_value_block_prod h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨blockMatrix_injective _, block_infinitesimally_symplectic_iff⟩, block_cast_real, fun _ => block_real_part_eq⟩, fun γ => ⟨blockSymplectic γ, fun _ => action_blockDiagonal hGram3 γ⟩⟩

theorem mem_reduceInteger_iff (𝔩 : Lie g) (Y : MatrixFamily g ℝ) : Y ∈ project2 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : SymplecticIndex g × SymplecticIndex g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : SymplecticIndex g × SymplecticIndex g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem reduceInteger_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : project2 𝔩 ≤ project2 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem rat_mem_real_span (𝔩 : Lie g) (A : MatrixFamily g ℚ) (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem block_mem_tangent_iff {τ : Fin j → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g) (Y : Fin j → MatrixFamily g ℝ) :
    φ ℝ Y ∈ anticommutingSubmodule (shiftedVertexProduct τ) ↔ ∀ i, Y i ∈ anticommutingSubmodule (τ i) := by
  show hcLe2 (shiftedVertexProduct τ) * φ ℝ Y + φ ℝ Y * hcLe2 (shiftedVertexProduct τ) = 0 ↔ _
  rw [block_real_part_eq h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (blockMatrix_injective _), funext_iff]; rfl

end GrowthBounds.U.BlockDiagonalCompat
