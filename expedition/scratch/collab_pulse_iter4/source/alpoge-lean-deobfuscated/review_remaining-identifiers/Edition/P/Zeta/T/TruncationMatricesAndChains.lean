/- Reading edition
Develops diagonal masks, selection matrices and a triangular coefficient block with
nonzero determinant, then shows the chain of iterated comaps stays below a mapped
intersection with a vanishing condition.
-/

module

public import P.Zeta.N.NodePolynomialCoefficientMatrices
public import P.Zeta.I.IteratedComapChainRelations
public import P.Zeta.C.CofactorPowerRelativeIndex
public import P.Auxiliary.D.DeterminantPadicValuationOfMatrixMaps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.TruncationMatrices

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

namespace Interpolation3

theorem mem_comap_bot_iff {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (SubmoduleModel.Sub.comap2 r (⊥ : M.Sub κ)).1 ↔ act2 M.W r x = 0 := by
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]

theorem lowerMask_add_upperMask (m : ℕ) : lowerMask F m + upperMask F m = 1 := by
  ext p q
  simp only [lowerMask, upperMask, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem action_diagonal_apply {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : act2 M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [arithmeticAction_apply]
  simp [Matrix.diagonal_apply, ite_smul]

theorem action_indicatorDiagonal_apply {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    act2 M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [action_diagonal_apply]
  split_ifs <;> simp

theorem mem_comap_selection_bot_iff {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (SubmoduleModel.Sub.comap2 (selectionMatrix R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [mem_comap_bot_iff, arithmeticAction_selection_apply]

theorem action_mul_complement_eq {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : act2 M.W l x = 0) : act2 M.W (r * h) x = act2 M.W r x := by
  rw [arithmeticAction_mul_apply]
  congr 1
  have := arithmeticAction_add_apply l h x
  rw [hlh, arithmeticAction_one_apply, hl, zero_add] at this
  exact this.symm

def matrixBlock (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun rowIdx2 colIndex => if rowIdx2.2 = colIndex.2 then
    (((F.nodePolyExcept2 rowIdx2.2).comp (Polynomial.X + Polynomial.C (F.node rowIdx2.2))) ^ (2 * F.radius8 - m) *
      (Polynomial.X : ℤ[X]) ^ (colIndex.1 : ℕ)).coeff rowIdx2.1 else 0

theorem matrixBlock_det_ne_zero (b m : ℕ) : (matrixBlock F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matrixBlock, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [CofactorRelative.cofactor_shift_pow_coeff_zero F]
    exact pow_ne_zero _ (CofactorRelative.node_difference_product_ne_zero F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matrixBlock, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have hSndEq : (ofLex i).2 = (ofLex j).2 := h1
        rw [hSndEq] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def shiftedBlockIndex (b m : ℕ) (h : m + b ≤ 2 * F.radius8) (rowIdx2 : Fin b × Fin k) : Fin (2 * F.radius8) × Fin k :=
  (⟨m + rowIdx2.1, by have := rowIdx2.1.isLt; omega⟩, rowIdx2.2)

theorem translateVariable_injective {b m : ℕ} (h : m + b ≤ 2 * F.radius8) : Function.Injective (shiftedBlockIndex F b m h) := by
  intro c c' he
  simp only [shiftedBlockIndex, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem shiftedCoeffMatrix_eq_block_mul_select {b m : ℕ} (h : m + b ≤ 2 * F.radius8) :
    shiftedCoeffMatrix F b m = matrixBlock F b m * selectionMatrix ℤ (shiftedBlockIndex F b m h) := by
  classical
  ext rowIdx2 q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ colIndex, shiftedBlockIndex F b m h colIndex = q
  · obtain ⟨colIndex, rfl⟩ := hq
    rw [Finset.sum_eq_single colIndex]
    · simp [shiftedCoeffMatrix, matrixBlock, selectionMatrix, shiftedBlockIndex]
    · intro c _ hc
      simp only [selectionMatrix]
      rw [if_neg, mul_zero]
      intro he
      exact hc (translateVariable_injective F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [shiftedCoeffMatrix, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := rowIdx2.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [shiftedBlockIndex]; omega)) rfl
      · rfl
    · intro c _
      simp only [selectionMatrix]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end Interpolation3

open Interpolation3 in
theorem chain_le_inf_comap_map (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) {t : ℕ} (ht : t < 2 * F.radius8 / b) :
    BlockChain.comapChain (A.pl ℓ).T ((A.placeImage ℓ (F.stackedSampledJets b B)).map F.nodeInterpolationMatrix) (fun s => BlockChain.divCoeffMatrix F b (s * b)) t ≤
      (A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (lowerMask F (t * b)) ⊥).map F.nodeInterpolationMatrix := by
  classical
  have hX : A.placeImage ℓ (F.stackedSampledJets b B) ∈ (A.pl ℓ).T.C _ := (A.pure2 ℓ _).1.1
  induction t with
  | zero =>
    have h0 : lowerMask F (0 * b) = 0 := by
      ext p q
      simp [lowerMask, Matrix.diagonal_apply]
    rw [h0, SubmoduleModel.Sub.comap_zero2, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.radius8 / b := by omega
    have hle : t * b + b ≤ 2 * F.radius8 :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.radius8 / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.radius8 := Nat.div_mul_le_self _ _
    rw [BlockChain.comapChain]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2]
    refine SubmoduleModel.Sub.map_mono2 _ ?_
    have hZC : A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (lowerMask F (t * b)) ⊥ ⊓
        SubmoduleModel.Sub.comap2 (BlockChain.divCoeffMatrix F b (t * b) * F.nodeInterpolationMatrix) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.inf_comap _ _ ((A.pl ℓ).T.inf_comap _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (lowerMask F (t * b)) ⊥ ⊓
        SubmoduleModel.Sub.comap2 (BlockChain.divCoeffMatrix F b (t * b) * F.nodeInterpolationMatrix) ⊥ ≤
        SubmoduleModel.Sub.comap2 (matrixBlock F b (t * b) * selectionMatrix ℤ (shiftedBlockIndex F b (t * b) hle)) ⊥ := by
      rw [SubmoduleModel.Sub.le_iff_pointwise]
      intro x hx
      rw [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_inf] at hx
      have hx1 := (mem_comap_bot_iff _ _).1 hx.1.2
      have hx2 := (mem_comap_bot_iff _ _).1 hx.2
      rw [mem_comap_bot_iff, ← shiftedCoeffMatrix_eq_block_mul_select, ← divMatrix_mul_projector_mul_upperMask F hle,
        action_mul_complement_eq _ _ (lowerMask_add_upperMask F (t * b)) _ x hx1]
      exact hx2
    have hInfBound : (A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (lowerMask F (t * b)) ⊥ ⊓
        SubmoduleModel.Sub.comap2 (BlockChain.divCoeffMatrix F b (t * b) * F.nodeInterpolationMatrix) ⊥).map (selectionMatrix ℤ (shiftedBlockIndex F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.mapMem (selectionMatrix ℤ (shiftedBlockIndex F b (t * b) hle)) _ hZC
      have hk := AuxiliaryTheory.SubmoduleGrowthTheory.inf_ker_eq_bot_of_mulVec_injective A ℓ (AuxiliaryTheory.SubmoduleGrowthTheory.mulVec_injective_of_det_ne_zero2 (matrixBlock_det_ne_zero F b (t * b))) hY
      rwa [inf_eq_left.2 (SubmoduleModel.Sub.map_le_iff_le_comap2.2 (by rw [SubmoduleModel.Sub.comap_comap2]; exact ha))] at hk
    have hc := SubmoduleModel.Sub.map_le_iff_le_comap2.1 hInfBound.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    have hx' := hx
    rw [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_inf] at hx'
    have hx1 := (mem_comap_bot_iff _ _).1 hx'.1.2
    have hx3 := (mem_comap_selection_bot_iff _ x).1 (SubmoduleModel.Sub.le_iff_pointwise.1 hc hx)
    rw [mem_comap_bot_iff]
    funext q
    unfold lowerMask
    simp only [action_indicatorDiagonal_apply, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold lowerMask at this
        simp only [action_indicatorDiagonal_apply, if_pos hq', Pi.zero_apply] at this
        exact this
      · have hqLtAdd : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : shiftedBlockIndex F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [shiftedBlockIndex]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end ZetaTheory.Probabilistic.TruncationMatrices
