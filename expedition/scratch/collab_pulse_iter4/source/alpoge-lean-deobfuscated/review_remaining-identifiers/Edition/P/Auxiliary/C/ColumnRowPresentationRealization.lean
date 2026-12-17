/- Reading edition
Defines monotone column and row presentations, computes the rank increment of combined
presentations via block comparisons, and deduces that a rank realization exists.
-/

module

public import P.Auxiliary.O.OrderedRankPresentationIncrements
public import P.Auxiliary.S.SigmaMatrixSubmoduleIdentities
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : OrderedMatrixRank C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def columnPresentation (R : Type) (a : C) : RankPresentation C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def rowPresentation (C : Type) (b : R) : RankPresentation C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_column_presentation : Monotone (columnPresentation R : C → RankPresentation C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [columnPresentation]⟩
  ext c
  simp [columnPresentation, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem monotone_row_presentation : Monotone (rowPresentation C : R → RankPresentation C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [rowPresentation], ?_⟩
  ext k c
  simp [rowPresentation, mul_apply, single_apply, one_apply] <;> grind

theorem base_rank_column_presentation (a : ι → C) : base_proof r (columnPresentation R ∘ a) = 0 := by
  have : localPairing (columnPresentation R ∘ a) = 0 := by ext x y; simp [localPairing, columnPresentation]
  rw [base_proof, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def combinedPresentationMatrix : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (localPairing (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b)))
    (outputMatrix (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b)) (fromCols t 1))
def augmentedPresentationMatrix : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (localPairing (rowPresentation C ∘ b)) (outputMatrix (rowPresentation C ∘ b) 1))

theorem combined_rank_le_block_rank : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (combinedPresentationMatrix a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (augmentedPresentationMatrix (C := C) b t) := by
  classical
  refine val_prod_le_add r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [combinedPresentationMatrix, augmentedPresentationMatrix, localPairing, outputMatrix, columnPresentation, rowPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem block_rank_le_combined_rank : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (augmentedPresentationMatrix (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (combinedPresentationMatrix a b t) := by
  classical
  refine val_prod_le_add r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [combinedPresentationMatrix, augmentedPresentationMatrix, localPairing, outputMatrix, columnPresentation, rowPresentation, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem rank_increment_from_cols_one : residueCount r (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b)) (fromCols t 1) =
    r.N b a t + residueCount r (rowPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : presentationRank r (Sum.elim (columnPresentation R ∘ a) (rowPresentation C ∘ b)) (fromCols t 1) =
      r.N b a t + presentationRank r (rowPresentation C ∘ b) 1 :=
    ((combined_rank_le_block_rank r a b t).antisymm (block_rank_le_combined_rank r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [residueCount, residueCount, e, base_rank_sum, base_rank_column_presentation, zero_add, add_tsub_assoc_of_le (base_rank_le_augmented_rank r _ _)]
end split

theorem nonempty_rank_realization : Nonempty (RankRealization r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (presentationGradedRank r).exists_surjective_strict_of_complete
  have dim_sigma_col_read_eq_rank {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → RankPresentation C R) (q : Matrix κ ι ℚ) :
      FiniteRankModel.size2 (span2 q (U ∘ τ)) = residueCount r τ q := by
    rw [span2, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toStrictMeasuredSystem, U ∘ columnPresentation R, U ∘ rowPresentation C, hU.comp monotone_column_presentation, hU.comp monotone_row_presentation,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, matrixComapInf p K = (span2 1 K).comap2 p := fun K => by
    rw [span_one, comap_row_preimage, Matrix.one_mul]
  rw [e, ← MeasuredSystem.rel_map_eq_rel_comap, map_column_span, ← MeasuredSystem.rel_sup_left,
    ← ENNReal.toReal_eq_toReal_iff' (FiniteRankModel.rel_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    FiniteRankModel.rel_toReal_eq_dim_sub le_sup_right, ← span_fromCols, ← Sum.comp_elim, dim_sigma_col_read_eq_rank, dim_sigma_col_read_eq_rank,
    rank_increment_from_cols_one]
  simp

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
