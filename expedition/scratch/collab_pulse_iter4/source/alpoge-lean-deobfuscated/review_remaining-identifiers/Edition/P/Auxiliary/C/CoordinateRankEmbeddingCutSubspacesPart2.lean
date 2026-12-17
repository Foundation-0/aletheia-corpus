/- Reading edition
Defines coordinate columns and rows from the top path and admissible shifted points, then
shows cut-out subspaces of a rank embedding are coordinate subspaces with dimensions read
from tagged matrix ranks.
-/

module

public import P.Auxiliary.M.MutuallyComparableSubspacesPart2
public import P.Auxiliary.K.KroneckerPaddingRankFormulasPart2
public import P.Auxiliary.A.AdmissiblePathFiltrationsPart2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Congruence2
open SubmoduleModel.Sub

variable {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} (F : CoordinateExtension r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def IsCoordinateColumn (u : F.C) : Prop := u = F.pc PartitionPath.zeroPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ u = F.cellChoice x b
def IsCoordinateRow (τ : F.R) : Prop := τ = F.pr PartitionPath.zeroPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ τ = F.sτ x b

theorem rank_one_top_path_eq_card (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (level2 0 fun _ => F.pr PartitionPath.zeroPath) (level2 0 fun _ => F.pc PartitionPath.zeroPath)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.identity_columns_formula (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i => i.elim
  rwa [← OrderedMatrixRank.reindex3 _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), Real.exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem identity_columns_formula [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, IsCoordinateColumn F (a i)) (v : Matrix μ ι ℚ) :
    ColumnAffinePadding F.r (F.pc PartitionPath.zeroPath) (F.pr PartitionPath.zeroPath) a v :=
  fun c hc => F.identity_columns_formula a v c hc ha

theorem coordinate_rows_rank_bound [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsCoordinateRow F (b k)) (v : Matrix κ μ ℚ) :
    RowAffinePadding F.r (F.pc PartitionPath.zeroPath) (F.pr PartitionPath.zeroPath) b v :=
  fun c hc => F.coordinate_rows_rank_bound b v c hc hb

structure CoordinateRankEmbedding {C R : Type} (r : TaggedMatrixRank C R) (colMap : F.C → C) (fr : F.R → R) : Prop where
  symmetry2 : r.IsEigen
  tag_compat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map colMap ∘ a) m = F.r.N b a m
  column_mem : ∀ u, IsCoordinateColumn F u → r.ColumnDominatedBy (colMap u) (colMap (F.pc PartitionPath.zeroPath))
  row_mem : ∀ τ, IsCoordinateRow F τ → r.RowDominatedBy (fr τ) (fr (F.pr PartitionPath.zeroPath))

variable {F} {C R : Type} {r : TaggedMatrixRank C R} {colMap : F.C → C} {fr : F.R → R} {ρ : RankRealization r}

def IsCoordinateSubspace (colMap : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : UnitIntervalModel ρ c₀ t₀)
    (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, IsCoordinateColumn F u ∧ IsCoordinateRow F τ ∧ U = colRead W (colMap u) ∧ U = rowRead W (fr τ)

theorem gaussian_tail_zero_eq_zero_or_one (b : ℝ) : gaussianTail 0 b = 0 ∨ gaussianTail 0 b = 1 := by
  unfold gaussianTail
  rcases le_or_gt b 0 with h | h
  · simp [h]
  · simp [h.not_ge]

namespace CoordinateRankEmbedding
variable (E : CoordinateRankEmbedding F r colMap fr) (W : UnitIntervalModel ρ (colMap (F.pc PartitionPath.zeroPath)) (fr (F.pr PartitionPath.zeroPath)))
include E

theorem one_eq_exp (b : Tag F.R) (a : Tag F.C) : r.one2 (b.map fr) (a.map colMap) = F.r.one2 b a :=
  congrArg _ (E.tag_compat (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem dim_sigma_col_read_eq_rank {a : ι → F.C} (ha : ∀ i, IsCoordinateColumn F (a i)) (q : Matrix μ ι ℚ) :
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => colRead W (colMap (a i))) =
      F.r.N (level2 0 fun _ => F.pr PartitionPath.zeroPath) (level2 0 a) q := by
  rw [Congruence2.dim_sigma_col_read_eq_rank (W := W) (fun i => E.column_mem _ (ha i)) q]
  exact congrArg _ (E.tag_compat (level2 0 fun _ => F.pr PartitionPath.zeroPath) (level2 0 a) q)

theorem dim_jump_row_read_eq_rank [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsCoordinateRow F (b k)) (p : Matrix κ μ ℚ) :
    FiniteRankModel.size2 (M := W.N) (matrixComapInf p fun k => rowRead W (fr (b k))) =
      Fintype.card μ - F.r.N (level2 0 b) (level2 0 fun _ => F.pc PartitionPath.zeroPath) p := by
  rw [Congruence2.dim_jump_row_read_eq_rank (W := W) (fun k => E.row_mem _ (hb k)) p, ← rank_one_top_path_eq_card F μ]
  exact congrArg₂ (fun s t : ℝ≥0 => (s : ℝ) - t)
    (E.tag_compat (level2 0 fun _ => F.pr PartitionPath.zeroPath) (level2 0 fun _ => F.pc PartitionPath.zeroPath) 1)
    (E.tag_compat (level2 0 b) (level2 0 fun _ => F.pc PartitionPath.zeroPath) p)

theorem dim_top : FiniteRankModel.size2 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.dim_jump_row_read_eq_rank W (b := Empty.elim) (fun k => k.elim) (0 : Matrix Empty Unit ℚ)
  simpa [matrixComapInf, F.r.zero] using h

theorem gaussian_realizable_mapped_shift (h : PartitionFiltrationModel r₀) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) :
    IsGaussianRealizable r (fun (_ : Bool) y => colMap (F.pc (shift3 x y))) (fun _ y => fr (F.pr (shift3 x y)))
      fun _ _ => PartitionPath.quantileInner I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self
  refine ⟨q, ξ, r', hF, hG, fun b a m => ?_⟩
  rw [← hN]
  exact (E.tag_compat _ _ m).trans (F.agree (fun k => ⟨shift3 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨shift3 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.shift3 _) fun _ => hx.shift3 _)

theorem cut_is_coordinate_subspace (h : PartitionFiltrationModel r₀) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) (b : ℝ) :
    IsCoordinateSubspace colMap fr W (W.read Unit
      (ρ.cut2 ⟨fr (F.pr PartitionPath.zeroPath), 0⟩ (fun y => colMap (F.pc (shift3 x y))) 0 b)) := by
  have hI := E.gaussian_realizable_mapped_shift h hx
  have hc : ∀ _ : Bool, colMap (F.pc (shift3 x 0)) = colMap (F.pc PartitionPath.zeroPath) := fun _ => by simp [shift3]
  have hr : ∀ _ : Bool, fr (F.pr (shift3 x 0)) = fr (F.pr PartitionPath.zeroPath) := fun _ => by simp [shift3]
  rcases (Real.sqrt_nonneg (PartitionPath.quantileInner I x x)).eq_or_lt with hσ | hσ
  · obtain ⟨h1, h2⟩ := K_le_cut_out_le_sup ρ ⟨fr (F.pr PartitionPath.zeroPath), 0⟩ (fun y => colMap (F.pc (shift3 x y))) 0 b
    have hl := dim_read_eq_rel W le_sup_right (S := ρ.cut2 _ _ 0 b) (by rwa [SubmoduleModel.Sub.pow_unit])
      (by simpa [shift3, SubmoduleModel.Sub.pow_unit] using h2)
    rw [SubmoduleModel.Sub.pow_unit, hI.rel_cut_eq hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases gaussian_tail_zero_eq_zero_or_one b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact Or.inl (FiniteRankModel.eq_of_le_of_dim_le bot_le (by rw [hl, FiniteRankModel.dim_bot])).symm
    · exact Or.inr (Or.inl (FiniteRankModel.eq_of_le_of_dim_le le_top (by rw [hl, E.dim_top W])))
  have hs : 0 < quantileNorm I x := hσ
  have hG := Real.sqrt_pos.mp hσ
  have hSource := F.source x b hx hs
  have hTarget := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.U_sup_eq_cut hc hr ρ E.symmetry2 true hG ⟨E.column_mem _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.one_eq_exp _ _).trans_le (hSource.kill y hy), hSource.mass.trans_eq (E.one_eq_exp _ _).symm⟩ 0]
    rfl
  · rw [← hI.inf_sup_eq_cut hc hr ρ E.symmetry2 true hG ⟨E.row_mem _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.one_eq_exp _ _).trans_le (hTarget.kill y hy), hTarget.mass.trans_eq (E.one_eq_exp _ _).symm⟩ 0]
    rfl
end CoordinateRankEmbedding

variable {W : UnitIntervalModel ρ (colMap (F.pc PartitionPath.zeroPath)) (fr (F.pr PartitionPath.zeroPath))}

theorem exists_column_sum_representation {U : ι → W.N.Sub Unit} (hU : ∀ i, IsCoordinateSubspace colMap fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, IsCoordinateColumn F (a i)) ∧
      span2 q U = span2 q' fun i => colRead W (colMap (a i)) := by
  have : ∀ i, ∃ u v, IsCoordinateColumn F u ∧ mapVector (fun m => q m i) (U i) = mapVector v (colRead W (colMap u)) := fun i => by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, mapVector, SubmoduleModel.Sub.map_bot2]; exact (SubmoduleModel.Sub.map_zero2 _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, col_read_base_eq_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hWitness using this
  exact ⟨a, Matrix.of fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hWitness i⟩

theorem exists_row_preimage_representation {K : κ → W.N.Sub Unit} (hK : ∀ k, IsCoordinateSubspace colMap fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, IsCoordinateRow F (b k)) ∧
      matrixComapInf p K = matrixComapInf p' fun k => rowRead W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), IsCoordinateRow F τ ∧
      comap2 (fun _ m => p k m) (K k) = comap2 (fun _ m => v m) (rowRead W (fr τ)) := fun k => by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, row_read_base_eq_bot]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]; exact (SubmoduleModel.Sub.comap_top2 _).trans (SubmoduleModel.Sub.comap_zero2 _).symm⟩
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hWitness using this
  exact ⟨b, Matrix.of fun k m => v k m, hb, Finset.inf_congr rfl fun k _ => hWitness k⟩

end AuxiliaryTheory.PlanarValuation.Congruence2
