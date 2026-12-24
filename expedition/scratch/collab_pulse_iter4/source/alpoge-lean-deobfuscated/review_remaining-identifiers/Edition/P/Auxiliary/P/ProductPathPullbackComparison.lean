/- Reading edition
Builds pullbacks of rank realizations along admissible path pairs, comparing a
sum-of-paths model with a product model and verifying coordinate domination and
correspondence of supported subspaces.
-/

module

public import P.Auxiliary.C.CoordinateRankEmbeddingCutSubspaces

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Congruence2
open SubmoduleModel.Sub

variable {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I I' : Finset BinaryIndex} (w : ProductExtension r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem product_rank_multiplicative : IsKroneckerMultiplicative w.A.r w.B.r w.r := w.mul

theorem product_column_le_left {u : w.A.C} (hu : IsCoordinateColumn w.A u) (u' : w.B.C) :
    w.r.ColumnDominatedBy (u, u') (w.A.pc PartitionPath.zeroPath, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [col_dominated_refl _, w.product_column_le_left x b u' hx hs]

theorem product_column_le_right (u : w.A.C) {u' : w.B.C} (hu : IsCoordinateColumn w.B u') :
    w.r.ColumnDominatedBy (u, u') (u, w.B.pc PartitionPath.zeroPath) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [col_dominated_refl _, w.product_column_le_right x b u hx hs]

theorem product_row_le_left {τ : w.A.R} (hτ : IsCoordinateRow w.A τ) (τ' : w.B.R) :
    w.r.RowDominatedBy (τ, τ') (w.A.pr PartitionPath.zeroPath, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [row_dominated_refl _, w.product_row_le_left x b τ' hx hs]

theorem product_row_le_right (τ : w.A.R) {τ' : w.B.R} (hτ : IsCoordinateRow w.B τ') :
    w.r.RowDominatedBy (τ, τ') (τ, w.B.pr PartitionPath.zeroPath) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [row_dominated_refl _, w.product_row_le_right x b τ hx hs]

theorem top_unit_rank_eq_one {I : Finset BinaryIndex} (F : CoordinateExtension r₀ I) :
    F.r.N (level2 0 fun _ => F.pr PartitionPath.zeroPath) (level2 0 fun _ => F.pc PartitionPath.zeroPath)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using rank_one_top_path_eq_card F Unit

theorem embedding_left :
    CoordinateRankEmbedding w.A w.r (fun u => (u, w.B.pc PartitionPath.zeroPath)) fun τ => (τ, w.B.pr PartitionPath.zeroPath) := by
  refine ⟨w.symmetry2, fun b a m => ?_, fun u hu => product_column_le_left w hu _, fun τ hτ => product_row_le_left w hτ _⟩
  have h := w.mul b a m (level2 0 fun _ : Unit => w.B.pr PartitionPath.zeroPath)
    (level2 0 fun _ => w.B.pc PartitionPath.zeroPath) (1 : Matrix Unit Unit ℚ)
  rw [top_unit_rank_eq_one, mul_one] at h
  refine .trans ?_ ((OrderedMatrixRank.reindex3 _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, level2]

theorem embedding_right :
    CoordinateRankEmbedding w.B w.r (fun u => (w.A.pc PartitionPath.zeroPath, u)) fun τ => (w.A.pr PartitionPath.zeroPath, τ) := by
  refine ⟨w.symmetry2, fun b a m => ?_, fun u hu => product_column_le_right w _ hu, fun τ hτ => product_row_le_right w _ hτ⟩
  have h := w.mul (level2 0 fun _ : Unit => w.A.pr PartitionPath.zeroPath) (level2 0 fun _ => w.A.pc PartitionPath.zeroPath)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [top_unit_rank_eq_one, one_mul] at h
  refine .trans ?_ ((OrderedMatrixRank.reindex3 _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, level2]

variable {w} {ρ : RankRealization w.r}
  (W : UnitIntervalModel ρ (w.A.pc PartitionPath.zeroPath, w.B.pc PartitionPath.zeroPath) (w.A.pr PartitionPath.zeroPath, w.B.pr PartitionPath.zeroPath))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, IsCoordinateColumn w.A (a i)) (ha' : ∀ i, IsCoordinateColumn w.B (a' i)) (hb : ∀ k, IsCoordinateRow w.A (b k))
  (hb' : ∀ k, IsCoordinateRow w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem dim_column_sum_times_row_preimage : FiniteRankModel.size2 (M := W.N) ((span2 q fun i => columnRead W (a i, w.B.pc PartitionPath.zeroPath)).vectorTimesRow
      (matrixComapInf p' fun k => rowRead W (w.A.pr PartitionPath.zeroPath, b' k))) =
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => columnRead W (a i, w.B.pc PartitionPath.zeroPath)) *
      FiniteRankModel.size2 (M := W.N) (matrixComapInf p' fun k => rowRead W (w.A.pr PartitionPath.zeroPath, b' k)) := by
  classical
  rw [product_eq_left_inf_right, left_column_sum, right_row_preimage, dim_sigma_inf_jump_eq_rank (fun i => product_column_le_left w (ha i.1) (w.B.pc _))
    (fun k => product_row_le_right w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (embedding_left w).dim_sigma_col_read_eq_rank W ha, (embedding_right w).dim_jump_row_read_eq_rank W hb',
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', rank_one_top_path_eq_card w.B]
  ring

include hb ha' in
theorem dim_row_preimage_times_column_sum : FiniteRankModel.size2 (M := W.N) ((matrixComapInf p fun k => rowRead W (b k, w.B.pr PartitionPath.zeroPath)).vectorTimesRow
      (span2 q' fun i => columnRead W (w.A.pc PartitionPath.zeroPath, a' i))) =
    FiniteRankModel.size2 (M := W.N) (matrixComapInf p fun k => rowRead W (b k, w.B.pr PartitionPath.zeroPath)) *
      FiniteRankModel.size2 (M := W.N) (span2 q' fun i => columnRead W (w.A.pc PartitionPath.zeroPath, a' i)) := by
  classical
  rw [product_eq_left_inf_right, left_row_preimage, right_column_sum, inf_comm, dim_sigma_inf_jump_eq_rank
    (fun i => product_column_le_right w (w.A.pc _) (ha' i.2)) (fun k => product_row_le_left w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (embedding_left w).dim_jump_row_read_eq_rank W hb,
    (embedding_right w).dim_sigma_col_read_eq_rank W ha',
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', rank_one_top_path_eq_card w.A]
  ring

include ha ha' in
theorem dim_column_sum_times_column_sum : FiniteRankModel.size2 (M := W.N) ((span2 q fun i => columnRead W (a i, w.B.pc PartitionPath.zeroPath)).vectorTimesRow
      (span2 q' fun i => columnRead W (w.A.pc PartitionPath.zeroPath, a' i))) =
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => columnRead W (a i, w.B.pc PartitionPath.zeroPath)) *
      FiniteRankModel.size2 (M := W.N) (span2 q' fun i => columnRead W (w.A.pc PartitionPath.zeroPath, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.ColumnDominatedBy (a i.1, w.B.pc PartitionPath.zeroPath) _ := fun i => product_column_le_left w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.ColumnDominatedBy (w.A.pc PartitionPath.zeroPath, a' i.2) _ := fun i => product_column_le_right w _ (ha' i.2)
  have hIndexJ := dim_sigma_col_read_eq_rank (a := kronPaddingCols (w.A.pc PartitionPath.zeroPath) (w.B.pc PartitionPath.zeroPath) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := FiniteRankModel.dim_sup_add_dim_inf
    (span2 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => columnRead W (a i.1, w.B.pc PartitionPath.zeroPath))
    (span2 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => columnRead W (w.A.pc PartitionPath.zeroPath, a' i.2))
  rw [show (fun i => columnRead W (kronPaddingCols (w.A.pc PartitionPath.zeroPath) (w.B.pc PartitionPath.zeroPath) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => columnRead W (a i.1, w.B.pc PartitionPath.zeroPath))
        (fun i : μ × ι' => columnRead W (w.A.pc PartitionPath.zeroPath, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), span_fromCols, kron_padded_col_rank_bound w.symmetry2 (product_rank_multiplicative w)
      (identity_columns_formula w.A ha q) (identity_columns_formula w.B ha' q') (rank_one_top_path_eq_card w.A μ) (rank_one_top_path_eq_card w.B μ')
      (fun i => product_column_le_left w (ha i)) fun u j => product_column_le_right w u (ha' j)] at hIndexJ
  rw [dim_sigma_col_read_eq_rank hA _ W, dim_sigma_col_read_eq_rank hB _ W,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    rank_one_top_path_eq_card w.A, rank_one_top_path_eq_card w.B] at hm
  rw [product_eq_left_inf_right, left_column_sum, right_column_sum, (embedding_left w).dim_sigma_col_read_eq_rank W ha, (embedding_right w).dim_sigma_col_read_eq_rank W ha']
  linarith

include hb hb' in
theorem dim_row_preimage_times_row_preimage : FiniteRankModel.size2 (M := W.N) ((matrixComapInf p fun k => rowRead W (b k, w.B.pr PartitionPath.zeroPath)).vectorTimesRow
      (matrixComapInf p' fun k => rowRead W (w.A.pr PartitionPath.zeroPath, b' k))) =
    FiniteRankModel.size2 (M := W.N) (matrixComapInf p fun k => rowRead W (b k, w.B.pr PartitionPath.zeroPath)) *
      FiniteRankModel.size2 (M := W.N) (matrixComapInf p' fun k => rowRead W (w.A.pr PartitionPath.zeroPath, b' k)) := by
  classical
  have hIndexJ : ∀ k, w.r.RowDominatedBy (kronPaddingCols (w.A.pr PartitionPath.zeroPath) (w.B.pr PartitionPath.zeroPath) b b' μ μ' k)
      (w.A.pr PartitionPath.zeroPath, w.B.pr PartitionPath.zeroPath) := by
    rintro (k | k); exacts [product_row_le_left w (hb k.1) _, product_row_le_right w _ (hb' k.2)]
  rw [product_eq_left_inf_right, left_row_preimage, right_row_preimage, ← cutOut_fromRows, show Sum.elim _ _ =
      fun k => rowRead W (kronPaddingCols (w.A.pr PartitionPath.zeroPath) (w.B.pr PartitionPath.zeroPath) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    dim_jump_row_read_eq_rank hIndexJ, ← Matrix.one_kronecker_one,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    kron_padded_row_rank_bound w.symmetry2 (product_rank_multiplicative w) (coordinate_rows_rank_bound w.A hb p) (coordinate_rows_rank_bound w.B hb' p') (rank_one_top_path_eq_card w.A μ)
      (rank_one_top_path_eq_card w.B μ') (fun k => product_row_le_left w (hb k)) fun τ k => product_row_le_right w τ (hb' k),
    (embedding_left w).dim_jump_row_read_eq_rank W hb, (embedding_right w).dim_jump_row_read_eq_rank W hb', rank_one_top_path_eq_card w.A, rank_one_top_path_eq_card w.B]
  ring

theorem dim_product_of_coordinate_families {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, IsCoordinateSubspace (F := w.A) (fun u => (u, w.B.pc PartitionPath.zeroPath))
      (fun τ => (τ, w.B.pr PartitionPath.zeroPath)) W (U i))
    (hU' : ∀ i, IsCoordinateSubspace (F := w.B) (fun u => (w.A.pc PartitionPath.zeroPath, u))
      (fun τ => (w.A.pr PartitionPath.zeroPath, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = span2 q U) ∨ ∃ p, S = matrixComapInf p U)
    (hT : (∃ q, T = span2 q U') ∨ ∃ p, T = matrixComapInf p U') :
    FiniteRankModel.size2 (M := W.N) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_column_sum_representation hU q
    obtain ⟨a', q', ha', e'⟩ := exists_column_sum_representation hU' q'
    rw [e, e', dim_column_sum_times_column_sum W ha ha']
  · obtain ⟨a, q, ha, e⟩ := exists_column_sum_representation hU q
    obtain ⟨b', p', hb', e'⟩ := exists_row_preimage_representation hU' p'
    rw [e, e', dim_column_sum_times_row_preimage W ha hb']
  · obtain ⟨b, p, hb, e⟩ := exists_row_preimage_representation hU p
    obtain ⟨a', q', ha', e'⟩ := exists_column_sum_representation hU' q'
    rw [e, e', dim_row_preimage_times_column_sum W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := exists_row_preimage_representation hU p
    obtain ⟨b', p', hb', e'⟩ := exists_row_preimage_representation hU' p'
    rw [e, e', dim_row_preimage_times_row_preimage W hb hb']

def tagOrderMap {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def AdmissiblePathPair (I I' : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × PartitionPath BinaryIndex // IsAdmissible I p.1 ∧ IsAdmissible I' p.2}

def pathSumPullback (I I' : Finset BinaryIndex) (ρ₀ : RankRealization r₀) :=
  ρ₀.pull (tagOrderMap fun p : AdmissiblePathPair I I' => p.1.1.add p.1.2)
    (tagOrderMap fun p : AdmissiblePathPair I I' => p.1.1.add p.1.2)

def productCoordinatePullback (ρ : RankRealization w.r) :=
  ρ.pull (tagOrderMap fun p : AdmissiblePathPair I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tagOrderMap fun p : AdmissiblePathPair I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def AdmissiblePathPair.topPath (I I' : Finset BinaryIndex) : AdmissiblePathPair I I' :=
  ⟨(PartitionPath.zeroPath, PartitionPath.zeroPath), adapted_chain_top_path I, adapted_chain_top_path I'⟩

theorem contract2 (ρ₀ : RankRealization r₀) (ρ : RankRealization w.r) :
    SharedIntervalData (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩ ⟨AdmissiblePathPair.topPath I I', 0⟩
      (ρ₀.U ⟨PartitionPath.zeroPath, 0⟩ ⊔ ρ₀.K ⟨PartitionPath.zeroPath, 0⟩) (ρ₀.K ⟨PartitionPath.zeroPath, 0⟩)
      (ρ.U ⟨(w.A.pc PartitionPath.zeroPath, w.B.pc PartitionPath.zeroPath), 0⟩ ⊔
        ρ.K ⟨(w.A.pr PartitionPath.zeroPath, w.B.pr PartitionPath.zeroPath), 0⟩)
      (ρ.K ⟨(w.A.pr PartitionPath.zeroPath, w.B.pr PartitionPath.zeroPath), 0⟩) := by
  have e : PartitionPath.zeroPath.add PartitionPath.zeroPath = PartitionPath.zeroPath := (add_zero2 _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : RankRealization r₀} (m : StepRealization ρ₀)

theorem comparable_of_shift_decomposition {x : PartitionPath BinaryIndex} (hx : x.IsPosAdapted) (γ : ℝ → AdmissiblePathPair I I') (h₀ : γ 0 = AdmissiblePathPair.topPath I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = shift3 x y) (b : ℝ) :
    MutuallyComparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.cut2 ⟨(w.A.pr PartitionPath.zeroPath, w.B.pr PartitionPath.zeroPath), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (pathSumPullback I I' ρ₀).cut2 ⟨AdmissiblePathPair.topPath I I', 0⟩ γ 0 b = cutSubspace ρ₀ x 0 b := by
    rw [cutSubspace, ← funext hγ, ← (add_zero2 PartitionPath.zeroPath).1]; rfl
  rw [m.step x hx b, ← e]
  exact SharedIntervalData.cut2 (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) (by rw [h₀]; exact contract2 ρ₀ ρ) b

theorem exists_comparable_left_generated (h : PartitionFiltrationModel r₀) {S : m.W.N.Sub μ} (hS : BasicGenerated (supportedSteps PartitionPath.IsPosAdapted m.F I) μ S) :
    ∃ S' : W.N.Sub μ, MutuallyComparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoordinateSubspace (F := w.A) (fun u => (u, w.B.pc PartitionPath.zeroPath))
          (fun τ => (τ, w.B.pr PartitionPath.zeroPath)) W (U k)) ∧
        ((∃ q, S' = span2 q U) ∨ ∃ p, S' = matrixComapInf p U) := by
  refine (contract2 ρ₀ ρ).exists_generated_comparable (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, comparable_of_shift_decomposition W m hx (fun y => ⟨(shift3 x y, PartitionPath.zeroPath),
    IsAdmissible.shift3 ⟨hx, hI⟩ y, adapted_chain_top_path I'⟩) (Subtype.ext (by simp
    [AdmissiblePathPair.topPath, shift3])) (fun y => (add_zero2 _).1) b,
    (embedding_left w).cut_is_coordinate_subspace W h ⟨hx, hI⟩ b⟩

theorem exists_comparable_right_generated (h : PartitionFiltrationModel r₀) {T : m.W.N.Sub μ} (hT : BasicGenerated (supportedSteps PartitionPath.IsPosAdapted m.F I') μ T) :
    ∃ T' : W.N.Sub μ, MutuallyComparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoordinateSubspace (F := w.B) (fun u => (w.A.pc PartitionPath.zeroPath, u))
          (fun τ => (w.A.pr PartitionPath.zeroPath, τ)) W (U k)) ∧
        ((∃ q, T' = span2 q U) ∨ ∃ p, T' = matrixComapInf p U) := by
  refine (contract2 ρ₀ ρ).exists_generated_comparable (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, comparable_of_shift_decomposition W m hx (fun y => ⟨(PartitionPath.zeroPath, shift3 x y), adapted_chain_top_path I,
    IsAdmissible.shift3 ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [AdmissiblePathPair.topPath, shift3])) (fun y => (add_zero2 _).2) b,
    (embedding_right w).cut_is_coordinate_subspace W h ⟨hx, hI⟩ b⟩

end AuxiliaryTheory.PlanarValuation.Congruence2
