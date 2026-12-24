/- Reading edition
Defines the graph of an integer matrix as a subobject, computes its projection, trivial
kernel and dimension, and bounds the adjusted degree of the graph against the pulled-back
subobject plus logarithmic costs.
-/

module
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
import P.Auxiliary.R.RationalVolumeComparisonEstimates
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def binomialRowFactor {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_graph_matrix (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : intMatrixCast R (binomialRowFactor t) = binomialRowFactor (intMatrixCast R t) := by
  ext k (i | k')
  · simp [binomialRowFactor]
  · by_cases h : k = k' <;> simp [binomialRowFactor, h]

section Graph
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev evalGraphClosure : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).blockSum Λ ⊓ comap2 (binomialRowFactor t) ⊥

omit [DecidableEq ι] in
theorem mem_endGraph {x : ι ⊕ κ → M.W} : x ∈ (evalGraphClosure t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ act2 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.val_top, Submodule.mem_top,
    true_and, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, binomialRowFactor, arithmeticAction_fromCols, arithmeticAction_neg_apply,
    arithmeticAction_one_apply, add_neg_eq_zero]

theorem map_fst_graph : (evalGraphClosure t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap2 t := by
  refine SubmoduleModel.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (mem_endGraph t Λ).1 hx
    rwa [SubmoduleModel.Sub.mem_comap2, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero, h₂]
  · refine ⟨Sum.elim y (act2 M.W t y), (mem_endGraph t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero]; rfl

theorem graph_inf_ker_fst : evalGraphClosure t Λ ⊓ comap2 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [SubmoduleModel.Sub.mem_comap2, arithmeticAction_fromCols] using hp
  have hx := h0 ▸ (mem_endGraph t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem dim_graph_eq_dim_comap : FiniteRankModel.size2 (evalGraphClosure t Λ) = FiniteRankModel.size2 (M := M) (Λ.comap2 t) := by
  rw [FiniteRankModel.dim_eq_map_add_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), map_fst_graph, graph_inf_ker_fst, FiniteRankModel.dim_bot,
    add_zero]

omit [DecidableEq ι] in
theorem map_graph_matrix_eq_top (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).blockSum Λ).map (binomialRowFactor t) = ⊤ := by
  rw [binomialRowFactor, SubmoduleModel.Sub.map_blockSum_fromCols, h, top_sup_eq]
end Graph

variable {A : ArithmeticModel} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem ker_graph_matrix_eq_graph (Λ : A.M.Sub κ) : infKer (binomialRowFactor t) (blockSum2 ⊤ Λ) = evalGraphClosure (intMatrixCast ℚ t) Λ := by
  rw [ArithmeticModel.infKer, cast_graph_matrix]

theorem dim_comap_red_sub_le_localDefect (d : DegreeTheory A) (hΛ : A.Generated Λ) (P : Nat.Primes) :
    FiniteRankModel.size2 (M := (A.res P).M) ((A.red P Λ).comap2 (intMatrixCast _ t)) - FiniteRankModel.size2 (M := A.M) (Λ.comap2 (intMatrixCast ℚ t)) ≤
      A.localDefect P (binomialRowFactor t) (blockSum2 ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := blockSum2 ⊤ Λ with hS
  have hQ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (binomialRowFactor t)) S
  rw [show S ⊓ comap2 (intMatrixCast ℚ (binomialRowFactor t)) ⊥ = infKer (binomialRowFactor t) S from rfl, hS, ker_graph_matrix_eq_graph, dim_graph_eq_dim_comap, ← hS] at hQ
  have hRedSEq : A.red P S = (⊤ : (A.res P).M.Sub ι).blockSum (A.red P Λ) := by
    rw [hS, blockSum2, A.red_add, ArithmeticModel.red_top]
  have hK := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast _ (binomialRowFactor t)) (A.red P S)
  rw [cast_graph_matrix, hRedSEq, dim_graph_eq_dim_comap, ← hRedSEq, ← cast_graph_matrix, A.dim_red] at hK
  have hr := ENNReal.toReal_mono (ArithmeticModel.extendedLocalDefect_ne_top P
    (d.summable _ _ (ArithmeticModel.generated_direct_sum ArithmeticModel.generated_top hΛ))) (A.red_shift_bounds P (binomialRowFactor t) S).2
  rw [FiniteRankModel.rel_toReal_eq_dim_sub (A.red_shift_bounds P (binomialRowFactor t) S).1, A.dim_red] at hr
  rw [ArithmeticModel.localDefect_eq_toReal]; linarith

variable (d : DegreeTheory A) (ν : LocalPointData A)

theorem adjustedDegree_graph_le_comap (hΛ : A.Generated Λ) : d.adjustedDegree2 ν (infKer (binomialRowFactor t) (blockSum2 ⊤ Λ)) ≤
    d.adjustedDegree2 ν (Λ.comap2 (intMatrixCast ℚ t) : A.M.Sub ι) + sizeLogCost (Fintype.card ι + Fintype.card κ) := by
  have hG := ArithmeticModel.generated_inf_ker (binomialRowFactor t) (ArithmeticModel.generated_direct_sum ArithmeticModel.generated_top hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : intMatrixCast ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.adjustedDegree_add_defects_le_volume ν p hG ∅ (Finset.disjoint_empty_left _)
  have hWitness := d.height_fst_le hG
  rw [← d.rationalVolume_intMatrixCast hG, hp] at h
  rw [ker_graph_matrix_eq_graph] at h hWitness ⊢
  rw [ArithmeticModel.infKer, ArithmeticModel.mapIntMatrix, hp, graph_inf_ker_fst, map_fst_graph, d.adjustedDegree_bot] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def comapLogCost (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * sizeLogCost (m + 2 * n)

theorem adjustedDegree_comap_ge (hΛ : A.Generated Λ) {N : ℝ} (hN : 1 ≤ N) (ht : entriesBoundedBy (intMatrixCast ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.adjustedDegree2 ν Λ - d.adjustedDegree2 ν (mapIntMatrix (binomialRowFactor t) (blockSum2 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (binomialRowFactor t) (blockSum2 ⊤ Λ) -
      comapLogCost (Fintype.card ι) (Fintype.card κ) N ≤ d.adjustedDegree2 ν (Λ.comap2 (intMatrixCast ℚ t) : A.M.Sub ι) := by
  have hS := ArithmeticModel.generated_direct_sum (ArithmeticModel.generated_top (ι := ι)) hΛ
  have h := d.adjustedDegree_add_defects_le_volume ν (binomialRowFactor t) hS s hs
  have hk := adjustedDegree_graph_le_comap t d ν hΛ
  have hn : entriesBoundedBy (intMatrixCast ℚ (binomialRowFactor t)) N := by
    rw [cast_graph_matrix]; rintro k (i | k')
    · simpa [binomialRowFactor] using ht k i
    · by_cases e : k = k' <;> simp [binomialRowFactor, e, hN, zero_le_one.trans hN]
  have hWitness := d.rationalVolume_le_of_entriesBoundedBy hS (by linarith) hn
  rw [d.rationalVolume_intMatrixCast hS, Fintype.card_sum, add_assoc, ← two_mul] at hWitness
  have hl := FiniteRankModel.dim_mono (M := A.M) (le_top : (blockSum2 ⊤ Λ).map (intMatrixCast ℚ (binomialRowFactor t)) ≤ ⊤)
  rw [FiniteRankModel.dim_top, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : sizeLogCost (Fintype.card ι + Fintype.card κ) ≤ sizeLogCost (Fintype.card ι + 2 * Fintype.card κ) :=
    sizeLogCost_mono (by omega)
  rw [d.adjustedDegree_blockSum ν ArithmeticModel.generated_top hΛ, d.adjustedDegree_top, zero_add] at h
  unfold comapLogCost
  linarith

end SupportReduction
end AuxiliaryTheory
