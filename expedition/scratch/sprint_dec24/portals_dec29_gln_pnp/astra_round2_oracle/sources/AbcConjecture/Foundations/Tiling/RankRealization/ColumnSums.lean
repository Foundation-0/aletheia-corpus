module

public import AbcConjecture.Foundations.Tiling.TwoSidedRank
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open Matrix Finset
noncomputable section
namespace AbcFoundations.Tiling.RankRealization
open PP PP.Sub

variable {M N : PP.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem map_cols (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (cols q U).map p = cols (p * q) U := by
  unfold cols
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.map_sup p) (Sub.map_bot p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.map_map p _ (U i)

theorem cols_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    cols (fromCols q q') (Sum.elim U U') = cols q U ⊔ cols q' U' := by
  unfold cols
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem cols_one [DecidableEq κ] (K : κ → M.Sub Unit) :
    cols (1 : Matrix κ κ ℚ) K = rows (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine inf_comap_le (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.col (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem comap_rows (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (rows p K).comap q = rows (p * q) K := by
  unfold rows
  rw [Finset.apply_inf_eq_inf_comp (Sub.comap q) (Sub.comap_inf q) (Sub.comap_top q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.comap_comap _ q (K i)

theorem app_cols (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (cols q U) = cols q (φ.app Unit ∘ U) := by
  unfold cols
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.app_map _ _

theorem app_rows (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (rows p K) = rows p (φ.app Unit ∘ K) := by
  unfold rows
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.app_comap _ _

end AbcFoundations.Tiling.RankRealization
