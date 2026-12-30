module

public import AbcConjecture.Foundations.Tiling.Levels
public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.PureLayers
open PP PP.Sub

section cols
variable {M : PP.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem col_mono (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : col v U ≤ col v U' := map_mono _ h

theorem col_sup (v : σ → ℚ) (U U' : M.Sub Unit) : col v (U ⊔ U') = col v U ⊔ col v U' := Sub.map_sup _ _ _

theorem col_le_pow (v : σ → ℚ) (U : M.Sub Unit) : col v U ≤ pow σ U := by
  simpa only [pow_unit, col] using map_pow_le (Matrix.of fun i (_ : Unit) => v i) U

theorem col_zero (U : M.Sub Unit) : col (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (map_le_iff_le_comap.2 (le_top.trans (comap_zero _).ge))

theorem pow_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.mem_pow.2 fun i => h (Sub.mem_pow.1 hx i)

theorem col_le_cols (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : col (fun m => q m i) (U i) ≤ cols q U :=
  le_sup (f := fun i => col (fun m => q m i) (U i)) (mem_univ i)

theorem cols_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : cols q U ≤ cols q U' :=
  sup_mono_fun fun i _ => col_mono _ (h i)

theorem cols_le_pow (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    cols q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (col_mono _ (h i)).trans (col_le_pow _ _)

theorem col_sup_le (v : σ → ℚ) (U K : M.Sub Unit) : col v (U ⊔ K) ≤ col v U ⊔ pow σ K := by
  rw [col_sup]
  exact sup_le_sup_left (col_le_pow _ _) _

theorem cols_sup_eq {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, col (fun m => q m i) (U i) ⊔ T = col (fun m => q' m i) (U' i) ⊔ T) : cols q U ⊔ T = cols q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (col_le_cols q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (col_le_cols q U i) T))

theorem cols_fromCols (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    cols (Matrix.fromCols q q') (Sum.elim U U') = cols q U ⊔ cols q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (col_le_cols q U _), le_sup_of_le_right (col_le_cols q' U' _)]
  · exact col_le_cols (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact col_le_cols (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem rows_one (K : M.Sub Unit) : rows (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine ext_mem fun x => ?_
  rw [rows, mem_finset_inf, Sub.mem_pow]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← act_pick (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact mem_comap

theorem cols_one (U : M.Sub Unit) : cols (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (cols_le_pow _ fun _ => le_rfl) ?_
  rw [← rows_one]
  refine inf_comap_le _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => col_le_cols 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem pow_sup (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
  rw [← cols_one, ← cols_one U]
  exact Finset.sup_le fun j _ => (col_sup_le _ _ _).trans (sup_le_sup_right (col_le_cols 1 (fun _ => U) j) _)
end cols

section rel
variable (M : PreLen.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_sup_le_add (A B C : M.toPP.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.rel_triangle _ (C ⊔ B) _).trans (add_le_add (M.rel_sup_le _ _ _) (M.rel_sup_left' _ _).le)

theorem rel_finset_sup_le {J : Type} (s : Finset J) (A : J → M.toPP.Sub σ) (C : M.toPP.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_of_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_sup_le_add M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_cols_le (q : Matrix σ ι ℚ) (U X : ι → M.toPP.Sub Unit) {T : M.toPP.Sub σ}
    (h : ∀ i, col (fun m => q m i) (X i) ≤ T) : M.rel (cols q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_finset_sup_le M _ _ _).trans
    (sum_le_sum fun i _ => (M.rel_anti_right _ (h i)).trans (M.rel_map_le _ _ _))
end rel

section window
variable {M : Len.{0} ℚ} {A B : M.toPP.Sub Unit} (W : Window M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_sup_col (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toPP.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => col (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => col (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, col (fun m => q m i) (U i) ≤ pow σ A := fun i => (col_mono _ (hA i)).trans (col_le_pow _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.read_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.read_sup _ _ _ le_sup_right (sup_le (up j) (pow_mono hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (pow_mono hBA)), ih]
    exact congrArg (· ⊔ _) (W.read_map _ _ (by rw [pow_unit]; exact hB j) (by rw [pow_unit]; exact hA j))

theorem length_colSpan_read_eq_rel (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toPP.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : FiniteLengthSystem.lg (colSpan v fun i => W.read Unit (U i)) =
      (M.rel (cols (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.rel_read _ _ _ le_sup_right (sup_le (cols_le_pow _ hA) (pow_mono hBA)) le_rfl (pow_mono hBA), cols,
    read_sup_col W hBA _ hB hA, W.read_bot, colSpan, ← Finset.sup_univ_eq_iSup]
  rfl
end window

section corr
variable {C R : Type} [Preorder C] [Preorder R] {r r' : TwoSided C R} {ρ : LengthRealization r} {ρ' : LengthRealization r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_unit (ρ : LengthRealization r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [LengthRealization.low]

theorem lengthRealization_corr_pow (k : R) : LengthRealization.RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := LengthRealization.RealizationWordCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [eq_of_isEmpty (_ ⊓ _) ⊥, eq_of_isEmpty (_ ⊓ _) ⊥, Sub.map_bot, Sub.map_bot, bot_sup_eq, bot_sup_eq, low_unit,
    low_unit] at this

theorem lengthRealization_corr_cols_sup_pow {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, LengthRealization.RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    LengthRealization.RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k) σ (cols q U ⊔ pow σ (ρ.K k)) (cols q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [cols, cols]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using lengthRealization_corr_pow k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (col _ (U' j))]
    refine .sup ?_ ih
    simpa only [low_unit, col] using (h j).map (Matrix.of fun m _ => q m j)
end corr

end AbcFoundations.Tiling.PureLayers
