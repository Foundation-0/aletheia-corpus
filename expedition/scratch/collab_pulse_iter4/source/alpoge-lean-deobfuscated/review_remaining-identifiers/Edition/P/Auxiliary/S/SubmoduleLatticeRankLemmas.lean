/- Reading edition
Collects lattice facts about scalar-vector maps, sigma matrices and coordinate powers of
submodules, plus subadditivity of relative rank and transfer of corresponding submodule
systems.
-/

module

public import P.Auxiliary.P.PartitionPathFiltrationModels
public import P.Auxiliary.T.TaggedMatrixRankRealizations
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PathDensity
open SubmoduleModel SubmoduleModel.Sub

section span2
variable {M : SubmoduleModel.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem vectorImage_mono (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : mapVector v U ≤ mapVector v U' :=
  map_mono2 _ h

theorem mapVector_sup (v : σ → ℚ) (U U' : M.Sub Unit) : mapVector v (U ⊔ U') = mapVector v U ⊔ mapVector v U' :=
  Sub.map_sup2 _ _ _

theorem mapVector_le_pow (v : σ → ℚ) (U : M.Sub Unit) : mapVector v U ≤ pow σ U := by
  have h := map_pow_le (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rw [pow_unit] at h
  exact h

theorem mapVector_zero_eq_bot (U : M.Sub Unit) : mapVector (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 <| map_le_iff_le_comap3.2 <| le_top.trans (comap_zero2 (ι := Unit) (⊥ : M.Sub σ)).ge

theorem pow_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.mem_step_iff_fixed.2 fun i => h (Sub.mem_step_iff_fixed.1 hx i)

theorem mapVector_le_sigma (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    mapVector (fun m => q m i) (U i) ≤ span2 q U :=
  le_sup (f := fun i => mapVector (fun m => q m i) (U i)) (mem_univ i)

theorem sigmaMatrices_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    span2 q U ≤ span2 q U' :=
  sup_mono_fun fun i _ => vectorImage_mono _ (h i)

theorem sigma_le_pow (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    span2 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (mapVector_le_pow _ _).trans (pow_mono (h i))

theorem mapVector_sup_le_sup_pow (v : σ → ℚ) (U K : M.Sub Unit) : mapVector v (U ⊔ K) ≤ mapVector v U ⊔ pow σ K :=
  (mapVector_sup v U K).le.trans (sup_le_sup_left (mapVector_le_pow v K) _)

theorem sigmaMatrices_sup_congr {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, mapVector (fun m => q m i) (U i) ⊔ T = mapVector (fun m => q' m i) (U' i) ⊔ T) :
    span2 q U ⊔ T = span2 q' U' ⊔ T := by
  refine le_antisymm ?_ ?_ <;> refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (mapVector_le_sigma _ _ i) _))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (mapVector_le_sigma _ _ i) _))

theorem span_fromCols (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    (U' : κ → M.Sub Unit) :
    span2 (Matrix.fromCols q q') (Sum.elim U U') = span2 q U ⊔ span2 q' U' := by
  rw [span2, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

theorem one_eq_pow (K : M.Sub Unit) : matrixComapInf (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine ext2 fun x => ?_
  rw [matrixComapInf, mem_finset_inf, Sub.mem_step_iff_fixed]
  refine forall_congr' fun k => ?_
  simp only [mem_univ, true_implies]
  have e := arithmeticAction_of_selection_entries (W := M.W) (fun _ : Unit => k) (Matrix.of fun _ m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ i hi => Matrix.one_apply_ne hi.symm) x
  exact mem_comap2.trans (e ▸ Iff.rfl)

theorem span_one (U : M.Sub Unit) : span2 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (sigma_le_pow _ fun _ => le_rfl) ?_
  rw [← one_eq_pow, matrixComapInf]
  refine inf_comap_le_of_sum_eq_one (A := fun _ => U) (B := span2 (1 : Matrix σ σ ℚ) fun _ => U)
    (fun j => Matrix.of fun _ m => (1 : Matrix σ σ ℚ) j m)
    (fun j => Matrix.of fun m _ => (1 : Matrix σ σ ℚ) m j) ?_
    fun j => mapVector_le_sigma (1 : Matrix σ σ ℚ) (fun _ => U) j
  refine Matrix.ext fun a b => ?_
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem pow_sup (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
  rw [← span_one, ← span_one (U := U)]
  exact Finset.sup_le fun i _ => (mapVector_sup_le_sup_pow (fun m => (1 : Matrix σ σ ℚ) m i) U K).trans
    (sup_le_sup_right (mapVector_le_sigma (1 : Matrix σ σ ℚ) (fun _ => U) i) _)
end span2

section rel
variable (M : MeasuredSystem.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_sup_le_add2 (A B C : M.toSubmoduleModel.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C :=
  (M.rel_triangle _ (C ⊔ B) _).trans (add_le_add (M.rel_sup_le A C B) (M.rel_sup_left_comm B C).le)

theorem rel_finset_sup_le_sum2 {J : Type} (s : Finset J) (A : J → M.toSubmoduleModel.Sub σ) (C : M.toSubmoduleModel.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_sup_le_add2 M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_sigmaMatrices_le_sum (q : Matrix σ ι ℚ) (U X : ι → M.toSubmoduleModel.Sub Unit) {T : M.toSubmoduleModel.Sub σ}
    (h : ∀ i, mapVector (fun m => q m i) (X i) ≤ T) : M.rel (span2 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_finset_sup_le_sum2 M _ _ _).trans <| sum_le_sum fun i _ =>
    (M.rel_anti_right _ (h i)).trans (M.rel_map_le _ _ _)
end rel

section IntervalModel3
variable {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_sup_column_images (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toSubmoduleModel.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) :
    W.read σ ((s.sup fun i => mapVector (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => mapVector (fun m => q m i) (W.read Unit (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.read_lower_eq_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.read_binary_op _ _ _ le_sup_right
      (sup_le ((mapVector_le_pow _ _).trans (pow_mono (hA j))) (pow_mono hBA)) le_sup_right
      (sup_le (Finset.sup_le fun i _ => (mapVector_le_pow _ _).trans (pow_mono (hA i))) (pow_mono hBA)),
      ih]
    congr 1
    exact W.read_map _ (U j) (by rw [pow_unit]; exact hB j) (by rw [pow_unit]; exact hA j)

theorem dim_columnSpan_eq_rel (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toSubmoduleModel.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : FiniteRankModel.size2 (columnSpan v fun i => W.read Unit (U i)) =
      (M.rel (span2 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.rel_read_eq σ _ _ le_sup_right (sup_le (sigma_le_pow _ hA) (pow_mono hBA)) le_rfl
      (pow_mono hBA),
    W.read_lower_eq_bot, span2, read_sup_column_images W hBA _ hB hA univ, FiniteRankModel.size2, columnSpan, sup_univ_eq_iSup]
  rfl
end IntervalModel3

section PreorderRanks
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} {ρ : RankRealization r}
  {ρ' : RankRealization r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_unit_eq2 (ρ : RankRealization r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [RankRealization.low]

theorem corresponding_pow_kernel (k : R) :
    RankRealization.CorrespondingSubmodules ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have h := RankRealization.CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (ν := Empty) (μ := σ)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [eq_of_isEmpty (_ ⊓ _) ⊥, eq_of_isEmpty (_ ⊓ _) ⊥, Sub.map_bot2, Sub.map_bot2, bot_sup_eq,
    bot_sup_eq, low_unit_eq2, low_unit_eq2] at h

theorem corresponding_sigmaMatrices_sup {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, RankRealization.CorrespondingSubmodules ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    RankRealization.CorrespondingSubmodules ρ ρ' (fun _ : Unit => k) σ (span2 q U ⊔ pow σ (ρ.K k))
      (span2 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [span2, span2]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using corresponding_pow_kernel k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right (mapVector _ (U j)),
      sup_sup_distrib_right (mapVector _ (U' j))]
    have hj := (h j).map (Matrix.of fun m (_ : Unit) => q m j)
    rw [low_unit_eq2, low_unit_eq2] at hj
    exact hj.sup ih
end PreorderRanks

end AuxiliaryTheory.PlanarValuation.PathDensity
