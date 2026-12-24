/- Reading edition
Develops lattice and dimension properties of submodules spanned by matrix-weighted
coordinate pieces, including universal bounds, column concatenation, subadditivity of
relative distance, telescoping, and additivity of dimension for diagonal spans.
-/

module

public import P.Analytic.S.SingleModuleReexportA
public import P.Analytic.S.SingleModuleReexportJ
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegerMatrix2
universe u
open SubmoduleModel SubmoduleModel.Sub

section PP
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem mapVector_le_columnSpan (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).mapVector (fun j => v j i) ≤ columnImageSpan v U := by
  exact Finset.le_sup (f := fun i => (U i).mapVector fun j => v j i) (Finset.mem_univ i)
theorem le_of_component_bounds {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).mapVector (fun j => v j i) ≤ B) : columnImageSpan v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem shift_span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    columnImageSpan v U ≤ columnImageSpan v V := by
  exact le_of_component_bounds fun i => (vectorImage_mono _ (h i)).trans (mapVector_le_columnSpan v V i)
theorem columnSpan_fromCols (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    columnImageSpan (Matrix.fromCols v v') U = columnImageSpan v (fun i => U (.inl i)) ⊔ columnImageSpan v' fun i => U (.inr i) := by
  refine le_antisymm (le_of_component_bounds ?_)
    (sup_le (le_of_component_bounds fun i => mapVector_le_columnSpan (Matrix.fromCols v v') U (.inl i))
      (le_of_component_bounds fun i => mapVector_le_columnSpan (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (mapVector_le_columnSpan v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (mapVector_le_columnSpan v' (fun i => U (.inr i)) i)
theorem mapVector_le_pow (v : ρ → R) (U : M.Sub Unit) : U.mapVector v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
  exact SubmoduleModel.Sub.mem_step_iff_fixed.2 fun i => U.1.smul_mem (v i) hw
theorem mem_columnSpan_one [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (columnImageSpan (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [SubmoduleModel.Sub.combine_eq_stack_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert SubmoduleModel.Sub.mem_pi2.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, SubmoduleModel.Sub.mem_pi2.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem columnSpan_one_inf_pow [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    columnImageSpan (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = columnImageSpan 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, mem_columnSpan_one, SubmoduleModel.Sub.mem_step_iff_fixed]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem rightInvertible_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStandardBasisColumns v) : IsRightInvertible v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_sup_le_add2 (A A' B : M.toSubmoduleModel.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.rel_triangle _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.rel_sup_le A B A') (by simpa [sup_comm] using M.rel_sup_le A' B B)
theorem rel_columnSpan_le_sum (v : Matrix ρ κ R) (U : κ → M.toSubmoduleModel.Sub Unit) (B : M.toSubmoduleModel.Sub ρ) :
    M.rel (columnImageSpan v U) B ≤ ∑ i, M.rel ((U i).mapVector fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).mapVector fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).mapVector fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.rel_eq_zero_of_le (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (rel_sup_le_add2 M _ _ B).trans (add_le_add le_rfl ih)
theorem sum_rel_succ_eq_rel {A : ℕ → M.toSubmoduleModel.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_eq_zero_of_le le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ρ : Type} [Fintype ρ]

theorem sigmaTensor_eq_columnSpan_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    LocalModels.productSub U = columnImageSpan (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => mem_columnSpan_one.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := SubmoduleModel.Sub.mem_comap2.1 ((iInf_le _ j : LocalModels.productSub U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine SubmoduleModel.Sub.mem_comap2.2 ?_
    convert (mem_columnSpan_one.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem dim_sup_sub_antitone {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FiniteRankModel.size2 (B ⊔ C) - FiniteRankModel.size2 B ≤ FiniteRankModel.size2 (A ⊔ C) - FiniteRankModel.size2 A := by
  have h1 := FiniteRankModel.dim_sup_add_dim_inf B C
  have h2 := FiniteRankModel.dim_sup_add_dim_inf A C
  have h3 := FiniteRankModel.dim_strictMono.monotone (inf_le_inf_right C h)
  linarith
theorem dim_sup_mapVector_sub_le (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.mapVector v ≤ B) :
    FiniteRankModel.size2 (B ⊔ U'.mapVector v) - FiniteRankModel.size2 B ≤ FiniteRankModel.size2 U' - FiniteRankModel.size2 U := by
  have h1 := dim_sup_sub_antitone hB (U'.mapVector v)
  rw [sup_eq_right.2 (vectorImage_mono v h)] at h1
  have h2 : FiniteRankModel.size2 U = FiniteRankModel.size2 (U.mapVector v) +
      FiniteRankModel.size2 (U ⊓ SubmoduleModel.Sub.comap2 (Matrix.of fun i (_ : Unit) => v i) ⊥) := FiniteRankModel.dim_eq_map_add_ker _ U
  have h3 : FiniteRankModel.size2 U' = FiniteRankModel.size2 (U'.mapVector v) +
      FiniteRankModel.size2 (U' ⊓ SubmoduleModel.Sub.comap2 (Matrix.of fun i (_ : Unit) => v i) ⊥) := FiniteRankModel.dim_eq_map_add_ker _ U'
  have h4 := FiniteRankModel.dim_strictMono.monotone
    (inf_le_inf_right (SubmoduleModel.Sub.comap2 (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem dim_columnSpan_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FiniteRankModel.size2 (M := M) (columnImageSpan (1 : Matrix ρ ρ K) U) = ∑ j, FiniteRankModel.size2 (U j) := by
  have e : columnImageSpan (1 : Matrix ρ ρ K) U =
      (SubmoduleModel.Sub.stack U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    SubmoduleModel.Sub.combine_eq_stack_map 1 U
  have hp : (columnImageSpan (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = SubmoduleModel.Sub.stack U := by
    rw [e]
    refine (SubmoduleModel.Sub.map_map2 _ _ _).trans ?_
    convert SubmoduleModel.Sub.map_one2 (SubmoduleModel.Sub.stack U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← FiniteRankModel.dim_prod U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact FiniteRankModel.dim_map_le _ _
  · rw [← hp]
    exact FiniteRankModel.dim_map_le _ _
end FiniteRankModel

end IntegerMatrix2
end AuxiliaryTheory
