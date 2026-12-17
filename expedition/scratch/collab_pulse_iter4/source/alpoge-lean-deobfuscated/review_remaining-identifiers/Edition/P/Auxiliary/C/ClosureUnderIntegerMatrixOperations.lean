/- Reading edition
Shows that any predicate on subspaces closed under top, direct sums, permutations,
injective integer images and coordinate restrictions also holds for preimages,
intersections, bottoms and generated subspaces, via graph-matrix encodings.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxiomsPart2
public import P.Auxiliary.S.SubmoduleSystemMembershipBasics

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
open SubmoduleModel.Sub
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem arithmetic_action_equiv (e : ι ≃ κ) (y : ι → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (equivMatrix ℚ e) y = fun k => y (e.symm k) :=
  arithmeticAction_of_selection_entries _ _ (fun k => by simp [equivMatrix]) (fun k i hi => by
    simp only [equivMatrix, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem arithmetic_action_inr (x : κ → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [arithmeticAction_apply, inclRight]
private theorem arithmetic_action_proj_left (z : ι ⊕ κ → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [arithmeticAction_apply, projLeft]
private theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show perm_matrix e S = SubmoduleModel.Sub.map (equivMatrix ℚ e) S from rfl, SubmoduleModel.Sub.mem_map2]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [arithmetic_action_equiv] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem mem_flat_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← arithmetic_action_inr]; rfl
private theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (sharp_inequalities_and_all_degrees S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact SubmoduleModel.Sub.mem_map2.trans (by simp only [arithmetic_action_proj_left])

private def graphMatrix [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def differenceGraphMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem graphMatrix_mulVec_injective [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (graphMatrix t).mulVec := by
  intro v w h
  funext i
  simpa [graphMatrix, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem differenceGraphMatrix_mulVec_injective [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (differenceGraphMatrix t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [differenceGraphMatrix, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [differenceGraphMatrix, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem int_matrix_cast_one_rat [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem arithmeticAction_graphMatrix [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (graphMatrix t)) x = Sum.elim (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) x) x := by
  funext j; cases j <;> simp [arithmeticAction_apply, graphMatrix, Matrix.one_apply]
private theorem arithmeticAction_differenceGraphMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (differenceGraphMatrix t)) x =
      Sum.elim (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [arithmeticAction_apply, differenceGraphMatrix, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem project_graph_image [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    sharp_inequalities_and_all_degrees (mapIntMatrix (graphMatrix t) S) = mapIntMatrix t S := by
  exact ext2 fun x => by simp [arithmeticAction_graphMatrix, arithmetic_action_proj_left]
private theorem flat_differenceGraph_image [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (mapIntMatrix (differenceGraphMatrix t) (blockSum2 S S')) = S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) S' := by
  refine ext2 fun x => ?_
  simp only [arithmetic_action_inr, SubmoduleModel.Sub.mem_map2, arithmeticAction_differenceGraphMatrix, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2,
    SubmoduleModel.Sub.mem_prod2]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem map_add_matrix_eq_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    mapIntMatrix (Matrix.fromCols 1 1) (blockSum2 S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [arithmeticAction_apply, Fintype.sum_sum_type, Matrix.one_apply]
  refine ext2 fun x => ?_
  simp only [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_sup2, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem exists_unit_smul_int_matrix_cast (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have hBNeZero : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero hBNeZero), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ hBNeZero]

structure GenerationClosure (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (blockSum2 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (perm_matrix e S)
  commutant_bound_of_pow_sub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (mapIntMatrix g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  sharp_inequalities_and_all_degrees : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (sharp_inequalities_and_all_degrees S)

namespace GenerationClosure
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : GenerationClosure Q)
include hQ

theorem of_isEmpty2 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact SubmoduleModel.Sub.eq_of_isEmpty _ _
theorem bot_mem2 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.commutant_bound_of_pow_sub (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.of_isEmpty2 ⊥)
  exact (SubmoduleModel.Sub.map_bot2 _).symm
theorem top_mem_of_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact ext2 fun x => iff_of_true (SubmoduleModel.Sub.mem_top2 x) (mem_reindex_iff.2 (SubmoduleModel.Sub.mem_top2 _))
theorem top_mem2 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.top_mem_of_equiv (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.of_isEmpty2 ⊤
  | succ n ih =>
    refine hQ.top_mem_of_equiv finSumFinEquiv ?_
    simpa [ArithmeticModel.blockSum2] using hQ.sum ih (hQ.top_mem_of_equiv (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem map_int_mem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (ArithmeticModel.mapIntMatrix t S) := by
  classical
  rw [← project_graph_image]
  exact hQ.sharp_inequalities_and_all_degrees (hQ.commutant_bound_of_pow_sub _ (graphMatrix_mulVec_injective t) h)
theorem inf_comap_int_mem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) S') := by
  classical
  rw [← flat_differenceGraph_image]
  exact hQ.flat (hQ.commutant_bound_of_pow_sub _ (differenceGraphMatrix_mulVec_injective t) (hQ.sum h h'))
theorem of_generated {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : SubmoduleModel.Generated 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.bot_mem2 ι
  | inf _ _ a b => simpa [int_matrix_cast_one_rat] using hQ.inf_comap_int_mem 1 a b
  | sup _ _ a b => rw [← map_add_matrix_eq_sup]; exact hQ.map_int_mem _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_int_matrix_cast t
    rw [SubmoduleModel.Sub.map_smul_of_isUnit hc]; exact hQ.map_int_mem t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_int_matrix_cast t
    simpa [SubmoduleModel.Sub.comap_smul_of_isUnit hc] using hQ.inf_comap_int_mem t' (hQ.top_mem2 _) b
end GenerationClosure

end ArithmeticModel
end AuxiliaryTheory
