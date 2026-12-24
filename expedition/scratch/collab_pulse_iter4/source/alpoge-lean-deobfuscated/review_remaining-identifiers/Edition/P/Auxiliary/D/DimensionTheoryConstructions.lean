/- Reading edition
Builds scaled, subquotient and product dimension theories from relation axioms, then turns
a descending flag into a graded theory with a rank-preserving graded map, and defines
dimension-preserving maps and interval theories.
-/

module

public import P.Auxiliary.G.GroupActionsOnFiltrationSpaces
import P.Auxiliary.S.ScaledQuotientProductMeasures
import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
theorem rel_axioms_scale (M : FiniteRankModel.{u} R) (c : ℝ≥0) : IsMeasuredSystem M.toSubmoduleModel fun A B => c * M.rel A B :=
  SubobjectBounds.rel_axioms_scale M.toMeasuredSystem c
theorem isStrictCompleteFinite_smul (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 M.toSubmoduleModel (fun A B => c * M.rel A B) (rel_axioms_scale M c)) :=
  SubobjectBounds.isStrictCompleteFinite_smul M c hc _
def rescale (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : FiniteRankModel.{u} R :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 M.toSubmoduleModel (fun A B => c * M.rel A B) (rel_axioms_scale M c))
    (isStrictCompleteFinite_smul M c hc)
theorem dimension_rescale (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    size2 (M := M.rescale c hc) S = c * size2 S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end FiniteRankModel

namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] (M : StrictMeasuredSystem.{u} R) {κ : Type} [Fintype κ] (A B : M.toSubmoduleModel.Sub κ)
  (hBA : B ≤ A)
theorem rel_axioms_subquotient : IsMeasuredSystem (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩ :=
  SubobjectBounds.rel_axioms_subquotient M.toMeasuredSystem A B hBA
theorem is_strict_complete_finite_subquotient (h : M.rel A B ≠ ∞) : IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) (fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩)
    (rel_axioms_subquotient M A B hBA)) :=
  SubobjectBounds.is_strict_complete_finite_subquotient M A B hBA h _
def exists_lattice_matrix_factorization (h : M.rel A B ≠ ∞) : FiniteRankModel.{u} R := FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) (fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩)
    (rel_axioms_subquotient M A B hBA))
  (is_strict_complete_finite_subquotient M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : M.toSubmoduleModel.Sub (ι × κ) := SubmoduleModel.quotientEmbed (hBA := hBA) S
def upper_companion (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toSubmoduleModel.Sub (ι × κ)) : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι :=
  SubmoduleModel.quotientOf hBA X
theorem rel_eq_rel_lift (S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) :
    (M.exists_lattice_matrix_factorization A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_le_lift_iff {S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := SubmoduleModel.quotientEmbed_le_iff
theorem lift_injective2 : Function.Injective (lift : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_le_lift_iff.1 e.le) (lift_le_lift_iff.1 e.ge)
theorem lift_inf3 (S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  SubmoduleModel.quotientEmbed_inf S T
theorem lift_sup2 (S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  SubmoduleModel.quotientEmbed_sup S T
theorem lift_top3 : lift (⊤ : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) = A.rowProductSubmodule ι := SubmoduleModel.quotientEmbed_top
theorem lift_bot2 : lift (⊥ : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) = B.rowProductSubmodule ι := SubmoduleModel.quotientEmbed_bot
open Classical in
theorem lift_map2 (t : Matrix ι' ι R) (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) :
    lift (S.map t : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.rowProductSubmodule ι' := SubmoduleModel.quotientEmbed_map t S
open Classical in
theorem lift_comap (t : Matrix ι' ι R) (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι') :
    lift (S.comap2 t : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) =
    (lift S).comap2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.rowProductSubmodule ι :=
  SubmoduleModel.quotientEmbed_comap t S
theorem lift_project (X : M.toSubmoduleModel.Sub (ι × κ)) : lift (upper_companion hBA h X) = X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι :=
  SubmoduleModel.quotientEmbed_quotientOf X
theorem project_mono {X Y : M.toSubmoduleModel.Sub (ι × κ)} (l : X ≤ Y) : upper_companion hBA h X ≤ upper_companion hBA h Y :=
  SubmoduleModel.quotientOf_mono l
theorem dimension_eq_rel_lift_bot (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : FiniteRankModel.size2 S = (M.rel (lift S) (B.rowProductSubmodule ι)).toReal :=
  congrArg (fun X => (M.rel (lift S) X).toReal) lift_bot2
end StrictMeasuredSystem

namespace FiniteRankModel
variable {R : Type} [CommRing R] (M : FiniteRankModel.{u} R)
structure DescendingFlag where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
private theorem DescendingFlag.succ_le_castSucc (C : M.DescendingFlag) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
theorem DescendingFlag.product_succ_le_product_castSucc (C : M.DescendingFlag) : (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ) ≤
    SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc := SubmoduleModel.Sub.pi_mono2 C.succ_le_castSucc
def DescendingFlag.inducedMap (C : M.DescendingFlag) : FiniteRankModel.{u} R :=
  M.toStrictMeasuredSystem.exists_lattice_matrix_factorization (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc) (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ)
    C.product_succ_le_product_castSucc (rel_ne_top _ _)
private def DescendingFlag.gradedRepresentative (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  SubobjectBounds.matrixBlock fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem DescendingFlag.lower_stack_le_gradedRepresentative (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ).rowProductSubmodule ι ≤ C.gradedRepresentative S := by
  rw [← SubobjectBounds.matrixBlock_pow_eq_replicate_stack]
  exact SubobjectBounds.matrix_block_mono fun j => le_sup_right
private theorem DescendingFlag.gradedRepresentative_le_upper_stack (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    C.gradedRepresentative S ≤ (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc).rowProductSubmodule ι := by
  rw [← SubobjectBounds.matrixBlock_pow_eq_replicate_stack]
  exact SubobjectBounds.matrix_block_mono fun j => sup_le inf_le_right (SubmoduleModel.Sub.pow_mono (C.succ_le_castSucc j))
private theorem DescendingFlag.lift_project_graded_representative (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (StrictMeasuredSystem.upper_companion C.product_succ_le_product_castSucc (rel_ne_top _ _) (C.gradedRepresentative S)) = C.gradedRepresentative S :=
  SubobjectBounds.quotient_embed_of_interval (C.lower_stack_le_gradedRepresentative S) (C.gradedRepresentative_le_upper_stack S)
private theorem DescendingFlag.rel_graded_representative_eq_dim (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.gradedRepresentative S) ((SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ).rowProductSubmodule ι)).toReal = size2 S := by
  rw [DescendingFlag.gradedRepresentative, ← SubobjectBounds.matrixBlock_pow_eq_replicate_stack, SubobjectBounds.rel_matrixBlock,
    ENNReal.toReal_sum fun j _ => rel_ne_top _ _]
  rw [Finset.sum_congr rfl fun j _ =>
    SubobjectBounds.rel_gradedPiece_eq_sub_dim S (SubmoduleModel.Sub.pow_mono (C.succ_le_castSucc j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k => size2 (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k => size2 (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, dim_bot] at *
  linarith
theorem DescendingFlag.exists_graded_map (C : M.DescendingFlag) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.inducedMap.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ SubmoduleModel.quotientLift _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ SubmoduleModel.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleModel.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => StrictMeasuredSystem.upper_companion (M := M.toStrictMeasuredSystem) C.product_succ_le_product_castSucc (rel_ne_top _ _) (C.gradedRepresentative S), fun S T l =>
    StrictMeasuredSystem.project_mono (SubobjectBounds.matrix_block_mono fun j => sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S => ?_, ?_, fun S x => ?_⟩
  · erw [val_eq_dim, val_eq_dim, StrictMeasuredSystem.dimension_eq_rel_lift_bot, C.lift_project_graded_representative, C.rel_graded_representative_eq_dim]
  · apply StrictMeasuredSystem.lift_injective2
    erw [C.lift_project_graded_representative, StrictMeasuredSystem.lift_top3, DescendingFlag.gradedRepresentative, ← SubobjectBounds.matrixBlock_pow_eq_replicate_stack]
    simp [SubmoduleModel.Sub.pow_mono, C.succ_le_castSucc]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.lift_project_graded_representative S))).trans SubobjectBounds.mem_matrix_block_iff
def DescendingFlag.gradedMap (C : M.DescendingFlag) (ι : Type) [Fintype ι] : M.Sub ι →o C.inducedMap.Sub ι :=
  (C.exists_graded_map ι).choose
def DescendingFlag.gradedFiltration (C : M.DescendingFlag) (x : M.F) : C.inducedMap.F :=
  Filtration2.map2 (C.gradedMap Unit) (C.exists_graded_map Unit).choose_spec.1
    (C.exists_graded_map Unit).choose_spec.2.1 x
theorem DescendingFlag.mem_lift_graded_map_iff (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (StrictMeasuredSystem.lift (C.gradedMap ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ SubmoduleModel.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleModel.Sub.pow ι (C.c j.succ)).1 :=
  (C.exists_graded_map ι).choose_spec.2.2 S x
private theorem DescendingFlag.lift_graded_map (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (C.gradedMap ι S) = C.gradedRepresentative S :=
  SubmoduleModel.Sub.ext fun x => (C.mem_lift_graded_map_iff S x).trans SubobjectBounds.mem_matrix_block_iff.symm
theorem DescendingFlag.map_graded_map_le (C : M.DescendingFlag) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (A : M.Sub ι) :
    (C.gradedMap ι A).map t ≤ C.gradedMap κ (A.map t) := by
  refine StrictMeasuredSystem.lift_le_lift_iff.1 ?_
  erw [StrictMeasuredSystem.lift_map2, C.lift_graded_map, C.lift_graded_map]
  exact sup_le ((SubobjectBounds.map_matrixBlock_le t _).trans (SubobjectBounds.matrix_block_mono fun j =>
    SubobjectBounds.map_gradedPiece_le t A _ _)) (C.lower_stack_le_gradedRepresentative _)
theorem DescendingFlag.graded_map_comap_le (C : M.DescendingFlag) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (B : M.Sub κ) :
    C.gradedMap ι (B.comap2 t) ≤ (C.gradedMap κ B).comap2 t := by
  refine StrictMeasuredSystem.lift_le_lift_iff.1 ?_
  erw [StrictMeasuredSystem.lift_comap, C.lift_graded_map, C.lift_graded_map]
  refine le_inf ((SubmoduleModel.Sub.gc_map_comap2 _).le_u ((SubobjectBounds.map_matrixBlock_le t _).trans
    (SubobjectBounds.matrix_block_mono fun j => (SubobjectBounds.map_gradedPiece_le t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((SubmoduleModel.Sub.gc_map_comap2 t).l_u_le B)) _))))
    (C.gradedRepresentative_le_upper_stack _)
theorem DescendingFlag.graded_map_direct_sum (C : M.DescendingFlag) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) :
    C.gradedMap (ι ⊕ κ) (A.blockSum B) = (C.gradedMap ι A).blockSum (C.gradedMap κ B) := by
  refine StrictMeasuredSystem.lift_injective2 (SubmoduleModel.Sub.ext fun x => (C.mem_lift_graded_map_iff _ x).trans ?_)
  erw [SubobjectBounds.mem_quotientEmbed_blockSum, C.mem_lift_graded_map_iff, C.mem_lift_graded_map_iff]
  simp only [SubobjectBounds.gradedPiece_sum, SubmoduleModel.Sub.mem_prod2, forall_and]
end FiniteRankModel

namespace FiniteRankModel
variable {R : Type} [CommRing R]
open MetricCone
structure DimensionPreservingMap (M N : FiniteRankModel.{u} R) where
  inducedMap : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  rank_split_eq : ∀ ι [Fintype ι] (A : M.Sub ι), size2 (inducedMap ι A) = size2 A
  graph_subgroup_top_eq : ∀ ι [Fintype ι], inducedMap ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (inducedMap ι A).map t ≤ inducedMap κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    inducedMap ι (B.comap2 t) ≤ (inducedMap κ B).comap2 t
  split_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    inducedMap (ι ⊕ κ) (A.blockSum B) = (inducedMap ι A).blockSum (inducedMap κ B)
def DimensionPreservingMap.toFiltration3 {M N : FiniteRankModel.{u} R} (d : DimensionPreservingMap M N) (x : M.F) : N.F :=
  Filtration2.map2 (d.inducedMap Unit) (d.rank_split_eq Unit) (d.graph_subgroup_top_eq Unit) x
structure AsymptoticCompatibility {M N : FiniteRankModel.{u} R} (d : DimensionPreservingMap M N) (V : M.F) (V' : N.F) : Prop where
  of_equiv2 : Filtration2.IsOpposite (d.toFiltration3 V) V'
  eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps (d.toFiltration3 V) V' (d.toFiltration3 x)
  inner_eq_integral_mul : ∀ x, pairing2 (d.toFiltration3 x) (d.toFiltration3 V) = pairing2 x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.toFiltration3 x) (d.toFiltration3 y)))
def DescendingFlag.pushforward2 {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) : DimensionPreservingMap M C.inducedMap where
  inducedMap ι _ := C.gradedMap ι
  rank_split_eq ι _ := fun A =>
    (val_eq_dim _).symm.trans (((C.exists_graded_map ι).choose_spec.1 A).trans (val_eq_dim A))
  graph_subgroup_top_eq ι _ := (C.exists_graded_map ι).choose_spec.2.1
  map_le := C.map_graded_map_le
  le_comap := C.graded_map_comap_le
  split_sum := C.graded_map_direct_sum
theorem DescendingFlag.induced_eq_graded_filtration {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) (x : M.F) :
    C.pushforward2.toFiltration3 x = C.gradedFiltration x := rfl
def DimensionPreservingMap.comp {M N P : FiniteRankModel.{u} R} (e : DimensionPreservingMap N P) (d : DimensionPreservingMap M N) : DimensionPreservingMap M P where
  inducedMap ι _ := (e.inducedMap ι).comp (d.inducedMap ι)
  rank_split_eq ι _ A := (e.rank_split_eq ι _).trans (d.rank_split_eq ι A)
  graph_subgroup_top_eq ι _ := (congrArg (e.inducedMap ι) (d.graph_subgroup_top_eq ι)).trans (e.graph_subgroup_top_eq ι)
  map_le t A := (e.map_le t _).trans ((e.inducedMap _).monotone (d.map_le t A))
  le_comap t B := ((e.inducedMap _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  split_sum A B := (congrArg (e.inducedMap _) (d.split_sum A B)).trans (e.split_sum _ _)
theorem DimensionPreservingMap.induced_comp {M N P : FiniteRankModel.{u} R} (e : DimensionPreservingMap N P) (d : DimensionPreservingMap M N) (x : M.F) :
    (e.comp d).toFiltration3 x = e.toFiltration3 (d.toFiltration3 x) := rfl
def DimensionPreservingMap.IsEquivariant {M N : FiniteRankModel.{u} R} (d : DimensionPreservingMap M N) {G : Type} [Group G] (a : GroupAction2 G M)
    (b : GroupAction2 G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.inducedMap ι ((a.hom g).app ι A) = (b.hom g).app ι (d.inducedMap ι A)

def interval (M : FiniteRankModel.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : FiniteRankModel.{u} R :=
  M.toStrictMeasuredSystem.exists_lattice_matrix_factorization a b h (rel_ne_top _ _)
theorem isMeasuredSystem_pi {J : Type} [Fintype J] (M : J → FiniteRankModel.{u} R) :
    IsMeasuredSystem (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    fun A B => ∑ j, (M j).rel (SubmoduleModel.piComponent A j) (SubmoduleModel.piComponent B j) := SubobjectBounds.isMeasuredSystem_pi M
theorem isStrictCompleteFinite_pi {J : Type} [Fintype J] (M : J → FiniteRankModel.{u} R) :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (SubmoduleModel.piComponent A j) (SubmoduleModel.piComponent B j)) (isMeasuredSystem_pi M)) :=
  SubobjectBounds.isStrictCompleteFinite_pi M _
def stack {J : Type} [Fintype J] (M : J → FiniteRankModel.{u} R) : FiniteRankModel.{u} R :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (SubmoduleModel.piComponent A j) (SubmoduleModel.piComponent B j)) (isMeasuredSystem_pi M)) (isStrictCompleteFinite_pi M)
def intervalMap {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.interval b a h).Sub ι where
  toFun S := StrictMeasuredSystem.upper_companion h (rel_ne_top _ _) (S.comap2 (selectionMatrix R fun i => (i, ())))
  monotone' _ _ l := StrictMeasuredSystem.project_mono ((SubmoduleModel.Sub.gc_map_comap2 _).monotone_u l)
private theorem lift_interval_map {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) : StrictMeasuredSystem.lift (intervalMap h ι S) = SubobjectBounds.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  SubobjectBounds.quotientEmbed_quotientOf_up h S
theorem dimension_interval_map {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) :
    size2 (intervalMap h ι S) = size2 (S ⊓ a.pow ι) - size2 (S ⊓ b.pow ι) := by
  erw [StrictMeasuredSystem.dimension_eq_rel_lift_bot, lift_interval_map, ← SubobjectBounds.up_pow_eq_replicate, SubobjectBounds.rel_up,
    SubobjectBounds.rel_gradedPiece_eq_sub_dim S (SubmoduleModel.Sub.pow_mono h)]
theorem interval_map_val_sub_le {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (intervalMap h Unit S) - val (intervalMap h Unit T) ≤ 1 * (val S - val T) := by
  simp only [val_eq_dim, dimension_interval_map, one_mul]
  have h1 := dim_sup_add_dim_inf T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [dim_strictMono.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    dim_strictMono.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem interval_map_top {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    intervalMap h ι ⊤ = ⊤ :=
  StrictMeasuredSystem.lift_injective2 (by
    erw [lift_interval_map, StrictMeasuredSystem.lift_top3, top_inf_eq, sup_eq_left.2 (SubmoduleModel.Sub.pow_mono h),
      SubobjectBounds.up_pow_eq_replicate])
theorem interval_map_bot {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    intervalMap h ι ⊥ = ⊥ :=
  StrictMeasuredSystem.lift_injective2 (by
    erw [lift_interval_map, StrictMeasuredSystem.lift_bot2, bot_inf_eq, bot_sup_eq, SubobjectBounds.up_pow_eq_replicate])
def intervalFiltration {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.interval b a h).F :=
  Filtration2.mapBounded (intervalMap h Unit) 1 (interval_map_val_sub_le h) (interval_map_top h Unit) (interval_map_bot h Unit) x
end FiniteRankModel

end AuxiliaryTheory
