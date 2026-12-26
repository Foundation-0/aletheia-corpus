/- Reading edition
Defines closed systems of submodules stable under lattice operations and matrix maps, and
independence meaning dimensions multiply on product subspaces, then proves independent
filtrations have additive squared distances for their sums.
-/

module
public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
public import P.Auxiliary.L.LatticeExpressionNormalForms
import P.Auxiliary.I.IndependentFiltrationsAndConvolution
import P.Auxiliary.D.DimensionPreservingHomTransfer
import P.Auxiliary.A.AsymptoticRelationalDefect
import P.Analytic.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure SubmoduleModel.Closed2 {M : SubmoduleModel.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap2 t ∈ 𝒲 ι
theorem SubmoduleModel.closed_generated {M : SubmoduleModel.{u} R} (𝒰 : Set (M.Sub Unit)) :
    SubmoduleModel.Closed2 fun ι _ => {S | SubmoduleModel.Generated 𝒰 ι S} :=
  ⟨fun ι _ => SubmoduleModel.Generated.bot ι, fun _ a _ b => SubmoduleModel.Generated.inf a b, fun _ a _ b => SubmoduleModel.Generated.sup a b,
    fun t _ a => SubmoduleModel.Generated.map t a, fun t _ b => SubmoduleModel.Generated.comap t b⟩
theorem FiniteRankModel.closed_generatedFamily {M : FiniteRankModel.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleModel.Closed2 fun ι _ => M.approxClosure 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.approxClosure 𝒰 ι ↔ ∃ B, (M.closureInclusion 𝒰).app ι B = A :=
    (M.mem_range_closureInclusion_iff 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.closureInclusion 𝒰).app_bot⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.closureInclusion 𝒰).app_inf A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.closureInclusion 𝒰).app_sup A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.closureInclusion 𝒰).mapComm t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.closureInclusion 𝒰).comapComm t B⟩

namespace SubmoduleModel.Closed2
variable {M : SubmoduleModel.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleModel.Closed2 𝒲)
include c
private theorem top_mem_of_closed (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem stack_mem_of_forall_mem2 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    SubmoduleModel.Sub.stack A ∈ 𝒲 (ι × J) := by
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (top_mem_of_closed c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def unitSublattice : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end SubmoduleModel.Closed2

namespace SubmoduleModel.Sub
variable {M : SubmoduleModel.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem swap_indicator_eq_selectionMatrix {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = selectionMatrix R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [selectionMatrix]
    · simp [selectionMatrix, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem fst_indicator_eq_selectionMatrix :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = selectionMatrix R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [selectionMatrix]
    · simp [selectionMatrix, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem mem_tensor {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.vectorTimesRow T = stack (fun _ : κ => S) ⊓ (stack fun _ : ι => T).comap2 (selectionMatrix R Prod.swap) := by
    rw [vectorTimesRow, swap_indicator_eq_selectionMatrix]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr mem_pi2 (mem_comap_reindex.trans mem_pi2)))
private theorem pi_inf_const (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (stack fun i => V i ⊓ U) = stack V ⊓ U.pow (Unit × κ) := by
  rw [pi_inf V fun _ => U]
  congr 1
  refine Sub.ext fun x => (mem_pi2.trans ?_).trans mem_step_iff_fixed.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem tensor_swap_eq_comap (S : M.Sub ι) (T : M.Sub κ) :
    T.vectorTimesRow S = (S.vectorTimesRow T).comap2 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [swap_indicator_eq_selectionMatrix]
  exact Sub.ext fun x =>
    mem_tensor.trans (and_comm.trans ((mem_comap_reindex (f := Prod.swap)).trans mem_tensor).symm)
open Classical in
theorem tensor_unit_eq_comap (S : M.Sub ι) (U : M.Sub Unit) :
    S.vectorTimesRow U = (S ⊓ U.pow ι).comap2 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [fst_indicator_eq_selectionMatrix]
  refine Sub.ext fun x => mem_tensor.trans (Iff.trans ?_
    (mem_comap_reindex.trans (Submodule.mem_inf.trans (and_congr Iff.rfl mem_step_iff_fixed))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end SubmoduleModel.Sub

namespace FiniteRankModel
variable {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem dim_comap_selectionMatrix_equiv (e : κ ≃ ι) (X : M.Sub κ) :
    size2 (M := M) (X.comap2 (selectionMatrix R e)) = size2 X := by
  classical
  have a : selectionMatrix R e.symm * selectionMatrix R e = 1 := by rw [selection_mul_selection, e.self_comp_symm, selection_id]
  have b : selectionMatrix R e * selectionMatrix R e.symm = 1 := by rw [selection_mul_selection, e.symm_comp_self, selection_id]
  rw [← SubmoduleModel.Sub.map_eq_comap_of_inverse a b]
  refine le_antisymm (dim_map_le _ X) ?_
  calc size2 X = size2 ((X.map (selectionMatrix R e.symm)).map (selectionMatrix R e)) := by rw [SubmoduleModel.Sub.map_map2, b, SubmoduleModel.Sub.map_one2]
    _ ≤ _ := dim_map_le _ _
private theorem val_tensor_comm (S : M.Sub ι) (T : M.Sub κ) :
    size2 (M := M) (T.vectorTimesRow S) = size2 (M := M) (S.vectorTimesRow T) := by
  rw [SubmoduleModel.Sub.tensor_swap_eq_comap, SubmoduleModel.Sub.swap_indicator_eq_selectionMatrix]
  exact dim_comap_selectionMatrix_equiv (Equiv.prodComm ι κ) _
private theorem val_tensor_unit (S : M.Sub ι) (U : M.Sub Unit) :
    size2 (M := M) (S.vectorTimesRow U) = size2 (M := M) (S ⊓ U.pow ι) := by
  rw [SubmoduleModel.Sub.tensor_unit_eq_comap, SubmoduleModel.Sub.fst_indicator_eq_selectionMatrix]
  exact dim_comap_selectionMatrix_equiv (Equiv.prodPUnit ι).symm _
end FiniteRankModel

def FiniteRankModel.Indep (M : FiniteRankModel.{u} R) (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ otherFamily κ,
    FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T

namespace FiniteRankModel.Indep
variable {M : FiniteRankModel.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 otherFamily) : M.Indep otherFamily 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← val_tensor_comm, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily)
include h c c'
theorem val_inf_pow_eq_mul {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    FiniteRankModel.size2 (M := M) (S ⊓ U.pow ι) = FiniteRankModel.size2 S * FiniteRankModel.size2 U := by
  rw [← val_tensor_unit]
  exact h S hS U hU
private theorem inf_pow_map {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ otherFamily Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (SubmoduleModel.Sub.map_mono2 t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    have hx' := SubmoduleModel.Sub.mem_step_iff_fixed.1 (Submodule.mem_inf.1 hx).2
    refine SubmoduleModel.Sub.mem_step_iff_fixed.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [arithmeticAction_apply, Finset.sum_apply]
  refine eq_of_le_of_dim_le le (le_of_eq ?_)
  have e1 := dim_eq_map_add_ker t (A ⊓ U.pow μ)
  have e2 := dim_eq_map_add_ker t A
  rw [inf_right_comm, val_inf_pow_eq_mul h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    val_inf_pow_eq_mul h c c' hA hU] at e1
  rw [val_inf_pow_eq_mul h c c' (c.map t A hA) hU]
  linear_combination e1 - FiniteRankModel.size2 U * e2
private theorem indep_unitSublattice : IndependentPair (SubmoduleModel.Closed2.unitSublattice c) (SubmoduleModel.Closed2.unitSublattice c') := by
  refine ⟨c.bot Unit, SubmoduleModel.Closed2.top_mem_of_closed c Unit, c'.bot Unit, SubmoduleModel.Closed2.top_mem_of_closed c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    SubmoduleModel.Sub.ext fun x => SubmoduleModel.Sub.mem_step_iff_fixed.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, FiniteRankModel.val_eq_dim] using val_inf_pow_eq_mul h c c' hU hV
theorem matrixImage_inf_const (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ otherFamily Unit) : SubmoduleModel.Sub.columnImageSpan v (fun i => V i ⊓ U) = SubmoduleModel.Sub.columnImageSpan v V ⊓ U.pow ι := by
  rw [SubmoduleModel.Sub.combine_eq_stack_map, SubmoduleModel.Sub.combine_eq_stack_map, SubmoduleModel.Sub.pi_inf_const]
  exact inf_pow_map h c c' (SubmoduleModel.Closed2.stack_mem_of_forall_mem2 c hV) hU _
variable {y y' z z' : M.F} (hm : M.mass2 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ otherFamily Unit)
include hm hy hz
theorem distribution_sum_eq_convolution (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit) :
    Filtration2.jointMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((Filtration2.jointMeasure y y').prod (Filtration2.jointMeasure z z')).map fun p => p.1 + p.2 :=
  (indep_unitSublattice h c c').distribution_sum_eq_convolution hy hz hy' hz'
theorem dist_sum_sq_eq_add (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit)
    (h0 : y.mean2 = y'.mean2) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (indep_unitSublattice h c c').dist_sum_sq_eq_add hy hz hy' hz' hm h0
end FiniteRankModel.Indep

theorem DisjointDimensionProduct.linear_independent_of_cover {N : Type} [SizedIndex N] [DecidableEq N] {K : Type} [Field K]
    {M : FiniteRankModel.{u} K} {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : DisjointDimensionProduct Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | SubmoduleModel.Generated (supportedSteps Q F I) ι S})
      fun ι _ => {S | SubmoduleModel.Generated (supportedSteps Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end AuxiliaryTheory
