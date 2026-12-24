/- Reading edition
Defines scaled embeddings of a measured system into powers of another, constructs them
from quotient subsystems with injective representations, and proves lift compatibility
with meets and top plus two-sided dimension comparisons.
-/

module

public import P.CoordinateModels.I.IdempotentGradingsAndSetProjections

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {κ : Type} [Fintype κ]

structure ScaledEmbedding (A : M.Sub κ) (c : ℝ) where
  N : FiniteRankModel.{0} K
  rep : N.toSubmoduleModel.W →ₗ[K] (κ → M.toSubmoduleModel.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  hMul16 : ∀ S, size2 (lift S) = c * size2 (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra, A.mapEndMatrix t ≤ A →
    ∃ g : N.toSubmoduleModel.endomorphismAlgebra, ∀ y, rep (g.1 y) = endMatrixAction t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev subspaceSystem : FiniteRankModel.{0} K := M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A ⊥ bot_le (rel_ne_top _ _)

def subspaceRep : (subspaceSystem A).toSubmoduleModel.W →ₗ[K] (κ → M.toSubmoduleModel.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem exists_mk_eq (y : (subspaceSystem A).toSubmoduleModel.W) : ∃ x : A.1, Submodule.Quotient.mk x = y := by
  exact Submodule.Quotient.mk_surjective _ y

theorem subspace_rep_injective : Function.Injective (subspaceRep A) := by
  rintro ⟨x⟩ ⟨_⟩ e
  exact congrArg _ (Subtype.ext e)

def subspaceLift (S : M.Sub Unit) : (subspaceSystem A).Sub Unit :=
  StrictMeasuredSystem.upper_companion bot_le (rel_ne_top _ _) ((S.pow κ).rowProductSubmodule Unit)

theorem lift_subspace_lift_eq (S : M.Sub Unit) : StrictMeasuredSystem.lift (subspaceLift A S) = (S.pow κ ⊓ A).rowProductSubmodule Unit := by
  have e : (S.pow κ).rowProductSubmodule Unit ⊓ A.rowProductSubmodule Unit = (S.pow κ ⊓ A).rowProductSubmodule Unit :=
    Sub.ext fun x => by simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_product_iff, forall_and]
  rw [subspaceLift, StrictMeasuredSystem.lift_project, e, sup_eq_left.2 fun _ hx =>
    Sub.mem_product_iff.2 fun i => bot_le (a := S.pow κ ⊓ A) (Sub.mem_product_iff.1 hx i)]

theorem mem_subspace_lift_iff (S : M.Sub Unit) (y : Unit → (subspaceSystem A).toSubmoduleModel.W) :
    y ∈ (subspaceLift A S).1 ↔ ∀ k, (fun _ : Unit => subspaceRep A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := exists_mk_eq A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have e : (fun p : Unit × κ => x.1 p.2) ∈ (StrictMeasuredSystem.lift (subspaceLift A S)).1 ↔
      (fun _ : Unit => Submodule.Quotient.mk x) ∈ (subspaceLift A S).1 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => x.2, h⟩⟩
  refine e.symm.trans ?_
  rw [lift_subspace_lift_eq, Sub.mem_product_iff]
  simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_step_iff_fixed, x.2, and_true, forall_const]
  rfl

theorem dim_subspace_lift (S : M.Sub Unit) : size2 (subspaceLift A S) = size2 (S.pow κ ⊓ A) := by
  rw [StrictMeasuredSystem.dimension_eq_rel_lift_bot, lift_subspace_lift_eq, MeasuredSystem.rel_replicate, Fintype.card_unit, Nat.cast_one, one_mul]
  rfl

theorem exists_op_of_invariant (t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra) (ht : A.mapEndMatrix t ≤ A) :
    ∃ g : (subspaceSystem A).toSubmoduleModel.endomorphismAlgebra, ∀ y, subspaceRep A (g.1 y) = endMatrixAction t (subspaceRep A y) := by
  obtain ⟨g, hg⟩ := exists_induced_quotient_matrix_map bot_le t ht (by rintro _ ⟨x, rfl : x = 0, rfl⟩; exact map_zero _)
  exact ⟨g, by rintro ⟨x⟩; exact congrArg (subspaceRep A) (hg x)⟩

theorem scaled_embedding_nonempty (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (ScaledEmbedding A c) := by
  refine ⟨{
    N := (subspaceSystem A).rescale c hc
    rep := subspaceRep A
    inj := subspace_rep_injective A
    rep_mem := fun y => ?_
    lift := subspaceLift A
    mem_lift := mem_subspace_lift_iff A
    hMul16 := fun S => (FiniteRankModel.dimension_rescale _ c hc _).trans (by rw [dim_subspace_lift])
    op := exists_op_of_invariant A }⟩
  obtain ⟨x, rfl⟩ := exists_mk_eq A y
  exact x.2
end Construction

namespace ScaledEmbedding
variable {A : M.Sub κ} {c : ℝ} (Z : ScaledEmbedding A c)

theorem lift_inf3 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' := by
  exact Sub.ext fun y => by simp only [Sub.val_inf, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top3 : Z.lift ⊤ = ⊤ := by
  exact Sub.ext fun y => by simp [Z.mem_lift]

theorem endo_ext_of_rep {g g' : Z.N.toSubmoduleModel.endomorphismAlgebra} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' := by
  exact Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem dim_lift_le_measure_add (hc : 0 ≤ c) (S : M.Sub Unit) : size2 (Z.lift S) ≤ c * (Fintype.card κ * size2 S) := by
  rw [Z.hMul16, ← dim_pow]
  exact mul_le_mul_of_nonneg_left (dim_strictMono.monotone inf_le_left) hc

theorem measure_le_dim_lift (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * size2 S) ≤ size2 (Z.lift S) := by
  rw [Z.hMul16, ← dim_pow]
  refine mul_le_mul_of_nonneg_left ((dim_strictMono.monotone fun y hy =>
    (Sub.mem_map_reindex (A := S.pow κ ⊓ A)).2
    ⟨Function.extend f y 0, ⟨Sub.mem_step_iff_fixed.2 fun k => ?_, hA _ fun k => Function.extend_apply' _ _ _⟩,
      funext (hf.extend_apply y 0)⟩).trans (dim_map_le (selectionMatrix K f) _)) hc
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply]
    exact Sub.mem_step_iff_fixed.1 hy i
  · rw [Function.extend_apply' _ _ _ hk]
    exact S.1.zero_mem
end ScaledEmbedding

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
