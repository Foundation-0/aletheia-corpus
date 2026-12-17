/- Reading edition
Studies the embedding of K into the fraction field of L ⊗ K, showing it preserves linear
independence and generates the whole field over L, then assembles curve base change with
derivations.
-/

module
public import P.Arithmetic.P.PlaneModelReductionChain

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace ArithmeticCore.HankelDeterminantsAndCurves

namespace BaseChangeAssembly

open IntermediateField

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem linearIndependent_one_tmul2 {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L fun i => ((1 : L) ⊗ₜ[k] f i : L ⊗[k] K) := by
  have hs : LinearIndepOn k id (Set.range f) := (linearIndepOn_id_range_iff hf.injective).mpr hf
  let b := Module.Basis.extend hs
  have hmem : ∀ i, f i ∈ hs.extend (Set.subset_univ _) := fun i => hs.subset_extend _ ⟨i, rfl⟩
  let g : ι → hs.extend (Set.subset_univ _) := fun i => ⟨f i, hmem i⟩
  have hg : Function.Injective g := fun i j hij => hf.injective (congrArg Subtype.val hij)
  have := (Algebra.TensorProduct.basis L b).linearIndependent.comp g hg
  convert this using 1
  funext i
  simp [g, b, Algebra.TensorProduct.basis_apply]

variable [IsDomain (L ⊗[k] K)]

def includeRightFraction (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)] :
    K →ₐ[k] FractionRing (L ⊗[k] K) :=
  (IsScalarTower.toAlgHom k (L ⊗[k] K) (FractionRing (L ⊗[k] K))).comp Algebra.TensorProduct.includeRight

theorem quotientFractionMap_apply (f : K) :
    includeRightFraction k K L f = algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) (1 ⊗ₜ f) := rfl

theorem mem_adjoin_range (z : L ⊗[k] K) :
    algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) z ∈ adjoin L (Set.range (includeRightFraction k K L)) := by
  induction z with
  | tmul c f =>
    have h : (c ⊗ₜ[k] f : L ⊗[k] K) = (c ⊗ₜ[k] (1 : K)) * ((1 : L) ⊗ₜ[k] f) := by simp
    rw [h, map_mul]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (subset_adjoin _ _ ⟨f, rfl⟩)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem adjoin_range_quotientFractionMap_eq_top : adjoin L (Set.range (includeRightFraction k K L)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (L ⊗[k] K) x
  exact div_mem (mem_adjoin_range a) (mem_adjoin_range b)

theorem linearIndependent_quotientFractionMap {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent L (includeRightFraction k K L ∘ f) := by
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom L (L ⊗[k] K) (FractionRing (L ⊗[k] K))).toLinearMap :=
    IsFractionRing.injective (L ⊗[k] K) (FractionRing (L ⊗[k] K))
  have h := (linearIndependent_one_tmul2 (L := L) hf).map' _ (LinearMap.ker_eq_bot.mpr hinj)
  exact h

end BaseChangeAssembly

open BaseChangeAssembly in
theorem base_change_assembly : BaseChangeAssembly := by
  intro hD hC hT k K L _ _ _ _ _ _ hK
  have : IsDomain (L ⊗[k] K) := hD k K L hK
  refine ⟨FractionRing (L ⊗[k] K), inferInstance, inferInstance, inferInstance, inferInstance, includeRightFraction k K L,
    hC k K L hK, adjoin_range_quotientFractionMap_eq_top, fun _ _ hf => linearIndependent_quotientFractionMap hf, fun D₁ D₂ => ?_⟩
  obtain ⟨D, h₁, h₂⟩ := hT k K L D₁ D₂
  exact ⟨D, h₁, h₂⟩

end ArithmeticCore.HankelDeterminantsAndCurves
