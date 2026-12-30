module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Statements.Places

public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open NumberField Module Finset

namespace ArchBaseChange

theorem sum_mult_mul_eq_sum_embeddings (K : Type) [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w = ∑ ψ : K →+* ℂ, g (InfinitePlace.mk ψ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun ψ : K →+* ℂ => InfinitePlace.mk ψ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], Finset.sum_const,
    nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

theorem card_filter_comp_eq (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (σ : F →+* ℂ) [DecidablePred fun ψ : L →+* ℂ => ψ.comp (algebraMap F L) = σ] :
    #{ψ : L →+* ℂ | ψ.comp (algebraMap F L) = σ} = finrank F L := by
  let : Algebra F ℂ := σ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun f => (f : L →+* ℂ)) (fun f _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  · have hψ' : ψ.comp (algebraMap F L) = σ := by simpa using hψ
    exact ⟨⟨ψ, fun x => by simp [RingHom.algebraMap_toAlgebra, ← hψ']⟩, by simp, rfl⟩

end ArchBaseChange

open ArchBaseChange in
theorem archBaseChange : ArchBaseChange := by
  intro F L _ _ _ _ _ φ
  classical
  rw [sum_mult_mul_eq_sum_embeddings L, sum_mult_mul_eq_sum_embeddings F, Finset.mul_sum]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun ψ : L →+* ℂ => ψ.comp (algebraMap F L))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], Finset.sum_const,
    nsmul_eq_mul, card_filter_comp_eq F L σ]

end AbcNumberFields.CurveCount.Frame.Heights
