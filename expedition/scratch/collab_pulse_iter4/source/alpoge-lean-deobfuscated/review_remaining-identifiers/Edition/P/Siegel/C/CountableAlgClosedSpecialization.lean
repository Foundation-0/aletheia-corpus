/- Reading edition
Embeds countable sets of complex numbers into countable algebraically closed subfields and
uses monotonicity of defined forms to derive the stated property over countable
algebraically closed fields.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F
open MvPolynomial

private theorem exists_countable_algClosed_subfield3 (S : Set ℂ) (hS : S.Countable) :
    ∃ K' : Subfield ℂ, IsAlgClosed K' ∧ (K' : Set ℂ).Countable ∧ S ⊆ K' := by
  let L := Subfield.closure S
  refine ⟨(algebraicClosure L ℂ).toSubfield, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (R := L) (K := algebraicClosure L ℂ)
  · have hL : Countable L := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max S).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype) le_rfl)
    have hA : Countable {x : ℂ // IsAlgebraic L x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebraic.cardinalMk_le_max L ℂ).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hL) le_rfl)
    have hClosureEq : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [hClosureEq]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem fieldClosure_mono {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    formsOver θ K₁ ⊆ formsOver θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end Siegel2.F

theorem Siegel2.F.countable_algClosed_specialization : Siegel2.F.hNPos4 → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 → Siegel2.F.hRate2 := by
  open Siegel2.F MvPolynomial in
  intro hN1 _ _ hCastEq hP2 hPowLe A κ _ X θ 𝒯 specialSet sp hKernelBounds ζ hM hS K hKc hKBound V hV p hp hInjOpt c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, hWProp, hWSpec⟩
  have hKCountable : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', hKPrime2, hKExtCountable, hsub⟩ := Siegel2.F.exists_countable_algClosed_subfield3
    ((K : Set ℂ) ∪ Set.range (embed2 θ c₀ p ∘ j)) (hKCountable.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨hCastSpec, -⟩ := hCastEq A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (coordForm θ) hCastSpec
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, hPowSpec, -⟩ := hPowLe A κ X θ 𝒯 specialSet sp hKernelBounds ζ hM hS
  have hQb : idealDefinedOver θ AlgNumbers X := (hS.sub X hS.top).2
  obtain ⟨p', hPMem, hPSpec⟩ := hgen W (K' : Set ℂ) hW hKExtCountable
  have hFiberMem2 : p ∈ pointClosureOver X θ (K' : Set ℂ) p' := hPSpec hpW
  have hPInX : p' ∈ X := (hPSpec hPMem).1
  have hThetaNeZero : θ p' c₀ ≠ 0 := by
    intro h0
    have hEvalMem : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ formsOver θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using hFiberMem2.2 _ hEvalMem (by simpa using h0)
  have hAgreeOnJ : ∀ i, embed2 θ c₀ p' (j i) = embed2 θ c₀ p (j i) := by
    intro i
    have h := (hWV hPMem).2 i
    simp only [embed2] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' hKPrime2 p' hPInX).2 c₀ hThetaNeZero).2 (dim X (coordForm θ) W) |>.mp
    (hmono W _ hPSpec)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (embed2 θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact hAgreeOnJ i
  have hrange : Set.range (embed2 θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (hAgreeOnJ i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have hAlgIndep : AlgebraicIndependent K (embed2 θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K hKBound p' hPInX).2 c₀ hThetaNeZero).2 _ |>.mpr ⟨_, hAlgIndep⟩
  have hpp' : pointClosureOver X θ K p ⊆ pointClosureOver X θ K p' := by
    rintro τ ⟨hMemBase, hτ⟩
    exact ⟨hMemBase, fun f hf hTauMem => hτ f hf (hFiberMem2.2 f (Siegel2.F.fieldClosure_mono θ hKK' hf) hTauMem)⟩
  have hss : pointClosureOver X θ K p ⊂ pointClosureOver X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have hSubV : pointClosureOver X θ K p' ⊆ V := by
    obtain ⟨T, hT, hTSpec⟩ := hV
    have hPrimeMemV : p' ∈ V := (hWV hPMem).1
    rw [hTSpec] at hPrimeMemV ⊢
    rintro τ ⟨hMemBase, hτ⟩
    exact ⟨hMemBase, fun f hf => hτ f (hT hf) (hPrimeMemV.2 f hf)⟩
  have hlt := hInjOpt.2.2 _ (hloc hQb K hKBound p' hPInX).1 hss hSubV
  have hd := (hPowSpec K hKBound p hp).2 (pointClosureOver X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (hPowSpec K hKBound p' hPInX).2 (pointClosureOver X θ K p') ⟨hPInX, fun _ _ h => h⟩ subset_rfl
  have hj := hWSpec p' hPMem
  omega
