import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F
open MvPolynomial

private theorem exists_countable_isAlgClosed_superset (S : Set ℂ) (hS : S.Countable) :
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
    have hset : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [hset]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem formsOver_mono {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    formsOver θ K₁ ⊆ formsOver θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end SiegelZilberPink.F

theorem SiegelZilberPink.F.P6_of : SiegelZilberPink.F.N1 → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P6 := by
  open SiegelZilberPink.F MvPolynomial in
  intro hN1 _ _ hKR hP2 hP3 A κ _ X θ 𝒯 Spc sp Cx ζ hM hS K hKc hKa V hV p hp hopt c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, hdW, hsp⟩
  have hKset : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', hK'a, hK'c, hsub⟩ := SiegelZilberPink.F.exists_countable_isAlgClosed_superset
    ((K : Set ℂ) ∪ Set.range (rat θ c₀ p ∘ j)) (hKset.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨hNoeth, -⟩ := hKR A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (fm θ) hNoeth
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, hdef, -⟩ := hP3 A κ X θ 𝒯 Spc sp Cx ζ hM hS
  have hQb : DefOver θ Qb X := (hS.sub X hS.top).2
  obtain ⟨p', hp'W, hWloc⟩ := hgen W (K' : Set ℂ) hW hK'c
  have hpK' : p ∈ loc X θ (K' : Set ℂ) p' := hWloc hpW
  have hp'X : p' ∈ X := (hWloc hp'W).1
  have hc₀' : θ p' c₀ ≠ 0 := by
    intro h0
    have hform : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ formsOver θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using hpK'.2 _ hform (by simpa using h0)
  have hrat : ∀ i, rat θ c₀ p' (j i) = rat θ c₀ p (j i) := by
    intro i
    have h := (hWV hp'W).2 i
    simp only [rat] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' hK'a p' hp'X).2 c₀ hc₀').2 (dim X (fm θ) W) |>.mp
    (hmono W _ hWloc)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (rat θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact hrat i
  have hrange : Set.range (rat θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (hrat i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have hJ : AlgebraicIndependent K (rat θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K hKa p' hp'X).2 c₀ hc₀').2 _ |>.mpr ⟨_, hJ⟩
  have hpp' : loc X θ K p ⊆ loc X θ K p' := by
    rintro τ ⟨hτX, hτ⟩
    exact ⟨hτX, fun f hf hfp' => hτ f hf (hpK'.2 f (SiegelZilberPink.F.formsOver_mono θ hKK' hf) hfp')⟩
  have hss : loc X θ K p ⊂ loc X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have hlocV : loc X θ K p' ⊆ V := by
    obtain ⟨T, hT, hVeq⟩ := hV
    have hp'V : p' ∈ V := (hWV hp'W).1
    rw [hVeq] at hp'V ⊢
    rintro τ ⟨hτX, hτ⟩
    exact ⟨hτX, fun f hf => hτ f (hT hf) (hp'V.2 f hf)⟩
  have hlt := hopt.2.2 _ (hloc hQb K hKa p' hp'X).1 hss hlocV
  have hd := (hdef K hKa p hp).2 (loc X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (hdef K hKa p' hp'X).2 (loc X θ K p') ⟨hp'X, fun _ _ h => h⟩ subset_rfl
  have hj := hsp p' hp'W
  omega
