/- Reading edition
Combines the automorphism, dimension, field of definition, conjugation, extension and
finiteness results to prove the main theorem, using that linear slices of closed sets
defined over a field remain closed.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
import P.Siegel.C.CountableSubfieldClosure

set_option autoImplicit false

namespace Siegel2.F

open MvPolynomial Siegel2.CountableSubfieldClosure

private theorem forms_mono_field {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    formsOver θ K ⊆ formsOver θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem closed_mono {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : Closed2 X 𝓕 W) : Closed2 X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem subset_of_closed4 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem closed_linear_slice {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : Closed2 X (formsOver θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : Closed2 X (formsOver θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (hfMem12 | ⟨i, rfl⟩)
      · exact hf f hfMem12
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f hfMem12 => hf f (Or.inl hfMem12)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end Siegel2.F

open Siegel2.F Siegel2.CountableSubfieldClosure in
theorem Siegel2.F.main_finiteness_assembly : Siegel2.F.domainAutomorphismProperties → Siegel2.F.GaloisTransitivity → Siegel2.F.hNPos4 → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.ProductExpansionNormBounds → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 → Siegel2.F.hProductNonneg2 → Siegel2.F.hFirstProduct2 → Siegel2.F.hRate2 → Siegel2.F.OptimalFinitenessFromBounds := by
  intro hDomainAut hTower hN1 _ _ hCastEq hThree hP2 hPowLe hPLower hFiveLeP hRateAux A κ _ X θ 𝒯 specialSet sp kernelTestBounds ζ hM hSp hCx hAuxiliary V hV
  classical
  have hN := hN1 A X (coordForm θ) (hCastEq A κ X θ 𝒯 hM).1
  have hSub7 : idealDefinedOver θ AlgNumbers X := (hSp.sub X hSp.top).2
  obtain ⟨s, hsSpec⟩ := ((hThree A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with hEZero
  have : Countable E₀ := countable_closure_finset _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with hKDef
  have hKc : Countable K := countable_algebraicClosure E₀
  have hAlgClosed : IsAlgClosed K := isAlgClosed_algebraicClosure E₀
  have hAlgebraic : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have hBaseSub : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have hClosureSub : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have hZetaMemK : ζ ∈ K := hBaseSub (Subfield.subset_closure (by simp))
  have hFixZeta : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ hZetaMemK
  have hVK : Closed2 X (formsOver θ K) V := closed_mono (forms_mono_field θ (hClosureSub.trans hBaseSub)) hsSpec
  have hKCountable : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have hPowLeK := fun p hp => (hPowLe A κ X θ 𝒯 specialSet sp kernelTestBounds ζ hM hSp).2.1 K hAlgClosed p hp
  have hP2K := (hP2 A κ X θ 𝒯 hM).2 hSub7 K hAlgClosed
  have hMemSelf : ∀ p ∈ X, p ∈ pointClosureOver X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have hOrbitSub : ∀ p ∈ V, pointClosureOver X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, hVEq⟩ := hVK
    rw [hVEq] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, Optimal2 X (coordForm θ) specialSet V W → ∃ p ∈ W, pointClosureOver X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, hpSpec⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 hKCountable
    have hpX : p ∈ X := subset_of_closed4 hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra hNonzero
    have hlt : W ⊂ pointClosureOver X θ K p := lt_of_le_of_ne hpSpec (Ne.symm hNonzero)
    have h1 := hW.2.2 _ (hP2K p hpX).1 hlt (hOrbitSub p (hW.2.1 hpW))
    have h2 := (hPowLeK p hpX).2 W hpW hpSpec
    have h3 := (hPowLeK p hpX).2 _ (hMemSelf p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (hP2K p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt hSpec62 using (hDomainAut K hKc).2
  let towerField : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have hBaseLe6 : ∀ w, E₀ ≤ towerField w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hMemFamily2 : ∀ w i, tt w i ∈ towerField w := fun w i => Subfield.subset_closure (by simp)
  let fiberSet : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ fiberSet w c₀ j, (∀ c₀ c, IsAlgebraic (towerField w) (embed2 θ c₀ p c)) ∧
      ¬ IsOptimalAt X θ sp (fiberSet w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (coordForm θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => Subvariety2 X (coordForm θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact hFiveLeP A κ X θ 𝒯 specialSet sp kernelTestBounds ζ hM hSp hAuxiliary (towerField w) (countable_closure_finset _)
        (Subfield.subset_closure (by simp)) (hPLower A κ X θ 𝒯 specialSet sp kernelTestBounds ζ hM hSp hCx _) (fiberSet w c₀ j)
        (closed_linear_slice X θ (towerField w) (closed_mono (forms_mono_field θ (hClosureSub.trans (hBaseLe6 w))) hsSpec) c₀ j
          (tt w) (hMemFamily2 w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := subset_of_closed4 hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, hpLoc⟩ := hloc W hW
  have hpX : p ∈ X := subset_of_closed4 hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((hP2K p hpX).2 c₀ hc₀).2 (dim X (coordForm θ) W) |>.1 (by rw [hpLoc])
  obtain ⟨σ, hSigmaFix, hSigmaSpec⟩ := (hTower K hKc).1 _ (embed2 θ c₀ p ∘ j) (tt _) hj (hSpec62 _)
  obtain ⟨p', hconj, -⟩ := hSp.is_galois_of_algebraic_alg_closed σ (hFixZeta σ hSigmaFix) p hpX
  have hpX2 : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, hThetaEq⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun hThetaEq c
  have hThetaNe : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have hProjConj : ∀ c, embed2 θ c₀ p' c = σ (embed2 θ c₀ p c) := fun c => by
    simp only [embed2, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, embed2 θ c₀ p' (j i) = tt (dim X (coordForm θ) W) i := fun i => by
    rw [hProjConj]; exact hSigmaSpec i
  have hCompareEq : pointClosureOver X θ K p' = W := by
    rw [((hPowLe A κ X θ 𝒯 specialSet sp kernelTestBounds ζ hM hSp).2.2 σ (hFixZeta σ hSigmaFix)).2 p p' hconj |>.2 K hSigmaFix |>.1, hpLoc]
  have hpW3 : p' ∈ W := hCompareEq ▸ hMemSelf p' hpX2
  have hAllW : ∀ W' : Set A, pointClosureOver X θ K p' = W' → Optimal2 X (coordForm θ) specialSet V W' →
      ∀ j' : Fin (dim X (coordForm θ) W') → κ, AlgebraicIndependent K (embed2 θ c₀ p' ∘ j') →
      ¬ IsOptimalAt X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = embed2 θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl hWSpec j' hj'
    exact hRateAux A κ X θ 𝒯 specialSet sp kernelTestBounds ζ hM hSp K hKc hAlgClosed V hVK p' hpX2 hWSpec c₀ j' hThetaNe hj'
  have hind : AlgebraicIndependent K (embed2 θ c₀ p' ∘ j) := by
    have : embed2 θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact hSpec62 _
  have hnj := hAllW W hCompareEq hW j hind
  simp only [hti] at hnj
  have hAlgClosure : ∀ c, embed2 θ c₀ p' c ∈ algebraicClosure (towerField (dim X (coordForm θ) W)) ℂ := by
    intro c
    refine mem_algClosure_of_not_indep (tt _)
      (fun k hk => isAlgebraic_of_le4 (hBaseLe6 _) (hAlgebraic k hk)) (hMemFamily2 _) (hSpec62 _) _ fun hi => ?_
    have hle := ((hP2K p' hpX2).2 c₀ hThetaNe).2 (dim X (coordForm θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show embed2 θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [hCompareEq] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (towerField (dim X (coordForm θ) W)) (embed2 θ c₁ p' c) := by
    intro c₁ c
    have : embed2 θ c₁ p' c = embed2 θ c₀ p' c / embed2 θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ hThetaNe _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (hAlgClosure c) (hAlgClosure c₁))
  have hpMem4 : p' ∈ fiberSet (dim X (coordForm θ) W) c₀ j := by
    refine ⟨hW.2.1 hpW3, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ hThetaNe).symm
  have hSpMem : sp p' ∈ Fs (dim X (coordForm θ) W) c₀ j := ⟨p', hpMem4, halg, hnj, rfl⟩
  have hWSubSp : W ⊆ sp p' := by rw [← hCompareEq]; exact (hPowLeK p' hpX2).1
  have hStab5 := (hPowLeK p' hpX2).2 W hpW3 (by rw [hCompareEq])
  have hmax : Maximal (fun Y => Subvariety2 X (coordForm θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 hWSubSp⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, specialSet S ∧ Y ⊆ S ∧ dim X (coordForm θ) S = n} ≤ dim X (coordForm θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' hpX2).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [hStab5] at h1
    unfold sectionMassDefect at h1
    omega
  have hDimLe : dim X (coordForm θ) W ≤ dim X (coordForm θ) X := hN.2.2.2.1 W X (subset_of_closed4 hW.1.1)
  exact Set.mem_biUnion (x := dim X (coordForm θ) W) hDimLe
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hSpMem hmax⟩⟩)
