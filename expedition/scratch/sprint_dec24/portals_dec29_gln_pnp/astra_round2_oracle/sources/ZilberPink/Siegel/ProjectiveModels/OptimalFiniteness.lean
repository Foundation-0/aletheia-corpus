import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
import ZilberPink.Siegel.ProjectiveModels.OptimalFiniteness.AlgebraicOverAdjoin

set_option autoImplicit false

namespace SiegelZilberPink.F

open MvPolynomial SiegelZilberPink.AlgebraicOverAdjoin

private theorem formsOver_mono {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    formsOver θ K ⊆ formsOver θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem closed_mono {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : Closed X 𝓕 W) : Closed X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem subset_of_closed {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem closed_fibre {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : Closed X (formsOver θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : Closed X (formsOver θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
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
      rintro f (hfT | ⟨i, rfl⟩)
      · exact hf f hfT
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f hfT => hf f (Or.inl hfT)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end SiegelZilberPink.F

open SiegelZilberPink.F SiegelZilberPink.AlgebraicOverAdjoin in
theorem SiegelZilberPink.F.formalFinitenessTheorem_of : SiegelZilberPink.F.ComplexAutomorphismExtension₂ → SiegelZilberPink.F.ComplexAutOfAlgIndependent → SiegelZilberPink.F.N1 → SiegelZilberPink.F.K1 → SiegelZilberPink.F.K2 → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.K3 → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 → SiegelZilberPink.F.P4 → SiegelZilberPink.F.P5 → SiegelZilberPink.F.P6 → SiegelZilberPink.F.FormalFinitenessTheorem := by
  intro hAUT hComplexAutOfAlgIndependent hN1 _ _ hKR hK3 hP2 hP3 hP4 hP5 hP6 A κ _ X θ 𝒯 Spc sp Cx ζ hM hSp hCx hOrb V hV
  classical
  have hN := hN1 A X (fm θ) (hKR A κ X θ 𝒯 hM).1
  have hDefX : DefOver θ Qb X := (hSp.sub X hSp.top).2
  obtain ⟨s, hsV⟩ := ((hK3 A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with hE₀
  have : Countable E₀ := countable_closure_finset _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with hKdef
  have hKc : Countable K := countable_algebraicClosure E₀
  have hKac : IsAlgClosed K := isAlgClosed_algebraicClosure E₀
  have hKalg : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have hE₀K : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have hsE₀ : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have hζK : ζ ∈ K := hE₀K (Subfield.subset_closure (by simp))
  have hσζ : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ hζK
  have hVK : Closed X (formsOver θ K) V := closed_mono (formsOver_mono θ (hsE₀.trans hE₀K)) hsV
  have hKcount : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have hP3K := fun p hp => (hP3 A κ X θ 𝒯 Spc sp Cx ζ hM hSp).2.1 K hKac p hp
  have hP2K := (hP2 A κ X θ 𝒯 hM).2 hDefX K hKac
  have hmemloc : ∀ p ∈ X, p ∈ loc X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have hlocV : ∀ p ∈ V, loc X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, hVT⟩ := hVK
    rw [hVT] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, Optimal X (fm θ) Spc V W → ∃ p ∈ W, loc X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, hWloc⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 hKcount
    have hpX : p ∈ X := subset_of_closed hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra hne
    have hlt : W ⊂ loc X θ K p := lt_of_le_of_ne hWloc (Ne.symm hne)
    have h1 := hW.2.2 _ (hP2K p hpX).1 hlt (hlocV p (hW.2.1 hpW))
    have h2 := (hP3K p hpX).2 W hpW hWloc
    have h3 := (hP3K p hpX).2 _ (hmemloc p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (hP2K p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt htt using (hAUT K hKc).2
  let Es : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have hE₀Es : ∀ w, E₀ ≤ Es w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have httEs : ∀ w i, tt w i ∈ Es w := fun w i => Subfield.subset_closure (by simp)
  let Vt : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ Vt w c₀ j, (∀ c₀ c, IsAlgebraic (Es w) (rat θ c₀ p c)) ∧
      ¬ Jump X θ sp (Vt w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (fm θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => Subvariety X (fm θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact hP5 A κ X θ 𝒯 Spc sp Cx ζ hM hSp hOrb (Es w) (countable_closure_finset _)
        (Subfield.subset_closure (by simp)) (hP4 A κ X θ 𝒯 Spc sp Cx ζ hM hSp hCx _) (Vt w c₀ j)
        (closed_fibre X θ (Es w) (closed_mono (formsOver_mono θ (hsE₀.trans (hE₀Es w))) hsV) c₀ j
          (tt w) (httEs w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := subset_of_closed hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, hlocW⟩ := hloc W hW
  have hpX : p ∈ X := subset_of_closed hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((hP2K p hpX).2 c₀ hc₀).2 (dim X (fm θ) W) |>.1 (by rw [hlocW])
  obtain ⟨σ, hσK, hσt⟩ := (hComplexAutOfAlgIndependent K hKc).1 _ (rat θ c₀ p ∘ j) (tt _) hj (htt _)
  obtain ⟨p', hconj, -⟩ := hSp.gal σ (hσζ σ hσK) p hpX
  have hp'X : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, hpar⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun hpar c
  have hc₀' : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have hrat : ∀ c, rat θ c₀ p' c = σ (rat θ c₀ p c) := fun c => by
    simp only [rat, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, rat θ c₀ p' (j i) = tt (dim X (fm θ) W) i := fun i => by
    rw [hrat]; exact hσt i
  have hlocW' : loc X θ K p' = W := by
    rw [((hP3 A κ X θ 𝒯 Spc sp Cx ζ hM hSp).2.2 σ (hσζ σ hσK)).2 p p' hconj |>.2 K hσK |>.1, hlocW]
  have hp'W : p' ∈ W := hlocW' ▸ hmemloc p' hp'X
  have hjump : ∀ W' : Set A, loc X θ K p' = W' → Optimal X (fm θ) Spc V W' →
      ∀ j' : Fin (dim X (fm θ) W') → κ, AlgebraicIndependent K (rat θ c₀ p' ∘ j') →
      ¬ Jump X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = rat θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl hopt j' hj'
    exact hP6 A κ X θ 𝒯 Spc sp Cx ζ hM hSp K hKc hKac V hVK p' hp'X hopt c₀ j' hc₀' hj'
  have hind : AlgebraicIndependent K (rat θ c₀ p' ∘ j) := by
    have : rat θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact htt _
  have hnj := hjump W hlocW' hW j hind
  simp only [hti] at hnj
  have halg0 : ∀ c, rat θ c₀ p' c ∈ algebraicClosure (Es (dim X (fm θ) W)) ℂ := by
    intro c
    refine mem_algebraicClosure_of_not_algebraicIndependent_cons (tt _)
      (fun k hk => isAlgebraic_mono (hE₀Es _) (hKalg k hk)) (httEs _) (htt _) _ fun hi => ?_
    have hle := ((hP2K p' hp'X).2 c₀ hc₀').2 (dim X (fm θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show rat θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [hlocW'] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (Es (dim X (fm θ) W)) (rat θ c₁ p' c) := by
    intro c₁ c
    have : rat θ c₁ p' c = rat θ c₀ p' c / rat θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ hc₀' _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (halg0 c) (halg0 c₁))
  have hp'Vt : p' ∈ Vt (dim X (fm θ) W) c₀ j := by
    refine ⟨hW.2.1 hp'W, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ hc₀').symm
  have hSmem : sp p' ∈ Fs (dim X (fm θ) W) c₀ j := ⟨p', hp'Vt, halg, hnj, rfl⟩
  have hWS : W ⊆ sp p' := by rw [← hlocW']; exact (hP3K p' hp'X).1
  have hdefW := (hP3K p' hp'X).2 W hp'W (by rw [hlocW'])
  have hmax : Maximal (fun Y => Subvariety X (fm θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 hWS⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, Spc S ∧ Y ⊆ S ∧ dim X (fm θ) S = n} ≤ dim X (fm θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' hp'X).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [hdefW] at h1
    unfold defect at h1
    omega
  have hdimle : dim X (fm θ) W ≤ dim X (fm θ) X := hN.2.2.2.1 W X (subset_of_closed hW.1.1)
  exact Set.mem_biUnion (x := dim X (fm θ) W) hdimle
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hSmem hmax⟩⟩)
