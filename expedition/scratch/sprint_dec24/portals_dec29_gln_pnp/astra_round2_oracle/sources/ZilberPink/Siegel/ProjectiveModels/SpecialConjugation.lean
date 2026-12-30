import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink.F

open MvPolynomial

private theorem eval_smul_of_isHomogeneous {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdeg]
  ring

private theorem par_symm {κ : Type} {x y : κ → ℂ} (h : Par x y) : Par y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem par_trans {κ : Type} {x y z : κ → ℂ} (h : Par x y) (h' : Par y z) : Par x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem form_eq_zero_iff_of_par {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ formsOver θ K) {a b : A} (h : Par (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, eval_smul_of_isHomogeneous hP]
  simp [hs]

private theorem mem_closed_iff_of_par {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : Closed X (formsOver θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : Par (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => form_eq_zero_iff_of_par (hT hf) h)

private theorem eval_map_eq_zero_iff_of_conj {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : Conj X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, eval_smul_of_isHomogeneous (hP.map _), hσ]
  simp [hs]

private theorem map_map_symm (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem conj_of_conj_symm {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : Conj X θ σ.symm a b) : Conj X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have hσs : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero hσs, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ hσs]

private theorem form_eq_zero_iff_of_conj {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ formsOver θ K)
    {p p' : A} (h : Conj X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have hmap : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := eval_map_eq_zero_iff_of_conj h hP
  rw [hmap] at key
  exact key.symm

private theorem algebraic_subset_of_isAlgClosed (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (Qb : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem countable_algebraic : (Qb : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem subset_of_closed {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem defOver_mono {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (hKK : K ⊆ K') {W : Set A}
    (hW : DefOver θ K W) : DefOver θ K' W := fun k P hP hPW =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => hKK (hQ.2.1 m), hQ.2.2⟩) (hW k P hP hPW)

end SiegelZilberPink.F

open MvPolynomial

theorem SiegelZilberPink.F.P3_of : SiegelZilberPink.F.N1 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.K3 → SiegelZilberPink.F.P2 → SiegelZilberPink.F.P3 := by
  intro hN1 hTR hKR hK3 hP2 A κ _ X θ 𝒯 Spc sp Cx ζ hM hS
  have dim_mono : ∀ W W', W ⊆ W' → dim X (fm θ) W ≤ dim X (fm θ) W' :=
    (hN1 A X (fm θ) (hKR A κ X θ 𝒯 hM).1).2.2.2.1
  have loc_subset : ∀ K : Set ℂ, (Qb : Set ℂ) ⊆ K → ∀ p ∈ X, loc X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have hsp := (hS.least p hp).1
    obtain ⟨hsub, hdef⟩ := hS.sub _ hsp.1
    obtain ⟨T, hT, hTeq⟩ := ((hK3 A κ X θ).1 _ hsub.1).2.1 K (SiegelZilberPink.F.defOver_mono hK hdef)
    have hp' := hsp.2
    rw [hTeq] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W Qb hW SiegelZilberPink.F.countable_algebraic
    have hpX : p ∈ X := SiegelZilberPink.F.subset_of_closed hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (loc_subset _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := loc_subset K (SiegelZilberPink.F.algebraic_subset_of_isAlgClosed K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X (fm θ) S = n} = dim X (fm θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', hWS, rfl⟩
      exact dim_mono _ _ ((hS.least p hp).2 ⟨hS', hWS hpW⟩)
    simp only [defect, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have hCorr : ZeroSetCorrespondence X (fm θ) (Conj X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.gal σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.gal σ.symm hσ' τ' hτ'
        exact ⟨τ, SiegelZilberPink.F.conj_of_conj_symm h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (SiegelZilberPink.F.eval_map_eq_zero_iff_of_conj h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := SiegelZilberPink.F.eval_map_eq_zero_iff_of_conj h (hP.map σ.symm.toRingHom)
        rw [SiegelZilberPink.F.map_map_symm] at key
        exact key.symm
    have sp_subset : ∀ a b, a ∈ X → b ∈ X → Par (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (SiegelZilberPink.F.mem_closed_iff_of_par (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have dim_conj : ∀ p p', Conj X θ σ p p' → dim X (fm θ) (sp p') = dim X (fm θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.gal σ hσ p h.1
      have hpar : Par (θ p'') (θ p') := SiegelZilberPink.F.par_trans (SiegelZilberPink.F.par_symm h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (sp_subset _ _ h''.2.1 h.2.1 hpar).antisymm
        (sp_subset _ _ h.2.1 h''.2.1 (SiegelZilberPink.F.par_symm hpar))
      rw [← heq, hd]
    refine ⟨hCorr, fun p p' h => ⟨dim_conj p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, Closed X (formsOver θ K) V → ∀ a b, Conj X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => SiegelZilberPink.F.form_eq_zero_iff_of_conj hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (SiegelZilberPink.F.form_eq_zero_iff_of_conj hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, hp'W, hWV, hdim, hsp⟩
    have hflip := (hTR A X (fm θ) _ hCorr).1
    obtain ⟨-, hmem, -, hsubv, hchains⟩ := (hTR A X (fm θ) _ hflip).2 W hW.1
    have hdimW : dim X (fm θ) (img (flip (Conj X θ σ)) W) = dim X (fm θ) W := by
      simp only [dim, hchains]
    refine ⟨img (flip (Conj X θ σ)) W, hsubv hW, (hmem p' p h).mp hp'W, ?_, hdimW.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [hdimW, ← dim_conj τ y hR, ← dim_conj p p' h]
      exact hsp y hy
