/- Reading edition
Shows projectively equivalent or Galois conjugate coordinate points satisfy the same
vanishing of forms defined over a fixed field, then assembles these facts into invariance
of the closed and special structure under conjugation.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

noncomputable section

namespace Siegel2.F

open MvPolynomial

private theorem eval_smul_of_isHomogeneous {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSumDegreesEqK : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hSumDegreesEqK]
  ring

private theorem proportional_symm8 {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem proportional_trans7 {κ : Type} {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem form_zero_iff_of_proj_equiv {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ formsOver θ K) {a b : A} (h : NonzeroScalarProportional (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, eval_smul_of_isHomogeneous hP]
  simp [hs]

private theorem closed_mem_iff_of_proj_equiv {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : Closed2 X (formsOver θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : NonzeroScalarProportional (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => form_zero_iff_of_proj_equiv (hT hf) h)

private theorem eval_map_zero_iff_of_conjugate {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : GaloisRelated X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, eval_smul_of_isHomogeneous (hP.map _), hσ]
  simp [hs]

private theorem map_map_symm2 (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem conjugate_rel_symm {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : GaloisRelated X θ σ.symm a b) : GaloisRelated X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have hSigmaSNeZero : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero hSigmaSNeZero, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ hSigmaSNeZero]

private theorem form_zero_iff_of_conjugate_fixing {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ formsOver θ K)
    {p p' : A} (h : GaloisRelated X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have hMapPolynomialEq : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := eval_map_zero_iff_of_conjugate h hP
  rw [hMapPolynomialEq] at key
  exact key.symm

private theorem algebraicNumbers_subset_algClosed (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (AlgNumbers : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem algebraicNumbers_countable3 : (AlgNumbers : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem subset_of_closed4 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem definedOver_mono {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (hSub11 : K ⊆ K') {W : Set A}
    (hW : idealDefinedOver θ K W) : idealDefinedOver θ K' W := fun k P hP hPolynomialCondition =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => hSub11 (hQ.2.1 m), hQ.2.2⟩) (hW k P hP hPolynomialCondition)

end Siegel2.F

open MvPolynomial

theorem Siegel2.F.special_conjugation_invariance : Siegel2.F.hNPos4 → Siegel2.F.HasPairedFlagTransfer → Siegel2.F.ModelDimensionFormula → Siegel2.F.ProductExpansionNormBounds → Siegel2.F.BinaryPolynomial2 → Siegel2.F.hErrorNonneg2 := by
  intro hN1 hTR hAuxTheorem hThree hP2 A κ _ X θ 𝒯 hFamilySpec sp hSpanAux ζ hM hS
  have dim_mono2 : ∀ W W', W ⊆ W' → dim X (coordForm θ) W ≤ dim X (coordForm θ) W' :=
    (hN1 A X (coordForm θ) (hAuxTheorem A κ X θ 𝒯 hM).1).2.2.2.1
  have hCompareSubset : ∀ K : Set ℂ, (AlgNumbers : Set ℂ) ⊆ K → ∀ p ∈ X, pointClosureOver X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have hLeast2 := (hS.least p hp).1
    obtain ⟨hsub, hSubRelation⟩ := hS.sub _ hLeast2.1
    obtain ⟨T, hT, hTSpec⟩ := ((hThree A κ X θ).1 _ hsub.1).2.1 K (Siegel2.F.definedOver_mono hK hSubRelation)
    have hp' := hLeast2.2
    rw [hTSpec] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W AlgNumbers hW Siegel2.F.algebraicNumbers_countable3
    have hpX : p ∈ X := Siegel2.F.subset_of_closed4 hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (hCompareSubset _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := hCompareSubset K (Siegel2.F.algebraicNumbers_subset_algClosed K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, hFamilySpec S ∧ W ⊆ S ∧ dim X (coordForm θ) S = n} = dim X (coordForm θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', hMemTransfer, rfl⟩
      exact dim_mono2 _ _ ((hS.least p hp).2 ⟨hS', hMemTransfer hpW⟩)
    simp only [sectionMassDefect, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have hCorresponding : IsZeroLocusCorrespondence X (coordForm θ) (GaloisRelated X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.is_galois_of_algebraic_alg_closed σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.is_galois_of_algebraic_alg_closed σ.symm hσ' τ' hτ'
        exact ⟨τ, Siegel2.F.conjugate_rel_symm h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (Siegel2.F.eval_map_zero_iff_of_conjugate h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := Siegel2.F.eval_map_zero_iff_of_conjugate h (hP.map σ.symm.toRingHom)
        rw [Siegel2.F.map_map_symm2] at key
        exact key.symm
    have hOrthogonalSubset : ∀ a b, a ∈ X → b ∈ X → NonzeroScalarProportional (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (Siegel2.F.closed_mem_iff_of_proj_equiv (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have hDimEq8 : ∀ p p', GaloisRelated X θ σ p p' → dim X (coordForm θ) (sp p') = dim X (coordForm θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.is_galois_of_algebraic_alg_closed σ hσ p h.1
      have hThetaRelation : NonzeroScalarProportional (θ p'') (θ p') := Siegel2.F.proportional_trans7 (Siegel2.F.proportional_symm8 h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (hOrthogonalSubset _ _ h''.2.1 h.2.1 hThetaRelation).antisymm
        (hOrthogonalSubset _ _ h.2.1 h''.2.1 (Siegel2.F.proportional_symm8 hThetaRelation))
      rw [← heq, hd]
    refine ⟨hCorresponding, fun p p' h => ⟨hDimEq8 p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, Closed2 X (formsOver θ K) V → ∀ a b, GaloisRelated X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => Siegel2.F.form_zero_iff_of_conjugate_fixing hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (Siegel2.F.form_zero_iff_of_conjugate_fixing hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, hWCondition, hWV, hdim, hLeast2⟩
    have hTransformCondition := (hTR A X (coordForm θ) _ hCorresponding).1
    obtain ⟨-, hmem, -, hWProperty, hTransformSpec⟩ := (hTR A X (coordForm θ) _ hTransformCondition).2 W hW.1
    have hDimTransformEq : dim X (coordForm θ) (relImage (flip (GaloisRelated X θ σ)) W) = dim X (coordForm θ) W := by
      simp only [dim, hTransformSpec]
    refine ⟨relImage (flip (GaloisRelated X θ σ)) W, hWProperty hW, (hmem p' p h).mp hWCondition, ?_, hDimTransformEq.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [hDimTransformEq, ← hDimEq8 τ y hR, ← hDimEq8 p p' h]
      exact hLeast2 y hy
