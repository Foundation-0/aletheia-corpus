/- Reading edition
Shows that integral models and supported power data transfer along field maps, and that
number field ideals with integral models admit bounded witnesses with controlled
integrality.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.K.KernelTestConstruction
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.E.KernelTestPolynomials
open ProjectiveVarieties2.E.SpecializedFormCriteria (withJacobianMinors2 map_augmented_family exists_map_eq_of_coeff_mem_range6)
open Fintype (card)
namespace ProjectiveVarieties2.C
theorem SignMatrixFacts.map_compat {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → Poly2 N A) :
    (∀ q : _ → Poly2 N A, map ψ (∑ j, q j * withJacobianMinors2 c G j) = ∑ j, map ψ (q j) * withJacobianMinors2 c (quarterMin ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : Poly2 N A) = X l ^ e) ∧ ∀ n e, macaulayMatrix (withJacobianMinors2 c (quarterMin ψ G)) n e = (macaulayMatrix (withJacobianMinors2 c G) n e).map ψ := by
  have e : ∀ j, withJacobianMinors2 c (quarterMin ψ G) j = map ψ (withJacobianMinors2 c G j) := fun j => (map_augmented_family ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, macaulayMatrix, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem SignMatrixFacts.hom (o : CoreFoundations) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → Poly2 N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (withJacobianMinors2 c G j).IsHomogeneous (variableDegreeWeight c d j) := by
  obtain j | j := j
  · rw [withJacobianMinors2, variableDegreeWeight, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [withJacobianMinors2, variableDegreeWeight, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem SignMatrixFacts.growthRate (o : CoreFoundations) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → Poly2 N A} : MinorsNonvanishing c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ On2 (gen (withJacobianMinors2 c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [withJacobianMinors2, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem SignMatrixFacts.one2 (o : CoreFoundations) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → Poly2 N K) :
    (∀ Z, SupportedWithPowers Z c e G → SupportedWithPowers (φ '' Z) c e (quarterMin φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → SupportedWithPowers Z c e (quarterMin φ G) → hasIntegralModel c O G := by
  have i : ∀ {Z} {f : Poly2 N K}, HasBoundedDegreeCoeffsIn Z e f → HasBoundedDegreeCoeffsIn (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z hZProp h => ?_⟩
  · exact ((map_compat (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((map_compat φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace hZProp : Z ⊆ Set.range ψ := fun x a => (hZProp a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => exists_map_eq_of_coeff_mem_range6 ψ fun α => hZProp ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (growthRate o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show quarterMin ψ G₀ = quarterMin φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => exists_map_eq_of_coeff_mem_range6 ψ fun α => hZProp ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * withJacobianMinors2 c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((map_compat (c := c) ψ G₀).2.1 l e).trans (b.trans ((map_compat ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (withJacobianMinors2 c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open SignMatrixFacts in
theorem integral_model_witnesses_of_foundations : CoreFoundations → IntegralModelWitnesses := by
  refine fun o => ⟨one2 o, ?_⟩
  obtain ⟨f, hf, hfSpec⟩ := o.jacobianInput
  obtain ⟨g, hg, hgSpec⟩ := o.gridAux
  obtain ⟨C₀, hC, k⟩ := exists_computable_size_bound o.addClosure hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have hGradeLe : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), variableDegreeWeight c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have hCardLe : ∀ x ≤ e, card (DegreeMonomial N x) ≤ p := fun x a => (card_le_of_bounded_exponents _ fun α h => antidiag_coeff_le_degree ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have hTotalCardLe : card (DegreeMonomial N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), DegreeMonomial N (e - variableDegreeWeight c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((hCardLe e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hCardLe _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (macaulayMatrix (withJacobianMinors2 c G) (fun j => e - variableDegreeWeight c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := hgSpec m _ _ K (macaulayMatrix (withJacobianMinors2 c G) (fun j => e - variableDegreeWeight c d j) e) M (max 1 H) hTotalCardLe M0 (le_max_left _ _)
    (fun i j => AlgebraicSize.mono (o.sizeHeightComparison K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(map_compat _ G₀).2.2]
    refine exists_unit_minor_of_residue_injective O _ ?_
    rw [← (map_compat _ G₀).2.2]
    have hm := hom (c := c) o (G := quarterMin (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact eq_zero_of_monomials_generated _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (hfSpec _ N (by omega) _ _ _ _ (fun j => ⟨hm j, hGradeLe j⟩) ((SignMatrixFacts.growthRate o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (mem_finsuppAntidiag_iff_degree3.1 α.2))) e (isHomogeneous_monomial _ (mem_finsuppAntidiag_iff_degree3.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, hySpec, y2⟩ := exists_fin_enumeration (c := C') (Sum.elim (fun a : Fin q × DegreeMonomial N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((hCardLe d (by omega)).trans (by omega : p ≤ m))
      have hMulLe := Nat.mul_le_mul (le_add_self.trans hTotalCardLe) (le_self_add.trans hTotalCardLe)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    hySpec (.inl (j, ⟨α, mem_finsuppAntidiag_iff_degree3.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(isHomogeneous_sum_monomial _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (coeff_sum_monomial_mem _ γ).imp_right fun ⟨β, q⟩ => q ▸ hySpec (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (monomial_eq_sum_of_right_inverse _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((hGradeLe j).trans (by omega))⟩) e2 ⟨.single l e, mem_finsuppAntidiag_iff_degree3.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end ProjectiveVarieties2.C
