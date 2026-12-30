import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Count
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Cubic
import AbelianVarieties.IsogenyEstimate.Elimination.RelationAtGenericPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.GenericRelationBounds

open MvPolynomial IsogenyEstimate.E IsogenyEstimate.G

theorem x1_main : IsogenyEstimate.X.X1 := by
  intro F _ _ z δ ξ lam m hδ Kf _ _ η hG w hw N0 hLead hdeg ht hM5
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have htr : Transcendental (initialCoordinateField z η) (η w) := RamificationBound.kap_transc z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf ≤ δ ^ 10 := by
    rw [RamificationBound.kap_finrank z η w hw]
    simpa [rho] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf := by
    apply FiniteDimensional.of_finrank_pos
    rw [RamificationBound.kap_finrank z η w hw]
    exact Module.finrank_pos
  have hvars : N0.vars ⊆ sVars z := by
    intro i hi
    have h1 := hLead.1.1 hi
    simp only [below, sVars, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have hN00 : N0 ≠ 0 := by
    intro h
    apply hLead.1.2
    rw [h]
    simp
  set N := aeval (RamificationBound.toKap z η w) N0 with hN
  have hNev : Polynomial.aeval (η w) N = aeval η N0 := RamificationBound.aeval_toKap z η w hw N0 hvars
  have hNe : aeval η N0 ≠ 0 := RamificationBound.aeval_ne_zero_of_indep z η hind N0 hvars hN00
  have hN0 : N ≠ 0 := by
    intro h
    apply hNe
    rw [← hNev, h, map_zero]
  have hNd : N.natDegree ≤ δ ^ 14 := (RamificationBound.natDegree_aeval_toKap z η w N0).trans hdeg
  let ι := {nu : AddValuation Kf (WithTop ℤ) //
    (∃ π, IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π) ∧ 0 < nu (aeval η N0)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := X1a_holds (initialCoordinateField z η) Kf (η w) htr hfin N (δ ^ 10) (δ ^ 14) hN0 hNd hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [hNev]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have hcardι : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → Kf := fun i => aeval η (lam i) with hx
  have hev : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : tAt lam η = aeval x tPoly := by simp [tAt, genericQ, yAt, tPoly, qVar, yVar, hx]
  have hnat : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : Kf) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : initialCoordinateField z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, hv0, hc2⟩ := X1b_holds Kf ι (fun j => j.1) hnat x (muE δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := hM5 j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, hnat j _ (Nat.factorial_ne_zero _), sub_zero, hev] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [hev]; exact hv0, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := hc2 ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [hev, htx]
  exact ⟨h1, h2⟩

end IsogenyEstimate.X.GenericRelationBounds

namespace IsogenyEstimate.X

theorem X1_holds : X1 := GenericRelationBounds.x1_main

end IsogenyEstimate.X
