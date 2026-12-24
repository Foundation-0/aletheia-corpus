/- Reading edition
Shows that certificates for homogeneous polynomial systems over a field, built from points
in the image of an injective ring map, descend to certificates defined over the original
ring.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.R.RelationMapAndSpreadingOut
import P.Varieties.I.IntegralLiftsAndNondegenerateSpreading
import P.Varieties.S.SpecialFiberIdealDescent
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2.E
open SpecialFiberLinearForms

theorem descend_certificate_along_injection : DirectionsIncluded → ArithmeticToolkit → CertificateDescentToModel := fun o _ N n d a b e e' A L J _ _ _ ι Z G i hHyp _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := SpreadingOut3.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact linearForm_eq_zero_of_vanishing q (fun m => ⟨(h m).1, fun j => ⟨int hHyp ((h m).2 j).1, int hHyp ((h m).2 j).2⟩⟩) ψ hψ
  have hNonvanish : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : Poly2 N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have hStep : IsLocalCompleteIntersection (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift hHyp (h1 u).1.2
    have z := on.2 _ (mem_span_of_bounded_combination i hHyp h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * jacobianMinor G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, map_jacobianMinor]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ hNonvanish φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => mem_span_of_bounded_combination i hHyp ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift hHyp (c1 l S).2.2
  refine ⟨hStep, γ₀, e₀, (o.hEvaluationTransfer N n a b e' A J G γ₀ hStep nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine hNonvanish φ m hl (vanishesOnCommonZeros_spreadsOut (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (mem_span_of_bounded_combination i hHyp h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (mem_span_of_bounded_combination i hHyp h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, SpreadingOutProperties.map_rel o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (hNonvanish φ m hl)

end ProjectiveVarieties2.E
