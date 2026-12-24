/- Reading edition
Derives a quantitative relation between two tuples of complex evaluations when only
finitely many ring homomorphisms agree on the first tuple.
-/

import P.SpecialPoints.P.PolynomialValueDescentLemmas
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.PolynomialValueDescent
open MvPolynomial PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence AlgebraicHeight NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem coordinate_bound_of_finite_fiber (hComplexFibers : K.complexFiberWitnesses) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : ScaleAtLeast65536 R) (r : Fintype.card σ ≤ R) (z : C.BoundedGeneratingFamily R υ)
    (e : ∀ l, C.SubmoduleReindexing R υ (f l)) (x : B →+* ℂ) (hFiberFinite2 : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : firstRadius ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, FrameworkConditions P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, FrameworkConditions P a b → FrameworkConditions P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ FrameworkConditions P (x ∘ f) b}.Countable := ((hFiberFinite2.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((hComplexFibers (σ → ℂ) (τ → ℂ) R b (lexKey_card_le r) (lexKey_card_le z.1) _ (invariant_polynomial_graph b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem periodPoints2 (hComplexFibers : K.complexFiberWitnesses) : DomainPointsHaveHermitianLifts := fun _ _ _ _ _ g R _ b r _ _ _ z e x =>
  algebraic_over_coords_mono3 (R := A 2 R) (R' := A 4 R) (coordinate_bound_of_finite_fiber hComplexFibers b ((Fintype.card_fin _).trans_le r) z e x (eval2 g _)) (AlgebraicHeight.monotone_A (k := 2) (l := 4) (by omega) R)
end PureShimuraBounds2.QuantitativeReduction.PolynomialValueDescent
