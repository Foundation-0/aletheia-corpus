module
public import AbcConjecture.NumberFields.ThetaHeights.Cartier.Statements
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

@[expose] public section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial KaehlerDifferential

private theorem exists_basis_kaehler_of_transcendental (k K : Type) [Field k] [Field K]
    [Algebra k K] (g : ℕ) (x : Fin g → K) (hx : AlgebraicIndependent k x)
    (htop : IntermediateField.adjoin k (Set.range x) = ⊤) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄k], ∀ j, b j = D k K (x j) := by
  let _ : Algebra (MvPolynomial (Fin g) k) K :=
    (aeval x : MvPolynomial (Fin g) k →ₐ[k] K).toRingHom.toAlgebra
  have hmap : ∀ p, algebraMap (MvPolynomial (Fin g) k) K p = aeval x p := fun _ => rfl
  have _ : IsScalarTower k (MvPolynomial (Fin g) k) K :=
    IsScalarTower.of_algebraMap_eq fun r => by rw [hmap, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin g) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraicIndependent_iff_injective_aeval.1 hx)
  have _ : IsFractionRing (MvPolynomial (Fin g) k) K := .of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range x) := htop ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k x z).1 hz
    exact ⟨r, s, hrs⟩
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin g) k) K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin g) k))
  have hb := isBaseChange_of_formallyEtale k (MvPolynomial (Fin g) k) K
  refine ⟨hb.basis (mvPolynomialBasis k (Fin g)), fun j => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, hmap, aeval_X]

theorem kaehlerBasisTranscendental_holds : KaehlerBasisTranscendental := by
  intro k K _ _ _ g x hx htop
  obtain ⟨b, hb⟩ := exists_basis_kaehler_of_transcendental k K g x hx htop
  have hfun : ⇑b = fun j => D k K (x j) := funext hb
  exact ⟨hfun ▸ b.linearIndependent, hfun ▸ b.span_eq⟩

end AbcNumberFields.ThetaHeights
