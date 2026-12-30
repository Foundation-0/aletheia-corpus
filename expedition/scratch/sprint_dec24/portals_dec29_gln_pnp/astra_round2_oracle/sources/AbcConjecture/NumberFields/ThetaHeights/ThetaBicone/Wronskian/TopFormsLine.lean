module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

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

private theorem exists_basis_kaehler_of_isTranscendenceBasis (k K : Type) [Field k] [CharZero k]
    [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K) (hx : IsTranscendenceBasis k x) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄k], ∀ j, b j = D k K (x j) := by
  set E := IntermediateField.adjoin k (Set.range x)
  let y : Fin g → E := fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp E.val hx.1
  have htop : IntermediateField.adjoin k (Set.range y) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hmap : (IntermediateField.adjoin k (Set.range y)).map E.val = E := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : K) ∈ (IntermediateField.adjoin k (Set.range y)).map E.val := hmap.ge z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have hwz' : w = z := Subtype.ext hwz
    exact hwz' ▸ hw
  obtain ⟨b₀, hb₀⟩ := exists_basis_kaehler_of_transcendental k E g y hy htop
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have hb := isBaseChange_of_formallyEtale k E K
  refine ⟨hb.basis b₀, fun j => ?_⟩
  rw [IsBaseChange.basis_apply, hb₀, map_D]
  rfl

private theorem alternatingMap_eq_det_smul {F V N : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup N] [Module F N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι F V) (f : V [⋀^ι]→ₗ[F] N) (v : ι → V) : f v = e.det v • f e := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ => ?_
  have h := congrArg (fun G => G v) ((φ.compAlternatingMap f).eq_smul_basis_det e)
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul, mul_comm, sub_self]

theorem topFormsLine_holds : TopFormsLine := by
  intro g L K _ _ _ _ m ω
  obtain ⟨b, hb⟩ := exists_basis_kaehler_of_isTranscendenceBasis L K g (fun j => (m.coord j : K))
    m.isTranscendenceBasis
  have hω : ω ∈ Submodule.span K {exteriorPower.ιMulti K g ⇑b} := by
    have hmem : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K g (M := Ω[K⁄L]))) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨v, rfl⟩
    rw [alternatingMap_eq_det_smul b (exteriorPower.ιMulti K g) v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hω
  have hcoeff : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hb' : (fun j => D L K (m.coord j : K)) = ⇑b := (funext hb).symm
  refine ⟨c / m.coeff, ?_⟩
  simp only [TopFormModel.formIn, Algebra.algebraMap_self, RingHom.id_apply]
  rw [smul_smul, div_mul_cancel₀ _ hcoeff, hb', hc]

end AbcNumberFields.ThetaHeights
