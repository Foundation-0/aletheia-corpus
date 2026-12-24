/- Reading edition
The coordinate ring is integrally closed. For the adjoined
element y, multiplying by the evaluated derivative of its
relation gives membership in the required ℚ-subalgebra.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open Polynomial IntermediateField.algebraAdjoinAdjoin ArithmeticCore.V.Vojta

namespace DerivativeClearsIntegralElements

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem isIntegrallyClosed_ring {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) :
    IsIntegrallyClosed (ring z) := by
  haveI : UniqueFactorizationMonoid (ring z) :=
    hz.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

def evalToRing (z : Fin n → K) : MvPolynomial (Fin n) ℤ →+* ring z :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem algebraMap_comp_evalToRing (z : Fin n → K) :
    (algebraMap (ring z) K).comp (evalToRing z) = (MvPolynomial.aeval z).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp [evalToRing]) fun i => by simp [evalToRing]

theorem aeval_map_evalToRing (z : Fin n → K) (y : K) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    aeval y (P.map (evalToRing z)) = evalRelation z y P := by
  rw [aeval_def, eval₂_map, algebraMap_comp_evalToRing]
  rfl

theorem mem_adjoin_rat_of_mem_adjoin_ring {z : Fin n → K} {y x : K} (hx : x ∈ Algebra.adjoin (ring z) {y}) :
    x ∈ Algebra.adjoin ℚ (insert y (Set.range z)) := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hx

end DerivativeClearsIntegralElements

open DerivativeClearsIntegralElements in
public theorem derivative_clears_integral_elements : DerivativeClearsIntegralElements := by
  intro K _ _ n z y W hz hW b hb
  obtain ⟨hWMonic, hWEvalZero, -, hgen⟩ := hW
  haveI := isIntegrallyClosed_ring hz
  have hyA : IsIntegral (ring z) y :=
    ⟨W.map (evalToRing z), hWMonic.map _, by rw [← aeval_def, aeval_map_evalToRing, hWEvalZero]⟩
  have hyIntGen : IsIntegral (gen z) y := hyA.tower_top
  have hRangeEq : Set.range (fun o : Option (Fin n) => o.elim y z) = Set.range z ∪ {y} := by
    ext x
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have htop : IntermediateField.adjoin (gen z) {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hRangeEq]
    exact hgen
  have halg : Algebra.adjoin (gen z) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyIntGen.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (gen z) K :=
    ⟨by rw [← Algebra.top_toSubmodule, ← halg]; exact hyIntGen.fg_adjoin_singleton⟩
  have hDual := traceForm_dualSubmodule_adjoin (ring z) (gen z) halg hyA
  have hb' : b ∈ (Algebra.traceForm (gen z) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (ring z) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Subalgebra.mem_toSubmodule] at ha
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ring z) (L := gen z) (hb.mul (adjoin_le_integralClosure hyA ha)))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨c, hc⟩
  rw [hDual, Submodule.mem_smul_pointwise_iff_exists] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Subalgebra.mem_toSubmodule] at ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (gen z) hyA, derivative_map,
    aeval_map_algebraMap]
  obtain ⟨ν, hν⟩ := minpoly.isIntegrallyClosed_dvd hyA
    (p := W.map (evalToRing z)) (by rw [aeval_map_evalToRing]; exact hWEvalZero)
  have hDerivEq : evalRelation z y W.derivative =
      aeval y (derivative (minpoly (ring z) y)) * aeval y ν := by
    rw [← aeval_map_evalToRing, ← derivative_map, hν, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  set c := aeval y (derivative (minpoly (ring z) y))
  have hca : c * (c⁻¹ • a) ∈ Algebra.adjoin (ring z) {y} := by
    by_cases hc : c = 0
    · rw [hc, zero_mul]; exact zero_mem _
    · rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hDerivEq, mul_comm c, mul_assoc]
  exact mem_adjoin_rat_of_mem_adjoin_ring (mul_mem (aeval_mem_adjoin_singleton _ _) hca)

end ArithmeticCore.ProofSteps
