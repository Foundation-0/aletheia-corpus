/- Reading edition
Combines derivations on two fields into a tensor product derivation and extends it to the
fraction field using the quotient rule.
-/

module
public import P.Arithmetic.B.BaseChangeCurveStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open scoped TensorProduct

namespace TensorFractionDerivationExtension

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def quotientDerivative2 (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem algebra_map_fraction_ring_ne_zero {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem quotient_derivative_well_defined (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : quotientDerivative2 δ a s = quotientDerivative2 δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold quotientDerivative2
  rw [div_eq_div_iff (pow_ne_zero 2 (algebra_map_fraction_ring_ne_zero hs)) (pow_ne_zero 2 (algebra_map_fraction_ring_ne_zero ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def extend2 (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  quotientDerivative2 δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem extend_div_algebra_map (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    extend2 δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = quotientDerivative2 δ a s := by
  unfold extend2
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (algebra_map_fraction_ring_ne_zero hp2) (algebra_map_fraction_ring_ne_zero hs)] at hp
  apply quotient_derivative_well_defined δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem extend_algebra_map (δ : Derivation k A A) (a : A) :
    extend2 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := extend_div_algebra_map δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [quotientDerivative2]

theorem extend_add (δ : Derivation k A A) (x y : FractionRing A) :
    extend2 δ (x + y) = extend2 δ x + extend2 δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebra_map_fraction_ring_ne_zero hs
  have ht' := algebra_map_fraction_ring_ne_zero ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, extend_div_algebra_map δ (mul_ne_zero hs ht), extend_div_algebra_map δ hs, extend_div_algebra_map δ ht]
  unfold quotientDerivative2
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem extend_mul2 (δ : Derivation k A A) (x y : FractionRing A) :
    extend2 δ (x * y) = x * extend2 δ y + y * extend2 δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebra_map_fraction_ring_ne_zero hs
  have ht' := algebra_map_fraction_ring_ne_zero ht
  have hDivEq : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [hDivEq, extend_div_algebra_map δ (mul_ne_zero hs ht), extend_div_algebra_map δ hs, extend_div_algebra_map δ ht]
  unfold quotientDerivative2
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem extend_smul (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    extend2 δ (c • x) = c • extend2 δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), extend_mul2,
    extend_algebra_map, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def fractionRingDerivation2 (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := extend2 δ, map_add' := extend_add δ, map_smul' := extend_smul δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using extend_mul2 δ x y

theorem fraction_derivation_algebra_map (δ : Derivation k A A) (a : A) :
    fractionRingDerivation2 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  extend_algebra_map δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def tensorDerivationLinearMap (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem tensor_derivation_linear_map_tmul (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    tensorDerivationLinearMap D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [tensorDerivationLinearMap]

theorem tensor_derivation_leibniz (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    tensorDerivationLinearMap D₁ D₂ (u * v) = u * tensorDerivationLinearMap D₁ D₂ v + v * tensorDerivationLinearMap D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ secondVolume h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tensor_derivation_linear_map_tmul, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def tensorProductDerivation (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (tensorDerivationLinearMap D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using tensor_derivation_leibniz D₁ D₂ u v

end Tensor

end TensorFractionDerivationExtension

open TensorFractionDerivationExtension in
theorem exists_tensor_fraction_derivation : TensorFractionDerivationExtension := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨fractionRingDerivation2 (tensorProductDerivation D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [fraction_derivation_algebra_map]
    simp [tensorProductDerivation, tensor_derivation_linear_map_tmul]
  · rw [fraction_derivation_algebra_map]
    simp [tensorProductDerivation, tensor_derivation_linear_map_tmul]

end ArithmeticCore.HankelDeterminantsAndCurves
