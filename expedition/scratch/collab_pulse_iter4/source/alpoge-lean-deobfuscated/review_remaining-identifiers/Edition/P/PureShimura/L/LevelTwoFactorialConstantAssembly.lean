/- Reading edition
Derives from an automorphism decomposition hypothesis a definable positive constant c at
level two satisfying the factorial integrality property, then uses it to assemble a
downstream consequence.
-/

import P.PureShimura.F.FactorialUnitsAndGroupMembership
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.C.ChartLiftingAndCosetStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
variable {n l p c : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' : SquareMatrix n A}
theorem exists_level_two_constant (h : FiniteGrowthAlgebra.automorphismDecompStatement) (σ : FiniteGrowthAlgebra.Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ isDefinedAtLevel H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, hCSpec⟩ := σ.exists_good_ring_bound
  refine ⟨c + c', by omega, hCSpec _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (hCSpec _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := factorial_le_tensorPow (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (bounded_descent_of_flatness v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (bounded_descent_of_flatness v) 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  rw [FiniteGrowthAlgebra.K_eq_G_top γ.two] at hk hk₁
  have t : ∀ {δ : SquareMatrix n ℤ} {g k : SquareMatrix n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (bounded_descent_of_flatness (factorial_isUnit_map v f)) _).1 (isAutomorphism_map a f)).unique
    ⟨d, _, FiniteGrowthAlgebra.K_eq_G_top (γ.map f).two ▸ FiniteGrowthAlgebra.map_mem_group f γ.two hk, t e⟩
    ⟨d₁, _, FiniteGrowthAlgebra.K_eq_G_top (γ.map f).two ▸ mul_mem (FiniteGrowthAlgebra.map_mem_group f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toTaggedIndex.G_le_units hk₁
  have : g = k' * k := smul_left_cancel_of_isRegular v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem level_two_consequence (h : FiniteGrowthAlgebra.automorphismDecompStatement) : GroupMembershipDescends := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := exists_level_two_constant h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.hermitianDomain2 (factorial_isUnit_of_lt_prime hp hc j) a f').2 ((κ.hermitianDomain2 (factorial_isUnit_of_lt_prime hp hc j) a f).1 hf)⟩⟩
end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
