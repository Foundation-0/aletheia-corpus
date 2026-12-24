/- Reading edition
Shows from decomposition and Lang-type hypotheses that a definable positive constant c
exists at level three with factorial integrality and compatible Frobenius-twisted Galois
lifts over algebraically closed fields.
-/

import P.PureShimura.F.FrobeniusEquivariantLatticeAutomorphismLifts
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LevelTwoFactorialConstantAssembly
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
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}
variable {φ : A →+* A} {u : SquareMatrix n A}
theorem exists_level_three_constant (h : FiniteGrowthAlgebra.automorphismDecompStatement) (h' : FiniteGrowthAlgebra.langLemmaStatement) (σ : FiniteGrowthAlgebra.Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ isDefinedAtLevel H c ∧ HasCompatibleGaloisLift H c := by
  obtain ⟨c, c0, κ⟩ := exists_level_two_constant h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := field_isAdicComplete_maximal F; have := residueField_isAlgClosed6 F
  obtain ⟨h, b, e⟩ := a Λ F (frobeniusHom hp z) p 1 hp.two_le (bounded_descent_of_flatness (factorial_le_tensorPow (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (isLatticeAutomorphism_one (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
