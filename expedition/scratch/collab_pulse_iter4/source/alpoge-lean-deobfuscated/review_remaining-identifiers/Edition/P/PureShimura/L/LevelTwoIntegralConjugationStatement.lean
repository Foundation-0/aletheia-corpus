/- Reading edition
States at level two that valuation rings with coprime integers invertible admit integral
graded conjugating matrices when weight projectors are integral, and proves it from prior
constants.
-/

import P.PureShimura.I.IntegralMatrixSupportAndComparison
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.A.AutomorphismDecompositionHolds
import P.PureShimura.F.FactorialThresholdForAdmissibleRings
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.On2
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open SecondAuxIndex (AdmissibleRing)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : SquareMatrix n F}
variable {H : WeightedLieData n l} {μ : Fin l → ℤ}
def integralConjugationStatement : Prop := LatticeModel.forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → TaggedIndex H O.toSubring ∧ ∀ A A' : SquareMatrix n F, harm H.L A → A * A' = 1 →
    Support2 O (A * HasIntegralGrading F H μ 1 * A') → Support2 O (A * HasIntegralGrading F H (-μ) 1 * A') →
    ∃ m m', harm H.L m' ∧ m' * m = 1 ∧ m' ∈ TaggedSlotIndex H F (hPrimeCase ⊤ μ) ∧ Support2 O (A * m) ∧ Support2 O (m' * A')
theorem integrality_statement : integralConjugationStatement := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := automorphism_decomp_holds n l H σ
  obtain ⟨c', h'⟩ := SecondAuxIndex.admissible_threshold_core_statement σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := SecondAuxIndex.exists_right_inv_of_isUnit (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toTaggedIndex, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact intervalGrading γ w a e (K_eq_G_top (γ.map O.toSubring.subtype).two ▸ hk) (Support2.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end PureShimura2.FrobeniusChartsAndTransfer.On2
