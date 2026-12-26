/- Reading edition
Defines the period lattice data, polynomial derivations, auxiliary polynomial conditions
and multiplicity estimates used to bound cyclic isogeny degrees in terms of heights.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

open scoped Polynomial

noncomputable section

def HasLegendreParameter {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ ApproximableFamily : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    ApproximableFamily • W.baseChange (AlgebraicClosure K) = legendreCurveAt l

def isogenyHeightScale (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def ImplicitIsogenyDegreeBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), HasLegendreParameter W l → ¬ HasNonScalarRationalEndomorphism W → HasStableCyclicSubgroup W N →
      N ≤ isogenyHeightScale (Module.finrank ℚ K) (affineHeight2 l) N ^ 90

def IsReduced3 (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def ad_cube_zero_real_cast (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure PeriodData (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  assemble_reconstruction_input : IsReduced3 L1
  latticeRelation : IsReduced3 L2
  hOmegaOne2 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  eval_L1 : ad_cube_zero_real_cast L1 (legendreA2Coeff l) = f l

namespace PeriodData

variable {l : ℂ} (Λ : PeriodData l)

def N : ℕ := Λ.M.det.natAbs

def matrixBlock (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def toPoint2 (i : Fin 4) : ℂ[X] := ad_cube_zero_real_cast (Λ.matrixBlock i) (legendreA2Coeff l)

def shiftedWeierstrassX3 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.matrixBlock i) z - legendreA2Coeff l / 3

def weierstrassY3 (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.matrixBlock i) z / 2

def energy (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.shiftedWeierstrassX3 i (z i)) (fun i => Λ.weierstrassY3 i (z i))

def periodVector : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def halfPeriodWeierstrassValues : Fin 8 → ℂ := Λ.energy fun i => Λ.periodVector i / 2

def productPeriodLattice : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.matrixBlock i).lattice.toAddSubgroup

def periodGraphMatrix : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def periodGraphPlane : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.periodGraphMatrix)

def hWidthBound : Fin 4 → ℂ := fun k => Λ.periodGraphMatrix k 0

def periodVector3 : Fin 4 → ℂ := fun k => Λ.periodGraphMatrix k 1

end PeriodData

abbrev ArithmeticCompatibleForms : Type := MvPolynomial (Fin 8) ℂ

def periodVariable (i : Fin 4) : ArithmeticCompatibleForms := MvPolynomial.X (Fin.castAdd 4 i)

def conicParam (i : Fin 4) : ArithmeticCompatibleForms := MvPolynomial.X (Fin.natAdd 4 i)

def embedXVariables : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ArithmeticCompatibleForms := MvPolynomial.rename (Fin.castAdd 4)

namespace PeriodData

variable {l : ℂ} (Λ : PeriodData l)

def hWittSpec (i : Fin 4) : Derivation ℂ ArithmeticCompatibleForms ArithmeticCompatibleForms :=
  (2 * conicParam i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (periodVariable i) (Polynomial.derivative (Λ.toPoint2 i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def coordWeight (v : Fin 4 → ℂ) : Derivation ℂ ArithmeticCompatibleForms ArithmeticCompatibleForms := ∑ i, v i • Λ.hWittSpec i

def iteratedDerivation4 (κ : Fin 2 → ℕ) : ArithmeticCompatibleForms → ArithmeticCompatibleForms :=
  (⇑(Λ.coordWeight Λ.hWidthBound))^[κ 0] ∘ (⇑(Λ.coordWeight Λ.periodVector3))^[κ 1]

end PeriodData

def leftKer (ℓ : ℕ) : ℕ := ℓ ^ 14

def Compat (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * leftKer ℓ ^ 2

def coefficientVector4 {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def projective_height_properties {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * affineHeight2 l1 + 26 * Real.log (6 * (N : ℝ))

def analyticDimensionBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.toPoint2 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ projective_height_properties l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < leftKer ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < Compat ℓ →
          MvPolynomial.aeval Λ.halfPeriodWeierstrassValues (Λ.iteratedDerivation4 κ (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def MultiplicityDegreeBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.halfPeriodWeierstrassValues (Λ.iteratedDerivation4 κ (embedXVariables F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def uniformCountingBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), HasLegendreParameter W l → affineHeight2 l ≤ affineHeight2 W.j + 10

def LogSixMulPowerBound : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def ForwardStep : Prop := ImplicitIsogenyDegreeBound → uniformCountingBound → LogSixMulPowerBound → IsogenyHeightBound (10 ^ 1800) 180

theorem multiplicity_threshold_lt_order (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * leftKer ℓ) ^ 2 + 1) < Compat ℓ := by
  have hD : 1 ≤ leftKer ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold Compat
  rw [mul_pow]
  omega

theorem projectorPairDet_pow_le (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * leftKer ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold leftKer
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem period_vector_mem_graph_plane {l : ℂ} (Λ : PeriodData l) : Λ.periodVector ∈ Λ.periodGraphPlane := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [PeriodData.periodVector, PeriodData.periodGraphMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.hOmegaOne2, Λ.hM1]

theorem period_vector_mem_product_lattice {l : ℂ} (Λ : PeriodData l) : Λ.periodVector ∈ Λ.productPeriodLattice := by
  intro k _
  fin_cases k <;> simp [PeriodData.periodVector, PeriodData.matrixBlock, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end CyclicIsogenyBounds.PeriodMethod
