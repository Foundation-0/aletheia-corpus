import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument

open scoped Polynomial

noncomputable section

def IsLeg {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ Cv : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    Cv • W.baseChange (AlgebraicClosure K) = Leg l

def isogenyEstimateParam (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def IEp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), IsLeg W l → ¬ WeierstrassHasComplexMultiplication W → StableCyclic W N →
      N ≤ isogenyEstimateParam (Module.finrank ℚ K) (hgt l) N ^ 90

def Reduced (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def shiftedWeierstrassCubic (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure Lat (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  red1 : Reduced L1
  red2 : Reduced L2
  hM0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  legendre : shiftedWeierstrassCubic L1 (a2 l) = f l

namespace Lat

variable {l : ℂ} (Λ : Lat l)

def N : ℕ := Λ.M.det.natAbs

def blk (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def fc (i : Fin 4) : ℂ[X] := shiftedWeierstrassCubic (Λ.blk i) (a2 l)

def xz (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.blk i) z - a2 l / 3

def yz (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.blk i) z / 2

def psi (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.xz i (z i)) (fun i => Λ.yz i (z i))

def varpi : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def p0 : Fin 8 → ℂ := Λ.psi fun i => Λ.varpi i / 2

def Lam : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.blk i).lattice.toAddSubgroup

def Mw : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def GraphSubspace : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.Mw)

def w1 : Fin 4 → ℂ := fun k => Λ.Mw k 0

def w2 : Fin 4 → ℂ := fun k => Λ.Mw k 1

end Lat

abbrev Pol : Type := MvPolynomial (Fin 8) ℂ

def xv (i : Fin 4) : Pol := MvPolynomial.X (Fin.castAdd 4 i)

def yv (i : Fin 4) : Pol := MvPolynomial.X (Fin.natAdd 4 i)

def abscissaPolynomialInclusion : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Pol := MvPolynomial.rename (Fin.castAdd 4)

namespace Lat

variable {l : ℂ} (Λ : Lat l)

def dI (i : Fin 4) : Derivation ℂ Pol Pol :=
  (2 * yv i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (xv i) (Polynomial.derivative (Λ.fc i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def dv (v : Fin 4 → ℂ) : Derivation ℂ Pol Pol := ∑ i, v i • Λ.dI i

def dK (κ : Fin 2 → ℕ) : Pol → Pol :=
  (⇑(Λ.dv Λ.w1))^[κ 0] ∘ (⇑(Λ.dv Λ.w2))^[κ 1]

end Lat

def DegreeParameter (ℓ : ℕ) : ℕ := ℓ ^ 14

def VanishingOrderParameter (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * DegreeParameter ℓ ^ 2

def hvec {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def h0 {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * hgt l1 + 26 * Real.log (6 * (N : ℝ))

def AuxiliaryFunctionExists₂ : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < DegreeParameter ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < VanishingOrderParameter ℓ →
          MvPolynomial.aeval Λ.p0 (Λ.dK κ (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def ZeroEstimateStatement : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.p0 (Λ.dK κ (abscissaPolynomialInclusion F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def BoundL : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), IsLeg W l → hgt l ≤ hgt W.j + 10

def BoundLog : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def Step : Prop := IEp → BoundL → BoundLog → CyclicIsogenyEstimateWithConstants (10 ^ 1800) 180

theorem nine_mul_degree_sq_add_one_lt_vanishingOrder (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * DegreeParameter ℓ) ^ 2 + 1) < VanishingOrderParameter ℓ := by
  have hD : 1 ≤ DegreeParameter ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold VanishingOrderParameter
  rw [mul_pow]
  omega

theorem zero_le (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * DegreeParameter ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold DegreeParameter
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem varpi_mem_W {l : ℂ} (Λ : Lat l) : Λ.varpi ∈ Λ.GraphSubspace := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [Lat.varpi, Lat.Mw, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.hM0, Λ.hM1]

theorem varpi_mem_Lam {l : ℂ} (Λ : Lat l) : Λ.varpi ∈ Λ.Lam := by
  intro k _
  fin_cases k <;> simp [Lat.varpi, Lat.blk, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end IsogenyEstimate.TranscendenceArgument
