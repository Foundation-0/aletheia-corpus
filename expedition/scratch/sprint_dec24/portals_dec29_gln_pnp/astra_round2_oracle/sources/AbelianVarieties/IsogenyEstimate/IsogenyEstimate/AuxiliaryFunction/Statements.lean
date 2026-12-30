import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.A

open IsogenyEstimate.TranscendenceArgument
open scoped Polynomial

noncomputable section

structure Hyp {l : ℂ} (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ ℓ
  h46 : 46000 ≤ ℓ

def rho (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def StripHeight (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def rr (ℓ : ℕ) : ℝ := Real.exp (-rho ℓ)

def eps (ℓ : ℕ) : ℝ := Real.exp (-(3 * rho ℓ * VanishingOrderParameter ℓ))

def M1 (ℓ : ℕ) : ℝ := Real.exp (rho ℓ * VanishingOrderParameter ℓ / 2)

def A1strip : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def A1disc : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def ReducedBasisShortestVector : Prop :=
  ∀ L : PeriodPair, Reduced L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def LatticeInverseCubeSumBound : Prop :=
  ∀ L : PeriodPair, Reduced L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def WeierstrassPLaurentRemainderBound : Prop :=
  ∀ L : PeriodPair, Reduced L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def PeriodLowerBound : Prop :=
  ∀ (l : ℂ) (Λ : Lat l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def A2e : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def A2f : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def A2g : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : Lat l)

def periodRatio : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def SineProductRange (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(StripHeight ℓ + 2) / |(periodRatio Λ i).im|⌋₊

def SineProduct (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(SineProductRange Λ ℓ i : ℤ)) (SineProductRange Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * periodRatio Λ i))

open Classical in
def SineProductSqMulCoordinate (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.varpi i * ζ ∈ (Λ.blk i).lattice then deriv (SineProduct Λ ℓ i) ζ ^ 2 / Λ.varpi i ^ 2
  else SineProduct Λ ℓ i ζ ^ 2 * Λ.xz i (Λ.varpi i * ζ)

def eta (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (eta Λ ℓ : ℂ) * Λ.w2 k

def zt (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.varpi i

def auxiliaryFunction₂ (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, SineProduct Λ ℓ i (zt Λ ℓ i t s) ^ (2 * (DegreeParameter ℓ - m i)) * SineProductSqMulCoordinate Λ ℓ i (zt Λ ℓ i t s) ^ (m i)

def gam (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.p0 ((⇑(Λ.dv (Λ.w1 + (a : ℂ) • Λ.w2)))^[k]
    (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def SineProductFactorCount : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(periodRatio Λ i).im| ∧ (2 * SineProductRange Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * StripHeight ℓ

def SineProductPeriodic : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    SineProduct Λ ℓ i (ζ + 1) ^ 2 = SineProduct Λ ℓ i ζ ^ 2 ∧ SineProductSqMulCoordinate Λ ℓ i (ζ + 1) = SineProductSqMulCoordinate Λ ℓ i ζ

def SineProductUpperBound : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (SineProductSqMulCoordinate Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ StripHeight ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ StripHeight ℓ + 1 →
        ‖SineProduct Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * StripHeight ℓ ^ 2) ∧
          ‖SineProductSqMulCoordinate Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * StripHeight ℓ ^ 2)

def SineProductLowerBound : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * StripHeight ℓ)) ≤ ‖SineProduct Λ ℓ i ζ‖

def A3e : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < DegreeParameter ℓ) →
    (∀ i, Λ.varpi i * zt Λ ℓ i t s ∉ (Λ.blk i).lattice) →
      auxiliaryFunction₂ Λ ℓ F t s = (∏ i, SineProduct Λ ℓ i (zt Λ ℓ i t s) ^ (2 * DegreeParameter ℓ)) *
        MvPolynomial.aeval (Λ.psi fun i => Λ.varpi i * zt Λ ℓ i t s)
          (abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F))

def A3f : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < DegreeParameter ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ VanishingOrderParameter ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => auxiliaryFunction₂ Λ ℓ F t s) {t : ℂ | |t.im| ≤ StripHeight ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ StripHeight ℓ →
          DifferentiableOn ℂ (fun s => auxiliaryFunction₂ Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, auxiliaryFunction₂ Λ ℓ F (t + 1) s = auxiliaryFunction₂ Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ StripHeight ℓ → ‖s‖ ≤ 1 → ‖auxiliaryFunction₂ Λ ℓ F t s‖ ≤ M1 ℓ

def A4n : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ

def A4count : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ →
    (4 * M1 ℓ / eps ℓ) ^ (4 * VanishingOrderParameter ℓ * n1) < (2 : ℝ) ^ (VanishingOrderParameter ℓ * DegreeParameter ℓ ^ 4)

def A4 : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < DegreeParameter ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ VanishingOrderParameter ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * VanishingOrderParameter ℓ →
            ‖auxiliaryFunction₂ Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((rr ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * VanishingOrderParameter ℓ : ℕ) : ℂ)))‖ ≤ eps ℓ

def AuxiliaryFunctionSmallOnDisc : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * rho ℓ * VanishingOrderParameter ℓ / StripHeight ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < DegreeParameter ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ VanishingOrderParameter ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * VanishingOrderParameter ℓ →
            ‖auxiliaryFunction₂ Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((rr ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * VanishingOrderParameter ℓ : ℕ) : ℂ)))‖ ≤ eps ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ rr ℓ → ‖s‖ ≤ rr ℓ →
              ‖auxiliaryFunction₂ Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ))

def DirectionalDerivativeCauchyBound : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < DegreeParameter ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ rr ℓ → ‖s‖ ≤ rr ℓ →
        ‖auxiliaryFunction₂ Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * rho ℓ * VanishingOrderParameter ℓ))) →
        ∀ a : ℕ, a ≤ VanishingOrderParameter ℓ → ∀ k : ℕ, k < VanishingOrderParameter ℓ → ‖gam Λ F a k‖ ≤ Real.exp (-(rho ℓ * VanishingOrderParameter ℓ / 4))

def DerivativeVanishingByLiouville : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Hyp Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < DegreeParameter ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ VanishingOrderParameter ℓ) →
        ∀ a : ℕ, a ≤ VanishingOrderParameter ℓ → ∀ k : ℕ, k < VanishingOrderParameter ℓ →
          ‖gam Λ F a k‖ ≤ Real.exp (-(rho ℓ * VanishingOrderParameter ℓ / 4)) → gam Λ F a k = 0

def VanishingOfDirectionalVanishing : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (T : ℕ) (P : Pol),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.p0 ((⇑(Λ.dv (Λ.w1 + (a : ℂ) • Λ.w2)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.p0 (Λ.dK κ P) = 0

theorem aux_of (h4n : A4n) (h4 : A4) (h5a : AuxiliaryFunctionSmallOnDisc) (h5b : DirectionalDerivativeCauchyBound) (h5c : DerivativeVanishingByLiouville) (h5d : VanishingOfDirectionalVanishing) : AuxiliaryFunctionExists₂ := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd h46
  have H : Hyp Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, h46⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := h4n ℓ h46
  obtain ⟨F, hF0, hdeg, hcoef, hgrid⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, hdeg, ?_⟩
  have hsmall := h5a l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F hdeg hcoef hgrid
  have hγ := h5b l Λ ℓ K1 ι l1 r H F hdeg hsmall
  exact h5d l Λ (VanishingOrderParameter ℓ) _ fun a ha k hk => h5c l Λ ℓ K1 ι l1 r H F hdeg hcoef a ha k hk (hγ a ha k hk)

end

end IsogenyEstimate.TranscendenceArgument.A
