/- Reading edition
Defines frames of two-torsion roots, their Legendre coordinates and associated fields, and
formulates radical and discriminant estimates leading to conditional isogeny bounds.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def logDeriv2 : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.logDeriv2

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.logDeriv2 * fr.s)

open Classical in
def point2 : CoordinateFamily W → (legendreCurveAt fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def swapFirstTwo : Frame W := fr.reorder (Equiv.swap 0 1)
def swapLastTwo : Frame W := fr.reorder (Equiv.swap 1 2)

def natSmulCancels (N : ℕ) (T : CoordinateFamily W) (n : ℕ) : AddSubgroup (legendreCurveAt fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.point2 ((N / n) • T))

def H : ℝ := affineHeight2 fr.lam + 1

end Frame

def hInvLogMulLe {SampleDomain : Type*} [Field SampleDomain] {V : WeierstrassCurve.Affine SampleDomain} : V.Point → SampleDomain
  | .zero => 0
  | .some _ y _ => y

def PrimeFieldClosure2 (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance PrimeFieldClosure2.instNumberField {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (PrimeFieldClosure2 W) := by
  have : FiniteDimensional K (PrimeFieldClosure2 W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (PrimeFieldClosure2 W)).injective
          to_finiteDimensional := Module.Finite.trans K (PrimeFieldClosure2 W) }

theorem Frame.e_mem_splittingField (fr : Frame W) (i : Fin 3) : fr.e i ∈ PrimeFieldClosure2 W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.lambdaInSplittingField (fr : Frame W) : PrimeFieldClosure2 W :=
  ⟨fr.lam, div_mem (sub_mem (fr.e_mem_splittingField 2) (fr.e_mem_splittingField 0)) (sub_mem (fr.e_mem_splittingField 1) (fr.e_mem_splittingField 0))⟩

def ratAdjoin {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def HasCompatibleGaloisLift (fr : Frame W) (T : CoordinateFamily W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.swapFirstTwo.s, fr.swapLastTwo.s, pointX2 (fr.point2 T), hInvLogMulLe (fr.point2 T), pointX2 (fr.swapFirstTwo.point2 T), hInvLogMulLe (fr.swapFirstTwo.point2 T),
      pointX2 (fr.swapLastTwo.point2 T), hInvLogMulLe (fr.swapLastTwo.point2 T)})) (AlgebraicClosure K)

end Frames

section PrimeUnder

def CongruentMod {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.adicAbs2 w 2 = 1 ∧ Core.adicAbs2 w x = 1 ∧ Core.adicAbs2 w (1 - x) = 1 ∧ Core.adicAbs2 w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def AuxVar2 (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def AuxVar2.left (ι τ : F →+* L) : F →+* AuxVar2 ι τ :=
  ι.codRestrict (AuxVar2 ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ AuxVar2 ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def AuxVar2.right (ι τ : F →+* L) : F →+* AuxVar2 ι τ :=
  τ.codRestrict (AuxVar2 ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ AuxVar2 ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end PrimeUnder

section PreliminaryHeightHypotheses

def AdmissibleSetup {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : CoordinateFamily W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, galoisPointMap W σ T ∈ AddSubgroup.zmultiples T

def FrameExistence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def SubgroupPolynomialDescent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (subgroupXProduct fr.lam (fr.natSmulCancels N T n)).coeff i ∈ PrimeFieldClosure2 W

def LambdaRadicalBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → ∀ fr : Frame W,
      normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def pairedRowProduct : Prop := SubgroupPolynomialDescent ∧ LambdaRadicalBound

def BinaryField : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (ratAdjoin lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (AuxVar2 ι τ)),
          (p : 𝓞 (AuxVar2 ι τ)) ∈ w.asIdeal ∧ CongruentMod w (AuxVar2.left ι τ lam) (AuxVar2.right ι τ lam) ∧
          ∀ a : F, Core.adicAbs2 w (AuxVar2.left ι τ a) ≤ 1 →
            Core.adicAbs2 w (AuxVar2.right ι τ a - AuxVar2.left ι τ a) < 1)) ∧
    Real.log |(discr (ratAdjoin lam) : ℝ)| ≤
      (Module.finrank ℚ (ratAdjoin lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (ratAdjoin lam)).natAbs.primeFactors, Real.log p

def LambdaDiscriminantTrichotomy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → ∀ (fr : Frame W) (extDegree : ℕ), 1024 ≤ extDegree →
      affineHeight2 fr.lam ≤ (Core.towerBound4 extDegree : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.towerBound4 extDegree : ℝ) ^ 9 ∨
        normalizedLogDiscriminant (ratAdjoin fr.lambdaInSplittingField) ≤ (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) *
          (2 * (Core.towerBound4 extDegree : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField +
            (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / extDegree + (Core.towerBound4 extDegree : ℝ)))

def IntegralScalingHeightBound : Prop := FrameExistence → LambdaRadicalBound → LambdaDiscriminantTrichotomy → OrderOrJHeightBound

def MainImplication6 : Prop := OrderOrJHeightBound → ConditionalIsogenyOrderBound

end PreliminaryHeightHypotheses

end

end CyclicIsogenyBounds.F
