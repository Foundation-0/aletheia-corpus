/- Reading edition
Defines statements about lifted charts, including power series extension of sections,
Frobenius matrix normal forms, deformation uniqueness, finite coset representatives, and a
generation criterion for submonoids of fixed group points.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix MvPowerSeries LatticeModel
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : degreeFactor2 p W m)
variable {U V}
end
def SectionExtensionToPowerSeries : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r _ => ∀ m (U V : degreeFactor2 p e.W m) π, harm U V π → U.Db → Nontrivial V.S → ∀ z ∈ U.coefficientSpace,
  ∃ (f : U.S →+* FormalCoordinateData 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : LocalAlgebraicChart n m R} {U J : degreeFactor2 p W m}
end
def ForAllLiftedCharts (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : WeightedLieData n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → LocalAlgebraicChart n m R →
    degreeFactor2 p W m → Prop) : Prop := forAllAdmissibleCharts (degree18 := degree18) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : degreeFactor2 p W m), IsPadicHenselRing p W → Lift p σ → Q p H μ σ a U
theorem ForAllLiftedCharts.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : ForAllLiftedCharts (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : ForAllLiftedCharts (degree18 := degree18) (Sₜ := Sₜ) Q := PureShimura2.LatticeModel.forAllAdmissibleCharts.up hSource2
def GroupMembershipDescends : Prop := forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : SquareMatrix _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  isAutomorphismMatrix H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring F) → isFiberwiseGroupValued H g
def InitialStructureAndFrobeniusCriterion : Prop := ForAllLiftedCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (weightOneMinor H μ (a.G.map x)) →
    ∃ I : LiftingInputData p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : LiftingInputData p H μ σ k a U), (∀ V π, harm U V π → ∃ I', I.IsChartMorphism I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, TorsionApproximation p A → Lift p φ → IsLiftCompatible p H a φ (z.comp I.x) G → (isWeightTriangular H μ G ↔ z.comp I.c.φ = φ.comp z)
def LevelStructureDeepening : Prop := ForAllLiftedCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 6)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : LiftingInputData p H μ σ 0 a U) k,
  (∀ u : SquareMatrix n U.S, I₀.c.G = hCofWeight p H μ U.S * u → isFiberwiseGroupValued H u) →
  ∃ (J : degreeFactor2 p W m) (I : LiftingInputData p H μ σ k a J) (π : U.S →+* J.S), IsUniversalChartMap I π I₀.x
def FrobeniusMatrixNormalForm : Prop := ForAllLiftedCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : LiftingInputData p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, TorsionApproximation p A →
  Lift p φ → IsLiftCompatible p H I.c φ z G → (∃ Z u, ActiveKeysBounded H μ ⊤ Z ∧ isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u ∧ tailComplementSum p k u 1 ∧ G = hCofWeight p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ PeriodData p H μ σ N, ∃ G', HasIndexFactorization p H μ ⊤ G' ∧ Intertwining2 φ G G' (x.map (z.comp U.j))
def CommutationTransferAlongCharts : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : LocalAlgebraicChart _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.withinBounds p H μ Λ' → (∀ i, isGaugeCompatible H a a' (a.d i) (RingHom.id R) η Γ) → IsLiftCompatible p H a' a.φ η G' → Intertwining2 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    TorsionApproximation p A → Lift p φ → IsLiftCompatible p H a φ z G₁ → IsLiftCompatible p H a' φ (z.comp η) G₂ → Intertwining2 φ G₁ G₂ (Γ.map z)
def PowerSeriesDeformationUnique : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : LocalAlgebraicChart n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → SquareMatrix n (MvPowerSeries ι A)) Γ', TorsionApproximation p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, isWeightTriangular H μ (Γ s) ∧ ∀ d : right2 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → isGaugeCompatible H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def FiniteCosetRepresentatives2 : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e _ => ∀ N, (∀ Γ : SquareMatrix e.s.N e.W, Upper p e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) N Γ → tailComplementSum p (2 * N + 1) (Γ.map e.frobeniusOnValuationRing) Γ →
    ∃ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ g, isAutomorphismMatrix e.H.L g ∧ Γ * hCofWeight p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (SquareMatrix e.s.N e.W), ↑s ⊆ PeriodData p e.H e.μ e.frobeniusOnValuationRing N ∧ ∀ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃! x', x' ∈ s ∧
    ∃ g : SquareMatrix e.s.N e.W, IsUnit g ∧ x = g * x'
def FrobeniusTwistInCosetSet : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, IsFrobeniusLiftExtension p φ φ (RingHom.id O) →
  ActiveKeysBounded e.H e.μ ⊤ Z → isLatticeAutomorphism e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) u → tailComplementSum p (4 * N + 1) u 1 → IsUnit (weightOneMinor e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (hCofWeight p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ g, isAutomorphismMatrix e.H.L g ∧
    frobTwist φ (hCofWeight p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def SubmonoidGenerationCriterion2 : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (SquareMatrix e.s.N e.W)), ↑S ⊆ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing →
  (∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, tailComplementSum p k g 1 ∨ g ∈ FiniteGrowthAlgebra.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    RestIndex e.H π i ∧ (∀ ν (u : e.Wˣ), IsKernelWeight e.H π i ν → e.frobeniusOnValuationRing u = u → tailComplementSum p 1 (h * e.H.scale2 ν u) (e.H.scale2 ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing
end PureShimura2.FrobeniusChartsAndTransfer
