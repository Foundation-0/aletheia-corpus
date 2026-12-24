/- Reading edition
Defines bounded tower data and formulates the model realization, weighted reduction, local
normalization and number field estimates needed for an auxiliary sum over places.
-/

module
public import P.Vojta.P.PeriodRepresentationReductionChain
public import P.Arithmetic.A.AuxiliaryFrameWeightedReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData Height
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.Approximation3 (ChartTree)

structure FrameExponentData (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstants2 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace FrameExponentData
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

def expTower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstants2 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def evalFrameMonomial (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.twistedBlock κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def Admissible3 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def CoordDual (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s =>
        n) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : TowerConstants2 Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
      (Θ : WittVector p S) (v : CoordinateFamily p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    IsUnit (evaluationHom2 c' T 𝓜.dl) → evalCoeffPoly c' T Θ 𝓜.W = 0 →
    (∀ f, evaluationHom2 c' T 𝓜.dl * v f = evalCoeffPoly c' T Θ (𝓜.el f)) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ T Q =
      (κ.evalFrameMonomial 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _
          (κ.expTower 𝓜 v u) R
end FrameExponentData

def IsCompatibleChart {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : ImportedModel γ s Φ B) (c : γ → Λ)
    (M : ChartTree Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.squareInterp β = M.gen (𝓜.twistedBlock β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (evaluationHom2 (τ ∘ c) T 𝓜.dl) → evalCoeffPoly (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, evaluationHom2 (τ ∘ c) T 𝓜.dl * v f = evalCoeffPoly (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def modelRealizationStatement : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), ModelRelationsHold 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), VanishesOnIdeal I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : ChartTree Λ 𝒜 s g ρ Φ B), IsCompatibleChart 𝓜 c M

def frameConstructionStatement : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  ModelRelationsHold 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), VanishesOnIdeal I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) 𝒜] (g ρ : ℕ)
    (M : ChartTree (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) 𝒜 s g ρ Φ B), IsCompatibleChart 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => m + 1) (κ : FrameExponentData Φ B s),
    M.HasWeightedReduction p (PrimeCoordinates.PrimeFieldClosure p) (RingHom.id _) l m (D * p ^ m) (k *
        p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weightAtMost p _ _ 1 (D + k : ℕ) ∧ κ.CoordDual 𝓜 l D p (m + 1) c Q R

def Auxiliary11 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → FrameExponentData Φ B s)
  (l D : ℕ), ∃ 𝒜 : PeriodRepresentation γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ,
    (∀ I, ModelRelationsHold 𝓜 I → 𝒜.Unramified2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ) Q R,
      (κ f).CoordDual 𝓜 l D p n c Q R → 𝒜.CoordDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      evaluationHom2 c x 𝒜.D ≠ 0 ∧ evalCoeffPoly c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalCoeffPoly c x ϑ (𝒜.z f i) / evaluationHom2 c x 𝒜.D = (κ f).expTower 𝓜 v u i) ∧
        ∀ f, evalCoeffPoly c x ϑ (𝒜.β f) / evaluationHom2 c x 𝒜.D = (κ f).evalFrameMonomial 𝓜 l D v u

def boundedTowerDataFiniteStatement : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : FrameExponentData Φ B s | κ.Admissible3 l c W A}.Finite

def selectedPlaceHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def finitePlaceNormPowerStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def finitePlacePrimeAndLogBound : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def ramifiedPlaceUniformizerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def localTowerNormalizationStatement : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : FrameExponentData Φ B s, κ.Admissible3 l c W A ∧
    (∀ i, w (κ.expTower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.twistedBlock β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : FrameExponentData Φ B s, κ.Admissible3 l c W A ∧ (∀ i, w (κ.expTower 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) = l * Real.log (w (v (𝓜.twistedBlock β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : FrameExponentData Φ B s, κ.Admissible3 l c W A ∧
    (∀ i, w (κ.expTower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.evalFrameMonomial 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.twistedBlock β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def natCastAndInverseHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def AuxiliaryTowerChoice : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameExponentData Φ B s) (b' : FinitePlace F → FrameExponentData Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).Admissible3 l c W A ∧ ∀ i, w ((a' w).expTower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Admissible3 l c W A ∧ ∀ i, w ((b' w).expTower 𝓜 v u i) ≤ 1) ∧
      l * placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a' b'

def ramifiedUniformizerReduction : Prop := finitePlacePrimeAndLogBound → ramifiedPlaceUniformizerBound

def auxiliaryPlaceSumReduction : Prop :=
  selectedPlaceHeightBound → finitePlaceNormPowerStatement → ramifiedPlaceUniformizerBound →
      localTowerNormalizationStatement → natCastAndInverseHeightBound → AuxiliaryTowerChoice

end ArithmeticCore.V.AuxiliaryTower
