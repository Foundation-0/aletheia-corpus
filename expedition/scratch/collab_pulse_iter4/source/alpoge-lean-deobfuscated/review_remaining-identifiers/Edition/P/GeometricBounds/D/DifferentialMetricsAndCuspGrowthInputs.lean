/- Reading edition
Defines differential norms, Gram matrices, fiberwise extension estimates, and cusp growth
conditions, then combines the assumed implications to obtain weighted coefficient
effectivity and curve rigidity.
-/

import P.GeometricBounds.W.WeightedCoefficientEstimatesAndRigidity
import P.GeometricBounds.L.LaurentPlaneModelInterface
import P.GeometricBounds.F.FiltrationNormalizationAndReduction
import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev laurentDerivative (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def forms2 (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def nthGap (C : SaturatedFiltration ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.order_nonpos_and_gap_encard_eq) a

def gapDifferential (C : SaturatedFiltration ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = nthGap C a then 1 else 0) - (C.f (n + 1)).coeff (-(nthGap C a : ℤ)))

def columnMinor (C C' : SaturatedFiltration ℂ g) : ℂ := (Matrix.of fun a b => (gapDifferential C a).coeff (nthGap C' b - 1 : ℤ)).det

def RepresentsDifferential (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * laurentDerivative φ.1 = (aeval φ D).1 * ω

def differentialNormSq (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : algHomFiber φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def IsDifferentialGramMatrix (C : SaturatedFiltration ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → RepresentsDifferential φ a D (∑ i, c i • gapDifferential C i) → differentialNormSq φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def FormRepresentationInput : Prop := ∀ (g : ℕ) (C : SaturatedFiltration ℂ g), C.IsStandard →
  (∀ a b, (gapDifferential C a).coeff (nthGap C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ forms2 C.ring ↔ ω = ∑ a, ω.coeff (nthGap C a - 1 : ℤ) • gapDifferential C a) ∧
  (∑ a, nthGap C a = ∑ i ∈ C.order_nonpos_and_gap_encard_eq, i ∧ StrictMono (nthGap C) ∧ range (nthGap C) = C.order_nonpos_and_gap_encard_eq) ∧
  ∀ (C' : SaturatedFiltration ℂ g) (μ : ℂˣ) Φ, C.EquivariantBasisChanges C' μ Φ → (∀ y, laurentDerivative (Φ y) = Φ (laurentDerivative y) * laurentDerivative (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ forms2 C.ring, Φ ω * laurentDerivative (Φ (HahnSeries.single 1 1)) ∈ forms2 C'.ring

def FiberTraceResidueFormula : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), HasGapCount A γ → 0 < k → IsMonicPole k φ.1 →
  IsMonicPole (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (algHomFiber φ T).ncard = k → ∑ᶠ x ∈ algHomFiber φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * laurentDerivative φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def ResidueDualityAndRepresentation : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), HasGapCount A γ → 0 < k → IsMonicPole k φ.1 →
  IsMonicPole (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, DetectsGeometricGoodReduction k φ D → ∃ a, RepresentsDifferential φ a D ω) ∧
    ∀ a D y, RepresentsDifferential φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ algHomFiber φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, RepresentsDifferential φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ algHomFiber φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def PoleOrderGrowthComparison : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), HasGapCount A γ → 0 < k → IsMonicPole k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def FiniteNormIffRegularForm : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), HasGapCount A γ → 0 < k →
  IsMonicPole k φ.1 → IsMonicPole (k + 1) f.1 → IsIntegrallyClosed A → RepresentsDifferential φ a D ω → (differentialNormSq φ a D < ⊤ ↔ ω ∈ forms2 A)

def DifferentialMassIndependence : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), HasGapCount A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → RepresentsDifferential φ a D ω → RepresentsDifferential φ' a' D' ω →
    differentialNormSq φ a D = differentialNormSq φ' a' D'

def GramExistenceAndDeterminantChange : Prop := ∀ (g : ℕ) (C : SaturatedFiltration ℂ g), C.IsStandard → IsIntegrallyClosed C.ring → (∃ H, IsDifferentialGramMatrix C H) ∧
  ∀ (C' : SaturatedFiltration ℂ g) (μ : ℂˣ) Φ H H', C.IsAdmissibleZeta → C'.IsStandard → C.EquivariantBasisChanges C' μ Φ → IsDifferentialGramMatrix C H → IsDifferentialGramMatrix C' H' →
    H.det.re * ‖columnMinor C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, nthGap C a) * H'.det.re

def IsAnalyticFixedGapFamily {g : ℕ} (C : ℂ → SaturatedFiltration ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ (C s).IsStandard

def LocalGramDeterminantLowerBound : Prop := ∀ (g : ℕ) (C : ℂ → SaturatedFiltration ℂ g), 0 < g → IsAnalyticFixedGapFamily C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, IsDifferentialGramMatrix (C s) H → c ≤ H.det.re

def AnalyticScaledCoefficientBound : Prop := ∀ (g : ℕ) (C C' : ℂ → SaturatedFiltration ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → IsAnalyticFixedGapFamily C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).IsStandard ∧ (C s).IsAdmissibleZeta ∧ (C s).MatchedGenerated ∧ (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧
    ∃ Φ, (C s).EquivariantBasisChanges (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => columnMinor (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      columnMinor (C' s) (C 0) ≠ 0 ∧ ‖(μ s * columnMinor (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def LocalCoordinateAndGramGrowth : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → SaturatedFiltration ℂ g), 0 < g → importedIsModel C N e C' →
  (∀ s, (C s).IsStandard ∧ (C s).IsAdmissibleZeta ∧ (C s).MatchedGenerated ∧ (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, IsDifferentialGramMatrix (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, nthGap (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def fiber4 (C : BranchedDomain B 1) (T : BranchedDomain Y 2) (q : Y → B) (x : B) : BranchedDomain Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def power2 (F : BranchedDomain Y 1) (N : ℕ) : BranchedDomain (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def fiberPower (C : BranchedDomain B 1) (T : BranchedDomain Y 2) (q : Y → B) (N : ℕ) : BranchedDomain (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def blockAlternation {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def IsFiberGramBasis {g : ℕ} (F : BranchedDomain Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.IsRegularAlong (h i)) ∧ (∀ f ∈ F.bergmanSpaceWithPotential 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.mass2 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def IsFiberedCover (C : BranchedDomain B 1) (T : BranchedDomain Y 2) (q : Y → B) : Prop := C.IsFiniteCover ∧ T.IsFiniteCover ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (fiber4 C T q x).Δ ≠ 0

end

def WeightedSliceExtension : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (t : ℂ), U.IsFiniteCover →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).bergmanSpaceWithPotential 0,
    ∃ F ∈ U.bergmanSpaceWithPotential fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def FiberPowerIntegration : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : BranchedDomain B 1)
  (T : BranchedDomain Y 2) (q : Y → B), IsFiberedCover C T q → (fiberPower C T q N).IsFiniteCover ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (fiberPower C T q N).Ω →
    (fiberPower C T q N).mass2 G = C.mass2 fun x => (power2 (fiber4 C T q x) N).mass2 fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (fiber4 C T q x).IsFiniteCover ∧ (power2 (fiber4 C T q x) N).IsFiniteCover ∧
    ((fiberPower C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (fiberPower C T q N).IsRegularAlong F → (power2 (fiber4 C T q x) N).IsRegularAlong fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (fiberPower C T q N).Ω →
      ((fiberPower C T q N).slice (Pi.single 0 (C.p x 0))).mass2 G =
        ∑' x' : C.stableLead (C.p x), (power2 (fiber4 C T q x') N).mass2 fun y => G (x', y)

def OrthonormalTensorBasis : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : BranchedDomain Y 1) (h : Fin g → Y → ℂ), F.IsFiniteCover →
  IsFiberGramBasis F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (power2 F N).mass2 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (normSq2 d)) ∧ ∀ G, (power2 F N).IsRegularAlong G → (power2 F N).mass2 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (power2 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def AlternatingDeterminantEstimate : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : BranchedDomain Y 1) (h : Fin g → Y → ℂ) H, F.IsFiniteCover →
  IsFiberGramBasis F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (power2 F (l * g)).mass2 (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (power2 F (l * g)).IsRegularAlong G → (power2 F (l * g)).mass2 (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → blockAlternation G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (power2 F (l * g)).mass2 fun y => ‖G y‖ₑ ^ 2

def WeightedDeterminantExtension : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : BranchedDomain B 1)
  (T : BranchedDomain Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), IsFiberedCover C T q →
  (∀ i, T.IsRegularAlong (h i)) → (∀ x ∈ C.Ω, IsFiberGramBasis (fiber4 C T q x) h (H x)) → ∀ t, ∃ ξ, C.IsRegularAlong ξ ∧ (∀ x ∈ C.stableLead t, ξ x = 1) ∧
    C.mass2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + normSq2 (C.p x)) ^ 2)) < ⊤

def ExponentSumNonnegOfWeightedSections : Prop := ∀ (B : Type) [TopologicalSpace B] (C : BranchedDomain B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.IsFiniteCover → C.HasCuspCharts β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.IsRegularAlong ξ ∧
    (∀ x ∈ C.stableLead t, ξ x = 1) ∧ C.mass2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + normSq2 (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def FiberGramBasisOfRepresentations : Prop := ∀ (g k : ℕ) (C : SaturatedFiltration ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : BranchedDomain Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.IsStandard →
  IsIntegrallyClosed C.ring → 0 < k → IsMonicPole k φ.1 → IsMonicPole (k + 1) f.1 → (∀ i, RepresentsDifferential φ (a i) D (gapDifferential C i)) →
  IsDifferentialGramMatrix C H → F.IsFiniteCover → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.stableLead T) (algHomFiber φ (T 0))) →
  F.IsRegularFunction (fun y => x y f) → (∀ i, F.IsRegularAlong (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → IsFiberGramBasis F h H

def AnalyticFamilyFiberRealization : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : BranchedDomain B 1) (C : B → SaturatedFiltration ℂ g) (G : Finset ℕ),
  0 < g → U.IsFiniteCover → (∀ x, (C x).IsStandard ∧ (C x).MatchedGenerated ∧ (C x).order_nonpos_and_gap_encard_eq = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.IsRegularFunction fun x => (C x).c j w) → ∃ (T : BranchedDomain (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    IsFiberedCover U T Prod.fst ∧ (∀ i, T.IsRegularAlong (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, IsDifferentialGramMatrix (C x) H → IsFiberGramBasis (fiber4 U T Prod.fst x) h H

def SeparableRootCoverConstruction : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : BranchedDomain B 1) (u : B → WeightedPlaneAndMonicCoefficients k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.IsFiniteCover → (∀ i, U.IsRegularFunction fun x => (u x).1 i) → (∀ i, U.IsRegularFunction (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : BranchedDomain (B × ℂ × ℂ) 2, IsFiberedCover U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.IsRegularFunction fun z => z.2.2) ∧
    (∀ f, U.IsRegularAlong f → T.IsRegularAlong fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def CuspCoefficientGrowthBudget : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : BranchedDomain B 1) (C : B → SaturatedFiltration ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.IsFiniteCover →
  U.HasCuspCharts β e σ r → AnalyticFiltrationFamily U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    HasLogGrowth (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure FieldArithmeticInputs : Prop where
  coordinateData3 : LaurentBasics.StandardFiltrationSpan
  coordinates3 : LaurentBasics.GenusGapProperties
  equationData : LaurentBasics.PlaneEquationFacts
  equations2 : LaurentBasics.DiscriminantFacts
  lattice : LaurentBasics.NormPolynomialExists
  leadingCoefficients : LaurentBasics.GramInterpolationFormula
  family : LaurentBasics.WeightedCopyFamily
  familySpan : LaurentBasics.FamilyPresentationRegular
  latticeData2 : LaurentBasics.RegularFunctionsOnCurve
  coordinateEquations : LaurentBasics.LocalBranchSeparation
  base2 : Genus2.ScaledAutoGroupoidProperties
  root : Genus2.UniqueNormalizingAuto
  hReduce : Genus2.BasisReduction
  normalForm : Genus2.UniqueNormalization
  hNormalFormData : Genus2.FieldBasisChangeAndExtension
  separationBound2 : Count2.AdaptedBasisExists
  levelGeometry : Count2.CuspL2Characterization
  closing_estimate : Normalization2.DegreeLinearityAndAsymptotics
  dual : Normalization2.Dual
  coverRestrict : DiscAndPullbackCompatibility

def FormNormalizationOfArithmetic : Prop := FieldArithmeticInputs → FormRepresentationInput

def FiberTraceOfArithmetic : Prop := FieldArithmeticInputs → FiberTraceResidueFormula

def DifferentialRepresentationFromArithmetic : Prop := FieldArithmeticInputs → FiberTraceResidueFormula → ResidueDualityAndRepresentation

def PoleGrowthFromArithmetic : Prop := FieldArithmeticInputs → PoleOrderGrowthComparison

def FiniteNormOfDualityAndGrowth : Prop := BoxEstimates → FieldArithmeticInputs → ResidueDualityAndRepresentation → PoleOrderGrowthComparison → FiniteNormIffRegularForm

def DifferentialMassIndependenceFromEstimates : Prop := BoxEstimates → FieldArithmeticInputs → DifferentialMassIndependence

def GramChangeOfNormInvariance : Prop := BoxEstimates → FieldArithmeticInputs → FormRepresentationInput → ResidueDualityAndRepresentation → FiniteNormIffRegularForm → DifferentialMassIndependence → GramExistenceAndDeterminantChange

def GramLowerBoundOfDuality : Prop := BoxEstimates → FieldArithmeticInputs → FormRepresentationInput → ResidueDualityAndRepresentation → LocalGramDeterminantLowerBound

def ScaledCoefficientBoundFromArithmetic : Prop := FieldArithmeticInputs → FormRepresentationInput → AnalyticScaledCoefficientBound

def LocalGrowthOfGramAndCoordinates : Prop := GramExistenceAndDeterminantChange → LocalGramDeterminantLowerBound → AnalyticScaledCoefficientBound → LocalCoordinateAndGramGrowth

def SliceExtensionOfIndependentExtension : Prop := BoxEstimates → L2ExtensionFromSlice → WeightedSliceExtension

def FiberPowerIntegrationOfBoxEstimates : Prop := BoxEstimates → FiberPowerIntegration

def TensorBasisOfBoxEstimates : Prop := BoxEstimates → OrthonormalTensorBasis

def AlternationEstimateOfTensorBasis : Prop := BoxEstimates → OrthonormalTensorBasis → AlternatingDeterminantEstimate

def DeterminantExtensionOfAlternation : Prop := BoxEstimates → WeightedSliceExtension → FiberPowerIntegration → AlternatingDeterminantEstimate → WeightedDeterminantExtension

def CuspPositivityOfBoxEstimates : Prop := BoxEstimates → ExponentSumNonnegOfWeightedSections

def FiberBasisOfFiniteNormCriterion : Prop := BoxEstimates → FieldArithmeticInputs → FormRepresentationInput → FiniteNormIffRegularForm → FiberGramBasisOfRepresentations

def RootCoverOfBoxEstimates : Prop := BoxEstimates → SeparableRootCoverConstruction

def FamilyRealizationOfFiberBases : Prop := BoxEstimates → FieldArithmeticInputs → FormRepresentationInput → ResidueDualityAndRepresentation → FiberPowerIntegration → FiberGramBasisOfRepresentations → SeparableRootCoverConstruction → AnalyticFamilyFiberRealization

def CuspGrowthOfDeterminantEstimates : Prop := BoxEstimates → FormRepresentationInput → GramExistenceAndDeterminantChange → LocalCoordinateAndGramGrowth → WeightedDeterminantExtension → ExponentSumNonnegOfWeightedSections → AnalyticFamilyFiberRealization → CuspCoefficientGrowthBudget

def CoefficientEffectivityOfCuspGrowth : Prop := BoxEstimates → FieldArithmeticInputs → CuspCoefficientGrowthBudget → WeightedCoefficientEffectivity

def CurveRigidityOfCuspGrowth : Prop := BoxEstimates → CuspCoefficientGrowthBudget → CurveRigidityOfNonpositiveWeight

structure DifferentialMetricSteps : Prop where
  formNormalization2 : FormNormalizationOfArithmetic
  dualInput2 : FiberTraceOfArithmetic
  weightCount : DifferentialRepresentationFromArithmetic
  card_weightLevel_sqrt_growth : PoleGrowthFromArithmetic
  weightGrowth : FiniteNormOfDualityAndGrowth
  auxBound15 : DifferentialMassIndependenceFromEstimates
  jointEstimate : GramChangeOfNormInvariance
  dualEstimates : GramLowerBoundOfDuality
  heightInput6 : ScaledCoefficientBoundFromArithmetic
  transition4 : LocalGrowthOfGramAndCoordinates
  localData10 : SliceExtensionOfIndependentExtension
  levelData : FiberPowerIntegrationOfBoxEstimates
  tensor : TensorBasisOfBoxEstimates
  tensorEstimate : AlternationEstimateOfTensorBasis
  localEstimate : DeterminantExtensionOfAlternation
  positive : CuspPositivityOfBoxEstimates
  levelData6 : FiberBasisOfFiniteNormCriterion
  fiberData2 : RootCoverOfBoxEstimates
  towerInput4 : FamilyRealizationOfFiberBases
  lowerBound9 : CuspGrowthOfDeterminantEstimates
  excessLower : CoefficientEffectivityOfCuspGrowth
  excessUpper : CurveRigidityOfCuspGrowth

theorem DifferentialMetricSteps.top (s : DifferentialMetricSteps) (l : BoxEstimates) (e : FieldArithmeticInputs) (x : L2ExtensionFromSlice) :
    WeightedCoefficientEffectivity ∧ CurveRigidityOfNonpositiveWeight := by
  have formNormalization2 := s.formNormalization2 e
  have dualInput2 := s.dualInput2 e
  have weightCount := s.weightCount e dualInput2
  have card_weightLevel_sqrt_growth := s.card_weightLevel_sqrt_growth e
  have weightGrowth := s.weightGrowth l e weightCount card_weightLevel_sqrt_growth
  have auxBound15 := s.auxBound15 l e
  have jointEstimate := s.jointEstimate l e formNormalization2 weightCount weightGrowth auxBound15
  have dualEstimates := s.dualEstimates l e formNormalization2 weightCount
  have heightInput6 := s.heightInput6 e formNormalization2
  have transition4 := s.transition4 jointEstimate dualEstimates heightInput6
  have localData10 := s.localData10 l x
  have levelData := s.levelData l
  have tensor := s.tensor l
  have tensorEstimate := s.tensorEstimate l tensor
  have localEstimate := s.localEstimate l localData10 levelData tensorEstimate
  have positive := s.positive l
  have levelData6 := s.levelData6 l e formNormalization2 weightGrowth
  have fiberData2 := s.fiberData2 l
  have towerInput4 := s.towerInput4 l e formNormalization2 weightCount levelData levelData6 fiberData2
  have lowerBound9 := s.lowerBound9 l formNormalization2 jointEstimate transition4 localEstimate positive towerInput4
  have excessLower := s.excessLower l e lowerBound9
  have excessUpper := s.excessUpper l lowerBound9
  exact ⟨excessLower, excessUpper⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
