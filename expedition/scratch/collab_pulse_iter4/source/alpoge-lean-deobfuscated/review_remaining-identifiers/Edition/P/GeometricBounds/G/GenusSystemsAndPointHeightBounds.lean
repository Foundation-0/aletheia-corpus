/- Reading edition
Defines polynomial systems encoding filtration forms, finite valuation data, analytic
weight conditions and the transfer of system height estimates to pointed curves.
-/

import P.GeometricBounds.A.AnalyticFiltrationModelsAndTowerData
import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.F.FiveFamiliesForConeValuationBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2
open Cone

variable {g : ℕ}

def SaturatedFiltration.coordValue3 {R : Type} [CommRing R] {N : ℕ} (C : SaturatedFiltration R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def SaturatedFiltration.IsForm2 {R : Type} [CommRing R] (C : SaturatedFiltration R g) (S : Finset ℕ) : Prop :=
  C.IsStandard ∧ C.IsAdmissibleZeta ∧ C.MatchedGenerated ∧ C.order_nonpos_and_gap_encard_eq = S

structure MarkedSystemPresentation (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = coordinateBox g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.additional_joint_input_proof ↔ co p ∈ scalingBox g
  weightEq2 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | IsGapSet g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : SaturatedFiltration L g, C.IsForm2 S₀ ∧ C.coordValue3 co = x
  forms2 : ∀ (L : Type) [Field L] [CharZero L] (C : SaturatedFiltration L g), C.IsForm2 S₀ → ∀ z,
    z ∈ Q.forms2 (C.coordValue3 co) ↔ ∃ b D, C.IsGlobalSection (cell z.1) b D ∧ D.coordValue3 co = z.2
  pullback_unique : ∀ (L : Type) [Field L] [CharZero L] (C : SaturatedFiltration L g) S b, C.IsForm2 S₀ → Q.IsGlobalSection (C.coordValue3 co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.coordValue3 co) b) (pderiv (Sum.inr l) (Q.presentedSubmodule S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : SaturatedFiltration R g) S, IsUnit (small g : R) → D.IsStandard → D.MatchedGenerated → D.order_nonpos_and_gap_encard_eq = cell S →
    D.DetectsGeometricGoodReduction fun l => aeval (D.coordValue3 co) (Q.δ S l)

def ExistsBoundedSystem : Prop := ∀ G G', IteratedLift 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → IsGapSet g S₀ →
  ∃ Q co cell, MarkedSystemPresentation g S₀ Q co cell ∧ Q.Size2 (G' g)

def ForAllMarkedSystems (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → MarkedSystemPresentation g S₀ Q co cell → P Q

def IsValuativeCertificate (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.IsPoint2 (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.IsSplitAlong (ρ ∘ x) →
      (∀ a, Q.ImportedBelow (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.Good (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def FiniteTypeValuationData : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.BoxEstimates → Q.IsPoint2 x → Q.IsSplitAlong (algebraMap K L ∘ x) → (Q.forms2 (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      IsValuativeCertificate Q x' w (Q.valuationExponent c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def lossWeight {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (Hyperbolic2.normSq2 fun l => ρ x (w l))

def ModelGrowthFromLocalMap : Prop := ∀ g S₀ Q co cell, 0 < g → MarkedSystemPresentation g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : SaturatedFiltration R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : BranchedDomain X n) (ρ : X → R →+* ℂ), C.IsForm2 S₀ → 0 < m → IsValuativeCertificate Q (C.coordValue3 co) w m → U.IsFiniteCover →
  (∀ a, U.IsRegularFunction fun x => ρ x a) → AdaptedLiftModelGrowth U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (lossWeight ρ (w 0) - lossWeight ρ (w 1))) (lossWeight ρ (w 2) - lossWeight ρ (w 3))

def SaturatedFiltration.mass2 (C : SaturatedFiltration ℂ g) : ℝ := ∑ p ∈ coordinateBox g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def MarkedMassEffectivityAndRigidity : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (C : X → SaturatedFiltration ℂ g)
  (ψ : X → ℝ), 0 < g → U.IsConnectedFiniteCover → U.IsAdmissibleFunction ψ → (∀ j w, U.IsRegularFunction fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).IsForm2 S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.IsMeromorphicPuncturedDisk σ → ∃ N e C', importedIsModel (C ∘ σ) N e C' ∧ HasLogGrowth σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.Vojta ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).mass2) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def MarkedHeightFromSystemHeights : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, IsGapSet g S₀ → ∃ Q co cell, MarkedSystemPresentation g S₀ Q co cell ∧ Q.PlaceSumBound r ε B) →
    PointHeightAt2 g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def AckermannPointHeightBound : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (ack 19 (s + 5))

end ArithmeticCore.MilnorWood2.Genus2
