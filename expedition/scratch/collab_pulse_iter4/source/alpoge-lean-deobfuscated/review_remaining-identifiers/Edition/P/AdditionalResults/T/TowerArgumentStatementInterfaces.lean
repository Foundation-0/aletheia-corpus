/- Reading edition
States the analytic tools and closure, refinement, pigeonhole, parametrization and
elimination steps used in an inductive tower argument as propositions, proving subfamily
closure and transitivity of parameter domination.
-/

import P.AdditionalResults.U.UltrafilterPointFamilyFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F

noncomputable section

open Filter Topology

def ackermannBound2 {Index12 : Type} {ℓ : ℕ} (κ : Index12 → Fin ℓ → ℚ) (β : Index12 →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def weierstrassDivisionStmt : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def monomialRelationReduction : Prop :=
  ∀ (Λ I Index12 : Type) [Fintype Λ] [Fintype I] [Fintype Index12] (ℓ : ℕ)
    (lt : (Index12 →₀ ℕ) → (Index12 →₀ ℕ) → Prop), IsStrictTotalOrder (Index12 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : Index12 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (Index12 →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ ackermannBound2 κ (β i) = ackermannBound2 κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (Index12 → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (Index12 →₀ ℕ)))
          (a : (I →₀ ℕ) × (Index12 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (Index12 →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Index12 → ℂ) → ℂ),
          Set.InjOn (ackermannBound2 κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (Index12 →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Index12 → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def taylorApproximationBound : Prop :=
  ∀ (Λ Index12 I : Type) [Fintype Λ] [Fintype Index12] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (Index12 → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Index12 → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def constantRankCurveStmt : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def analyticToolkit : Prop := weierstrassDivisionStmt ∧ monomialRelationReduction ∧ taylorApproximationBound ∧ constantRankCurveStmt

def pigeonholeLargeSubfamily : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : FinsetSequence α) (ι : Type) [Fintype ι]
    (F : ι → FinsetSequence α), EventuallyPowerLowerBound T S → (∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : FinsetSequence α), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ boundedSubdatumEmbedding S' (F i)

def coveringLargeSubfamily : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : FinsetSequence α) (η : ℝ), 0 < η →
    (∀ᶠ m in PointCountHypotheses, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ cast_val_of_dvd : ℕ → Finset (Finset α),
      (∀ᶠ m in PointCountHypotheses, ((cast_val_of_dvd m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ cast_val_of_dvd m, x ∈ B) →
      ∃ S' : FinsetSequence α, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ ∀ᶠ m in PointCountHypotheses, ∃ B ∈ cast_val_of_dvd m, S' m ⊆ B

theorem pigeonhole_large_subfamily (h : pigeonholeLargeSubfamily) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ)
    (ι : Type) [Fintype ι] (F : ι → SetSequence N ℓ) (hS : EventuallyPowerLowerBound T S)
    (hF : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : SetSequence N ℓ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ boundedSubdatumEmbedding S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem covering_large_subfamily (h : coveringLargeSubfamily) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in PointCountHypotheses, T m ^ η ≤ ((S m).card : ℝ))
    (cast_val_of_dvd : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in PointCountHypotheses, ((cast_val_of_dvd m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ cast_val_of_dvd m, x ∈ B) :
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ ∀ᶠ m in PointCountHypotheses, ∃ B ∈ cast_val_of_dvd m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS cast_val_of_dvd hc

def eventuallyNearOrigin : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ) (Q : π.W N → Prop),
    Base T S → IsAdmissibleExtension T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      On2 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def dominatesTrans : Prop := ∀ (ℓ : ℕ) (start3 π' π : PointFamilyParameters ℓ), AnalyticallyDetermines start3 π' → AnalyticallyDetermines π' π → AnalyticallyDetermines start3 π

def commonRefinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : SetSequence N ℓ) (π₁ π₂ : PointFamilyParameters ℓ),
    ∃ π : PointFamilyParameters ℓ, AnalyticallyDetermines π π₁ ∧ AnalyticallyDetermines π π₂ ∧ (IsAdmissibleExtension T π₁ S → IsAdmissibleExtension T π₂ S → IsAdmissibleExtension T π S)

def modelTransfer : Prop :=
  ∀ (N ℓ : ℕ) (S : SetSequence N ℓ) (π' π : PointFamilyParameters ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    AnalyticallyDetermines π' π → hasAnalyticModel π S Φ f → ∃ Φ' : π'.W N → ℂ, hasAnalyticModel π' S Φ' f

def towerTransfer : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (s : ℕ) (π' π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    IsAdmissibleEquationSystem T S s π A P → AnalyticallyDetermines π' π → IsAdmissibleExtension T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, IsAdmissibleEquationSystem T S s π' A P' ∧ ∀ᶠ m in PointCountHypotheses, scaledOrbitSet π' P' m = scaledOrbitSet π P m

def adjoinLambdaParams : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ PointCountHypotheses (𝓝 0) →
      ∃ π' : PointFamilyParameters ℓ, AnalyticallyDetermines π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (IsAdmissibleExtension T π S → IsAdmissibleExtension T π' S)

def adjoinCharacters : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : PointFamilyParameters ℓ, AnalyticallyDetermines π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (IsAdmissibleExtension T π S →
          (∀ C : ℝ, On2 S (fun m x => ∀ i,
            ‖c' m i * hIdem4 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          IsAdmissibleExtension T π' S)

def rescaleCharacter : Prop :=
  ∀ (ℓ : ℕ) (π : PointFamilyParameters ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b PointCountHypotheses (𝓝 0) →
    ∃ π' : PointFamilyParameters ℓ, AnalyticallyDetermines π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def PointFamilyParameters.rescaleCoeffs {ℓ : ℕ} (π : PointFamilyParameters ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0)) : PointFamilyParameters ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  neZero3 := fun m j => div_ne_zero (π.neZero3 m j) (hb m j)
  tendsto2 := hTendstoZero4

def rescaleCoeffsAdmissible : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b PointCountHypotheses (𝓝 0) →
    (∀ᶠ m in PointCountHypotheses, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ hTendstoZero4 : Tendsto (fun m => Fin.append (π.lam m) (b m)) PointCountHypotheses (𝓝 0),
      AnalyticallyDetermines (π.rescaleCoeffs b hb hTendstoZero4) π ∧ (IsAdmissibleExtension T π S → IsAdmissibleExtension T (π.rescaleCoeffs b hb hTendstoZero4) S)

def ClosedUnderAdd : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (f g : ℕ → X N ℓ → ℂ),
    isModelledFunction T S f → isModelledFunction T S g → isModelledFunction T S (fun m x => f m x + g m x)

def ClosedUnderMul : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (f g : ℕ → X N ℓ → ℂ),
    isModelledFunction T S f → isModelledFunction T S g → isModelledFunction T S (fun m x => f m x * g m x)

def scalarMulClosed : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), isModelledFunction T S f → isModelledFunction T S (fun m x => a m * f m x)

def derivClosed : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → isModelledFunction T S f → ∀ v : X N ℓ, isModelledFunction T S (fun m x => fderiv ℂ (f m) x v)

def constCoordClosed : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ S : SetSequence N ℓ,
    isModelledFunction T S (fun _ _ => 1) ∧ ∀ i : Fin N, isModelledFunction T S (fun _ x => x.1 i)

def subfamilyClosed : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : SetSequence N ℓ) (f : ℕ → X N ℓ → ℂ),
    boundedSubdatumEmbedding S' S → isModelledFunction T S f → isModelledFunction T S' f

def vanishingFunctionStep : Prop :=
  analyticToolkit → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    EventuallyPowerLowerBound T S → Base T S → IsAdmissibleEquationSystem T S s π A P → isModelledFunction T S f →
    On2 S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[scaledOrbitSet π P m] x, f m y ≠ 0) →
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ (hasConcentratedCharacter T S' ∨ HasAdmissibleEquations T S' (s + 1))

def BinaryField : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) PointCountHypotheses atTop) ∧
      (∀ᶠ m in PointCountHypotheses, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) PointCountHypotheses atTop

def isTriangularSystem {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ CoordinateConstraint A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (basisVec2 N j))) =ᶠ[𝓝 0] fun _ => 0)

def triangularDivision : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), isTriangularSystem A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ CoordinateConstraint A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def integralDependence : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), isTriangularSystem A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ CoordinateConstraint A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def integralFractionGeneratorBounds : Prop :=
  analyticToolkit → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    EventuallyPowerLowerBound T S → Base T S → IsAdmissibleEquationSystem T S s π A P → AnalyticAt ℂ Φ 0 → CoordinateConstraint A s Φ →
    On2 S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ (hasConcentratedCharacter T S' ∨ HasAdmissibleEquations T S' (s + 1))

def vanishingStepReduction : Prop := BinaryField → triangularDivision → integralDependence → integralFractionGeneratorBounds → analyticToolkit → vanishingFunctionStep

def pulledComponent {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def eliminatedDirection {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (basisVec2 N k), 0)

abbrev SplitIndex (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def freeDirection2 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : SplitIndex N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (basisVec2 N (s + k)), 0)) (fun k => (0, basisVec2 ℓ k))

def freeCoords {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : SplitIndex N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def jacobianDet {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (pulledComponent π P m j) y (eliminatedDirection A k)).det

def borderedJacobian {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : SplitIndex N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (freeDirection2 A s i) fun k => eliminatedDirection A k))
      fun j => fderiv ℂ (pulledComponent π P m j) y (b.elim (freeDirection2 A s i) fun k => eliminatedDirection A k)).det

def implicitParametrization : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsAdmissibleEquationSystem T S s π A P →
    On2 S (fun m x => jacobianDet π A P m x ≠ 0 ∧
      ∃ Ψ : (SplitIndex N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ scaledOrbitSet π P m ∧ freeCoords A s (Ψ y) = freeCoords A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : SplitIndex N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * jacobianDet π A P m (Ψ y) =
            borderedJacobian π A P h m i (Ψ y))

def borderedJacobianModelled : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsAdmissibleEquationSystem T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : SplitIndex N s ℓ), isModelledFunction T S (fun m => borderedJacobian π A P (h m) m i)

def isScaledIntegral {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def GramDeterminantBounds : Prop :=
  analyticToolkit → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsAdmissibleEquationSystem T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → On2 S (isScaledIntegral T J) →
      ∃ D : ℕ, ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def noFullTowerWithoutCharacters : Prop :=
  analyticToolkit → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → EventuallyPowerLowerBound T S → Base T S → IsAdmissibleEquationSystem T S N π A P → False

def fullTowerLocalizes : Prop :=
  analyticToolkit → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    EventuallyPowerLowerBound T S → Base T S → IsAdmissibleEquationSystem T S N π A P →
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
      ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def analyticFiber : Prop :=
  ∀ (N ℓ a offset18 k : ℕ) (T : ℕ → ℝ), Tendsto T PointCountHypotheses atTop → ∀ S : SetSequence N ℓ, EventuallyPowerLowerBound T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, isModelledFunction T S (f i)) → (∀ i, On2 S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ), offset18 ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → On2 S (isScaledIntegral T J) →
    ∃ S' : SetSequence N ℓ, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
      (hasConcentratedCharacter T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = offset18 ∧ ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       On2 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
               ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                 (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ On2 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def MainReduction : Prop :=
  analyticToolkit → pigeonholeLargeSubfamily → coveringLargeSubfamily → eventuallyNearOrigin → dominatesTrans → commonRefinement → modelTransfer → towerTransfer → adjoinLambdaParams → adjoinCharacters → rescaleCharacter →
    ClosedUnderAdd → ClosedUnderMul → scalarMulClosed → derivClosed → constCoordClosed → subfamilyClosed → vanishingFunctionStep → implicitParametrization → borderedJacobianModelled → GramDeterminantBounds → noFullTowerWithoutCharacters → fullTowerLocalizes → analyticFiber

theorem subfamily_closed : subfamilyClosed := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, hFinal⟩ := hf
  exact ⟨π, Φ, fun C => eventuallyOn_of_subfamily (hA C) hs, hΦ, γ, hγ, eventuallyOn_of_subfamily hFinal hs⟩

theorem dominates_trans : dominatesTrans := by
  intro ℓ start3 π' π ⟨R₁, hR₁, hR1Prop, h₁⟩ ⟨R₂, hR₂, hR2Prop, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [hR1Prop, hR2Prop], ?_⟩
  · exact AnalyticAt.comp (by rw [hR1Prop]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end ModularFiniteness.F
