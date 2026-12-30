import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.GeneralField.Statements
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.IsogenyEstimateStatement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Lattice
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfPoint
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Assembly
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfCyclicSubgroup
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LogBoundStep
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap
import AbelianVarieties.IsogenyEstimate.Assembly.CyclicSubgroupBoundExplicit
import AbelianVarieties.IsogenyEstimate.MainTheorems.CyclicSubgroupBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G

open WeierstrassCurve.Affine

noncomputable section

def legendrePointMap₃ (σ : ℂ →+* ℂ) (l : ℂ) :
    (IsogenyEstimate.Leg l).toAffine.Point →+ (IsogenyEstimate.Leg (σ l)).toAffine.Point :=
  Classical.choose (IsogenyEstimate.C.legendre_fieldMap_injective_addHom ℂ ℂ σ l)

theorem legendrePointMap_injective₂ (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (legendrePointMap₃ σ l) :=
  (Classical.choose_spec (IsogenyEstimate.C.legendre_fieldMap_injective_addHom ℂ ℂ σ l)).1

theorem legendrePointMap_some₂ (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (IsogenyEstimate.Leg l).toAffine.Nonsingular x y) :
    ∃ h' : (IsogenyEstimate.Leg (σ l)).toAffine.Nonsingular (σ x) (σ y),
      legendrePointMap₃ σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (IsogenyEstimate.C.legendre_fieldMap_injective_addHom ℂ ℂ σ l)).2 x y h

def mapFix (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (IsogenyEstimate.Leg l).toAffine.Point) :
    (IsogenyEstimate.Leg l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (IsogenyEstimate.Leg m).toAffine.Point) h) (legendrePointMap₃ σ l P)

def psiL (L : PeriodPair) (l z : ℂ) : (IsogenyEstimate.Leg l).toAffine.Point :=
  IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) z

def IsLatticeAdjoin (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def NoCMLat {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, IsogenyEstimate.TranscendenceArgument.IsLeg W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 (ι l')) = IsogenyEstimate.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def X1 (A : ℝ) (B d : ℕ) : ℝ :=
  6 * IsogenyEstimate.isogenyEstimateConstant ^ 2 * (2 * IsogenyEstimate.kIE * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d) : ℝ) ^ (IsogenyEstimate.k1 + 2)) ^ (2 * IsogenyEstimate.kIE)

def X2 (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ IsogenyEstimate.k1 + C) ^ 4

def G1a : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L Ls : PeriodPair),
    IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l → IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic Ls (IsogenyEstimate.a2 (σ l)) = IsogenyEstimate.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, IsLatticeAdjoin L L' w →
    ∀ w'' : ℂ, psiL Ls (σ l) w'' = legendrePointMap₃ σ l (psiL L l w) →
    ∀ L'' : PeriodPair, IsLatticeAdjoin Ls L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def G1b : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), ModRel N x y → ModRel N (σ x) (σ y)

def G1c : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, IsLatticeAdjoin L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def G1 : Prop := G1a ∧ G1b ∧ G1c

def G2 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (IsogenyEstimate.Leg (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          mapFix σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        IsogenyEstimate.StableCyclic (IsogenyEstimate.Leg l) N

def LegendreParameterDegree : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def G3stab : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, IsLatticeAdjoin L L' w →
      ZilberPinkModularCurves.P.latticeJInvariant L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          mapFix σ l (hF l hl) (psiL L l w) ∈ AddSubgroup.zmultiples (psiL L l w)

def LegendreParameterJ : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), IsogenyEstimate.TranscendenceArgument.IsLeg W l' →
      (IsogenyEstimate.Leg l').c₄ ^ 3 / (IsogenyEstimate.Leg l').Δ = algebraMap K (AlgebraicClosure K) W.j

def LegendreNoCM : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ IsCMValue ((IsogenyEstimate.Leg (l : ℂ)).c₄ ^ 3 / (IsogenyEstimate.Leg (l : ℂ)).Δ) → NoCMLat (IsogenyEstimate.Leg l)

def IsogenyEstimateNoCMLattice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), IsogenyEstimate.TranscendenceArgument.IsLeg W l → NoCMLat W → IsogenyEstimate.StableCyclic W N →
      N ≤ IsogenyEstimate.TranscendenceArgument.isogenyEstimateParam (Module.finrank ℚ K) (IsogenyEstimate.hgt l) N ^ 90

def G3top : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      NoCMLat W → IsogenyEstimate.StableCyclic W N →
        (N : ℝ) ≤ 6 * IsogenyEstimate.isogenyEstimateConstant ^ 2 *
          (2 * IsogenyEstimate.kIE * (IsogenyEstimate.IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) ^ (IsogenyEstimate.k1 + 2)) ^ (2 * IsogenyEstimate.kIE)

def G3 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMValue x → ModRel N x y →
        (N : ℝ) ≤ X1 A B (Module.finrank ℚ F)

def QuadraticPointRationality : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ UpperHalfPlaneSet₅ → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → modularJComplex₂ τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ modularJComplex₂ ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def CMCyclicSubgroupStable : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        mapFix σ l (hF l hl) (psiL L l w) ∈ AddSubgroup.zmultiples (psiL L l w)

def QuadraticPointHeightBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ F0 : IntermediateField ℚ ℂ, FiniteDimensional ℚ F0 → ∀ (τ0 : ℂ) (b c : ℤ), τ0 ∈ UpperHalfPlaneSet₅ →
      τ0 ^ 2 + (b : ℂ) * τ0 + (c : ℂ) = 0 → modularJComplex₂ τ0 ∈ F0 →
      (∃ r ∈ F0, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ F0 : ℝ)) *
            (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) : ℝ) ^ IsogenyEstimate.k1 + C) ^ 4

def G4 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → IsCMValue x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ X2 A B (Module.finrank ℚ F) C ∧ ModRel N x x

def LargeOrbitImplication : Prop := G3 → G4 → ZilberPinkModularCurves.LargeGaloisOrbits

def BlockG : Prop :=
  G1 ∧ G2 ∧ LegendreParameterDegree ∧ G3stab ∧ LegendreParameterJ ∧ LegendreNoCM ∧ IsogenyEstimateNoCMLattice ∧ G3top ∧ G3 ∧
    QuadraticPointRationality ∧ CMCyclicSubgroupStable ∧ QuadraticPointHeightBound ∧ G4 ∧ LargeOrbitImplication

def BlockG_given : Prop := ZilberPinkModularCurves.C.G0 → ZilberPinkModularCurves.P.J1 → ZilberPinkModularCurves.P.J3 → ZilberPinkModularCurves.J.J5 → BlockG

theorem isLatticeAdjoin_zero (L : PeriodPair) : IsLatticeAdjoin L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem modRel_ringHomId (N : ℕ) (x y : ℂ) (h : ModRel N x y) :
    ModRel N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem legendrePointMap_zero (σ : ℂ →+* ℂ) (l : ℂ) : legendrePointMap₃ σ l 0 = 0 := map_zero _

theorem X2_nonneg (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ X2 A B d C := by
  unfold X2
  positivity

end

end ZilberPinkModularCurves.G
