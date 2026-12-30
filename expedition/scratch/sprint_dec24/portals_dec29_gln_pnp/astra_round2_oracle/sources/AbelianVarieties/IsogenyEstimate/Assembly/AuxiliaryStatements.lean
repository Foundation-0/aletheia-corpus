import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.AssemblyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem one6_vel_eq_oneVelu {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) : G.projectiveSixVector (vel l C) = V.oneVelu l C := by
  funext i
  fin_cases i <;> rfl

def TwoTorsionFieldDegreeLe : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (TwoTorsionField W) ≤ 6 * Module.finrank ℚ K

def SymmetricSumMemTwoTorsionField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ TwoTorsionField W) → (∑ᶠ S ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T n), g.eval (xc S)) ∈ TwoTorsionField W

def F2L : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (RatAdjoinSimple lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.finitePlaceAbs v (ι lam) ≠ 1 ∨ Core.finitePlaceAbs v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          Cong w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.finitePlaceAbs w a ≤ 1 → Core.finitePlaceAbs w (s a - a) < 1)

def VeluCommutesFieldMap : Prop :=
  ∀ (Om Om' : Type) [Field Om] [Field Om'] [CharZero Om] [CharZero Om'] [DecidableEq Om]
    [DecidableEq Om'] (φ : Om →+* Om') (l : Om)
    (m : (Leg l).toAffine.Point →+ (Leg (φ l)).toAffine.Point),
    (∀ (x y : Om) (h : (Leg l).toAffine.Nonsingular x y),
        ∃ h' : (Leg (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      ord (φ l) (C.map m) = ord l C ∧ (∀ i, vel (φ l) (C.map m) i = φ (vel l C i)) ∧
        KernelXPolynomial (φ l) (C.map m) = (KernelXPolynomial l C).map φ ∧ V.gam (φ l) (C.map m) = φ (V.gam l C)

def VeluDataCommutesFieldMap : Prop :=
  ∀ (Om Om' : Type) [Field Om] [Field Om'] [CharZero Om] [CharZero Om'] [DecidableEq Om]
    [DecidableEq Om'] (φ : Om →+* Om') (l : Om)
    (m : (Leg l).toAffine.Point →+ (Leg (φ l)).toAffine.Point),
    (∀ (x y : Om) (h : (Leg l).toAffine.Nonsingular x y),
        ∃ h' : (Leg (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      (ord (φ l) (C.map m) = ord l C ∧ (∀ i, vel (φ l) (C.map m) i = φ (vel l C i)) ∧
        KernelXPolynomial (φ l) (C.map m) = (KernelXPolynomial l C).map φ ∧ V.gam (φ l) (C.map m) = φ (V.gam l C)) ∧
      sx (φ l) (C.map m) = φ (sx l C) ∧ t1 (φ l) (C.map m) = φ (t1 l C) ∧
        t2 (φ l) (C.map m) = φ (t2 l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def TorsionFieldDescent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ fr : Frame W,
      NumberField (FrameNormalClosure fr T) ∧ IsGalois ℚ (FrameNormalClosure fr T) ∧ (∀ x ∈ TwoTorsionField W, x ∈ FrameNormalClosure fr T) ∧
      ∀ fr' ∈ ({fr, fr.swapZeroOneFrame, fr.swapOneTwoFrame} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ FrameNormalClosure fr T) (TL : (Leg (⟨fr'.lam, hl⟩ : FrameNormalClosure fr T)).toAffine.Point),
          addOrderOf TL = N ∧ ((xc TL : FrameNormalClosure fr T) : AlgebraicClosure K) = xc (fr'.pt T) ∧
            ((yc TL : FrameNormalClosure fr T) : AlgebraicClosure K) = yc (fr'.pt T)

def F1a : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.swapZeroOneFrame, fr.swapOneTwoFrame} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (TwoTorsionField W)), Core.finitePlaceAbs v (2 * (N : TwoTorsionField W)) = 1 →
        Core.finitePlaceAbs v fr'.lamInTwoTorsionField < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α) ≠ 0 ∧ ∃ hγ : V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α) ∈ TwoTorsionField W,
          Core.finitePlaceAbs v (⟨V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α), hγ⟩ : TwoTorsionField W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            hgt (V.gam fr'.lam (fr'.CyclicSubgroupTorsion N T α)) ≤ 2 * hgt fr'.lam + 20 * Real.log (2 * N)

def F1b : Prop :=
  F1a → G.G7a → G.G8 → G.RadSum → G.NormSum → G.FinPlace → G.FinitePlaceAbsFacts → G.HeightOneSubAndInv → LegendreRadicalBound

def F2core : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    Setting W N T → 5 ≤ N → ∀ (fr : Frame W) (Kk : ℕ), 1024 ≤ Kk →
      hgt fr.lam ≤ (Core.PowerBoundConstant Kk : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.PowerBoundConstant Kk : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.PowerBoundConstant Kk < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (RatAdjoinSimple fr.lamInTwoTorsionField) ∧
            ∀ v : HeightOneSpectrum (𝓞 (TwoTorsionField W)), (p : 𝓞 (TwoTorsionField W)) ∈ v.asIdeal →
              v.valuation (TwoTorsionField W) fr.lamInTwoTorsionField = 1 ∧ v.valuation (TwoTorsionField W) (1 - fr.lamInTwoTorsionField) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (TwoTorsionField W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ))

def F2b : Prop := F2core → F2 → TorsionFieldDescent → G.RadSum → G.FinitePlaceAbsFacts → HeightOrRootDiscriminantBound

def FrameHeightBoundOfAbc : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbcPoly A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
      Setting W N T → IsogenyBoundConstant A B (Module.finrank ℚ K) ^ k1 < N → ∀ fr : Frame W,
        fr.H ≤ (IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) * (Core.PowerBoundConstant (IsogenyBoundConstant A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def FrameHeightBoundAssembly : Prop := TwoTorsionFieldDegreeLe → G.RadicalFieldExtensionLe → G.RadSum → LegendreRadicalBound → HeightOrRootDiscriminantBound → FrameHeightBoundOfAbc

def F3b : Prop := G.JInvariantHeightBound₂ → FrameHeightBoundOfAbc → CyclicSubgroupBoundOfAbc

end

end IsogenyEstimate.F
