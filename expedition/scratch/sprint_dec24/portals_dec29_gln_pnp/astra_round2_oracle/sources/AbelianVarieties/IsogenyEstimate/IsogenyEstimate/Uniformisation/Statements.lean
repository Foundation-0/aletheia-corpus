import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def LatticeCubicCurve (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def xL (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def yL (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def weierstrassParametrisation (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (xL L c z) (yL L z) then
    .some (xL L c z) (yL L z) h.2
  else 0

def latticeImageSubgroup (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (weierstrassParametrisation L c W '' (L'.lattice : Set ℂ))

def U1zero : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def U1G : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def U1scale : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def ExistsReducedLatticeBasis : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ Reduced L'

def U1 : Prop :=
  ∀ g2 g3 : ℂ, g2 ^ 3 ≠ 27 * g3 ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = g3 ∧ Reduced L

def LegendreUniformisation₂ : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, Reduced L ∧ shiftedWeierstrassCubic L (a2 l) = f l

def U2 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, weierstrassParametrisation L c (LatticeCubicCurve L c) (a + b) = weierstrassParametrisation L c (LatticeCubicCurve L c) a + weierstrassParametrisation L c (LatticeCubicCurve L c) b) ∧
    (∀ z : ℂ, weierstrassParametrisation L c (LatticeCubicCurve L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (weierstrassParametrisation L c (LatticeCubicCurve L c))

def U2a : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def U2b : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    weierstrassParametrisation L c (LatticeCubicCurve L c) z + weierstrassParametrisation L c (LatticeCubicCurve L c) (w - z) = weierstrassParametrisation L c (LatticeCubicCurve L c) w

def U2c : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    weierstrassParametrisation L c (LatticeCubicCurve L c) (a + b) = weierstrassParametrisation L c (LatticeCubicCurve L c) a + weierstrassParametrisation L c (LatticeCubicCurve L c) b

def U2d : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def U3a : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), shiftedWeierstrassCubic L (a2 l) = f l → L.lattice ≤ L'.lattice →
    Finite (latticeImageSubgroup L L' (a2 l) (Leg l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - a2 l / 3 =
          RatFunc.eval (RingHom.id ℂ) (xL L (a2 l) z) (V.VeluX₂ l (latticeImageSubgroup L L' (a2 l) (Leg l)))

def U3b : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), shiftedWeierstrassCubic L (a2 l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      yL L' z = yL L z *
        RatFunc.eval (RingHom.id ℂ) (xL L (a2 l) z) (ratFuncDeriv (V.VeluX₂ l (latticeImageSubgroup L L' (a2 l) (Leg l))))

def U3c : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), shiftedWeierstrassCubic L (a2 l) = f l → L.lattice ≤ L'.lattice →
    shiftedWeierstrassCubic L' (a2 l) = g l (latticeImageSubgroup L L' (a2 l) (Leg l))

def U3d : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), shiftedWeierstrassCubic L (a2 l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      ord l (latticeImageSubgroup L L' (a2 l) (Leg l)) = M.det.natAbs

def U3e : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def U3 : Prop := U3a ∧ U3b ∧ U3c ∧ U3d ∧ U3e

def U4a : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def EndomorphismOfLatticeMultiplier : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), shiftedWeierstrassCubic L (a2 l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (Leg l).toAffine.Point →+ (Leg l).toAffine.Point,
      (∀ z : ℂ, φ (weierstrassParametrisation L (a2 l) (Leg l) z) = weierstrassParametrisation L (a2 l) (Leg l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (Leg l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (Leg l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def U4c : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (Leg l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (Leg l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def U4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), IsLeg W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), shiftedWeierstrassCubic L (a2 (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → WeierstrassHasComplexMultiplication W

theorem latticeCubicCurve_eq_leg (L : PeriodPair) (l : ℂ) (h : shiftedWeierstrassCubic L (a2 l) = f l) :
    LatticeCubicCurve L (a2 l) = Leg l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [shiftedWeierstrassCubic, f, a2, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [LatticeCubicCurve, Leg, a2, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end IsogenyEstimate.TranscendenceArgument.U
