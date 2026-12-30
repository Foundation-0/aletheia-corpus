import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Defs

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations MvPolynomial NumberField UniformInequality

def BalancedElementHyp : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, placeRadius F * N w ≤ w u ∧ w u ≤ 3 * placeRadius F * N w

def BalancedMultiple : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ IsBalancedAt (u * v) (Real.exp (logNorm u))

def BalancedLaws : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ placeRadius F * c → IsBalancedAt x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * placeRadius F * c ∧
    Real.log (placeRadius F * c) ≤ logNorm x ∧ logNorm x ≤ Real.log (3 * placeRadius F * c)

def BalancedPick : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm u ≤ logNorm U ∧
    lh U ≤ lh u + Real.log (9 * placeRadius F) ∧ lh V ≤ lh u + Real.log (9 * placeRadius F) ∧
    lh M ≤ Real.log (9 * placeRadius F ^ 2) ∧ logNorm M ≤ Real.log (9 * placeRadius F ^ 2)

def ThresholdNumbers : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    threshold (balanceBound B k) F ≤ J →
    2 ≤ placeRadius F ∧ 0 < J ∧ threshold (B (balancedDegreeBound k)) F ≤ 2 * J ∧
    (B (balancedDegreeBound k) : ℝ) * Real.log (9 * placeRadius F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * placeRadius F ^ 2) ≤ J ∧ Real.log (9 * placeRadius F) ≤ J / 4

end AbcNumberFields.DegreeFree.Homog.Balance
