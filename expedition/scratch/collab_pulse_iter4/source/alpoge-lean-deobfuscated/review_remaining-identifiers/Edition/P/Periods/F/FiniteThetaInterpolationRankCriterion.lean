/- Reading edition
Defines translated torsion values and a decidable theta interpolation criterion combining
a primitive root condition, nonvanishing on congruence classes, and equality of minor
ranks.
-/

import P.Periods.E.EffectiveThetaConstantLocusCriteria
import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Finset Matrix Transcendence.K HeightConstants

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def minorRank2 {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def ModEqPair (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (ModEqPair q x y) := by
  unfold ModEqPair
  infer_instance

variable {M : ℕ} (ζ : R) (y : LayeredIndex (Fin g) M → R)

def twistedThetaSum (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with ModEqPair M (l + u) (PiIExponential.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((PiIExponential.up r).1 ⬝ᵥ q' - (PiIExponential.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def gramConstrainedSum {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → LayeredIndex (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (PiIExponential.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (PiIExponential.up (μ j)).2) % M ^ 2).toNat)

def IsAlgebraicThetaNull : Prop :=
  let D := algebraic_dependence_degree (thetaLocusComplexityBound g M)
  let zeta := gramConstrainedSum (g := g) (M := M) (D := D) (t := thetaLocusComplexityBound g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : LayeredIndex (Fin g) 4, ∃ b, ModEqPair (M / 2) (PiIExponential.up b) ((M / 4) • PiIExponential.up a) ∧ y b ≠ 0) ∧
      minorRank2 (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) zeta) =
        minorRank2 zeta

instance : Decidable (IsAlgebraicThetaNull ζ y) := by
  unfold IsAlgebraicThetaNull
  infer_instance

end PeriodLatticeRealization.PeriodEncodingEnumeration
