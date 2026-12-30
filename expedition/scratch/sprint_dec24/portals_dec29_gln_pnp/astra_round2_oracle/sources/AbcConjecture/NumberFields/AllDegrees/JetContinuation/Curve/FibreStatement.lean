import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

def FibrePairSum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ),
    IsFrameRule ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (Witt p)) (j : Fin n) (N N' s : Witt p), Unif (fun ω α => Z α ω) → IsFrame w →
      IsUnit (N - N') →
      ξ Z (planeShear N w) (planeWeight j) ⊞₂ ξ Z (planeShear N' w) (planeWeight j) = ξ Z (planeShear s w) (pairWeight j)

def FibreGram : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ),
    IsFrameRule ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (Witt p)) (j : Fin n), Unif (fun ω α => Z α ω) → IsFrame w →
      nrm (ξ Z w (planeWeight j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      ip (ξ Z w (planeWeight j)) (ξ Z w (pairWeight j)) = 2 * nrm (ξ Z w (planeWeight j)) ^ 2 - κ ∧
      ip (ξ Z w (pairWeight j)) (ξ Z w (pairWeight j)) + 4 * nrm (ξ Z w (planeWeight j)) ^ 2 -
        4 * ip (ξ Z w (planeWeight j)) (ξ Z w (pairWeight j)) = 2 * κ

def ConeFibre : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * nrm z ^ 2 - κ ≤ ip h z → dist h V ≤ c * nrm z → ip z V = 2 * nrm z ^ 2 - κ →
    ip V V + 4 * nrm z ^ 2 - 4 * ip z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def CurveLabels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ),
    IsFrameRule ζ ξ κ → CurveLaw ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (Witt p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : Witt p),
      Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : Witt p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * nrm (ξ Z (planeShear s w) (planeWeight j)) ^ 2 - κ ≤
        ip (hS p (fun v => ptK (N v : ZMod p)) (fun v => c v • ξ Z (planeShear (N v : Witt p) w) (planeWeight j))
          (residuePoint s)) (ξ Z (planeShear s w) (planeWeight j))

def StrongPairBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : Witt p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, nrm (u v.succ.succ)

def FibreLawOfParts : Prop := FibrePairSum → FibreGram → ConeFibre → CurveLabels → StrongPairBound → FibreLawOf

end AbcNumberFields.DegreeFree.Continued.Curve
