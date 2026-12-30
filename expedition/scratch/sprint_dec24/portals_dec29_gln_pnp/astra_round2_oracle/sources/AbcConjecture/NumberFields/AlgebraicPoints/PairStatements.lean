import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Descent
import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.AlgebraicPoints.Statement

noncomputable section
namespace AbcNumberFields.Points
open MvPolynomial NumberField Module Height AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities AbcNumberFields.DegreeFree
open AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht tower)
open Fintype (card)

variable (E : ℕ → ℕ)

def QuotFrames : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * threshold (E g) F

def GradientBound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * threshold (E g) F

def FieldFrames (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : AbcVojtaHyperbolicity.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded g P T → DualTo P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.logJacobian (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : Point P.K F),
    QuotientsDefined (G g) P z → (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * threshold (E g) F

def QuotFramesOf : Prop := ScaleLossLaws → ∀ E, FramesWith E → QuotFrames fun g => E ((g + 1) ^ 3) + 1
def GradientBoundOf : Prop := ScaleLossLaws → ∀ E G, Monotone G → PlacesBoundWith G → QuotFrames E →
  GradientBound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def HypersurfaceOf : Prop := ScaleLossLaws → PolyDominatingIterateLaws → Leaf PlacesBoundWith → QuotFramesOf → GradientBoundOf →
  (FormsHeight fun g => 2 ^ (10 * (g + 2) ^ 3)) → FramesTower →
  VojtaExplicitBounds.HypersurfaceWith fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)
def FieldFramesOf : Prop := ∀ E a G G', Step a G G' → PairCalculus G → QuotFrames E →
  FieldFrames (fun g => E (2 * (g + 1) ^ 4)) G'
def VojtaDualOf : Prop := ScaleLossLaws → PolyDominatingIterateLaws → Charts.SumOverPlaces → Charts.CountOverPlaces → Leaf PairCalculus →
  Leaf KernelMinor → EtaleParametersOf → PairPointOf → BoundsOfCoverQuotOf → FieldFramesOf → QuotFramesOf → FramesTower →
  VojtaExplicitBounds.VojtaDualWith fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)
def TermsOf : Prop := ScaleLossLaws → QuotFramesOf → FramesTower → VojtaExplicitBounds.TermsWith fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)

end AbcNumberFields.Points
