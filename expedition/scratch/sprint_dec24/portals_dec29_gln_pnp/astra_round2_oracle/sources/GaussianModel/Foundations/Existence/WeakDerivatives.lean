import GaussianModel.Foundations.Existence.FlatBundles

namespace GaussianFoundations.Existence
open MeasureTheory

structure HasWeakDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set ℂ) (v : ℂ → E) (D : ℂ → ℂ →L[ℝ] E) : Prop where
  integrable : IntegrableOn v U
  integrable_deriv : IntegrableOn D U
  parts {φ : ℂ → ℝ} (e : ℂ) : ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ t, fderiv ℝ φ t e • v t = -∫ t, φ t • D t e

class Gleason (G : Type) extends Group G, MetricSpace G, MeasurableSpace G, IsTopologicalGroup G, CompactSpace G, BorelSpace G where
  [left : IsIsometricSMul G G]
  [right : IsIsometricSMul Gᵐᵒᵖ G]
  escape : ∃ C, ∀ g : G, g ≠ 1 → ∃ j : ℕ, j * dist g 1 ≤ C ∧ 1 < dist (g ^ j) 1

attribute [instance] Gleason.left Gleason.right

end GaussianFoundations.Existence
