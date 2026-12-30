import GaussianModel.Foundations.Curve.Defs
import GaussianModel.Foundations.CurveSquare.Smoothing.Basic

namespace GaussianFoundations
open Lin.Sub

class Rigidity : Prop where
  out {Z : Flow} {L K : Lin} [World L] [Sheaves L] [Places L] [World K] [Sheaves K] (c : Curve L Z) (ψ : Emb L K) (A : Z → K.Sub Unit) :
    Rules.SmoothingHypothesisPrice K → (∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), ψ (perm g X) = perm g (ψ X)) →
    (∀ {ι : Type} [Finite ι] (X : L.Sub ι), Neutral (ψ X)) → (∀ z, Bdl (A z)) → (∃ C, ∀ z, ht (A z) ≤ C * Z.exp z) → (∃ z, ht (A z) ≠ 0) →
    (∀ (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (X : L.Sub (Fin n × Unit)), c.C X →
      rk ((pi fun k => perm (g k) (A (z k))) ⊓ ψ X) = rk ((pi fun k => perm (g k) (c.A (z k))) ⊓ X)) →
    ∃ (C : Constants K) (σ : Sections C A), (∀ {ι : Type} [Finite ι] (Y : K.Sub ι), C Y ↔ ∃ X, c.C X ∧ ψ X = Y) ∧ ∀ z, On σ.sitesᶜ (A z)

end GaussianFoundations
