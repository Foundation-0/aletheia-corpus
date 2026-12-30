module
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Size
open MvPolynomial

def countDegree (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def countBound (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def ScaledRoot : Prop := ∀ (E : Based) (g : ℕ) (x : E.K), AlgOfSize g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, Bounded (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def ModByMonicBound : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, Bounded g (W.coeff i)) → ∀ j, Bounded ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def SiegelPoly : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, Bounded s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def MonicCountAt : Prop := ModByMonicBound → SiegelPoly →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, Bounded g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, Bounded (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → Exceptional (countBound g) z

def CountBoundLe : Prop := ∀ G G', Lift G G' → ∀ g, countBound g ≤ G' g

def CountOfStages : Prop := ScaledRoot → ModByMonicBound → SiegelPoly → MonicCountAt → CountBoundLe → CountOf

end AbcNumberFields.V.EffectiveHeightInequalities.Size
