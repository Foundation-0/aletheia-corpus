import PCurvature.Hull.Words.Defs

namespace PCurvatureTheory.Hull
open NumberField Polynomial

variable {F R : Type} [Field F] [NumberField F] [CommRing R] {σ κ κ' : Type} [Fintype σ] [Fintype κ]

structure Digits (D : F) (r : ℝ) (A : Matrix κ' κ F) : Prop where
  nonneg : 0 ≤ r
  integral (q p) : IsIntegral ℤ (D * A q p)
  sum_le (q) : ∑ p, house (A q p) ≤ r

def Alike [DecidableEq κ] (D : F) (r : ℝ) (A B : Matrix κ κ F) : Prop :=
  ∃ d : (Matrix κ κ F)ˣ, A = d * B ∧ Digits D r d.val ∧ Digits D r d⁻¹.val

noncomputable def disc (M : ℕ) (a ρ : σ → R) : Matrix (σ → Fin M) (σ → Fin M) R :=
  .of fun q p => ∏ s, ((C (a s) + C (ρ s) * X) ^ (p s).1).coeff (q s)

def Grid (K M : ℕ) (cut : ℕ × ℕ → ℕ) : Prop := ∃ n r, r < n ∧ M = K * n + r ∧ ∀ c, cut c = c.1 * n + c.2 * r

def grid (K M : ℕ) (c : ℕ × ℕ) : ℕ := c.1 * (M / K) + c.2 * (M % K)

end PCurvatureTheory.Hull
