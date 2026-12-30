import PCurvature.Basic.ZeroCurvature
import PCurvature.ZeroEstimate.Liouville.MonomialCounts
import PCurvature.ZeroEstimate.Liouville.Rank
import PCurvature.ZeroEstimate.Liouville.Values
import PCurvature.ZeroEstimate.FrobeniusAntecedent.Main

namespace PCurvatureTheory.Zero
open Polynomial Filter Module Real
variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype τ] {S : Sys F ι} {B : τ → Matrix ι ι F[X]}

theorem estimate (φ : F →+* ℂ) (flat : S.Flat) (irred : S.Irred) (tame : S.Tame) (eff : Effective S B) {n : ℕ} (hn : 0 < n) :
    ∃ c > (0 : ℝ), ∀ᶠ w : ℕ in atTop, ∃ k₀ : ℕ, ∀ H : ℝ, ∃ L : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ Φ : Set ((Fin n → Fin (w * N)) → F), (∀ ℓ ∈ Φ, Hull.Low (exp (H * N)) ℓ) →
        (∀ k ≤ k₀, ∃ I : Submodule ℂ (Mon τ k → ℂ), finrank ℂ I + Fintype.card (Mon (Fin (2 * n - 1)) k) ≤ Fintype.card (Mon τ k) ∧
          ∀ v ∈ values S B Φ N, ∀ γ : Mon τ k, ∃ z ∈ I, ∀ α : Mon τ k,
            ‖φ ((MvPolynomial.monomial γ.1 1 * v).coeff α.1) - z α‖ ≤ exp (-L * N)) →
        finrank F (Submodule.span F Φ) ≤ (1 - c) * (w * N : ℝ) ^ n := by
  obtain ⟨c, hc, h⟩ := exact_estimate flat irred tame eff hn
  refine ⟨c, hc, h.mono fun w ⟨k₀, h⟩ => ⟨k₀, fun H => ?_⟩⟩
  let κ := Σ N : ℕ, {Φ : Set ((Fin n → Fin (w * N)) → F) // ∀ ℓ ∈ Φ, Hull.Low (exp (H * N)) ℓ}
  have (k : ℕ) := Tempered.finrank_le φ (N := fun i : κ => i.1)
    (x := fun i (p : values S B i.2.1 i.1 × Mon τ k) (α : Mon τ k) => (MvPolynomial.monomial p.2.1 1 * p.1.1).coeff α.1) fun α => by
      simp only [MvPolynomial.coeff_monomial_mul', one_mul]
      exact (Tempered.pick (fun γ : Mon τ k => Tempered.values flat.isG (fun p : Σ i : κ, values S B i.2.1 i.1 × Mon τ k => p.1.2.1)
        (·.1.2.2) (·.2.1.2) (α.1 - γ.1)) (·.2.2)).ite _
  obtain ⟨L, hL⟩ := ((Set.finite_Iic k₀).eventually_all.2 fun k _ => this k).exists
  refine ⟨L, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with N h pos Φ low near
  refine h Φ fun k hk => (Mon.pow_le_card (by omega) k).trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨I, dim, near⟩ := near k hk
  have := (Mon.card_le (values S B Φ N) k).trans (Nat.add_le_add_left (hL k hk ⟨N, Φ, low⟩ pos I fun p => near _ p.1.2 p.2) _)
  omega

end PCurvatureTheory.Zero
