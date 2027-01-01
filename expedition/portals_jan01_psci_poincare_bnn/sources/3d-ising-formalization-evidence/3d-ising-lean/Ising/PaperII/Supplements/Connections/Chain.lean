import Ising.PaperII.Arithmetic.CyclotomicNorms.Int
import Ising.PaperII.Pressure.Uniqueness.Main
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Arithmetic.Reconstruction.Main
import Ising.PaperII.Arithmetic.Folding.Boundary

set_option autoImplicit false

/-!
# Paper II: the main result as one chain

The theorem below joins the links of the main result, so that the kernel checks that each link is
about the same objects as the next one: the Kummer trace on the torus, the cyclotomic norms, the
thermal factor, the thermodynamic limit of the pressure and the uniqueness of the coefficients.
Statement and proof by the third independent reader of 2026-12-17, as a check of the chain.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **The chain of the main result.** The only input is that, for every side `L`, the integer
polynomial `Q L` is the normalized Kummer trace on the torus of side `L` (`p2L_kummerTrace`; by
`p2L_kummer_iff` this holds exactly for `Q_V(t, y)`, `V = L³`). Then there are integer polynomials
`B_n` with the following properties.

1. `deg B_n ≤ 2n`, and for every `L > 2n` the coefficients of the cyclotomic norms of that same
   `Q L` give `(1 - y)^n B_n(y) = ½ binom(2n, n) - V⁻¹ Σ_{m=1}^n binom(2n, n+m) [t^m] 𝒞_m`.
2. For every `0 < y ≤ 1`, `y = e^{-4K}`, and every real `h`,
   `L⁻³ log Z_V → log(2 cosh h) - ¾ log y - Σ_{n ≥ 1} (B_n(y)/n) ((1 - y)/(4 cosh² h))^n`.
3. For `0 < y < 1` the coefficient extraction recovers `B_n(y)` from every analytic representation
   `F` of the pressure. -/
theorem p2Z_main_chain (Q : ∀ L : ℕ, [NeZero L] → (ℤ[X])[X])
    (hQ : ∀ (L : ℕ) [NeZero L], p2L_kummerTrace L (Q L)) :
    ∃ B : ℕ → ℤ[X],
      (∀ n : ℕ, 1 ≤ n → (B n).natDegree ≤ 2 * n ∧ ∀ (L : ℕ) [NeZero L], 2 * n < L →
        p2B_iota ((1 - X) ^ n * B n) = ((Nat.choose (2 * n) n : ℕ) : RatFunc ℚ) / 2 -
          ((L : RatFunc ℚ) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
            ((Nat.choose (2 * n) (n + m) : ℕ) : RatFunc ℚ) *
              (p2B_cycPoly (RatFunc ℚ) ((Q L).map p2B_iota) m).coeff m) ∧
      (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
        Tendsto (fun L : ℕ ↦ Real.log (exAH_Z (L + 1) (-(1 / 4) * Real.log y) h) /
            ((L + 1 : ℕ) : ℝ) ^ 3) atTop
          (𝓝 (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
            ∑' n : ℕ, aeval y (B (n + 1)) / ((n : ℝ) + 1) *
              ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 → ∀ F : ℂ → ℂ, p2D_IsRep y F → ∀ n : ℕ, 1 ≤ n →
        p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F) n = ((aeval y (B n) : ℝ) : ℂ) := by
  refine ⟨exAE_B, fun n hn ↦ ?_, fun y hy h ↦ ?_, p2D_pressure_uniqueness.2.1⟩
  · obtain ⟨h1, h2, h3, -⟩ := p2F_cor_zero.2.2.1 n hn
    refine ⟨h3, fun L _ hL ↦ ?_⟩
    rw [← h2, (p2L_kummer_iff L (Q L)).1 (hQ L)]
    exact h1 L hL
  · rw [← p2F_pressureintro.2.1 y hy h]
    exact p2F_pressureintro.1 y hy h

end Ising3D
