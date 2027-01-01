import Ising.Shared.Anisotropic.Poles.FirstPole
import Ising.Shared.Strips.Slices.SlicePole
import Ising.Shared.Consequences.DifferentialEquations.Slices

/-! # The first cyclotomic pole of the transverse expansion -/

set_option autoImplicit false

noncomputable section

open scoped PowerSeries Polynomial LaurentSeries

namespace Ising3D

/-- **Proposition A.1.**
One pair of rational families realizes all the slices and their antidiagonal sums.
At every primitive root of order `r ≥ 2`, each slice of total order below `2r − 1` is
regular, while the sum of order `2r − 1` has a simple pole. -/
theorem first_cyclotomic_pole :
    ∃ (R : ℕ → ℕ → RatFunc ℚ) (T : ℕ → RatFunc ℚ),
      (∀ j k, (R j k : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) ∧
      (∀ n, (T n : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) ∧
      (∀ n, T n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, R p.1 p.2) ∧
      ∀ (r : ℕ), 2 ≤ r → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
        (∀ j k, j + k < 2 * r - 1 → R j k ∈ regAt ζ) ∧
        (∀ n, n < 2 * r - 1 → T n ∈ regAt ζ) ∧
        T (2 * r - 1) ∉ regAt ζ ∧
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * T (2 * r - 1) ∈ regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * T (2 * r - 1)) ≠ 0 := by
  choose R hR using slice_htFreeEnergy_rational
  choose T hT using transverseCoeff_rational
  refine ⟨R, T, hR, hT, ?_, ?_⟩
  · intro n
    apply coe_ratFunc_injective
    dsimp only
    rw [hT n, transverseCoeff_eq_transSlice, transSlice, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ => (hR p.1 p.2).symm
  · intro r hr ζ hζ
    obtain ⟨reg, pole⟩ := comb_transverseCoeff_first_pole hr hζ
    exact ⟨fun j k hjk => slice_htFreeEnergy_regAt hζ (by omega) _ (hR j k),
      fun n hn => reg n hn _ (hT n), pole _ (hT _)⟩

end Ising3D

end
