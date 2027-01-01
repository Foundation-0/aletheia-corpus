import Ising.PaperII.ClosedForms.Criteria.ThreePoles

/-!
# Moving-pole readouts of the cavity function: definitions

Task `ISING-MOVING-POLE-NOGO-001` (hand-off of 2 December 2026) writes the cavity function
`B̂(t)`, `t = tanh K`, of the isotropic zero-field simple-cubic Ising model as a sum of moving
poles, `B̂ = Σ_j λ_j / (1 + t² λ_j)`, and asks which classes of parameters `λ_j` can be excluded.
In the library `B̂` is `compactB_Bz` (`CompactBNoGo.lean`; `z · B̂ = H = F'`).

This file fixes the readout relation in a form without division.

* `movPole_Readout lam B`: `(Π_j (1 + z² λ_j)) B = Σ_j λ_j Π_{i ≠ j} (1 + z² λ_i)`.
* `movPole_readout_iff`: since every `1 + z² λ_j` is a unit of `ℂ⟦z⟧`, this is
  `B = Σ_j λ_j (1 + z² λ_j)⁻¹`.
-/

set_option autoImplicit false

open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- The moving-pole readout with parameters `λ_j ∈ ℂ⟦z⟧`, cleared of denominators:
`(Π_j (1 + z² λ_j)) B = Σ_j λ_j Π_{i ≠ j} (1 + z² λ_i)`. Repeated parameters are allowed. -/
def movPole_Readout {m : ℕ} (lam : Fin m → ℂ⟦X⟧) (B : ℂ⟦X⟧) : Prop :=
  (∏ j, (1 + PowerSeries.X ^ 2 * lam j)) * B =
    ∑ j, lam j * ∏ i ∈ Finset.univ.erase j, (1 + PowerSeries.X ^ 2 * lam i)

/-- The denominators `1 + z² λ` have constant coefficient one. -/
theorem movPole_constantCoeff_denominator (l : ℂ⟦X⟧) :
    PowerSeries.constantCoeff (1 + PowerSeries.X ^ 2 * l) = 1 := by
  simp

/-- **The readout as a sum of poles.** The cleared relation `movPole_Readout lam B` holds if and
only if `B = Σ_j λ_j (1 + z² λ_j)⁻¹`. -/
theorem movPole_readout_iff {m : ℕ} (lam : Fin m → ℂ⟦X⟧) (B : ℂ⟦X⟧) :
    movPole_Readout lam B ↔ B = ∑ j, lam j * (1 + PowerSeries.X ^ 2 * lam j)⁻¹ := by
  have hu : ∀ j, (1 + PowerSeries.X ^ 2 * lam j) * (1 + PowerSeries.X ^ 2 * lam j)⁻¹ = 1 :=
    fun j ↦ PowerSeries.mul_inv_cancel _ (by simp)
  have hD : (∏ j, (1 + PowerSeries.X ^ 2 * lam j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h ↦ by
      have := congrArg PowerSeries.constantCoeff h
      simp at this
  have hsum : (∏ j, (1 + PowerSeries.X ^ 2 * lam j)) *
      ∑ j, lam j * (1 + PowerSeries.X ^ 2 * lam j)⁻¹ =
        ∑ j, lam j * ∏ i ∈ Finset.univ.erase j, (1 + PowerSeries.X ^ 2 * lam i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    linear_combination (lam j * ∏ i ∈ Finset.univ.erase j, (1 + PowerSeries.X ^ 2 * lam i)) * hu j
  unfold movPole_Readout
  constructor
  · intro h
    exact mul_left_cancel₀ hD (h.trans hsum.symm)
  · intro h
    rw [h, hsum]

end

end Ising3D
