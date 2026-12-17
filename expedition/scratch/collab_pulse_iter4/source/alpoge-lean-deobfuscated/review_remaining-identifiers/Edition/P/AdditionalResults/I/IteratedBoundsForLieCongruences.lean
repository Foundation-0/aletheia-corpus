/- Reading edition
Bounds iterates of an auxiliary growth map, controls an auxiliary index by the second
iterate of the growth function, and uses this to prove a divisibility statement for
integer matrices against rational Lie subalgebras.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.M.MatrixTraceDivisibilityBounds

set_option autoImplicit false
namespace GrowthBounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace HasBoundedEqualityExpansion

theorem le_iterate2 {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (addThreePowFour^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.discriminant_estimates_le_bound).pow Le.discriminant_estimates_le_bound

theorem aux_le_E_two {R N : ℕ} (hR : ScaleAtLeast65536 R) (hN : N ≤ R) : traceDivisibilityExponent N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.pairSub hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.discriminant_estimates_le_bound).mul ((Le.mul Le.discriminant_estimates_le_bound (a 0)).add Le.discriminant_estimates_le_bound)).add Le.discriminant_estimates_le_bound)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have hLeK : Le 7 R k := hk ▸ Le.mul Le.discriminant_estimates_le_bound ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.discriminant_estimates_le_bound)).mul
    ((a 2).mul (a 2))).add Le.discriminant_estimates_le_bound).add Le.discriminant_estimates_le_bound)
  have K : Le (4 + 3 * k + 1) R (matrixDegreeBound N) := hk ▸ (le_iterate2 s _).add Le.discriminant_estimates_le_bound
  have c : Le (4 + 3 * k + 1 + 4) R (traceDivisibilityExponent N) := ((Le.pow Le.discriminant_estimates_le_bound K).add (a _)).add ((K.add Le.discriminant_estimates_le_bound).pow Le.discriminant_estimates_le_bound)
  have hLeSum : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.discriminant_estimates_le_bound (Le.mul Le.discriminant_estimates_le_bound hLeK)).add Le.discriminant_estimates_le_bound).add Le.discriminant_estimates_le_bound
  exact ((c hR).trans (tower_mono_height (le_E_one_of_Le hR hLeSum.mono) R)).trans (tower_mono_base _ (le_E 1 R))

end HasBoundedEqualityExpansion

theorem lie_congruence_divisibility : TracePairingDivisibilityBound := fun ι _ _ R hR hι => by
  refine ⟨HasBoundedEqualityExpansion.traceDivisibilityExponent (Fintype.card ι), HasBoundedEqualityExpansion.aux_le_E_two hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := HasBoundedEqualityExpansion.reduction_main 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end GrowthBounds
