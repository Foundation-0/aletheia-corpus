/- Reading edition
Derives the Frobenius–Hodge frame divisibility property from a general-position hypothesis
by applying a previously proved curve-point lemma and a transfer result.
-/

import P.PureShimura.C.CoreDiagonalScalingSetup
import P.PureShimura.W.WeightBlockTruncationAndFrobeniusIterates

set_option autoImplicit false
namespace PureShimura2.FrobeniusChartsAndTransfer
theorem localShiftPoint (fiberWitnesses : LatticeModel.boundedFiberWitnesses) : FrobHodgeFrameDivisibility := fun s => by
  obtain ⟨c, -, hc⟩ := LatticeModel.TriBits.curve_point_gives_solution s.hH.1
  refine (FrobeniusLiftNormalForm.exists_bound_large_primes_good_reduction fiberWitnesses s c).imp fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu hCond hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, hLiftEq, e2⟩ := FrobeniusLiftNormalForm.reduce2 ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := FrobeniusLiftNormalForm.tailComplementSum_iff_exists.1 hCond
  obtain ⟨x, hx, g, hg, hEqLift⟩ := co O j φ N Γ₀ w P M L up (FrobeniusLiftNormalForm.tailComplementSum_iff_exists.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, FrobeniusLiftNormalForm.mul_mem17 hLiftEq.1 hg, by rw [e2, hEqLift, mul_assoc]⟩
end PureShimura2.FrobeniusChartsAndTransfer
