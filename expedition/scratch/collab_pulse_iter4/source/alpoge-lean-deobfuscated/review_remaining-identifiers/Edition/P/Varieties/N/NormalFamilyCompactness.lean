/- Reading edition
Derives compactness of normal families from the standing conjecture package, using a base
comparison condition that produces a relative dimension gain together with control from
three further iterates.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.H.HolomorphicGraphUniformBounds

open MeasureTheory Metric Filter Topology ArithmeticCore ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2
open HolomorphicGraphBounds

theorem normal_family_compactness : ExplicitEstimateStatements → NormalFamilyCompactness := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, hSpec, m, tb⟩ := z.baseComparison n Z
  obtain ⟨-, s2, hNonempty⟩ := z.exists_local_sheets_of_covering n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := hNonempty.exists
  have gp : ∀ a, ∀ q ∈ Z.periodPoints2, 0 < Z.scaledEvalPower a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have hTb := fun p (hp : p ∈ Z.periodPoints2) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.pointwiseInput (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have hGp := gp a' _ (m q hq).1
    obtain ⟨r, hrPos, B, hB⟩ := hb _ t s _ (mem_ball_self hGp)
    exact exists_ball_eventually_differentiableOn_and_norm_le (o.mem_nhds hq) hSpec.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self hGp) e) hGp hrPos (fun i => hh i _ t s)
      (fun i => ((z.pointwiseInput n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (differentiableOn_cons s.2.1) fun ξ hξ => (hTb _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (hTb p hp).1
  simpa only [(hTb p hp).2, Fin.tail_cons] using this

end ProjectiveVarieties2
