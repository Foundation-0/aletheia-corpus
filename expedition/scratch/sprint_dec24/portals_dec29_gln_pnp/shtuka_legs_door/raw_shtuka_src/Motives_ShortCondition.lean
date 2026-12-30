import Motives.AbelianVarieties.Shtukas.Shtuka.ShortConditionDefs
import Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Motives.AbelianVarieties.Shtukas.Chart.ShortDefs
import Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Motives.AbelianVarieties.Shtukas.Average.Defs
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter TensorProduct

instance hasShort [ShortTheorem] [HeightAverageLaws] [Chebotarev] (W : HeightedPlaceSystem) : HasShort W where
  short {I R O M _ _ _ _ _ _ _ _ V tr A x s n t y} hV hA hx hs hn ht box low ε hε := by
    have := hV.free
    have := hV.finite
    have := hV.nontrivial
    obtain ⟨e, g, hg⟩ := hA.exists_frame
    have fr := hg.mono fun _ h => h.1
    have hB := Frames.of fr
    have nz := hB.weight_ne_zero hV hx.toLarge
    have key := ShortTheorem.short W (w := fun i => (V i).weight (⋃ j, (V i).cls e (g i j)) (x i)) e
      (fun i j => (V i).ρ (g i j)) (fun i v => (V i).ρ v.frob) hn ht box low.light (.of_forall hs)
      (fr.mono fun _ h => h.span) ?_ ?_ ?_ ε hε
    · filter_upwards [key, hg, hB.weight_d hV hx.toLarge] with i k hg d
      rw [W.size_quot_sq, Res.index_ker_down R _ (ht i), Nat.cast_pow, Real.log_pow,
        Module.finrank_tensorProduct] at k
      simp only [Preworld.avg, d] at k
      rw [← hg.2] at k
      refine le_trans k (le_of_eq ?_)
      push_cast
      ring
    · filter_upwards [nz] with i nz k
      refine ⟨⟨(V i).ker k, (V i).isOpen_ker k⟩, fun σ hσ v hv => ?_⟩
      obtain ⟨w, m⟩ := (nz v).1 hv
      obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
      rw [Galois.mem_window] at w
      exact (Submodule.Quotient.eq _).2 ((V i).frob_smul_sub w.1 w.2.1 hσ m.1)
    · filter_upwards [nz] with i nz v hv
      obtain ⟨j, m⟩ := Set.mem_iUnion.1 ((nz v).1 hv).2
      exact ⟨(V i).isUnit m.1, j, m.2⟩
    · refine fun j => (hV.tendsto_law_cls hx.toLarge fr j).congr' ?_
      filter_upwards [nz] with i nz
      refine measureReal_congr ((ae_withDensity_iff (Weight.simple _).loc.measurable.ennreal_ofReal).2
        (.of_forall fun v hv => ?_))
      obtain ⟨k, m⟩ := Set.mem_iUnion.1 ((nz v).1 fun z => hv (by simp [z])).2
      exact propext (and_iff_right m.1)

end ShtukaTheory.Shtuka
