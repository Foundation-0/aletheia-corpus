import PCurvature.Hull.Single.Main
import PCurvature.Hull.Descent.Defs
import GaussianModel.Arakelov.Places.Main

noncomputable section
namespace PCurvatureTheory.Hull.Infinity
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground NumberField Real
open Arakelov.Places (Over powers Measures periods exists_fixes ae_measures ae_periods)
open GaussianVarieties.Pascal (galOf act_eq field_le translate translate_translate tendsto_translate)
open GaussianFoundations.Motives (GalQ)
variable [Ground] {F ι κ : Type} [Field F] [NumberField F] [Algebra F Qbar] [Finite ι] [Finite κ] {v : L.Place} {s ε : ℝ}

theorem no_atom {o : Over none v} (h : Measures o) (top : periods v = ⊤) {a : L.Map ι κ} (m : (KF F).HasMap a) (ne : s ≠ 0) (pos : 0 < ε) :
    ∃ t > s, (powers o).r t a ≤ (powers o).r s a + ε := by
  have lim : Tendsto log (𝓝 1) (𝓝 0) := by simpa using (continuousAt_log one_ne_zero).tendsto
  obtain ⟨l, u, ⟨l1, u1⟩, near⟩ := ((Metric.tendsto_nhds.1 ((tendsto_translate m.1).comp (lim.prodMk tendsto_const_nhds)) ε pos).and
    (lt_mem_nhds one_pos)).exists_Ioo_subset
  obtain ⟨p, mem, lt⟩ : ∃ p : ℚ, (p : ℝ) ∈ Set.Ioo l u ∧ s * p < s := by
    rcases ne.lt_or_gt with k | k
    · exact (exists_rat_btwn u1).imp fun p ⟨x, y⟩ => ⟨⟨l1.trans x, y⟩, by nlinarith⟩
    · exact (exists_rat_btwn l1).imp fun p ⟨x, y⟩ => ⟨⟨x, y.trans u1⟩, by nlinarith⟩
  obtain ⟨close, p0⟩ := near mem
  obtain ⟨z, e, fixes, fix⟩ := Single.exists_time (algebraMap F Qbar) top (log p)
  rw [exp_log p0] at e
  have bar : Kbar.HasMap a := field_le m.1
  have graph : ((act z).onMap a).graph = translate matrices (log p) 1 a.graph := by
    rw [PHom.graph_onMap _ bar, ← e, show log (modulus z) = z.1.toAdd from log_exp _]
    refine (act_eq _ m.1).trans ?_
    conv_rhs => rw [← m.2 (galOf z) fun x => by simpa [gal_eq] using fix x, translate_translate m.1]
    rw [zero_add, one_mul]
  obtain ⟨t, st, ts⟩ := exists_between ((lt_div_iff₀ p0).2 lt)
  have k := (h.multiplies fixes ⟨p, e⟩ bar ts).1
  rw [e, mul_div_cancel₀ _ p0.ne'] at k
  simp only [Function.comp, ← graph, Lin.Map.dist_graph] at close
  exact ⟨t, st, k.trans (((powers o).r_le_add_rk s _ a).trans (by linarith))⟩

structure Typical (w : InfinitePlace F) (o : Over none v) : Prop where
  le {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {s t} : (KF F).HasMap a → s < t → meanRk (algebraMap F Qbar) w s a ≤ (powers o).r t a
  leading {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {s ε} : (KF F).HasMap a → (powers o).r s a ≤ 0 → 0 < ε →
    ∃ C, Neutral.HasMap C ∧ (s ≠ 0 → C = 0) ∧ ∃ t > s, meanRk (algebraMap F Qbar) w t (a - C) ≤ ε

theorem exists_typical (w : InfinitePlace F) : ∃ (v : L.Place) (o : Over none v), Typical w o := by
  obtain ⟨v, single, above, meas, per⟩ := ((ae_single w).and <| (ae_above _ w).and <|
    ae_placesOver.2 <| ((ae_measures none).and ae_periods).mono fun _ h _ => h).exists
  have o := above.infinite
  refine ⟨v, o, fun m => (single _ m).1 _ _, fun {_ _ _ _ a s ε} m h pos => ?_⟩
  obtain rfl | ne := eq_or_ne s 0
  · simpa using (single a m).2 h ε pos
  obtain ⟨t, lt, le⟩ := no_atom (meas o) (per.1 none o) m ne pos
  obtain ⟨u, x, y⟩ := exists_between lt
  exact ⟨0, .zero, fun _ => rfl, u, x, by rw [sub_zero]; exact ((single a m).1 _ _ y).trans (le.trans (by linarith))⟩

end PCurvatureTheory.Hull.Infinity
