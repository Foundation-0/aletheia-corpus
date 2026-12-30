module

public import AbcConjecture.Foundations.HadamardValuedLattices.Filtration
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.PlaneMeasures
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AbcFoundations.FilDistance
open ValLat RkLat
variable {L : Type*} [RkLat L]

theorem anti_val_inf (S : L) (x : Fil L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => val_mono (inf_le_inf_left S (x.anti h))

theorem exists_lt_val_step (x : Fil L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have glb := isGLB_val_iInf dir
  rw [iInf_subtype'', ← x.left] at glb
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := glb.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem continuousWithinAt_val_inf (S : L) (x : Fil L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (anti_val_inf S x hb)
  · obtain ⟨c, hc, lt⟩ := exists_lt_val_step x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [anti_val_inf S x hb, val_inf_sub_le S (x.anti hc.le)]

theorem tendsto_val_inf_atTop (S : L) (x : Fil L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := tendsto_val_iInf x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => val_nonneg _) (fun _ => val_mono inf_le_right) lim

theorem tendsto_val_inf_atBot (S : L) (x : Fil L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := tendsto_val_iSup (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => val_mono inf_le_left
  have := val_inf_sub_le S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem exists_slice (x : Fil L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine exists_tail (M := mass L) (fun a b hab => ?_)
    (fun a => (continuousWithinAt_val_inf S x a).sub (continuousWithinAt_val_inf T x a))
    (by simpa using (tendsto_val_inf_atTop S x).sub (tendsto_val_inf_atTop T x)) fun a => ?_
  · have mod := modular (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      val_mono (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [val_le_mass (S ⊓ x.step a), val_nonneg (T ⊓ x.step a)]

def slice (x : Fil L) (S : L) : Measure ℝ := (exists_slice x (bot_le : ⊥ ≤ S)).choose

instance (x : Fil L) (S : L) : IsFiniteMeasure (slice x S) := (exists_slice x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_Ici (x : Fil L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (exists_slice x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem slice_mono (x : Fil L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := exists_slice x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, slice_Ici, slice_Ici, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem slice_univ (x : Fil L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), slice_Ici] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (tendsto_val_inf_atBot S x))

theorem exists_law (x y : Fil L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := exists_plane (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => slice_mono x le_top) (fun b c h => slice_mono x (y.anti h))
    (fun t ht => by
      simp only [slice_univ] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_val_inf_atBot ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [slice_univ] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_val_inf_atTop ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [slice_Ici, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((continuousWithinAt_val_inf (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end AbcFoundations.FilDistance
