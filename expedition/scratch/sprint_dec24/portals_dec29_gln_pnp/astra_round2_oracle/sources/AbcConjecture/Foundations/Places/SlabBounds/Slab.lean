module

public import AbcConjecture.Foundations.Places.ModelNorms.Rays
import AbcConjecture.Foundations.Places.NormalRay.NormalLaw
import AbcConjecture.Foundations.Places.SlabBounds.GridAverage
import AbcConjecture.Foundations.Places.SlabBounds.Spans
import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.Join
import AbcConjecture.Foundations.Places.EnfloCube.Span

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations
open SlabBounds Closed

theorem SlabBounds.integrable_tail (d β : ℝ) :
    Integrable fun b => normalTail d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitone_step zero_le_one (sub_le_sub_right h β))
      (antitone_step zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_normalTail_sub d).comp_sub_right β).add steps

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : LeveledPartitionParty N → Prop} {f : SysFun N}

namespace VolumeRealization
variable (R : VolumeRealization Q f) (hQ : IsLeveledPartitionClass Q) (hf : Laws Q f) (hp : PairLaw Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Sys N ρ κ} (hs : s.Valid Q)
include hQ hf hp hs

theorem raySpanAtHeight_mem (b : ℝ) : R.raySpanAtHeight s b ∈ R.T.C ρ := span_mem_C _ fun i => (R.pure_ray hQ hf hp (hs.1 i) _).1.1

theorem slab_le_o_pow (b : ℝ) : R.raySpanAtHeight s b ≤ R.T.o.pow ρ := span_le_o fun i => (R.pure_ray hQ hf hp (hs.1 i) _).1

theorem antitone_raySpanAtHeight : Antitone (R.raySpanAtHeight s) := fun _ _ h =>
  EnfloCube.span_mono _ fun i => R.antitone_ray hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem raySpanAtHeight_scale {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.raySpanAtHeight (s.scale ξ) b = R.raySpanAtHeight s (b / ξ) := by
  refine congrArg (PP.Sub.span s.v) (funext fun i => ?_)
  rw [← R.ray_scale hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_of_between {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.ell (R.raySpanAtHeight s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.rk (R.T.sat (R.raySpanAtHeight s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.pure_ray hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.pure_ray hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitone_step (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_tail (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_tail (s.x i).norm (s.β i)).abs)
  · have h := (sum_rk_le (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (rk_le_card (pure_sat (R.raySpanAtHeight_mem hQ hf hp hs b)
        (R.slab_le_o_pow hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((rk_span_le fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem antitone_saturation_slab : Antitone fun b => R.T.sat (R.raySpanAtHeight s b) := fun x y h =>
  sat_mono (R.raySpanAtHeight_mem hQ hf hp hs y) (R.raySpanAtHeight_mem hQ hf hp hs x) (R.slab_le_o_pow hQ hf hp hs x)
    (R.antitone_raySpanAtHeight hQ hf hp hs h)

theorem integrable_rank_saturation_slab :
    Integrable fun b => R.T.rk (R.T.sat (R.raySpanAtHeight s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_of_between hQ hf hp hs
    (fun x _ h => Purity.ell_mono (pure_sat (R.raySpanAtHeight_mem hQ hf hp hs x) (R.slab_le_o_pow hQ hf hp hs x)).1.2.1
      (R.antitone_saturation_slab hQ hf hp hs h) zero_le_one) one_pos
    (fun b => ell_div_le_rk (R.raySpanAtHeight_mem hQ hf hp hs b) (R.slab_le_o_pow hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_ell_slab_div {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.ell (R.raySpanAtHeight s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_of_between hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (Purity.ell_mono (R.slab_le_o_pow hQ hf hp hs x) (R.antitone_raySpanAtHeight hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => ell_div_le_rk (R.raySpanAtHeight_mem hQ hf hp hs b) (R.slab_le_o_pow hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem span_mem_L : PP.Sub.span s.v (fun i => R.T.pw (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toNormSys.span_mem (onto_of_hasUnits hs.2) fun i => uniformizerPow_mem_L _ (R.U_mem (hs.1 i))

theorem integral_ell_slab_sub_card_mul_le {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.ell (R.raySpanAtHeight s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine integral_ell_sub_le (R.span_mem_L hs) (R.raySpanAtHeight_mem hQ hf hp hs) (R.slab_le_o_pow hQ hf hp hs)
    (R.antitone_raySpanAtHeight hQ hf hp hs) (fun b => ?_) hφ (R.integrable_ell_slab_div hQ hf hp hs hφ)
  have mem := fun i b => (R.pure_ray hQ hf hp (hs.1 i) b).1.1
  rw [raySpanAtHeight, piPow_span _ _ fun i => mem i _]
  refine EnfloCube.span_mono _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, uniformizerPow_add _ _ (mem i _)]
  exact (uniformizerPow_le_uniformizerPow_iff _ (R.T.power_mem_aux _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.isCSup_ray hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem le_integral_rank_saturation_slab :
    f s ≤ ∫ b, (R.T.rk (R.T.sat (R.raySpanAtHeight s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => pure_sat (R.raySpanAtHeight_mem hQ hf hp hs b) (R.slab_le_o_pow hQ hf hp hs b)
  have mem := fun i b => (R.pure_ray hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, vol⟩ := exists_chainJoin (fun b => (sat b).1) (R.antitone_saturation_slab hQ hf hp hs)
    (R.integrable_rank_saturation_slab hQ hf hp hs)
  rw [← R.value s hs, ← vol]
  refine Purity.vol_mono hn (R.span_mem_L hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.power_mem_aux (s.β i) n sup.1
  have le : (R.U (s.x i)).col (fun j => s.v j i) ≤ R.T.pw (s.β i) n := by
    refine col_le_of_isCSup (mem i) (R.isCSup_ray hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.ray (s.x i) b).col (fun j => s.v j i) ≤ R.T.sat (R.raySpanAtHeight s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, raySpanAtHeight] using
        EnfloCube.col_le_span s.v (fun i' => R.ray (s.x i') (b + s.β i - s.β i')) i
    refine ((uniformizerPow_le_uniformizerPow_iff _ (R.T.map_mem'' _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, uniformizerPow_add _ _ (sat _).1.1]
    exact (uniformizerPow_le_uniformizerPow_iff _ (R.T.power_mem_aux _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have shifted := (uniformizerPow_le_uniformizerPow_iff (-s.β i) (R.T.map_mem'' _ _ hU) hn').2 le
  rw [← uniformizerPow_add _ _ sup.1, neg_add_cancel, uniformizerPow_zero sup.1] at shifted
  exact (piPow_col_eq _ _ hU).ge.trans shifted
end VolumeRealization

end AbcFoundations
