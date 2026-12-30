module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace HNExistence
open HCone Fil
variable {L : Type*} [RkLat L]

structure IsEps (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  lsc : @LowerSemicontinuous L _ (ValLat.metric (L := L)).toUniformSpace.toTopologicalSpace _ ε

def tot (ε : L → ℝ≥0∞) (x : Fil L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lintegral_grid {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

theorem exists_grid_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have grid : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [lintegral_grid hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have meas : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (meas k).aemeasurable, lintegral_grid hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have vol : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (vol ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum meas).aemeasurable
  rw [setLAverage_eq, mean, vol, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (grid θ).trans_le hθ⟩

namespace IsEps
variable (h : IsEps ε)
include h

theorem le_liminf {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => ValLat.d1 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := ValLat.metric (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.lsc T c hc)).mono fun _ => le_of_lt)

theorem measurable (x : Fil L) : Measurable fun a => ε (x.step a) := by
  let _ := ValLat.metric (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => val_mono (x.anti e)
  refine h.lsc.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = ValLat.d1 _ _
  rcases le_total a b with e | e
  · rw [ValLat.d1_of_le (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [ValLat.d1_comm, ValLat.d1_of_le (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem lowerSemicontinuous_total : LowerSemicontinuous (tot ε : Fil L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := exists_subseq_step lim
  calc tot ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.le_liminf ha)
    _ ≤ liminf (fun n => tot ε (x (k n))) atTop := lintegral_liminf_le fun n => h.measurable _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem tot_clip_le_tot (A : ℝ≥0) (x : Fil L) : tot ε (clip A x) ≤ tot ε x := lintegral_mono fun a => by
  simp only [step_clip_eq_ite]
  split_ifs <;> simp [h.bot, h.top]

theorem exists_finite (x : Fil L) {η : ℝ} (hη : 0 < η) :
    ∃ y : Fil L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ tot ε y ≤ tot ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_clip x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(mass L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(mass L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := exists_grid_le (h.measurable x) hδ
  refine ⟨(x.round _ θ hδ).clip n, finite_range_step_clip_round₂ x θ hδ n, fun a => ?_, ?_, (h.tot_clip_le_tot _ _).trans hθ⟩
  · rw [step_clip_eq_ite]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.clip n) ((x.round _ θ hδ).clip n)
  have h₂ := (lipschitzWith_one_clip (L := L) n).dist_le_mul x (x.round _ θ hδ)
  have h₃ := dist_round (θ := θ) hδ x
  have h₄ : η / 2 / (√(mass L) + 1) * √(mass L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end IsEps
end HNExistence
end AbcFoundations
