module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepwiseInequalities
public import AbcConjecture.Foundations.Preliminaries.Probability.UltrafilterWeakLimit

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.FilUltralimit
universe u
open HCone Fil

section One
variable {L : Type*} [RkLat L]

theorem integrable_norm_sq_law (x : Fil L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.law := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_law x).integrable_sq

theorem dist_clip_sq_eq_integral (A : ℝ≥0) (x : Fil L) : dist x (x.clip A) ^ 2 = ∫ a, exc A a ∂x.law := dist_clip_sq A x

theorem law_comp {φ : ℝ → ℝ} (h : Lev φ) (x : Fil L) : (comp φ h x).law = x.law.map φ := by
  have hm := h.mono.measurable
  rw [law, law2_comp, ← map_fst_jointLaw x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem dist_comp_clip_le_mul {φ : ℝ → ℝ} (h : Lev φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : Fil L) : dist (comp φ h x) ((comp φ h x).clip (K * (1 + A))) ≤ K * dist x (x.clip A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_clip_sq_eq_integral, dist_clip_sq_eq_integral, law_comp,
    integral_map h.mono.measurable.aemeasurable (continuous_excess₂ _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_excess₂ (integrable_norm_sq_law x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [exc, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem within_of_le {x : Fil L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : Within x R :=
  within_iff.2 ⟨h₁, h₂⟩

theorem within_box {x y : Fil L} {R R' : ℝ} (hx : Within x R) (hy : Within y R') : Within (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : Fil L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [box_const, ← zero_addConst, addConst_addConst, zero_addConst]
  refine within_of_le ?_ ?_
  · rw [neg_add, ← sum]; exact box_mono (within_iff.1 hx).1 (within_iff.1 hy).1
  · rw [← sum]; exact box_mono (within_iff.1 hx).2 (within_iff.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {x y : ∀ i, Fil (L i)}

def HasUniformSquareTails (𝒰 : Ultrafilter I) (x : ∀ i, Fil (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).clip A) ≤ ε

namespace HasUniformSquareTails

theorem of_within {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), Within (x i) R) : HasUniformSquareTails 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).clip_eq_self, dist_self]; exact hε.le⟩

theorem of_near (h : ∀ ε > 0, ∃ y, HasUniformSquareTails 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : HasUniformSquareTails 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, near⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (near.and hA).mono fun i hi => ?_⟩
  linarith [dist_clip_le_two_mul_of_within (x := x i) (within_clip_self (y i) A), dist_triangle (x i) (y i) ((y i).clip A),
    hi.1, hi.2]

theorem congr (hx : HasUniformSquareTails 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : HasUniformSquareTails 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem of_law {L' : I → Type u} [∀ i, RkLat (L' i)] {x' : ∀ i, Fil (L' i)} (hx : HasUniformSquareTails 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).law = (x i).law) : HasUniformSquareTails 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_clip_sq, dist_clip_sq, hi.2])) hi.1

theorem of_const_law {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).law = μ) : HasUniformSquareTails 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_clip (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_clip_sq, dist_clip_sq, hi, hj])

theorem exists_common {ι : Type*} (s : Finset ι) {z : ι → ∀ i, Fil (L i)} (h : ∀ k ∈ s, HasUniformSquareTails 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).clip A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_clip_le_two_mul_dist_clip (z k i) (Finset.le_sup (f := A) hk)]

theorem pair (hx : HasUniformSquareTails 𝒰 x) (hy : HasUniformSquareTails 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).clip A) ≤ ε ∧ dist (y i) ((y i).clip A) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : HasUniformSquareTails 𝒰 x) {φ : ℝ → ℝ} (h : Lev φ) : HasUniformSquareTails 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.growth
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (dist_comp_clip_le_mul h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).clip A)]

theorem box (hx : HasUniformSquareTails 𝒰 x) (hy : HasUniformSquareTails 𝒰 y) : HasUniformSquareTails 𝒰 fun i => x i ⊞₂ y i := by
  refine of_near fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.pair hy (half_pos hε)
  refine ⟨fun i => (x i).clip A ⊞₂ (y i).clip A, of_within (.of_forall fun i =>
    within_box (within_clip_self _ A) (within_clip_self _ A)), hA.mono fun i hi => (dist_box _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end HasUniformSquareTails
end AbcFoundations.FilUltralimit
