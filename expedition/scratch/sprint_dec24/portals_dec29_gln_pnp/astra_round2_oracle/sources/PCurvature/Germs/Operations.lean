import PCurvature.Germs.Liouville

noncomputable section
namespace PCurvatureTheory.Germ
open Polynomial Matrix Metric
open scoped PowerSeries

variable {P : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {M : Cochain P (Matrix ι ι ℂ)} {w w' : ℂ → ℝ} {y y' : ι → ℂ⟦X⟧}

theorem analyticAt_apply {f : Chart P → ℂ → ι → ℂ} (hf : IsSection M f) {i : Chart P} {z} (hz : z ∈ i.set) (a) : AnalyticAt ℂ (f i · a) z :=
  (differentiableOn_pi.1 (hf.holo i) a).analyticAt (Chart.mem_nhds hz)

theorem nonneg_of_mem (h : y ∈ germs M w) {z} (hz : z ∉ P) : 0 ≤ w z :=
  let ⟨_, _, le, _⟩ := h; (norm_nonneg _).trans (le _ z (Chart.mem_at hz))

theorem mono (h : y ∈ germs M w) (le : ∀ z ∉ P, w z ≤ w' z) : y ∈ germs M w' := let ⟨f, a, b, c⟩ := h; ⟨f, a, b.mono le, c⟩

theorem zero_mem (h : ∀ z ∉ P, 0 ≤ w z) : 0 ∈ germs M w := ⟨0, .zero, fun _ z hz => by simpa using h z (Chart.notMem hz), by simp⟩

theorem add_mem (h₀ : 0 ∉ P) (h : y ∈ germs M w) (h' : y' ∈ germs M w') : y + y' ∈ germs M fun z => w z + w' z := by
  obtain ⟨⟨f, hf, le, e⟩, g, hg, le', e'⟩ := h, h'
  exact ⟨f + g, hf.add hg, fun i z hz => norm_add_le_of_le (le i z hz) (le' i z hz), fun a => by
    simp [e, e', series_add (analyticAt_apply hf (Chart.mem_at h₀) a) (analyticAt_apply hg (Chart.mem_at h₀) a)]⟩

theorem smul_mem (h : y ∈ germs M w) (c : ℂ) : c • y ∈ germs M (‖c‖ * w ·) := by
  obtain ⟨f, hf, le, e⟩ := h
  exact ⟨_, hf.smul fun _ _ => differentiableAt_const c, fun i z hz => by simp only [norm_smul]; grw [le i z hz], by simp [e, series_const_mul]⟩

theorem sum_mem (h₀ : 0 ∉ P) {α : Type*} {s : Finset α} {y : α → ι → ℂ⟦X⟧} {w : α → ℂ → ℝ} (h : ∀ a ∈ s, y a ∈ germs M (w a)) :
    ∑ a ∈ s, y a ∈ germs M (∑ a ∈ s, w a ·) := by
  induction s using Finset.cons_induction with
  | empty => exact zero_mem (by simp)
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using add_mem h₀ h.1 (ih h.2)

theorem series_mul_mem (h₀ : 0 ∉ P) (h : y ∈ germs M w) {g : ℂ → ℂ} (hg : ∀ z ∉ P, DifferentiableAt ℂ g z) :
    series g • y ∈ germs M fun z => ‖g z‖ * w z := by
  obtain ⟨f, hf, le, e⟩ := h
  have m := Chart.mem_at h₀
  have : AnalyticAt ℂ g 0 := DifferentiableOn.analyticAt (fun z hz => (hg z (Chart.notMem hz)).differentiableWithinAt) (Chart.mem_nhds m)
  exact ⟨_, hf.smul hg, fun i z hz => by simp only [norm_smul]; grw [le i z hz], by simp [e, series_mul this (analyticAt_apply hf m _)]⟩

theorem mul_mem (h₀ : 0 ∉ P) (h : y ∈ germs M w) (p : ℂ[X]) : (p : ℂ⟦X⟧) • y ∈ germs M fun z => ‖p.eval z‖ * w z :=
  series_eval p ▸ series_mul_mem h₀ h fun _ _ => p.differentiableAt

theorem pairing (h₀ : 0 ∉ P) {c c' : ℝ} {k k' : ℕ} (h : y ∈ germs M (c * far · ^ k)) (h' : y' ∈ germs (fun i j => (M j i)ᵀ) (c' * far · ^ k')) :
    ∃ p : ℂ[X], p.natDegree ≤ k + k' ∧ (∀ z, ‖p.eval z‖ ≤ Fintype.card ι * c * c' * far z ^ (k + k')) ∧ y' ⬝ᵥ y = p := by
  obtain ⟨⟨f, hf, le, e⟩, g, hg, le', e'⟩ := h, h'
  obtain ⟨p, d, b, H⟩ := exists_polynomial (f := fun i z => g i z ⬝ᵥ f i z) (c := Fintype.card ι * c * c') (k := k + k')
    (fun i => .fun_sum fun a _ => (differentiableOn_pi.1 (hg.holo i) a).mul (differentiableOn_pi.1 (hf.holo i) a))
    (fun i j z m => by rw [hg.glued m.1 m.2, hf.glued m.2 m.1, smul_eq_mulVec, smul_eq_mulVec, mulVec_transpose, dotProduct_mulVec])
    fun i z m => (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le ((norm_le_pi_norm _ a).trans (le' i z m))
      ((norm_le_pi_norm _ a).trans (le i z m))).trans_eq (by simp; ring)
  have m := Chart.mem_at h₀
  have A := analyticAt_apply hf m
  have B := analyticAt_apply hg m
  refine ⟨p, d, b, ?_⟩
  rw [← series_eval, ← series_congr (Filter.eventually_of_mem (Chart.mem_nhds m) (H _))]
  simp only [dotProduct, series_sum fun a _ => (B a).fun_mul (A a), series_mul (B _) (A _), e, e']

end PCurvatureTheory.Germ
