import PCurvature.TraceFormula.OverconvergentSeries.Basic
import Mathlib.Analysis.SpecificLimits.Normed

namespace PCurvatureTheory.Trace.Series
open PowerSeries Filter Topology
open scoped Polynomial

variable {K : Type*} [NormedField K] {q : K[X]} {ε b : ℝ} {f : K⟦X⟧} {α : K}

theorem tendsto_decay (hε : 0 < ε) (b : ℝ) : Tendsto (fun n : ℕ => b * Real.exp (-ε * n)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).const_mul b

theorem exists_within {g : K⟦X⟧} (hf : Over q f) (hg : Over q g) : ∃ ε > 0, ∃ b, Within q ε b f ∧ Within q ε b g :=
  let ⟨ε, hε, a, hf⟩ := hf
  let ⟨δ, hδ, b, hg⟩ := hg
  ⟨min ε δ, lt_min hε hδ, max a b, hf.mono (min_le_left ..) (le_max_left ..), hg.mono (min_le_right ..) (le_max_right ..)⟩

variable [IsUltrametricDist K]

theorem norm_numer_succ (hq : Unital q) (hα : ‖α‖ ≤ 1) (hε : 0 ≤ ε) (hf : Within q ε b f) (n : ℕ) :
    ‖(numer q (n + 1) f).eval α - q.eval α * (numer q n f).eval α‖ ≤ b * Real.exp (-ε) ^ n := by
  have h := within_iff_numer.1 hf
  have := hf.nonneg
  have : Bd _ ((numer q (n + 1) f - q * numer q n f : K[X]) : K⟦X⟧) :=
    ((hq.bd.unit_mul (h n)).sub ((h (n + 1)).mono (by simp only [neg_mul]; gcongr; omega))).congr (by simp; ring)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, mul_comm (-ε), Real.exp_nat_mul] using this.norm_eval hα

variable [CompleteSpace K] (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hf : Over q f)
include hq hα hu hf

theorem tendsto_value : Tendsto (fun n => (numer q n f).eval α / q.eval α ^ n) atTop (𝓝 (value q α f)) := by
  obtain ⟨ε, hε, b, hf⟩ := hf
  refine (cauchySeq_of_le_geometric (Real.exp (-ε)) b (by simpa) fun n => ?_).tendsto_limUnder
  rw [dist_eq_norm', ← mul_div_mul_left _ (_ ^ n) (norm_ne_zero_iff.1 (hu ▸ one_ne_zero : ‖q.eval α‖ ≠ 0)), ← pow_succ', ← sub_div]
  simpa [hu] using norm_numer_succ hq hα hε.le hf n

theorem norm_value_sub_le {s P : K[X]} (hs : Bd 1 (s : K⟦X⟧)) (hv : ‖s.eval α‖ = 1) (h : Bd b ((s : K⟦X⟧) * f - (P : K⟦X⟧))) :
    ‖value q α f - P.eval α / s.eval α‖ ≤ b := by
  have ⟨ε, hε, a, w⟩ := hf
  rw [← max_eq_left h.nonneg]
  refine le_of_tendsto_of_tendsto' ((tendsto_value hq hα hu hf).sub_const _).norm (tendsto_const_nhds.max (tendsto_decay hε a)) fun n => ?_
  have : Bd (max b (a * Real.exp (-ε * n))) ((numer q n f * s - q ^ n * P : K[X]) : K⟦X⟧) :=
    ((((hq.bd_pow n).unit_mul h).mono (le_max_left ..)).sub ((hs.unit_mul (within_iff_numer.1 w n)).mono (le_max_right ..))).congr
      (by simp; ring)
  rw [div_sub_div _ _ (norm_ne_zero_iff.1 (by simp [hu])) (norm_ne_zero_iff.1 (by simp [hv]))]
  simpa [hu, hv] using this.norm_eval hα

theorem value_eq_of_tendsto (s P : ℕ → K[X]) {δ : ℕ → ℝ} {v : K} (hs : ∀ n, Bd 1 (s n : K⟦X⟧)) (hv : ∀ n, ‖(s n).eval α‖ = 1)
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ n, Bd (δ n) ((s n : K⟦X⟧) * f - (P n : K⟦X⟧)))
    (t : Tendsto (fun n => (P n).eval α / (s n).eval α) atTop (𝓝 v)) : value q α f = v :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    le_of_tendsto_of_tendsto' (t.const_sub _).norm hδ fun n => norm_value_sub_le hq hα hu hf (hs n) (hv n) (h n)

end PCurvatureTheory.Trace.Series
