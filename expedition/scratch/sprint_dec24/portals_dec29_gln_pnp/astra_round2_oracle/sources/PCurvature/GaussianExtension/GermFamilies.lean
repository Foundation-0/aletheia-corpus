import PCurvature.VectorBundles.Main
import PCurvature.Germs.Main
import PCurvature.GaussianExtension.PowerBounds
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace PCurvatureTheory
open Metric PowerSeries
variable {P : Finset ℂ} {e n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℂ → Cochain P (Matrix ι ι ℂ)} {r r' : ℝ} {w w' : ℂ → ℝ}
  {Y Y' : ℂ → ι → ℂ⟦X⟧} {y : ι → ℂ⟦X⟧}

theorem Gain.inv_mem (h₀ : 0 ∉ P) {M : Cochain P (Matrix ι ι ℂ)} (h : y ∈ germs M w) :
    (punctures P : ℂ⟦X⟧)⁻¹ • y ∈ germs M fun z => pole P z * w z := by
  obtain ⟨f, hf, le, eq⟩ := h
  have ne {z} (hz : z ∉ P) : (punctures P).eval z ≠ 0 := mt eval_punctures_eq_zero.1 hz
  have an : AnalyticAt ℂ (fun z => (punctures P).eval z) 0 := (AnalyticOnNhd.eval_polynomial _) 0 trivial
  have an' : AnalyticAt ℂ (fun z => ((punctures P).eval z)⁻¹) 0 := an.inv (ne h₀)
  refine ⟨_, hf.smul (h := fun z => ((punctures P).eval z)⁻¹) fun z hz => (Polynomial.differentiableAt _).inv (ne hz), fun i z hz => ?_, fun a => ?_⟩
  · rw [norm_smul, norm_inv]
    refine mul_le_mul ?_ (le i z hz) (norm_nonneg _) (pole_pos P z).le
    rw [inv_le_iff_one_le_mul₀' (norm_pos_iff.2 (ne (Chart.notMem hz)))]
    exact one_le_punctures_mul_pole (Chart.notMem hz)
  have : (punctures P : ℂ⟦X⟧)⁻¹ = series fun z => ((punctures P).eval z)⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simpa [Polynomial.coeff_zero_eq_eval_zero] using ne h₀), ← Germ.series_eval, ← Germ.series_mul an' an,
      ← Polynomial.coe_one, ← Germ.series_eval]
    ext k
    simp only [series, coeff_mk]
    rw [Filter.EventuallyEq.iteratedDeriv_eq]
    filter_upwards [an.continuousAt.eventually_ne (ne h₀)] with z hz using by simp [hz]
  rw [Pi.smul_apply, this, eq, smul_eq_mul, ← Germ.series_mul an' ((differentiableOn_pi.1 (hf.holo _) a).analyticAt (Chart.mem_nhds (Chart.mem_at h₀)))]
  rfl

theorem IsFamily.normLE (h : IsFamily e M n) {t : ℂ} (ht : t ∈ ball 0 (1 / 8)) : NormLE (ι → ℂ) (M t) ((Fintype.card ι + 1 : ℕ) * 2 ^ n) :=
  (NormLE.of_entries (h.norm_le t (by linarith [mem_ball_zero_iff.1 ht])) (by positivity)).mono (by gcongr; omega)

theorem Gain.one_le_norms (c n : ℕ) : (1 : ℝ) ≤ (c + 1 : ℕ) * 2 ^ n := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ one_le_two)

namespace GermFamily

theorem mono (h : GermFamily M r w Y) (le : ∀ z ∉ P, w z ≤ w' z) : GermFamily M r w' Y := ⟨h.holo, fun t ht => Germ.mono (h.mem t ht) le⟩

theorem shrink (h : GermFamily M r w Y) (le : r' ≤ r) : GermFamily M r' w Y :=
  ⟨fun a j => (h.holo a j).mono (ball_subset_ball le), fun t ht => h.mem t (ball_subset_ball le ht)⟩

theorem holo_mul (h : GermFamily M r w Y) (p : ℂ⟦X⟧) (a j) : DifferentiableOn ℂ (fun t => coeff j (p * Y t a)) (ball 0 r) := by
  simp only [coeff_mul]
  exact .fun_sum fun _ _ => (h.holo a _).const_mul _

theorem add (h₀ : 0 ∉ P) (h : GermFamily M r w Y) (h' : GermFamily M r w' Y') : GermFamily M r (fun z => w z + w' z) fun t => Y t + Y' t :=
  ⟨fun a j => (h.holo a j).add (h'.holo a j), fun t ht => Germ.add_mem h₀ (h.mem t ht) (h'.mem t ht)⟩

theorem sum (h₀ : 0 ∉ P) {α : Type*} {s : Finset α} {Y : α → ℂ → ι → ℂ⟦X⟧} (h : ∀ a ∈ s, GermFamily M r w (Y a)) :
    GermFamily M r (s.card * w ·) fun t => ∑ a ∈ s, Y a t :=
  ⟨fun a j => by simpa using DifferentiableOn.fun_sum fun b hb => (h b hb).holo a j,
    fun t ht => Germ.mono (Germ.sum_mem h₀ fun b hb => (h b hb).mem t ht) (by simp)⟩

theorem smul (h : GermFamily M r w Y) {u : ℂ → ℂ} {c : ℝ} (hu : DifferentiableOn ℂ u (ball 0 r)) (le : ∀ t ∈ ball 0 r, ‖u t‖ ≤ c) :
    GermFamily M r (c * w ·) fun t => u t • Y t := by
  refine ⟨fun a j => hu.mul (h.holo a j), fun t ht => Germ.mono (Germ.smul_mem (h.mem t ht) _) fun z hz => ?_⟩
  obtain ⟨f, -, hf, -⟩ := h.mem t ht
  exact mul_le_mul_of_nonneg_right (le t ht) ((norm_nonneg _).trans (hf _ z (Chart.mem_at hz)))

end GermFamily

namespace Gain

def Extends (M : ℂ → Cochain P (Matrix ι ι ℂ)) (w : ℂ → ℝ) (y : ι → ℂ⟦X⟧) : Prop := ∃ Y, Y 0 = y ∧ GermFamily M (1 / 8) w Y

namespace Extends

theorem mono (h : Extends M w y) (le : ∀ z ∉ P, w z ≤ w' z) : Extends M w' y := h.imp fun _ h => ⟨h.1, h.2.mono le⟩

theorem sum (h₀ : 0 ∉ P) {α : Type*} {s : Finset α} {y : α → ι → ℂ⟦X⟧} (h : ∀ a ∈ s, Extends M w (y a)) :
    Extends M (s.card * w ·) (∑ a ∈ s, y a) := by
  choose! Y eq h using h
  exact ⟨_, Finset.sum_congr rfl eq, .sum h₀ h⟩

theorem smul (h : Extends M w y) (c : ℂ) : Extends M (‖c‖ * w ·) (c • y) := by
  obtain ⟨Y, rfl, h⟩ := h
  exact ⟨_, rfl, h.smul (differentiableOn_const c) fun _ _ => le_rfl⟩

theorem mul (h₀ : 0 ∉ P) (h : Extends M w y) (p : Polynomial ℂ) : Extends M (fun z => ‖p.eval z‖ * w z) ((p : ℂ⟦X⟧) • y) := by
  obtain ⟨Y, rfl, h⟩ := h
  exact ⟨fun t => (p : ℂ⟦X⟧) • Y t, rfl, h.holo_mul p, fun t ht => Germ.mul_mem h₀ (h.mem t ht) p⟩

theorem div (h₀ : 0 ∉ P) {l : ℕ} (h : Extends M w ((punctures P : ℂ⟦X⟧) ^ l • y)) : Extends M (fun z => pole P z ^ l * w z) y := by
  induction l generalizing y with
  | zero => simpa using h
  | succ l ih =>
    rw [pow_succ, mul_smul] at h
    obtain ⟨Y, eq, h⟩ := ih h
    refine ⟨fun t => (punctures P : ℂ⟦X⟧)⁻¹ • Y t, ?_, h.holo_mul _, fun t ht => Germ.mono (inv_mem h₀ (h.mem t ht)) fun z _ => le_of_eq (by ring)⟩
    simp only [eq, smul_smul]
    rw [PowerSeries.inv_mul_cancel, one_smul]
    simpa [Polynomial.coeff_zero_eq_eval_zero, eval_punctures_eq_zero]

theorem hasse (h₀ : 0 ∉ P) (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ C : ℕ, ∀ (M : ℂ → Cochain P (Matrix ι ι ℂ)) (n : ℕ) (c : ℝ) (k : ℕ) (y),
    IsFamily e M n → Extends M (c * pole P · ^ k) y → ∀ j,
      Extends M ((Fintype.card ι + 1 : ℕ) * 2 ^ n * c * C ^ (k + j) * pole P · ^ (k + j)) fun a => Germ.hasse j (y a) := by
  obtain ⟨C, H⟩ := Germ.hasse_mem h₀
  refine ⟨C, ?_⟩
  rintro M n c k _ hM ⟨Y, rfl, h⟩ j
  refine ⟨fun t a => Germ.hasse j (Y t a), rfl, fun a i => ?_, fun t ht => H ι _ _ c k (hM.normLE ht) (one_le_norms _ _) _ (h.mem t ht) j⟩
  simpa [Germ.hasse] using (h.holo a (i + j)).const_mul _

end Extends
end Gain
end PCurvatureTheory
