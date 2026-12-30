import PCurvature.VectorBundles.CauchyTransform

noncomputable section
namespace PCurvatureTheory
open Set ComplexConjugate
open scoped ContDiff

def fubini (z : ℂ) : ℝ := √(1 + ‖z‖ ^ 2)

theorem sq_fubini (z : ℂ) : fubini z ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_fubini (z : ℂ) : 1 ≤ fubini z := by simp [fubini]

theorem fubini_pos (z : ℂ) : 0 < fubini z := one_pos.trans_le (one_le_fubini z)

theorem fubini_le_one_add (z : ℂ) : fubini z ≤ 1 + ‖z‖ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩

namespace Solve

def bergman (z t : ℂ) : ℂ := (z * conj t + 1) / (t * conj t + 1)

theorem den_eq (t : ℂ) : t * conj t + 1 = (fubini t ^ 2 : ℝ) := by rw [sq_fubini]; simp [Complex.mul_conj', add_comm]

theorem den_ne (t : ℂ) : t * conj t + 1 ≠ 0 := by simp [den_eq, (fubini_pos t).ne']

theorem norm_bergman_le {z t : ℂ} {η : ℝ} (h₀ : 0 ≤ η) (h : η * (fubini z * fubini t) ≤ ‖z - t‖) :
    ‖bergman z t‖ * fubini t ≤ √(1 - η ^ 2) * fubini z := by
  have hz := fubini_pos z; have ht := fubini_pos t
  have e : ‖z * conj t + 1‖ ^ 2 + ‖z - t‖ ^ 2 = fubini z ^ 2 * fubini t ^ 2 := by
    simp [sq_fubini, Complex.sq_norm, Complex.normSq_apply]; ring
  have := pow_le_pow_left₀ (by positivity) h 2
  rw [bergman, norm_div, den_eq, Complex.norm_of_nonneg (by positivity), ← div_le_iff₀ hz]
  refine Real.le_sqrt_of_sq_le ?_
  field_simp; linarith

theorem exists_decay {K : Set ℂ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ z, ∀ t ∈ K, r ≤ ‖z - t‖ → ‖bergman z t‖ * fubini t ≤ c * fubini z := by
  obtain ⟨R, hR, b⟩ := hK.isBounded.exists_pos_norm_le
  have p : 0 < (((1 + R) / r + 1) * (1 + R))⁻¹ := by positivity
  refine ⟨_, Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 (by nlinarith), fun z t m le => norm_bergman_le p.le ?_⟩
  have : fubini z ≤ ((1 + R) / r + 1) * ‖z - t‖ := by
    grw [fubini_le_one_add, norm_le_insert' z t, b t m]; field_simp; nlinarith
  have := (fubini_pos t).le
  grw [‹fubini z ≤ _›, fubini_le_one_add t, b t m]; field_simp; rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : ℂ → V}

def weighted (k : ℕ) (g : ℂ → V) (z : ℂ) : V := cauchy (fun t => bergman z t ^ k • g t) z

theorem norm_weighted_le {K : Set ℂ} (hK : IsCompact K) {k : ℕ} {δ c : ℝ} {z : ℂ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (h₀ : ∀ t ∉ K, g t = 0)
    (h : ∀ t, ‖g t‖ ≤ δ * fubini t ^ k) (hb : ∀ t, g t ≠ 0 → ‖bergman z t‖ * fubini t ≤ c * fubini z) :
    ‖weighted k g z‖ ≤ cauchyNorm K * (δ * (c * fubini z) ^ k) := by
  refine norm_cauchy_le hK (fun t m => by simp [h₀ t m]) (fun t => ?_) z
  have hz := fubini_pos z; have ht := fubini_pos t
  by_cases e : g t = 0
  · rw [e, smul_zero, norm_zero]; positivity
  · grw [norm_smul, h, ← hb t e, norm_pow, mul_pow, mul_left_comm]

theorem weighted_spec [CompleteSpace V] (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ) :
    ContDiff ℝ ∞ (weighted k g) ∧ ∀ z, dbar (weighted k g) z = g z := by
  let G (j : ℕ) (t : ℂ) : V := (conj t ^ j * k.choose j * (t * conj t + 1)⁻¹ ^ k) • g t
  have cj : ContDiff ℝ ∞ fun t : ℂ => conj t := Complex.conjCLE.contDiff
  have s j : ContDiff ℝ ∞ (G j) := (((cj.pow j).mul contDiff_const).mul ((((contDiff_id.mul cj).add contDiff_const).inv den_ne).pow k)).smul hg
  have c j : HasCompactSupport (G j) := hc.mono (Function.support_smul_subset_right ..)
  have e z t : bergman z t ^ k • g t = ∑ j ∈ .range (k + 1), z ^ j • G j t := by
    rw [bergman, div_eq_mul_inv, mul_pow, add_pow, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by simp only [G]; module
  have w : weighted k g = fun z => ∑ j ∈ .range (k + 1), z ^ j • cauchy (G j) z := by
    ext z; simp only [weighted, e, ← cauchy_smul]
    exact cauchy_sum _ (fun j => (s j).continuous.const_smul (z ^ j)) (fun j => (c j).mono (Function.support_const_smul_subset ..)) z
  have t j := contDiff_cauchy (s j) (c j)
  have u j : ContDiff ℝ ∞ fun z : ℂ => z ^ j • cauchy (G j) z := (contDiff_id.pow j).smul (t j)
  rw [w]
  refine ⟨.sum fun j _ => u j, fun z => ?_⟩
  rw [dbar_sum fun j _ => (u j).differentiable (by simp) z]
  simp only [dbar_holo_smul (differentiableAt_pow _) ((t _).differentiable (by simp) z), dbar_cauchy (s _) (c _), ← e]
  simp [bergman, den_ne]

end Solve
end PCurvatureTheory
