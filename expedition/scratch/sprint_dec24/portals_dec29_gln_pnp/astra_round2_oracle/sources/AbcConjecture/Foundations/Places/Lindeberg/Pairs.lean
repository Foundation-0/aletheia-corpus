module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
noncomputable section
namespace AbcFoundations.Lindeberg

theorem exists_cholesky {a b c : ℝ} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) :
    ∃ p q r : ℝ, p ^ 2 = a ∧ p * q = b ∧ q ^ 2 + r ^ 2 = c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  have hd : b ^ 2 ≤ a * c := by
    have := discrim_le_zero (a := a) (b := 2 * b) (c := c) fun s => by linarith [h s 1]
    rw [discrim] at this
    linarith
  rcases ha.eq_or_lt with rfl | ha'
  · have hb : b = 0 := by nlinarith
    exact ⟨0, 0, √c, by simp, by simp [hb], by simp [Real.sq_sqrt hc]⟩
  · have hp : √a ≠ 0 := (Real.sqrt_pos.2 ha').ne'
    have hrest : 0 ≤ c - b ^ 2 / a := by
      rw [sub_nonneg, div_le_iff₀ ha']
      linarith
    refine ⟨√a, b / √a, √(c - b ^ 2 / a), Real.sq_sqrt ha, mul_div_cancel₀ _ hp, ?_⟩
    rw [div_pow, Real.sq_sqrt ha, Real.sq_sqrt hrest]
    ring

theorem dual_apply (L : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) : L z = L (1, 0) * z.1 + L (0, 1) * z.2 := by
  have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

section Moments
variable {μ : Measure (ℝ × ℝ)}

theorem memLp_dual (h2 : MemLp id 2 μ) (L : StrongDual ℝ (ℝ × ℝ)) : MemLp L 2 μ :=
  L.comp_memLp' h2

theorem integral_sq_comb (h2 : MemLp id 2 μ) (s t : ℝ) :
    ∫ z, (s * z.1 + t * z.2) ^ 2 ∂μ =
      s ^ 2 * ∫ z, z.1 ^ 2 ∂μ + 2 * s * t * ∫ z, z.1 * z.2 ∂μ + t ^ 2 * ∫ z, z.2 ^ 2 ∂μ := by
  have h₁ : MemLp (fun z : ℝ × ℝ => z.1) 2 μ := memLp_dual h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h₂ : MemLp (fun z : ℝ × ℝ => z.2) 2 μ := memLp_dual h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have i₁ := h₁.integrable_sq.const_mul (s ^ 2)
  have i₁₂ : Integrable (fun z : ℝ × ℝ => 2 * s * t * (z.1 * z.2)) μ := (h₁.integrable_mul h₂).const_mul _
  have i₂ := h₂.integrable_sq.const_mul (t ^ 2)
  have i₃ : Integrable (fun z : ℝ × ℝ => s ^ 2 * z.1 ^ 2 + 2 * s * t * (z.1 * z.2)) μ := i₁.add i₁₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₁₂,
    ← integral_add i₃ i₂]
  congr with z
  ring

theorem memLp_of_linear_growth [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) : MemLp f 2 μ := by
  have hsum : MemLp (fun z : ℝ × ℝ => 1 + ‖z‖) 2 μ := (memLp_const (1 : ℝ)).add h2.norm
  exact MemLp.mono' (g := fun z => C * (1 + ‖z‖)) (hsum.const_mul C) hf.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hC z))

theorem integral_sq_le_of_linear_growth [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) :
    ∫ z, f z ^ 2 ∂μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
  have i₁ : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ :=
    (memLp_dual h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_sq
  have i₂ : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) μ :=
    (memLp_dual h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_sq
  have hone : (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ := by simp
  have i₃ : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) μ := i₁.add i₂
  have i₄ : Integrable (fun z : ℝ × ℝ => 1 + (z.1 ^ 2 + z.2 ^ 2)) μ := (integrable_const _).add i₃
  rw [hone, ← integral_add i₁ i₂, ← integral_add (integrable_const _) i₃, ← integral_const_mul]
  refine integral_mono (memLp_of_linear_growth h2 hf hC).integrable_sq (i₄.const_mul _) fun z => ?_
  have hz : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h, Real.norm_eq_abs, sq_abs] <;>
      linarith [sq_nonneg z.1, sq_nonneg z.2]
  have hf2 : f z ^ 2 ≤ C ^ 2 * (1 + ‖z‖) ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
  have hsum : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) := by nlinarith [sq_nonneg (1 - ‖z‖)]
  calc f z ^ 2 ≤ C ^ 2 * (2 * (1 + (z.1 ^ 2 + z.2 ^ 2))) := hf2.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg C))
    _ = 2 * C ^ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) := by ring

end Moments

section Normal
variable (p q r : ℝ)

def tri : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (q • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem tri_apply (z : ℝ × ℝ) : tri p q r z = (p * z.1, q * z.1 + r * z.2) := rfl

def normalPair : Measure (ℝ × ℝ) := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (tri p q r)

instance : IsGaussian (normalPair p q r) := by
  unfold normalPair
  infer_instance

theorem memLp_normalPair : MemLp id 2 (normalPair p q r) := IsGaussian.memLp_two_id

theorem integral_normalPair {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂normalPair p q r =
      ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  integral_map (tri p q r).continuous.aemeasurable hf.aestronglyMeasurable

theorem charFunDual_gaussianReal (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = cexp (-((L 1 ^ 2 : ℝ) / 2)) := by
  have hL (x : ℝ) : L x = L 1 * x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have : charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr with x
    rw [hL x, ofReal_mul]
  rw [this, charFun_gaussianReal]
  simp

theorem charFunDual_normalPair (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (normalPair p q r) L =
      cexp (-(((L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 : ℝ) / 2)) := by
  have h₁ : ((L.comp (tri p q r)).comp (.inl ℝ ℝ ℝ)) 1 = L (1, 0) * p + L (0, 1) * q := by
    simpa [tri_apply] using dual_apply L (p, q)
  have h₂ : ((L.comp (tri p q r)).comp (.inr ℝ ℝ ℝ)) 1 = L (0, 1) * r := by
    simpa [tri_apply] using dual_apply L (0, r)
  rw [normalPair, charFunDual_map, charFunDual_prod, charFunDual_gaussianReal, charFunDual_gaussianReal, h₁, h₂,
    ← Complex.exp_add]
  push_cast
  ring_nf

end Normal

end AbcFoundations.Lindeberg
