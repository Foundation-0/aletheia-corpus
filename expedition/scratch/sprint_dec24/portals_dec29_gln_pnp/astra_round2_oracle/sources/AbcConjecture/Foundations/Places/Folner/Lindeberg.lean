module

public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus
import AbcConjecture.Foundations.Places.Lindeberg.WeakConvergence
import AbcConjecture.Foundations.Places.Lindeberg.Product
import AbcConjecture.Foundations.Places.Lindeberg.Pairs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

def CopyWord.Fine (W : ℕ → CopyWord) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def CopyWord.law (W : CopyWord) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section Law
open ProbabilityTheory Lindeberg
variable (W : CopyWord) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem measurable_wordSum : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem isProbabilityMeasure_law : IsProbabilityMeasure (W.law μ) := by
  unfold CopyWord.law
  infer_instance

private theorem memLp_law (h2 : MemLp id 2 μ) : MemLp id 2 (W.law μ) := by
  rw [CopyWord.law, memLp_map_measure_iff aestronglyMeasurable_id (measurable_wordSum W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem charFunDual_law (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.law μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, CopyWord.law,
    integral_map (measurable_wordSum W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem integral_dual (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem integral_sq_law (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.law μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (memLp_dual h2 L).const_mul _
  have hmean : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      integral_dual h2 h0, mul_zero]
  have hvar : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) hmean, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (integral_dual h2 h0 L)] at hvar
  rw [CopyWord.law, integral_map (measurable_wordSum W).aemeasurable (by fun_prop), ← hvar]
  simp

private theorem tendsto_charFunDual_law {W : ℕ → CopyWord} (hW : CopyWord.Fine W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).law μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (memLp_dual h2 L)
  have hL0 : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), integral_dual h2 h0]
  have ho := charFun_sub_exp_isLittleO (μ.map L) hL2 hL0
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [charFunDual_law] using tendsto_prod_exp (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end Law

theorem CopyWord.Fine.lindeberg {W : ℕ → CopyWord} (hW : CopyWord.Fine W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).law μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := Lindeberg.exists_cholesky fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (Lindeberg.integral_sq_comb h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).law μ) := isProbabilityMeasure_law (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).law μ) L) atTop
      (𝓝 (charFunDual (Lindeberg.normalPair p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (Lindeberg.dual_apply L z)),
        Lindeberg.integral_sq_comb h2, ← hp, ← hq, ← hr]
      ring
    rw [Lindeberg.charFunDual_normalPair, hQ]
    exact tendsto_charFunDual_law hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).law μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).law μ = ∫ z, z.1 ^ 2 ∂μ :=
      integral_sq_law (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).law μ = ∫ z, z.2 ^ 2 ∂μ :=
      integral_sq_law (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact Lindeberg.integral_sq_le_of_linear_growth (memLp_law (W i) h2) hf hC
  rw [← Lindeberg.integral_normalPair p q r hf]
  exact Lindeberg.tendsto_integral_of_sq_le (Lindeberg.tendsto_integral_of_charFunDual hchar) hf
    (fun i => Lindeberg.memLp_of_linear_growth (memLp_law (W i) h2) hf hC)
    (Lindeberg.memLp_of_linear_growth (Lindeberg.memLp_normalPair p q r) hf hC) hbound

end AbcFoundations
