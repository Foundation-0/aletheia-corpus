module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.JetLengths
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

private theorem integral_glue {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_div_of_affine {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem exists_tendsto_of_near {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, near⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (near q)
  have h₂ := abs_le.1 (near N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem dist_directSumFiltration_sq (x y : J → M.F) : dist (directSumFiltration x) (directSumFiltration y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq, ← coneInner_self, inner_directSumFiltration, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem indicator_directSumSub (S : J → M.Sub Unit) : Fil.ind (directSumSub S) = directSumFiltration fun j => Fil.ind (S j) := by
  ext1
  funext a
  change _ = directSumSub fun j => (Fil.ind (S j)).step a
  simp only [Fil.ind_step]
  split_ifs
  exacts [directSumSub_top.symm, rfl, directSumSub_bot.symm]
end

theorem jetLabel_step (z : M.F) (q : ℕ) (a : ℝ) : (jetLabel z q).step a = directSumSub fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_jetLabel_eq (z z' : M.F) (q : ℕ) : dist (jetLabel z q) (jetLabel z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, jetLabel, jetLabel, dist_directSumFiltration_sq]
  simp [Fil.dist_addConst]

theorem within_of_intLab {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) : z.Within R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace Subbundle₂
variable (𝔟 : Subbundle₂ M) {g : Matrix (Fin 2) (Fin 2) K}

def conSeq (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  ip (jetLabel z q) (Fil.ind (𝔟.jet g q)) - ip (jetLabel (0 : M.F) q) (Fil.ind (𝔟.jet g q))

def stepLen (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.jetLen g q fun i => z.step (a - i)

theorem integrable_stepLen_sub (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.stepLen g q z a - 𝔟.stepLen g q z' a := by
  have := (Fil.integrable_val_inf_step (𝔟.jet g q) (jetLabel z q)).sub
    (Fil.integrable_val_inf_step (𝔟.jet g q) (jetLabel z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem conSeq_sub (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.conSeq g z q - 𝔟.conSeq g z' q = ∫ a, (𝔟.stepLen g q z a - 𝔟.stepLen g q z' a) := by
  rw [conSeq, conSeq, sub_sub_sub_cancel_right, coneInner_comm, coneInner_comm (jetLabel z' q), Fil.inner_ind_eq_integral₂,
    Fil.inner_ind_eq_integral₂, ← integral_sub (Fil.integrable_val_inf_step _ _) (Fil.integrable_val_inf_step _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem conSeq_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.conSeq g 0 q = 0 := sub_self _

theorem conSeq_eq_integral (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.conSeq g z q = ∫ a, (𝔟.stepLen g q z a - 𝔟.stepLen g q 0 a) := by
  rw [← conSeq_sub, conSeq_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem stepLen_add_of_le {z : M.F} {R : ℝ} (hz : z.Within R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.stepLen g (q + n) z a = 𝔟.stepLen g q z a + n * 𝔟.rk :=
  𝔟.jetLen_add_of_top hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem stepLen_succ_of_lt {z : M.F} {R : ℝ} (hz : z.Within R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.stepLen g (q + 1) z a = 𝔟.stepLen g q z (a - 1) := by
  rw [stepLen, 𝔟.jetLen_succ_of_bot hg (hz.high _ (by simpa using h)), stepLen]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem stepLen_zero {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.stepLen g (2 * R) 0 a = R * 𝔟.rk := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact Fil.const_step_of_lt (by linarith [h.1])
  have top := 𝔟.jetLen_add_of_top hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => Fil.const_step_of_le (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [jetLen_zero, zero_add, zero_add] at top
  rw [two_mul, stepLen, 𝔟.jetLen_add_of_bot hg R bot, top]

theorem conSeq_succ {z : M.F} {R : ℕ} (hz : z.Within R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.conSeq g z (q + 1) =
    𝔟.conSeq g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.stepLen g (2 * R) z a - R * 𝔟.rk) := by
  have h0 : (0 : M.F).Within R := Fil.within_zero.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [conSeq_eq_integral, conSeq_eq_integral, integral_glue (𝔟.integrable_stepLen_sub g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.stepLen_add_of_le hg hz le, 𝔟.stepLen_add_of_le hg h0 le, 𝔟.stepLen_zero hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.stepLen_add_of_le hg hz le, 𝔟.stepLen_add_of_le hg h0 le]
    ring
  · intro a ha
    rw [𝔟.stepLen_succ_of_lt hg hz _ ha, 𝔟.stepLen_succ_of_lt hg h0 _ ha]

theorem abs_conSeq_div_sub_le (z z' : M.F) (q : ℕ) :
    |𝔟.conSeq g z q / q - 𝔟.conSeq g z' q / q| ≤ √𝔟.rk * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := abs_coneInner_sub_le (Fil.ind (𝔟.jet g q)) (jetLabel z q) (jetLabel z' q)
  rw [← Real.sqrt_sq (nrm_nonneg _), Fil.nrm_ind_sq, FiniteLengthSystem.val_eq_length, 𝔟.length_jet hg, dist_jetLabel_eq,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', conSeq, conSeq, sub_sub_sub_cancel_right, coneInner_comm,
    coneInner_comm (jetLabel z' q)]
  exact h

theorem tendsto_conSeq_of_within {z : M.F} {R : ℕ} (hz : z.Within R) : Tendsto (fun q : ℕ => 𝔟.conSeq g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.stepLen g (2 * R) z a - R * 𝔟.rk))) :=
  tendsto_div_of_affine fun _ hq => 𝔟.conSeq_succ hg hz hq

theorem tendsto_conSeq (z : M.F) : Tendsto (fun q : ℕ => 𝔟.conSeq g z q / q) atTop (𝓝 (𝔟.con g z)) := by
  refine tendsto_nhds_limUnder (exists_tendsto_of_near fun ε hε => ?_)
  have lim := (Fil.tendsto_dist_clip z).const_mul √𝔟.rk
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendsto_conSeq_of_within hg (R := n) (Fil.within_clip_self z n),
    fun q => (𝔟.abs_conSeq_div_sub_le hg _ _ q).trans hn.le⟩

theorem con_eq_window {z : M.F} {R : ℕ} (hz : z.Within R) :
    𝔟.con g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.stepLen g (2 * R) z a - R * 𝔟.rk) :=
  tendsto_nhds_unique (𝔟.tendsto_conSeq hg z) (𝔟.tendsto_conSeq_of_within hg hz)

theorem abs_con_sub_le (z z' : M.F) : |𝔟.con g z - 𝔟.con g z'| ≤ √𝔟.rk * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_conSeq hg z).sub (𝔟.tendsto_conSeq hg z')).abs (𝔟.abs_conSeq_div_sub_le hg z z')

end Subbundle₂
end HarderNarasimhan
end AbcFoundations
