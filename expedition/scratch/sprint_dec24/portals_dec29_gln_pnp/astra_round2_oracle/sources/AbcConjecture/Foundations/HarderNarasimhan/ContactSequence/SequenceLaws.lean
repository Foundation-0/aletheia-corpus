module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.Sequence
public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.JetMaps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem directSumFiltration_geo {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geo (directSumFiltration x) (directSumFiltration y) t = directSumFiltration fun j => geo (x j) (y j) t := by
  simp only [geo_eq_box _ _ ht, directSumFiltration_smul, directSumFiltration_box]

theorem jetLabel_addConst (z : M.F) (a : ℝ) (q : ℕ) : jetLabel (z.addConst a) q = (jetLabel z q).addConst a := by
  ext1
  funext b
  simp only [Fil.addConst_step, jetLabel_step, sub_right_comm]

namespace Subbundle₂
variable (𝔟 𝔟' : Subbundle₂ M) {g : Matrix (Fin 2) (Fin 2) K}

theorem conSeq_addConst (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.conSeq g (z.addConst a) q = 𝔟.conSeq g z q + a * 𝔟.rk * q := by
  rw [conSeq, conSeq, jetLabel_addConst, Fil.inner_addConst_left, Fil.mean_ind, FiniteLengthSystem.val_eq_length, 𝔟.length_jet hg]
  ring

theorem conSeq_const (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).conSeq g z q = ip (Fil.ind S) z * q := by
  rw [conSeq, const_jet S hg, indicator_directSumSub, jetLabel, jetLabel, inner_directSumFiltration, inner_directSumFiltration, ← Finset.sum_sub_distrib]
  simp [Fil.inner_addConst_left, coneInner_comm z, mul_comm]

theorem stepLen_mono (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.stepLen g q z a ≤ 𝔟.stepLen g q z' a :=
  FiniteLengthSystem.length_strictMono.monotone (inf_le_inf_left _ (directSumSub_mono fun _ => h _))

theorem conSeq_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.conSeq g z q ≤ 𝔟.conSeq g z' q := by
  rw [← sub_nonneg, conSeq_sub]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.stepLen_mono q h a)

theorem conSeq_incr_mono (h𝔟 : 𝔟' ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    𝔟'.conSeq g z' q - 𝔟'.conSeq g z q ≤ 𝔟.conSeq g z' q - 𝔟.conSeq g z q := by
  rw [conSeq_sub, conSeq_sub]
  refine integral_mono (𝔟'.integrable_stepLen_sub g q z' z) (𝔟.integrable_stepLen_sub g q z' z) fun a => ?_
  have le := ValLat.rel_mono_left (inf_le_inf_left (𝔟.jet g q) ((directSumSub_mono fun _ => h _ :
    (jetLabel z q).step a ≤ (jetLabel z' q).step a))) (𝔟'.jet g q)
  simp only [ValLat.rel, inf_right_comm _ _ (𝔟'.jet g q), inf_eq_right.2 (jet_mono h𝔟 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem conSeq_row {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.conSeq g' z q = 𝔟.conSeq g z q := by
  have step : ∀ (y : M.F) b, 𝔟.stepLen g' q y b = 𝔟.stepLen g q y b := fun y b =>
    𝔟.jetLen_row hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [conSeq_eq_integral, step]

theorem conSeq_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).conSeq g (FiniteLengthSystem.mapFiltration₂ φ hφ z) q = 𝔟.conSeq g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).stepLen g q (FiniteLengthSystem.mapFiltration₂ φ hφ y) b = 𝔟.stepLen g q y b := fun y b =>
    𝔟.jetLen_hom φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = FiniteLengthSystem.mapFiltration₂ φ hφ 0 := (Fil.mapVal_const _ _ _ 0).symm
  simp only [conSeq_eq_integral, zero, step]

theorem stepLen_pull (Λ : Lev K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).stepLen (nodeMat s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.stepLen (nodeMat (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [stepLen, jetLen_pull]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [Fil.smul_step (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem conSeq_pull (Λ : Lev K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).conSeq (nodeMat s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.conSeq (nodeMat (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_stepLen_sub (nodeMat (Λ.up 1 s)) m z 0
  rw [conSeq_eq_integral, ← HCone.smul_zero (X := M.F) (Λ.q : ℝ≥0)]
  simp only [stepLen_pull, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.stepLen (nodeMat (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.stepLen (nodeMat (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.stepLen (nodeMat (Λ.up 1 s)) m z a - 𝔟.stepLen (nodeMat (Λ.up 1 s)) m 0 a,
    ← conSeq_eq_integral]
  simp

theorem con_eq_add_of_seq {N : FiniteLengthSystem.{0} K} {𝔠 : Subbundle₂ N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.conSeq g' z' q = 𝔟.conSeq g z q + m * q) :
    𝔠.con g' z' = 𝔟.con g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_conSeq hg' z') (((𝔟.tendsto_conSeq hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem rk_le_mass : 𝔟.rk ≤ M.mass := by
  rw [← 𝔟.length_fiber_eq_rank (p := (1, 0)) (by simp)]
  exact FiniteLengthSystem.length_strictMono.monotone le_top

end Subbundle₂
end HarderNarasimhan
end AbcFoundations
