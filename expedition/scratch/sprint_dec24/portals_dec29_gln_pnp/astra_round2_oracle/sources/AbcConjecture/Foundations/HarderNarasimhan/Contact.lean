module

public import AbcConjecture.Foundations.HarderNarasimhan.Curve
import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.Offsets

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Contact
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 𝔟' : Subbundle₂ M) (c c' : Curve M)
theorem jetLabel_box (z z' : M.F) (q : ℕ) : jetLabel (z ⊞₂ z') q = jetLabel z q ⊞₂ directSumFiltration fun _ => z' := by
  simp only [jetLabel, directSumFiltration_box, Fil.addConst_box]
theorem dist_jetLabel (z z' : M.F) (q : ℕ) : dist (jetLabel z q) (jetLabel z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_jetLabel_eq, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem jetLabel_geo (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    jetLabel (geo z z' t) q = geo (jetLabel z q) (jetLabel z' q) t := by
  simp only [jetLabel, directSumFiltration_geo _ _ ht, isometry_geo (Fil.isometry_addConst _) z z' ht]
theorem Curve.law_fib {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fib p).law = (c.fib p').law :=
  Fil.law_unique _ fun a => (Fil.law_Ici _ a).trans (((c.step a).length_fiber_eq_rank hp').trans ((c.step a).length_fiber_eq_rank hp).symm)
theorem Curve.curve_degree_nonneg₂ : 0 ≤ c.dg := integral_nonneg fun a => (c.step a).subbundle_degree_nonneg
include hg
theorem Subbundle₂.tendsto_con (z : M.F) : Tendsto (fun q : ℕ => (ip (jetLabel z q) (Fil.ind (𝔟.jet g q)) -
    ip (jetLabel (0 : M.F) q) (Fil.ind (𝔟.jet g q))) / q) atTop (𝓝 (𝔟.con g z)) := 𝔟.tendsto_conSeq hg z
theorem Curve.tendsto_con (z : M.F) : Tendsto (fun q : ℕ => (ip (jetLabel z q) (c.jet g hg q) -
    ip (jetLabel (0 : M.F) q) (c.jet g hg q)) / q) atTop (𝓝 (c.con g z)) := by
  simpa only [(c.conSeq_eq_integral hg z _).2, integral_div] using c.tendsto_integral_conSeq hg z
theorem Subbundle₂.con_eq_conInt {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R) : 𝔟.con g z = 𝔟.conInt g z R :=
  𝔟.con_of_intLab hg hz
theorem Curve.con_eq_conInt {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R) : c.con g z = c.conInt g z R := by
  simp only [Curve.con, Curve.conInt, Subbundle₂.con_eq_conInt hg _ hz]
theorem Subbundle₂.con_eq_integral (z : M.F) :
    𝔟.con g z = ∫ θ in (0 : ℝ)..1, 𝔟.con g ((z.addConst θ).round 1 0 one_pos) := 𝔟.con_eq_integral_floorAt hg z
theorem Subbundle₂.con_zero : 𝔟.con g 0 = 0 := 𝔟.con_zero_eq hg
theorem Subbundle₂.con_addConst (z : M.F) (a : ℝ) : 𝔟.con g (z.addConst a) = 𝔟.con g z + a * 𝔟.rk :=
  𝔟.con_eq_add_of_seq hg hg (𝔟.conSeq_addConst hg z a)
theorem Subbundle₂.con_const (S : M.Sub Unit) (z : M.F) : (Subbundle₂.const S).con g z = ip (Fil.ind S) z := by
  have := (Subbundle₂.const S).con_eq_add_of_seq hg hg (z := 0) (z' := z) (m := ip (Fil.ind S) z) fun q => by
    rw [Subbundle₂.conSeq_const hg, Subbundle₂.conSeq_zero, zero_add]
  rwa [Subbundle₂.con_zero hg, zero_add] at this
theorem Subbundle₂.con_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.con g z ≤ 𝔟.con g z' :=
  𝔟.con_le_con hg h
theorem Subbundle₂.con_incr_mono (h𝔟 : 𝔟' ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.con g z - 𝔟'.con g z ≤ 𝔟.con g z' - 𝔟'.con g z' := by
  have := le_of_tendsto_of_tendsto' ((𝔟'.tendsto_conSeq hg z').sub (𝔟'.tendsto_conSeq hg z))
    ((𝔟.tendsto_conSeq hg z').sub (𝔟.tendsto_conSeq hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.conSeq_incr_mono 𝔟' h𝔟 h q) q.cast_nonneg
  linarith
theorem Subbundle₂.con_congr {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.con g' z = 𝔟.con g z := by
  simpa using 𝔟.con_eq_add_of_seq hg hg' (m := 0) fun q => by rw [𝔟.conSeq_row hg hg' h, zero_mul, add_zero]
theorem Subbundle₂.con_width {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.con g z = ip (Fil.ind (𝔟.fib (zeroPt g))) z := by
  have rk : FiniteLengthSystem.lg (𝔟.fib (zeroPt g)) = 𝔟.rk := 𝔟.length_fiber_eq_rank fun h => hg (by
    rw [zeroPt, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have shifted := 𝔟.con_of_unit_range hg (z := z.addConst (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.con_addConst hg, Fil.inner_addConst_right, Fil.mean_ind, FiniteLengthSystem.val_eq_length, rk] at shifted
  exact add_right_cancel shifted
set_option linter.unusedSectionVars false in
theorem Subbundle₂.con_mobius (γ : GL (Fin 2) K) (z : M.F) : (𝔟.subbundleMobius γ).con (g * γ) z = 𝔟.con g z := by
  simp only [Subbundle₂.con, Subbundle₂.mobius_jet]
theorem Subbundle₂.con_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (z : M.F) :
    (𝔟.hom φ).con g (FiniteLengthSystem.mapFiltration₂ φ hφ z) = 𝔟.con g z := by
  simpa using 𝔟.con_eq_add_of_seq hg hg (m := 0) fun q => by rw [𝔟.conSeq_hom φ hφ, zero_mul, add_zero]
omit hg in
theorem Subbundle₂.con_pull (Λ : Lev K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).con (nodeMat s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.con (nodeMat (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (nodeMat v).det ≠ 0 := fun v => by rw [det_nodeMat]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_conSeq (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendsto_conSeq (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.conSeq_pull, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end Contact
end HarderNarasimhan
end AbcFoundations
