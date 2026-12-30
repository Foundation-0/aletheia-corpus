module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveGradedFiber.Laws
public import AbcConjecture.Foundations.HarderNarasimhan.ContactOfCurves
public import AbcConjecture.Foundations.HadamardValuedLattices.HarderNarasimhanExistence.ChoquetIntegral

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberCurve

section Choquet
variable {L : Type*} [RkLat L]

theorem choquet_sub_le {f g k : L → ℝ} (f0 : f ⊥ = 0) (g0 : g ⊥ = 0) (k0 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : Fil L} (hx : (Set.range x.step).Finite) :
    Fil.choquet f x - Fil.choquet g x ≤ Fil.choquet k x := by
  have hf := HNExistence.integrable_of_finite f0 hx
  have hg := HNExistence.integrable_of_finite g0 hx
  have hk := HNExistence.integrable_of_finite k0 hx
  rw [HNExistence.choquet_eq_integral hf, HNExistence.choquet_eq_integral hg, HNExistence.choquet_eq_integral hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end Choquet

variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace IsGradedEval
variable {j : ℕ} {s : OnePoint K} {c : Cells M} {F : Cv Λ M →o M.Sub Unit} (hF : IsGradedEval j s c F)
include hF

private theorem con_gen_le (y : M.F) (i : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) :
    Cv.con s y (Cv.gen Λ (j + i) 𝔟 h) - Cv.con s ((Λ.Q j)⁻¹ • c.z) (Cv.gen Λ (j + i) 𝔟 h) ≤
      ip (Fil.ind (F (Cv.gen Λ (j + i) 𝔟 h))) (c.degen.fil y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.Q_pos j).ne'
    rw [← mul_smul]
    congr 1
    simp only [Lev.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have degen : ∀ w, (c.smul (Λ.q ^ i)).degen.fil w = c.degen.fil w := fun w =>
    Fil.ext (funext fun a => hF.grSub_smul i _)
  have count := 𝔟.contact_sub_le_inner_subbundleGradedFiber (det_ne (Λ.root (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [degen, smul_z, smul_z', scale, scale, FiniteLengthSystem.Degen.fil, Fil.mapVal_smul, ← smul_box, coneInner_smul_right] at count
  rw [Cv.con_gen, Cv.con_gen, hF.gen, Subbundle₂.conAt, Subbundle₂.conAt, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.Q_pos _))]
  exact count

theorem con_le (y : M.F) (x : Cv Λ M) : Cv.con s y x - Cv.con s ((Λ.Q j)⁻¹ • c.z) x ≤
    ip (Fil.ind (F x)) (c.degen.fil y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.degen.fil y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (ValLat.le_of_dense (dense_above j)
    (f := fun x => Cv.con s y x - Cv.con s z x - ip (Fil.ind (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < nrm y + nrm z + nrm w + 1 := by linarith [nrm_nonneg y, nrm_nonneg z, nrm_nonneg w]
    refine ⟨(ε / (nrm y + nrm z + nrm w + 1)) ^ 2, by positivity, fun x' near => ?_⟩
    have root : √(ValLat.d1 x x') ≤ ε / (nrm y + nrm z + nrm w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, near.le⟩
    have h₁ := Cv.con_sub_le s y x x'
    have h₂ := Cv.con_sub_le s z x' x
    have h₃ := (abs_le.1 (Fil.abs_inner_ind_sub_le (F x) (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hF.d1_le x x')) (nrm_nonneg w)
    rw [ValLat.d1_comm] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (ValLat.d1 x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.con_gen_le y i 𝔟 h)

theorem con_sub_le (y : M.F) (ξ : CurveFiltration Λ M) : CurveFiltration.con s y ξ - CurveFiltration.con s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    ip (c.degen.fil y ⊞₂ (Λ.Q j)⁻¹ • c.z') (Fil.mapVal F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.degen.fil y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (CurveFiltration.con s u : CurveFiltration Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨nrm u, nrm_nonneg u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (CurveFiltration.con_lip_right ξ η s u)).continuous
  refine Fil.dense_finite_steps.induction (P := fun ξ => CurveFiltration.con s y ξ - CurveFiltration.con s z ξ ≤
    ip w (Fil.mapVal F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (continuous_coneInner.comp (continuous_const.prodMk (Fil.mapVal_lip F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, Cv.con s u (⊤ : Cv Λ M) = u.mean := fun u => by rw [← Cv.cst_top, Cv.con_cst, Fil.inner_ind_top₂]
  have bot : ∀ u : M.F, Cv.con s u (⊥ : Cv Λ M) = 0 := fun u => by
    rw [← Cv.cst_bot, Cv.con_cst, Fil.ind_bot, coneInner_zero_left]
  have means : y.mean = z.mean + w.mean := by
    have law : (c.degen.fil y).mean = y.mean := by rw [Fil.mean, FiniteLengthSystem.Degen.law_fil, Fil.mean]
    rw [hw, Fil.mean_box, (c.opp.smul _).mean, law]
    ring
  have le := choquet_sub_le (k := fun x => ip (Fil.ind (F x)) w) (bot y) (bot z)
    (by rw [hF.bot, Fil.ind_bot, coneInner_zero_left]) (by rw [top, top, hF.top, Fil.inner_ind_top₂, means, add_sub_cancel_left])
    (hF.con_le y) hξ
  rw [coneInner_comm, Fil.inner_eq_choquet₂]
  simpa only [CurveFiltration.con, Fil.choquet, Fil.mapVal_step, hF.top] using le
end IsGradedEval

end HarderNarasimhan.GradedFiberCurve
end AbcFoundations
