module

public import AbcConjecture.Foundations.HarderNarasimhan.FibersOfCurves
public import AbcConjecture.Foundations.Preliminaries.Filtrations.ChoquetIntegral

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace CurveContact

theorem con_bot (s : OnePoint K) (z : M.F) : Cv.con s z (⊥ : Cv Λ M) = 0 := by
  rw [← Cv.cst_bot, Cv.con_cst, Fil.ind_bot, coneInner_zero_left]
theorem con_top (s : OnePoint K) (z : M.F) : Cv.con s z (⊤ : Cv Λ M) = z.mean := by
  rw [← Cv.cst_top, Cv.con_cst, Fil.inner_ind_top₂]
theorem con_ind (s : OnePoint K) (z : M.F) (x : Cv Λ M) : CurveFiltration.con s z (Fil.ind x) = Cv.con s z x :=
  Fil.choquet_ind (con_bot s z) x
theorem con_smul (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : CurveFiltration Λ M) : CurveFiltration.con s z (a • ξ) = a * CurveFiltration.con s z ξ :=
  Fil.choquet_smul (con_bot s z) a ξ

omit [Infinite K] in
def smulCurve (c : Curve M) (a : ℝ) (ha : 0 < a) : Curve M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem toStrongCurve_smulCurve (c : Curve M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (smulCurve c a ha).toStrongCurve Λ f = a • c.toStrongCurve Λ f :=
  Fil.ext (funext fun b => (Fil.smul_step ha.ne' (c.toStrongCurve Λ f) b).symm)

omit [Infinite K] in
def indCurve (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : Curve M where
  step a := if a ≤ 0 then Subbundle₂.const ⊤ else if a ≤ 1 then 𝔟 else Subbundle₂.const ⊥
  fin := (toFinite {Subbundle₂.const ⊤, 𝔟, Subbundle₂.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(Subbundle₂.const_finDeg _).1, h, (Subbundle₂.const_finDeg _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : Subbundle₂ M, 𝔠 ≤ Subbundle₂.const ⊤ := fun 𝔠 e => le_top.trans (Subbundle₂.const_top e).ge
    have bot : ∀ 𝔠 : Subbundle₂ M, Subbundle₂.const ⊥ ≤ 𝔠 := fun 𝔠 e => (Subbundle₂.const_bot e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem toStrongCurve_indCurve (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) (f : ℕ) :
    (indCurve 𝔟 h).toStrongCurve Λ f = Fil.ind (Cv.gen Λ f 𝔟 h) := by
  refine CurveFiltration.ext_fib _ _ fun s => Fil.ext (funext fun a => ?_)
  change Subbundle₂.fib (if a ≤ 0 then Subbundle₂.const ⊤ else if a ≤ 1 then 𝔟 else Subbundle₂.const ⊥) _ =
    ((Fil.ind (Cv.gen Λ f 𝔟 h)).step a).1 s
  rw [Fil.ind_step]
  split_ifs
  exacts [(Subbundle₂.const_fib ..).trans (Cv.top_ev s).symm, rfl, (Subbundle₂.const_fib ..).trans (Cv.bot_ev s).symm]

variable (c c' : Curve M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem det_ne : (nodeMat s).det ≠ 0 := by rw [det_nodeMat]; exact one_ne_zero
omit [Infinite K] in
private theorem Q_pos : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.Q_pos f)

private theorem con_eq : c.con (nodeMat (Λ.root f s)) (Λ.Q f • z) = Λ.Q f * CurveFiltration.con s z (c.toStrongCurve Λ f) := by
  rw [Curve.con_toStrongCurve, mul_div_cancel₀ _ (Q_pos f).ne']

private theorem sqrt_genericProduct_self : √(c.genericProduct c) = nrm (c.toStrongCurve Λ f) := by
  rw [← Curve.inner_toStrongCurve (Λ := Λ) c c f, coneInner_self, Real.sqrt_sq (nrm_nonneg _)]

private theorem genericDist_eq : c.genericDist c' = dist (c.toStrongCurve Λ f) (c'.toStrongCurve Λ f) := by
  rw [Curve.genericDist, ← Curve.inner_toStrongCurve (Λ := Λ) c c f, ← Curve.inner_toStrongCurve (Λ := Λ) c' c' f,
    ← Curve.inner_toStrongCurve (Λ := Λ) c c' f, coneInner_self, coneInner_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg]

private theorem fib_zeroPt : c.fib (zeroPt (nodeMat (Λ.root f s))) = (c.toStrongCurve Λ f).fib s := by
  rw [Curve.toStrongCurve_fib]
  rcases zeroPt_nodeMat (Λ.root f s) with e | e
  · rw [e]
  · refine Fil.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).fib_smul _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_inner_const :
    Tendsto (fun v : OnePoint K => ip z (c.fib (pt v))) cofinite (𝓝 (ip (CurveFiltration.cst Λ z) (c.toStrongCurve Λ f))) := by
  have := (CurveFiltration.tendsto_inner_fiber_cofinite (CurveFiltration.cst Λ z) (c.toStrongCurve Λ f)).comp
    (Function.LeftInverse.injective (Λ.root_up f)).tendsto_cofinite
  simpa only [Function.comp_def, CurveFiltration.cst_fib, Curve.toStrongCurve_fib, Λ.root_up] using this

theorem fin_box : CurveFiltration.con s z (c.toStrongCurve Λ f) + ip (CurveFiltration.cst Λ z') (c.toStrongCurve Λ f) ≤ CurveFiltration.con s (z ⊞₂ z') (c.toStrongCurve Λ f) := by
  have := c.con_box (det_ne (Λ.root f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_inner_const (Λ := Λ) c f _)
  rw [← smul_box, con_eq, con_eq, CurveFiltration.cst_smul, coneInner_smul_left, ← mul_add] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem fin_le_fib : CurveFiltration.con s z (c.toStrongCurve Λ f) ≤ ip z ((c.toStrongCurve Λ f).fib s) := by
  have := c.con_le_fib (det_ne (Λ.root f s)) (Λ.Q f • z)
  rw [con_eq, fib_zeroPt, coneInner_smul_left] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem fin_quad : (CurveFiltration.con s z (c.toStrongCurve Λ f) - CurveFiltration.con s z' (c.toStrongCurve Λ f)) -
    (CurveFiltration.con s z (c'.toStrongCurve Λ f) - CurveFiltration.con s z' (c'.toStrongCurve Λ f)) ≤ dist z z' * dist (c.toStrongCurve Λ f) (c'.toStrongCurve Λ f) := by
  have := c.con_quad (det_ne (Λ.root f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [con_eq, con_eq, con_eq, con_eq, HCone.dist_smul, genericDist_eq (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem fin_lip : CurveFiltration.con s z (c.toStrongCurve Λ f) - CurveFiltration.con s z' (c.toStrongCurve Λ f) ≤ dist z z' * nrm (c.toStrongCurve Λ f) := by
  have := c.con_lip (det_ne (Λ.root f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [con_eq, con_eq, HCone.dist_smul, sqrt_genericProduct_self (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem fin_concave : GConcave fun z => CurveFiltration.con s z (c.toStrongCurve Λ f) := fun z z' t ht => by
  have := c.con_concave (det_ne (Λ.root f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← HCone.smul_geo _ _ _ ht, con_eq, con_eq, con_eq, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

theorem fin_ray : ip (c.toStrongCurve Λ f) (c'.toStrongCurve Λ f) - √(dist z z' ^ 2 + nrm (c.toStrongCurve Λ f) ^ 2 -
    2 * (CurveFiltration.con s z' (c.toStrongCurve Λ f) - CurveFiltration.con s z (c.toStrongCurve Λ f))) * nrm (c'.toStrongCurve Λ f) ≤
      CurveFiltration.con s z' (c'.toStrongCurve Λ f) - CurveFiltration.con s z (c'.toStrongCurve Λ f) := by
  have := (smulCurve c (Λ.Q f) (Λ.Q_pos f)).con_ray (det_ne (Λ.root f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [con_eq, con_eq, con_eq, con_eq, sqrt_genericProduct_self (Λ := Λ) c' f, ← Curve.inner_toStrongCurve (Λ := Λ) _ _ f,
    ← Curve.inner_toStrongCurve (Λ := Λ) _ _ f, toStrongCurve_smulCurve c (Λ.Q_pos f), con_smul, con_smul, coneInner_self, nrm_smul,
    coneInner_smul_left, HCone.dist_smul] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (Q_pos (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Q_pos f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (Q_pos f)

end CurveContact
end HarderNarasimhan
end AbcFoundations
