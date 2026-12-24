/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.RankCircuits.XL.Classic.Song
public import Mathlib.NumberTheory.ModularForms.LFunction
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash

/-! The completed L-function of strongly modular Euler data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

namespace Cadence
open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter
open scoped Real Asymptotics
open OAI.NumberTheory.Transcendence.MixedTate.Modular

def ray (d x : ℝ) : ℍ := ofComplex (Complex.I * (x/d : ℝ))

variable {d x : ℝ}

theorem ray_val (hd : 0 < d) (hx : 0 < x) :
    (ray d x : ℂ) = Complex.I * (x/d : ℝ) := by
  have hi : 0 < (Complex.I * (x/d : ℝ)).im := by
    simpa only [Complex.I_mul_im, Complex.ofReal_re] using div_pos hx hd
  rw [ray, ofComplex_apply_of_im_pos hi]

theorem ray_im (hd : 0 < d) (hx : 0 < x) : (ray d x).im = x/d := by
  change ((ray d x : ℂ)).im = _
  rw [ray_val hd hx, Complex.I_mul_im, Complex.ofReal_re]

theorem ray_top (hd : 0 < d) : Tendsto (ray d) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  exact (tendsto_id.atTop_div_const hd).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun x hx => (ray_im hd hx).symm)

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

theorem ray_invert {w : ℂ} (he : fricke N f = -w • (f : ℍ → ℂ)) (x : ℝ) (hx : 0 < x) :
    f (ray (√N) (1/x)) = (w * (x ^ (2:ℝ) : ℝ)) • f (ray (√N) x) := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  have hd' : (√N : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (√N : ℂ) ^ 2 = N := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
  have hz : toReal (W N) • ray (√N) x = ray (√N) (1/x) := by
    apply UpperHalfPlane.ext
    rw [smul_W hn, ray_val hd hx, ray_val hd (one_div_pos.2 hx)]
    push_cast
    field_simp
    rw [hs, Complex.I_sq]
    ring
  have hf := congrFun he (ray (√N) x)
  rw [fricke, ← slash_rat, rat_slash_apply (pos_W hn), hz, det_W hn,
    denom_toReal, val_W hn, Pi.smul_apply, ray_val hd hx] at hf
  norm_num [smul_eq_mul] at hf ⊢
  rw [mul_pow, mul_pow, Complex.I_sq, div_pow, hs] at hf
  field_simp at hf ⊢
  linear_combination -hf

def completed (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ :=
  mellin (fun x => f (ray (√N) x))

theorem fe {w : ℂ} (_hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) :
    Differentiable ℂ (completed f) ∧
      ∀ s, completed f (2 - s) = w * completed f s := by
  constructor
  · have ha : 0 < (√N : ℝ)⁻¹ := by have := NeZero.pos N; positivity
    have hk : (0:ℤ) < 2 := by decide
    have e : completed f = fun s => (((√N : ℝ)⁻¹ : ℝ) : ℂ)^(-s) * ModularForm.Λ hk f s := by
      funext s
      rw [CuspForm.Λ_eq_mellin, completed, ← smul_eq_mul, ← mellin_comp_mul_right _ _ ha]
      simp only [ray, div_eq_mul_inv]
    rw [e]
    exact (differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).mul (CuspForm.differentiable_Λ hk f)
  · intro s
    let F (t : ℝ) := f (ray (√N) t)
    change mellin F (2-s) = w • mellin F s
    rw [← neg_sub, ← mellin_comp_inv]
    calc
      _ = mellin (fun t => w • ((t : ℂ) ^ (2:ℂ) • F t)) (s-2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [F, ← one_div t, ray_invert he t ht, Real.rpow_ofNat,
          Complex.ofReal_pow, Complex.cpow_two, mul_smul]
      _ = _ := by rw [mellin_const_smul,mellin_cpow_smul,sub_add_cancel]

def scale (N : ℕ) (s : ℂ) := (((2 * π / √N : ℝ) : ℂ))^(-s)

theorem score_ray {g : ℍ → ℂ} {a} (ha : Score g a) (hx : 0 < x) :
    HasSum (fun n => a n * Real.exp (-(n : ℝ) * x)) (g (ray (2*π) x)) := by
  refine (ha _).congr_fun fun n => ?_
  rw [Function.Periodic.qParam, ray_val (by positivity) hx, ← Complex.exp_nat_mul,
    Complex.ofReal_exp]
  congr 2
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

theorem mellin_score {g : ℍ → ℂ} {a : ℕ → ℂ} (ha : Score g a) (h0 : a 0 = 0)
    {s L : ℂ} (hs : 0 < s.re) (h : LSeriesHasSum a s L) (hd : 0 < d) :
    mellin (fun t => g (ray d t)) s =
      ((2 * π / d : ℝ) : ℂ)^(-s) * (Complex.Gamma s * L) := by
  have e : (fun t => g (ray d t)) = (fun t => g (ray (2*π) (2*π/d*t))) := by
    funext t
    rw [ray,ray,show 2*π/d*t/(2*π) = t/d by field_simp]
  rw [e,mellin_comp_mul_left (fun t => g (ray (2*π) t)) _ (by positivity),smul_eq_mul]
  congr 1
  have hm := hasSum_mellin (a := a) (p := fun n => (n : ℝ)) (s := s)
    ?_ hs (fun _ hx => score_ray ha hx) ?_
  · apply hm.unique
    refine (h.mul_left _).congr_fun fun n => ?_
    rw [LSeries.term_def₀ h0, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, mul_assoc]
  · rintro (_|n)
    · exact Or.inl h0
    · right; positivity
  · refine h.summable.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split
    · next h => simp [h, h0]
    · rfl

variable {A : Atlas}

theorem equals_L (ha : Score f A.tune) {s : ℂ} (hs : 3/2 < s.re) :
    completed f s = scale N s * Complex.Gamma s * LSeries A.tune s := by
  rw [mul_assoc]
  exact mellin_score ha A.tune_zero (by linarith : 0 < s.re)
    (A.tune_summable hs).hasSum (by have := NeZero.pos N; positivity)

theorem nz (N : ℕ) [NeZero N] : ((2 * π / √N : ℝ) : ℂ) ≠ 0 := by
  have hn := NeZero.pos N
  exact_mod_cast (show (2*π / √N : ℝ) ≠ 0 by positivity)

theorem scale_ne (s) : scale N s ≠ 0 := by
  rw [scale, Complex.cpow_def_of_ne_zero (nz N)]
  exact Complex.exp_ne_zero _

def plain (f : CuspForm (Gamma0 N) 2) (s : ℂ) :=
  completed f s * (scale N s)⁻¹ * (Complex.Gamma s)⁻¹

theorem plain_diff (hd : Differentiable ℂ (completed f)) : Differentiable ℂ (plain f) := by
  have ds : Differentiable ℂ (scale N) :=
    differentiable_id.neg.const_cpow (Or.inl (nz N))
  exact (hd.mul (ds.inv (fun s => scale_ne s))).mul Complex.differentiable_one_div_Gamma

theorem plain_complete {s : ℂ} (hs : 0 < s.re) :
    completed f s = scale N s * Complex.Gamma s * plain f s := by
  have hg := Complex.Gamma_ne_zero_of_re_pos hs
  have hn : scale N s ≠ 0 := scale_ne s
  rw [plain]
  field_simp

theorem plain_eq (ha : Score f A.tune) {s : ℂ} (hs : 3/2 < s.re) :
    plain f s = LSeries A.tune s := by
  have hp : 0 < s.re := by linarith
  apply mul_left_cancel₀ (mul_ne_zero (scale_ne (N := N) s)
    (Complex.Gamma_ne_zero_of_re_pos hp))
  rw [← plain_complete hp, equals_L ha hs]

end Cadence
end OAI.NumberTheory.RankCircuits.XL.Classic
