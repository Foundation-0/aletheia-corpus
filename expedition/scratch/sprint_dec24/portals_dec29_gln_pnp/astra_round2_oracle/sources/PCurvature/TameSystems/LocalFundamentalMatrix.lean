import PCurvature.TameSystems.FormalTruncation
import PCurvature.DifferentialEquations.Main
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Group.Pi.Units

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PCurvatureTheory.TamePoint
open Matrix Polynomial Filter Topology Metric Complex
open scoped Matrix.Norms.Operator Real
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℂ[X]} {B : Matrix ι ι ℂ[X]} {F : ℂ → Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem hasDerivAt_iff {F' : Matrix ι ι ℂ} {z : ℂ} : HasDerivAt F F' z ↔ ∀ a b, HasDerivAt (F · a b) (F' a b) z :=
  (hasDerivAt_pi (E' := fun _ : ι => ι → ℂ)).trans (forall_congr' fun _ => hasDerivAt_pi)

def size (g : Matrix ι ι ℂ) : ℝ := max ‖g‖ ‖g⁻¹‖

theorem size_nonneg (g : Matrix ι ι ℂ) : 0 ≤ size g := le_max_of_le_left (norm_nonneg _)

theorem size_mul (g h : Matrix ι ι ℂ) : size (g * h) ≤ size g * size h := by
  refine max_le (norm_mul_le_of_le (le_max_left ..) (le_max_left ..)) ?_
  rw [Matrix.mul_inv_rev, mul_comm (size g)]
  exact norm_mul_le_of_le (le_max_right ..) (le_max_right ..)

theorem norm_entry_le (g : Matrix ι ι ℂ) (a b) : ‖g a b‖ ≤ ‖g‖ := by
  show ‖g a b‖₊ ≤ ‖g‖₊
  rw [linfty_opNNNorm_def]
  exact Finset.le_sup_of_le (Finset.mem_univ a) (Finset.single_le_sum (f := (‖g a ·‖₊)) (by simp) (Finset.mem_univ b))

theorem norm_le_of_meromorphic (h : ∀ a b, MeromorphicAt (F · a b) 0) : ∀ᶠ k : ℕ in atTop, ∀ᶠ v in 𝓝[≠] 0, ‖F v‖ ≤ ‖v‖⁻¹ ^ k := by
  obtain ⟨n, hn⟩ : MeromorphicAt F 0 := by
    have : F = fun v => ∑ a, ∑ b, F v a b • single a b (1 : ℂ) := funext fun v => by simpa using matrix_eq_sum_single (F v)
    rw [this]
    exact .fun_sum fun a _ => .fun_sum fun b _ => (h a b).fun_smul (.const ..)
  filter_upwards [eventually_gt_atTop n] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have := ((continuous_norm.pow (k + 1)).continuousAt.mul hn.continuousAt.norm).eventually_lt_const (u := 1) (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with v hv (ne : v ≠ 0)
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by simp [norm_smul]; ring)) (le_of_lt hv)

theorem meromorphic_det (h : ∀ a b, MeromorphicAt (F · a b) 0) : MeromorphicAt (fun v => (F v).det) 0 := by
  simp only [det_apply']
  exact .fun_sum fun _ _ => .fun_mul (.const ..) (.fun_prod fun _ _ => h ..)

theorem size_le_of_meromorphic (h : ∀ a b, MeromorphicAt (F · a b) 0) : ∀ᶠ k : ℕ in atTop, ∀ᶠ v in 𝓝[≠] 0, size (F v) ≤ ‖v‖⁻¹ ^ k := by
  have (a b : ι) : MeromorphicAt (fun v => (F v)⁻¹ a b) 0 := by
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
    refine (meromorphic_det h).fun_inv.fun_mul (meromorphic_det fun c d => ?_)
    by_cases e : c = b <;> simp only [updateRow_apply, e, ite_true, ite_false]
    exacts [.const .., h c d]
  filter_upwards [norm_le_of_meromorphic h, norm_le_of_meromorphic this] with k a b
  filter_upwards [a, b] with v using max_le

theorem eventually_eval_ne {p : ℂ[X]} (hp : p ≠ 0) {e : ℕ} (he : 0 < e) : ∀ᶠ v : ℂ in 𝓝[≠] 0, p.eval (v ^ e) ≠ 0 := by
  filter_upwards [nhdsNE_le_cofinite _ (finite_setOfPred_isRoot ((expand_ne_zero he).2 hp)).compl_mem_cofinite] with v hv
  simpa using hv

theorem exists_meromorphic (h : Puiseux u B) (hu : u ≠ 0) : ∃ e > 0, ∃ F : ℂ → Matrix ι ι ℂ, (∀ a b, MeromorphicAt (F · a b) 0) ∧
    ∀ᶠ v in 𝓝[≠] 0, IsUnit (F v) ∧ HasDerivAt F (((e : ℕ) / (v * u.eval (v ^ e))) • B.map (eval (v ^ e)) * F v) v := by
  obtain ⟨ε, h⟩ := h.exists_truncation hu
  obtain ⟨e, he, hE⟩ : ∃ e : ℕ, 0 < e ∧ ∀ a, ∃ E : ℤ, (E : ℂ) = e * ε a := by
    refine ⟨∏ a, (ε a).den, Finset.prod_pos fun _ _ => Rat.pos _, fun a => ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun a => (ε a).den) (Finset.mem_univ a)
    exact ⟨c * (ε a).num, by rw [hc, Rat.cast_def]; push_cast; field_simp⟩
  choose E hE using hE
  obtain ⟨n, hk⟩ : ∃ n : ℕ, ∀ a b, ∃ k : ℕ, (e * n : ℕ) + E b - E a - 1 = k := by
    refine (eventually_all.2 fun a => eventually_all.2 fun b => ?_ : ∀ᶠ n in atTop, _).exists
    filter_upwards [eventually_gt_atTop (E a - E b).toNat] with n hn
    have := Nat.le_mul_of_pos_left n he
    exact Int.eq_ofNat_of_zero_le (by omega)
  choose k hk using hk
  obtain ⟨G, N, d, hG, d0, h⟩ := h n
  obtain ⟨r, hr, hd⟩ := eventually_nhds_iff_ball.1 <|
    ContinuousAt.eventually_ne (g := fun v : ℂ => d.eval (v ^ e)) (x := 0) (y := 0) (by fun_prop) (by simpa [he.ne'])
  let A (v : ℂ) : Matrix ι ι ℂ := .of fun a b => e * v ^ k a b * (N a b).eval (v ^ e) / d.eval (v ^ e)
  obtain ⟨Z, -, hZ⟩ := exists_solution (a := A) isOpen_ball (convex_ball 0 r) (fun v hv => by
    have := hd v hv
    have (a b : ι) : DifferentiableAt ℂ (A · a b) v := by simp only [A, of_apply]; fun_prop (disch := assumption)
    exact (hasDerivAt_iff.2 fun a b => (this a b).hasDerivAt).differentiableAt.differentiableWithinAt) (mem_ball_self hr)
  let W (v : ℂ) : Matrix ι ι ℂ := G.map (eval (v ^ e)) * diagonal (v ^ E ·)
  have hW (v a b) : W v a b = (G a b).eval (v ^ e) * v ^ E b := mul_diagonal ..
  refine ⟨e, he, fun v => W v * Z v, fun a b => ?_, ?_⟩
  · simp only [Matrix.mul_apply, hW]
    refine .fun_sum fun c _ => .fun_mul (.fun_mul (Differentiable.analyticAt (by fun_prop) _).meromorphicAt (by fun_prop)) ?_
    exact (DifferentiableOn.analyticAt (fun v hv => (hasDerivAt_iff.1 (hZ v hv).2 c b).differentiableAt.differentiableWithinAt)
      (ball_mem_nhds 0 hr)).meromorphicAt
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hr), eventually_eval_ne hu he, eventually_eval_ne hG he]
    with v (v0 : v ≠ 0) hv u0 G0
  have d0 := hd v hv
  refine ⟨.mul (.mul ?_ ?_) (hZ v hv).1, ?_⟩
  · exact (isUnit_iff_isUnit_det _).2 (((evalRingHom (v ^ e)).map_det G).symm.trans_ne G0).isUnit
  · exact isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => (zpow_ne_zero _ v0).isUnit)
  suffices HasDerivAt W ((e / (v * u.eval (v ^ e))) • B.map (eval (v ^ e)) * W v - W v * A v) v from
    (this.fun_mul (hZ v hv).2).congr_deriv (by simp only [sub_mul, mul_assoc, sub_add_cancel])
  refine hasDerivAt_iff.2 fun a b => ?_
  have e₁ : (B.map (eval (v ^ e)) * W v) a b = ((B * G) a b).eval (v ^ e) * v ^ E b := by
    simp [Matrix.mul_apply, hW, eval_finsetSum, Finset.sum_mul, mul_assoc]
  have e₂ : (W v * A v) a b = ((G * N) a b).eval (v ^ e) * (e * (v ^ e) ^ n * v ^ E b / v / d.eval (v ^ e)) := by
    simp only [Matrix.mul_apply, hW, eval_finsetSum, Finset.sum_mul, A, of_apply, eval_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← zpow_natCast v (k c b), ← hk, zpow_sub₀ v0, zpow_sub₀ v0, zpow_add₀ v0, zpow_natCast, pow_mul, zpow_one]
    field_simp
  simp only [hW, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, e₁, e₂, smul_eq_mul]
  refine ((((G a b).hasDerivAt _).comp v (hasDerivAt_pow e v)).fun_mul (hasDerivAt_zpow (E b) v (.inl v0))).congr_deriv ?_
  have := congr(eval (v ^ e) $(h a b))
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, eval_pow] at this
  rw [zpow_sub_one₀ v0, pow_sub₀ v v0 he, hE, pow_one, Function.comp_apply]
  generalize v ^ e = t at *
  linear_combination (norm := (field_simp; ring)) -(e * v ^ E b / (v * u.eval t * d.eval t)) * this

theorem exists_periodic (h : Puiseux u B) (hu : u ≠ 0) : ∃ (e k : ℕ) (Φ : ℂ → Matrix ι ι ℂ), 0 < e ∧ Φ.Periodic (e * (2 * π * I)) ∧
    ∀ᶠ τ in comap re atBot, IsUnit (Φ τ) ∧ size (Φ τ) ≤ ‖exp τ‖⁻¹ ^ k ∧
      HasDerivAt Φ ((u.eval (exp τ))⁻¹ • B.map (eval (exp τ)) * Φ τ) τ := by
  obtain ⟨e, he, F, m, h⟩ := exists_meromorphic h hu
  obtain ⟨k, hk⟩ := eventually_atTop.1 (size_le_of_meromorphic m)
  have e0 : (e : ℂ) ≠ 0 := mod_cast he.ne'
  have t : Tendsto (fun τ => exp (τ / e)) (comap re atBot) (𝓝[≠] 0) :=
    tendsto_exp_comap_re_atBot_nhdsNE.comp (tendsto_comap_iff.2 <| by
      simpa [Function.comp_def] using (tendsto_comap (f := re)).atBot_div_const (Nat.cast_pos.2 he))
  refine ⟨e, k, fun τ => F (exp (τ / e)), he, fun τ => by simp [add_div, e0, exp_add], ?_⟩
  filter_upwards [t.eventually h, t.eventually (hk _ (Nat.le_mul_of_pos_left k he))] with τ ⟨a, b⟩ c
  have p : exp (τ / e) ^ e = exp τ := by rw [← exp_nat_mul, mul_div_cancel₀ _ e0]
  refine ⟨a, by rwa [pow_mul, inv_pow _ e, ← norm_pow, p] at c, (b.scomp τ ((hasDerivAt_id' τ).div_const _).cexp).congr_deriv ?_⟩
  rw [p, ← smul_mul_assoc, smul_smul]
  congr 2
  field_simp

end PCurvatureTheory.TamePoint
