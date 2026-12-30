import PCurvature.DifferentialEquations.Main
import PCurvature.Germs.TaylorSeries
import PCurvature.Basic.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace PCurvatureTheory.Riemann
open Filter Topology Matrix Finset
open scoped PowerSeries Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ} {u : ℂ[X]} {B : Matrix ι ι ℂ[X]}

section
open PowerSeries

def pick (j : Fin e) : ℂ⟦X⟧ →+ ℂ⟦X⟧ := .mk' (fun y => .mk fun n => coeff (e * n + j) y) fun _ _ => by ext; simp

theorem coeff_pick (j : Fin e) (y n) : coeff n (pick j y) = coeff (e * n + j) y := by simp [pick]

theorem pick_term (he : e ≠ 0) (j k : Fin e) (y : ℂ⟦X⟧) : pick j (X ^ (k : ℕ) * expand e he y) = if k = j then y else 0 := by
  ext n
  rw [coeff_pick, coeff_X_pow_mul']
  obtain rfl | ne := eq_or_ne k j
  · simp
  · simp only [ne, ↓reduceIte, map_zero, ite_eq_right_iff]
    refine fun le => coeff_expand_of_not_dvd _ _ _ fun d => ne (Fin.ext ?_)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt] using (Nat.modEq_iff_dvd' le).2 d

theorem sum_pick (he : e ≠ 0) (y : ℂ⟦X⟧) : ∑ j : Fin e, X ^ (j : ℕ) * expand e he (pick j y) = y := by
  ext n
  have (y : ℂ⟦X⟧) := Nat.div_add_mod n e ▸ coeff_pick ⟨n % e, n.mod_lt he.bot_lt⟩ y (n / e)
  rw [← this, ← this, map_sum (pick _)]
  simp only [pick_term, sum_ite_eq', mem_univ, ↓reduceIte]

theorem pick_mul (he : e ≠ 0) (j : Fin e) (a y : ℂ⟦X⟧) : pick j (expand e he a * y) = a * pick j y := by
  conv_lhs => rw [← sum_pick he y]
  simp only [mul_sum, mul_left_comm (expand e he a), ← map_mul, map_sum, pick_term, sum_ite_eq', mem_univ, ↓reduceIte]

theorem puiseux_of_expand (he : e ≠ 0) (m : ℕ) {F : Matrix ι ι ℂ⟦X⟧} (hF : F.det ≠ 0)
    (h : ∀ a b, expand e he (u : ℂ⟦X⟧) * (X * derivative (F a b) - (m : ℂ⟦X⟧) * F a b) = (e : ℂ⟦X⟧) * ∑ c, expand e he (B a c : ℂ⟦X⟧) * F c b) : Puiseux u B := by
  have : F.det = ∑ r : ι → Fin e, (∏ b, X ^ (r b : ℕ)) * expand e he (of fun a b => pick (r b) (F a b)).det := by
    have (σ : Equiv.Perm ι) := Fintype.prod_sum fun b (j : Fin e) => X ^ (j : ℕ) * expand e he (pick j (F (σ b) b))
    simp only [sum_pick, prod_mul_distrib] at this
    simp only [det_apply', this, map_sum, map_mul, map_prod, map_intCast, mul_sum, of_apply]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  obtain ⟨r, -, ne⟩ := exists_ne_zero_of_sum_ne_zero (this ▸ hF)
  refine ⟨of fun a b => pick (r b) (F a b), fun b => ((r b : ℕ) - m) / e, fun z => ne (by simp [z]), Matrix.ext fun a b => ?_⟩
  have he' : (e : ℂ) ≠ 0 := mod_cast he
  have := congrArg (pick (r b)) (h a b)
  simp only [← nsmul_eq_mul, map_nsmul, map_sum, pick_mul] at this
  refine smul_right_injective _ he' ?_
  simp only [Nat.cast_smul_eq_nsmul, Matrix.smul_apply, Matrix.add_apply, mul_diagonal, smul_eq_mul, ← mul_smul_comm]
  refine (congrArg _ (PowerSeries.ext fun n => ?_)).trans this
  have θ (y : ℂ⟦X⟧) (n) : coeff n (X * derivative y) = coeff n y * n := by cases n <;> simp [coeff_derivative]
  simp only [map_nsmul, map_add, map_sub, coeff_pick, θ, map_apply, of_apply, PowerSeries.algebraMap_apply, coeff_mul_C]
  simp; field_simp; ring

end

def holo : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg

def toSeries : holo →+* ℂ⟦X⟧ :=
  .mk' ⟨⟨fun f => series f.1, by simpa [Pi.one_def] using Germ.series_eval 1⟩, fun f g => Germ.series_mul f.2 g.2⟩ fun f g => Germ.series_add f.2 g.2

theorem toSeries_apply (f : holo) : toSeries f = series f.1 := rfl

theorem toSeries_eq_zero {f : holo} : toSeries f = 0 ↔ ∀ᶠ v in 𝓝 0, f.1 v = 0 := by
  simpa [toSeries_apply, EventuallyEq] using Germ.series_inj f.2 (analyticAt_const (v := 0))

theorem puiseux_of_analytic (he : e ≠ 0) (m : ℕ) {F : ℂ → Matrix ι ι ℂ} (hF : ∀ a b, AnalyticAt ℂ (F · a b) 0)
    (h : ∃ᶠ v in 𝓝[≠] 0, (F v).det ≠ 0 ∧
      ∀ a b, u.eval (v ^ e) * (v * deriv (F · a b) v - m * F v a b) = e * ∑ c, (B a c).eval (v ^ e) * F v c b) : Puiseux u B := by
  let G : Matrix ι ι holo := of fun a b => ⟨_, hF a b⟩
  let p (q : ℂ[X]) : holo := ⟨(q.eval ·), q.differentiable.analyticAt 0⟩
  have hp (q) : toSeries (p q) = q := Germ.series_eval q
  refine puiseux_of_expand he m (F := toSeries.mapMatrix G) (fun z => ?_) fun a b => ?_
  · rw [← RingHom.map_det, toSeries_eq_zero] at z
    obtain ⟨v, h, z⟩ := (h.and_eventually (nhdsWithin_le_nhds z)).exists
    exact h.1 ((((Pi.evalRingHom _ v).comp holo.subtype).map_det G).symm.trans z)
  · let D : holo := ⟨_, (hF a b).deriv⟩
    have hD : toSeries D = PowerSeries.derivative (toSeries (G a b)) := Germ.series_deriv _
    let E := p (u.expand ℂ e) * (p .X * D - m * G a b) - e * ∑ c, p ((B a c).expand ℂ e) * G c b
    have : toSeries E = 0 := toSeries_eq_zero.2 ((AnalyticAt.frequently_zero_iff_eventually_zero E.2).1
      (h.mono fun v h => by simpa [E, p, D, G, sub_eq_zero] using h.2 a b))
    simpa [E, hp, hD, sub_eq_zero, Fund.coe_expand e he] using this

def Unrolls (S : Sys ℂ ι) (φ : ℂ → ℂ) : Prop := ∃ e ≠ 0, ∃ (m : ℕ) (F : ℂ → Matrix ι ι ℂ), (∀ a b, AnalyticAt ℂ (F · a b) 0) ∧
  ∃ᶠ v in 𝓝[≠] 0, ∃ Y : ℂ → Matrix ι ι ℂ, (S.q.eval (φ (v ^ e)) ≠ 0 ∧ IsUnit (Y (φ (v ^ e))) ∧ S.SolvesAt Y (φ (v ^ e))) ∧
    ∀ᶠ w in 𝓝 v, F w = w ^ m • Y (φ (w ^ e))

theorem Unrolls.puiseux {S : Sys ℂ ι} {φ φ' : ℂ → ℂ} (h : Unrolls S φ) (hφ : ∀ t ≠ 0, HasDerivAt φ (φ' t) t)
    (hB : ∀ t ≠ 0, ∀ a b, (B a b).eval t * S.q.eval (φ t) = u.eval t * t * φ' t * (S.A a b).eval (φ t)) : Puiseux u B := by
  obtain ⟨e, he, m, F, hF, h⟩ := h
  refine puiseux_of_analytic he m hF ((h.and_eventually self_mem_nhdsWithin).mono ?_)
  rintro v ⟨⟨Y, ⟨q, unit, sol⟩, near⟩, (hv : v ≠ 0)⟩
  rw [near.self_of_nhds]
  refine ⟨by simpa [hv] using (isUnit_iff_isUnit_det _).1 unit, fun a b => ?_⟩
  have pow (n : ℕ) : HasDerivAt (· ^ n) (n * v ^ n / v) v := (hasDerivAt_pow n v).congr_deriv (by cases n <;> simp [pow_succ, ← mul_assoc, hv])
  have : HasDerivAt (fun w => Y (φ (w ^ e)) a b) _ v := (((sol a b).comp (v ^ e) (hφ _ (pow_ne_zero e hv))).comp (h := (· ^ e)) v (pow e) :)
  rw [(((pow m).mul this).congr_of_eventuallyEq (near.mono fun w h => congrFun₂ h a b)).deriv]
  simp only [Matrix.smul_apply, smul_eq_mul]
  trans e * (u.eval (v ^ e) * v ^ e * φ' (v ^ e) / S.q.eval (φ (v ^ e)) * v ^ m * (S.A.map (Polynomial.eval (φ (v ^ e))) * Y (φ (v ^ e))) a b)
  · field_simp; ring
  rw [mul_apply, mul_sum]
  exact congrArg _ (sum_congr rfl fun c _ => by rw [eq_div_of_mul_eq q (hB _ (pow_ne_zero e hv) a c), map_apply]; ring)

open Polynomial in
theorem tame_of_unrolls {S : Sys ℂ ι} (h : ∀ s, Unrolls S (· + s)) (h' : Unrolls S (·⁻¹)) : S.Tame := by
  refine ⟨IsAlgClosed.splits _, fun s => (h s).puiseux (fun t _ => (hasDerivAt_id t).add_const s) fun t _ a b => ?_,
    h'.puiseux (fun _ => hasDerivAt_inv) fun t ht a b => ?_⟩
  · simp [taylor_eval]; ring
  · let _ := invertibleOfNonzero (inv_ne_zero ht)
    have (p : ℂ[X]) (le : p.natDegree ≤ S.deg) : (reflect S.deg p).eval t = p.eval t⁻¹ * t ^ S.deg :=
      (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ ht)).1 (by simpa using eval₂_reflect_mul_pow (.id ℂ) t⁻¹ _ p le)
    rw [map_apply, eval_neg, this _ S.natDegree_q_lt.le, this _ (natDegree_mul_le.trans (by simpa [Nat.one_add_le_iff] using S.natDegree_A_lt a b))]
    simp only [eval_mul, eval_X]
    generalize S.q.eval t⁻¹ = x, (S.A a b).eval t⁻¹ = y
    field_simp

end PCurvatureTheory.Riemann
