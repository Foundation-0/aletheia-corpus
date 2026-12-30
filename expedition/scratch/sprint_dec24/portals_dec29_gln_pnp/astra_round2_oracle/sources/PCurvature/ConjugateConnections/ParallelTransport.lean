import PCurvature.ConjugateConnections.Basic
import PCurvature.DifferentialEquations.Main
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S T : Sys ℂ ι} {q q' : ℂ[X]} {c : ℂ → ℂ → Matrix ι ι ℂ}

theorem solvesAt_transport_mul {a : ℂ} (h : S.q.eval a ≠ 0) (B : Matrix ι ι ℂ) : ∀ᶠ z in 𝓝 a, S.SolvesAt (S.transport a · * B) z := by
  filter_upwards [S.eventually_transport h] with z hz i j
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun k _ => by simpa only [mul_assoc] using (hz.2 i k).mul_const (B k j)

theorem has_iff : Has S q c ↔ q.eval 0 ≠ 0 ∧ ∃ B : ℂ → Matrix ι ι ℂ, ∀ a, q.eval a ≠ 0 →
    S.q.eval a ≠ 0 ∧ IsUnit (B a) ∧ ∀ᶠ z in 𝓝 a, S.transport a z * B a = B z * c a z := by
  refine and_congr_right fun _ => ⟨fun ⟨Y, hY, hS⟩ => ⟨fun a => Y a a, fun a ha => ?_⟩,
    fun ⟨B, h⟩ => ⟨fun a z => S.transport a z * B a, fun a ha => ?_, fun a ha => ⟨(h a ha).1, ?_⟩⟩⟩
  · obtain ⟨an, unit, glue⟩ := hY a ha
    obtain ⟨ne, sol⟩ := hS a ha
    have : ∀ᶠ z in 𝓝 a, S.SolvesAt (Y a) z := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      filter_upwards [sol, (an i j).eventually_analyticAt, S.q.continuousAt.eventually_ne ne] with z e an ne
      rw [← e, inv_mul_cancel_left₀ ne]
      exact an.differentiableAt.hasDerivAt
    exact ⟨ne, unit, by filter_upwards [S.eq_transport_mul ne this, glue] with z e g using e ▸ g.self_of_nhds⟩
  · obtain ⟨ne, unit, glue⟩ := h a ha
    refine ⟨fun i j => Finset.analyticAt_fun_sum _ fun k _ => (S.analyticAt_transport ne i k).mul analyticAt_const, by simpa [S.transport_self], ?_⟩
    filter_upwards [glue, (solvesAt_transport_mul ne (B a)).eventually_nhds, S.q.continuousAt.eventually_ne ne] with z e sol ne
    filter_upwards [S.eq_transport_mul ne sol] with x hx
    rw [hx, e, mul_assoc]
  · filter_upwards [solvesAt_transport_mul (h a ha).1 (B a), S.q.continuousAt.eventually_ne (h a ha).1] with z sol ne i j
    rw [(sol i j).deriv, mul_inv_cancel_left₀ ne]

theorem Has.mono (h : Has S q c) (dvd : q ∣ q') (h0 : q'.eval 0 ≠ 0) : Has S q' c := by
  obtain ⟨-, B, h⟩ := has_iff.1 h
  exact has_iff.2 ⟨h0, B, fun a ha => h a fun e => ha (eval_eq_zero_of_dvd_of_eval_eq_zero dvd e)⟩

theorem Has.scale (h : Has S q c) {d : ℂ[X]} (dvd : d ∣ q) (hd) : Has (S.scale d hd) q c := by
  obtain ⟨h0, Y, hY, h⟩ := h
  refine ⟨h0, Y, hY, fun a ha => ⟨?_, Eventually.mono (h a ha).2 fun x e i j => ?_⟩⟩
  · simpa [Sys.scale] using And.intro (fun e => ha (eval_eq_zero_of_dvd_of_eval_eq_zero dvd e)) (h a ha).1
  simp [Sys.scale, mul_assoc, e, Matrix.mul_apply, Finset.mul_sum]

theorem exists_has {E : Subfield ℂ} {B} (h : S.IsBetti E B) : ∃ c, Has S S.q c ∧ ∀ a z i j, c a z i j ∈ E := by
  classical
  let c a z := (B z)⁻¹ * (S.transport a z * B a)
  have unit z := (isUnit_iff_isUnit_det _).1 (h.1 z)
  refine ⟨fun a z => if ∀ i j, c a z i j ∈ E then c a z else 0,
    has_iff.2 ⟨by simpa [coeff_zero_eq_eval_zero] using S.unit, B, fun a ha => ⟨ha, h.1 a, ?_⟩⟩, fun a z => ?_⟩
  · obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff_ball.1 ((S.q.continuousAt.eventually_ne ha).and (solvesAt_transport_mul ha (B a)))
    filter_upwards [Metric.ball_mem_nhds a hr] with z hz
    rw [ite_eq_left, mul_nonsing_inv_cancel_left _ _ (unit z)]
    intro i j
    refine h.2 _ (fun z i => (S.transport a z * B a) i j) Metric.isOpen_ball (convex_ball a r)
      (fun z hz => ⟨(good z hz).1, hasDerivAt_pi.2 fun i => (good z hz).2 i j⟩) a (Metric.mem_ball_self hr) z hz (fun i => ?_) i
    change c a a i j ∈ E
    simp only [c, S.transport_self, one_mul, nonsing_inv_mul _ (unit a), Matrix.one_apply]
    split_ifs <;> simp
  beta_reduce
  split_ifs with m
  exacts [m, by simp]

theorem Has.map (h : Has S q c) (σ : ℂ →+* ℂ) {P : ℂ → Matrix ι ι ℂ}
    (hP : ∀ᶠ a in cofinite ⊔ pure 0, IsUnit (P a) ∧ ∀ᶠ z in 𝓝 a, P z * (S.transport a z).map σ = T.transport a z * P a) :
    ∃ q, Has T q fun a z => (c a z).map σ := by
  have (p : ℂ → Prop) (h : ∀ᶠ a in cofinite ⊔ pure 0, p a) : ∃ q : ℂ[X], q.eval 0 ≠ 0 ∧ ∀ a, q.eval a ≠ 0 → p a := by
    rw [eventually_sup, eventually_cofinite, eventually_pure] at h
    have key (a : ℂ) : (∏ z ∈ h.1.toFinset, (X - C z : ℂ[X])).eval a ≠ 0 ↔ p a := by simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    exact ⟨_, (key 0).2 h.2, fun a => (key a).1⟩
  obtain ⟨q', h0, hP⟩ := this _ hP
  obtain ⟨h1, B, h⟩ := has_iff.1 h
  refine ⟨q * q' * T.q, has_iff.2 ⟨by simpa [coeff_zero_eq_eval_zero, h0, h1] using T.unit, fun a => P a * (B a).map σ, fun a ha => ?_⟩⟩
  simp only [eval_mul, mul_ne_zero_iff] at ha
  obtain ⟨-, unit, e⟩ := h a ha.1.1
  obtain ⟨unit', e'⟩ := hP a ha.1.2
  refine ⟨ha.2, unit'.mul (unit.map σ.mapMatrix), ?_⟩
  filter_upwards [e, e'] with z e e'
  rw [← mul_assoc, ← e', mul_assoc, ← Matrix.map_mul, e, Matrix.map_mul, mul_assoc]

end PCurvatureTheory.Conjugate
