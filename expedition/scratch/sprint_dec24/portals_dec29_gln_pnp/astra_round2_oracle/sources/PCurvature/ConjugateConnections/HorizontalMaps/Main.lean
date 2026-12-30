import PCurvature.ConjugateConnections.HorizontalMaps.Defs
import PCurvature.ConjugateConnections.HorizontalMaps.Gluing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries

variable {μ : Type} [Fintype μ] [DecidableEq μ]

namespace Horizontal

def short (N : ℕ → ℕ) : Subalgebra ℂ[X] (ℕ → ℂ[X]) where
  carrier := {p | ∃ d, ∀ n, (p n).natDegree ≤ d * (N n + 1)}
  algebraMap_mem' p := ⟨p.natDegree, fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  add_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨max d e, fun n => (natDegree_add_le_of_le (hd n) (he n)).trans (by simp)⟩
  mul_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d + e, fun n => (natDegree_mul_le_of_le (hd n) (he n)).trans (by simp [add_mul])⟩

variable (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) (q' : ℂ[X]) (A' : Matrix μ μ ℂ[X])

theorem defect_short {N : ℕ → ℕ} {Δ : ℕ → ℂ[X]} {P : ℕ → Matrix μ μ ℂ[X]} (hΔ : Δ ∈ short N) (hP : ∀ i j, (P · i j) ∈ short N) (i j : μ) :
    (fun n => defect q A q' A' (Δ n) (P n) i j) ∈ short N := by
  have hd {p} (h : p ∈ short N) : (fun n => derivative (p n)) ∈ short N :=
    Exists.imp (fun d h n => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h n))) h
  have hs {p} (c : ℂ[X]) (h : p ∈ short N) := (short N).smul_mem h c
  convert add_mem (hs (q * q') (sub_mem (mul_mem hΔ (hd (hP i j))) (mul_mem (hd hΔ) (hP i j))))
    (mul_mem hΔ (sub_mem (hs q' (sum_mem (t := .univ) fun k _ => hs (A k j) (hP i k))) (hs q (sum_mem (t := .univ) fun k _ => hs (A' i k) (hP k j))))) using 1
  funext n
  simp [defect, Matrix.mul_apply, mul_comm]

def hom (z : ℂ) : (μ → μ → ℂ) →L[ℂ] μ → μ → ℂ := LinearMap.toContinuousLinearMap (E := μ → μ → ℂ) (F' := μ → μ → ℂ)
  ((q'.eval z)⁻¹ • LinearMap.mulLeft ℂ (A'.map (eval z)) - (q.eval z)⁻¹ • LinearMap.mulRight ℂ (A.map (eval z)) : Module.End ℂ (Matrix μ μ ℂ))

theorem hom_apply (z : ℂ) (M : μ → μ → ℂ) (i j : μ) :
    hom q A q' A' z M i j = (q'.eval z)⁻¹ * ∑ k, (A' i k).eval z * M k j - (q.eval z)⁻¹ * ∑ k, M i k * (A k j).eval z := rfl

theorem isOpen_ordinary (p : ℂ[X]) : IsOpen {z | p.eval z ≠ 0} := isOpen_ne_fun p.continuous continuous_const

theorem analytic_hom : AnalyticOnNhd ℂ (hom q A q' A') {z | (q * q').eval z ≠ 0} := by
  refine ((contDiffOn_clm_apply.2 fun M => DifferentiableOn.contDiffOn ?_ (isOpen_ordinary _)).differentiableOn one_ne_zero).analyticOnNhd (isOpen_ordinary _)
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j z hz => DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨h, h'⟩ : q.eval z ≠ 0 ∧ q'.eval z ≠ 0 := by simpa using hz
  exact ((q'.differentiableAt.inv h').mul (.fun_sum fun k _ => (A' i k).differentiableAt.mul_const (M k j))).sub
    ((q.differentiableAt.inv h).mul (.fun_sum fun k _ => (A k j).differentiableAt.const_mul (M i k)))

end Horizontal
open Horizontal

variable {q q' : ℂ[X]} {A A' : Matrix μ μ ℂ[X]}

theorem NearlyEquivalent.isomonodromic (h : NearlyEquivalent q A q' A') (hq : q ≠ 0) (hq' : q' ≠ 0) : Isomonodromic q A q' A' := by
  obtain ⟨C, h⟩ := h
  choose N hN Δ P hΔ hP hΔ' hP' hE using fun n : ℕ => ((eventually_ge_atTop 1).and_frequently (h n)).exists
  let L (n : ℕ) : ℝ := n * N n
  have hC (n) : C * N n ≤ |C| * (N n + 1) := by nlinarith [le_abs_self C, abs_nonneg C, (N n).cast_nonneg (α := ℝ)]
  have deg {p : ℕ → ℂ[X]} (h : ∀ n, Size (N n) (exp (C * N n)) (p n)) : p ∈ short N := ⟨1, fun n => by linarith [(h n).1]⟩
  have mod {p : ℕ → ℂ[X]} (h : ∀ n, Size (N n) (exp (C * N n)) (p n)) (a) : ∀ᶠ x in around ℕ a, Horizontal.Small N 0 fun n => (p n).eval (x n) :=
    (around_bounded continuousAt_id).mono fun x => Small.eval ⟨|C|, by simpa using hC⟩ (fun n => (h n).2) (deg h)
  have thick {p} (hp : p ∈ short N) (h : ∀ n, ∃ k, exp (-C * N n) ≤ ‖(p n).coeff k‖) : Thick N p :=
    ⟨hp, |C|, fun n => (h n).imp fun k => le_trans (by simpa using hC n)⟩
  have hPd (i j) := deg fun n => hP n i j
  have hd (n z) : HasDerivAt (fun z i j => (P n i j).eval z) (fun i j => (derivative (P n i j)).eval z) z :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (P n i j).hasDerivAt z
  obtain ⟨a, ha⟩ : ∃ a, (q * q').eval a ≠ 0 := by_contra fun h => mul_ne_zero hq hq' (zero_of_eval_zero _ (not_exists_not.1 h))
  obtain ⟨S, hS, hn⟩ := exists_global (L := L) (P := fun n z i j => (P n i j).eval z) (isOpen_ordinary (q * q')) (fun b hb =>
    ⟨thick (deg hΔ) hΔ', mod hΔ b, analytic_hom q A q' A' b hb, fun n z => (hd n z).differentiableAt, by
      filter_upwards [around_bounded continuousAt_id, around_moderate N ((q * q').continuousAt.inv₀ hb),
        around_forall ((isOpen_ordinary (q * q')).eventually_mem hb)] with x hx hi h0
      refine Small.pi.2 fun i => Small.pi.2 fun j => (hi.mul (Small.eval (L := L) ⟨0, by simp [L]⟩ (fun n => hE n i j)
        (defect_short q A q' A' (deg hΔ) hPd i j) hx)).congr fun n => ?_
      obtain ⟨h, h'⟩ : q.eval (x n) ≠ 0 ∧ q'.eval (x n) ≠ 0 := by simpa using h0 n
      simp [(hd _ _).deriv, hom_apply, defect, Matrix.mul_apply, eval_finsetSum]
      field_simp
      ring⟩) ha
  by_contra H
  have hdet : (fun n => (P n).det) ∈ short N := by
    simpa only [det_apply', Finset.sum_fn, Finset.prod_fn] using!
      sum_mem (t := .univ) fun (σ : Equiv.Perm μ) _ => mul_mem (intCast_mem (short N) σ.sign) (prod_mem (t := .univ) fun i _ => hPd (σ i) i)
  obtain ⟨x, ⟨h0, hi⟩, hn, hx, hm⟩ := (((thick hdet hP').frequently a).and_eventually (Eventually.and hn
    ((around_forall ((isOpen_ordinary (q * q')).eventually_mem ha)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => mod (fun n => hP n i j) a)))).exists
  have hz (n) : (Matrix.of (S n (x n))).det = 0 := by_contra fun h =>
    H ⟨fun z => .of (S n z), ⟨x n, hx n, (isUnit_iff_isUnit_det _).2 (Ne.isUnit h)⟩, fun z hz i j =>
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hS n z hz) i) j).congr_deriv (by simp only [div_eq_inv_mul]; rfl)⟩
  obtain ⟨K, hK⟩ : Horizontal.Small N L fun _ => (1 : ℂ) := (hi.mul (Small.det_sub (f := fun n => (evalRingHom (x n)).mapMatrix (P n))
    (g := fun n => (Δ n).eval (x n) • Matrix.of (S n (x n))) (fun n => by simp only [Pi.zero_apply, L]; positivity) hm
    fun i j => Small.pi.1 (Small.pi.1 hn i) j)).congr fun n => by rw [det_smul, ← RingHom.map_det, hz]; simp [h0]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |K|)
  have h₁ : (n : ℝ) * N n ≤ K * (N n + 1) := by simpa using hK n
  have h₂ : (1 : ℝ) ≤ N n := mod_cast hN n
  nlinarith [le_abs_self K, abs_nonneg K]

end PCurvatureTheory.Conjugate
