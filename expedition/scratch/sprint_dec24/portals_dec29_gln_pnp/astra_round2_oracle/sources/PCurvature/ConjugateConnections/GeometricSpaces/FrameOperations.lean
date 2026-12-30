import PCurvature.ConjugateConnections.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
namespace PCurvatureTheory.Conjugate.Geometric
open Polynomial Matrix Filter Topology Finset
open scoped PowerSeries Kronecker

variable {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] {f g : ℂ → ℂ} {a : ℂ} {q q' : ℂ[X]}

theorem series_mul (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) : seriesAt (fun x => f x * g x) a = seriesAt f a * seriesAt g a := by
  ext n
  simp only [seriesAt, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have : (n.factorial : ℂ) ≠ 0 := mod_cast n.factorial_ne_zero
  rw [Nat.cast_choose ℂ (mem_range_succ_iff.1 hk)]
  field_simp

theorem series_sum {f : μ → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) a) : seriesAt (fun x => ∑ i, f i x) a = ∑ i, seriesAt (f i) a := by
  ext n
  simp [seriesAt, iteratedDeriv_fun_sum fun i _ => (hf i).contDiffAt, sum_div]

theorem series_deriv : seriesAt (deriv f) a = PowerSeries.derivative (seriesAt f a) := by
  ext n
  simp [seriesAt, PowerSeries.coeff_derivative, iteratedDeriv_succ', Nat.factorial_succ]
  field_simp

theorem series_eval (p : ℂ[X]) : seriesAt (fun x => p.eval x) a = (taylor a p : ℂ[X]) := by
  have this (n : ℕ) : iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
    induction n with
    | zero => simp
    | succ n ih => ext; simp [iteratedDeriv_succ, ih, Function.iterate_succ_apply', -Function.iterate_succ]
  ext n
  simp [seriesAt, this, taylor_coeff, ← factorial_smul_hasseDeriv, n.factorial_ne_zero]

theorem expansion_eq {S : Sys ℂ μ} {Y : ℂ → Matrix μ μ ℂ} (hY : ∀ i j, AnalyticAt ℂ (Y · i j) a) (h : SolvesNear S.q S.A Y a) (ha) :
    expansion Y a = (S.shift a ha).fund * (Y a).map (PowerSeries.C (R := ℂ)) := by
  have hp (p : ℂ[X]) : AnalyticAt ℂ (fun x => p.eval x) a := AnalyticOnNhd.eval_polynomial p a trivial
  refine (Sys.Solves.eq_fund_mul (S := S.shift a ha) (Sys.solves_iff.2 fun i j => ?_)).trans (by congr; ext; simp [expansion, seriesAt])
  have : seriesAt (fun x => S.q.eval x * deriv (Y · i j) x) a = seriesAt (fun x => ∑ k, (S.A i k).eval x * Y x k j) a := by
    ext n
    simp only [seriesAt, PowerSeries.coeff_mk]
    exact congrArg (· / _) (EventuallyEq.iteratedDeriv_eq n (h.mono fun x h => h i j))
  rw [series_mul (hp _) (hY i j).deriv, series_sum fun k => (hp _).fun_mul (hY k j)] at this
  simpa [series_mul (hp _) (hY _ j), series_eval, series_deriv, Sys.shift, expansion] using this

theorem expansion_kronecker (Y : ℂ → Matrix μ μ ℂ) (D : Matrix ν ν ℂ) :
    expansion (fun x => Y x ⊗ₖ D) a = expansion Y a ⊗ₖ D.map (PowerSeries.C (R := ℂ)) := by
  ext; simp [expansion, seriesAt, div_mul_eq_mul_div]

theorem expansion_blocks (Y : ℂ → Matrix μ μ ℂ) (Y' : ℂ → Matrix ν ν ℂ) :
    expansion (fun x => fromBlocks (Y x) 0 0 (Y' x)) a = fromBlocks (expansion Y a) 0 0 (expansion Y' a) := by
  ext (i | i) (j | j) <;> simp [expansion, seriesAt]

variable {c Y : ℂ → ℂ → Matrix μ μ ℂ} {c' Y' : ℂ → ℂ → Matrix ν ν ℂ}

theorem realises_kronecker (h : Realises q c Y) {D : Matrix ν ν ℂ} (hD : IsUnit D) :
    Realises q (fun a z => c a z ⊗ₖ 1) fun a x => Y a x ⊗ₖ D := fun a ha => by
  obtain ⟨h1, h2, h3⟩ := h a ha
  exact ⟨fun i j => (h1 ..).mul analyticAt_const, IsUnit.kronecker h2 hD,
    h3.mono fun z h => h.mono fun x h => by simp only [← mul_kronecker_mul, mul_one, h]⟩

theorem realises_blocks (h : Realises q c Y) (h' : Realises q' c' Y') :
    Realises (q * q') (fun a z => fromBlocks (c a z) 0 0 (c' a z)) fun a x => fromBlocks (Y a x) 0 0 (Y' a x) := fun a ha => by
  rw [eval_mul, mul_ne_zero_iff] at ha
  obtain ⟨h1, h2, h3⟩ := h a ha.1
  obtain ⟨k1, k2, k3⟩ := h' a ha.2
  exact ⟨by simp [h1, k1, analyticAt_const], by simp [h2, k2],
    (h3.and k3).mono fun z h => (h.1.and h.2).mono fun x h => by simp [fromBlocks_multiply, h]⟩

theorem realises_pow (h : Realises q c Y) (Q : ℕ) :
    Realises (expand ℂ Q q) (fun a z => c (a ^ Q) (z ^ Q)) fun a x => Y (a ^ Q) (x ^ Q) := fun a ha => by
  obtain ⟨h1, h2, h3⟩ := h (a ^ Q) (by simpa using ha)
  have (z : ℂ) := (continuous_pow Q).tendsto z
  exact ⟨fun i j => (h1 i j).comp (f := (· ^ Q)) (by fun_prop), h2, ((this a).eventually h3).mono fun z => (this z).eventually⟩

theorem expansion_pow {S : Sys ℂ μ} {Y : ℂ → Matrix μ μ ℂ} {Q : ℕ} (hQ : Q ≠ 0) (fix : a ^ Q = a) (hY : ∀ i j, AnalyticAt ℂ (Y · i j) a)
    (h : SolvesNear S.q S.A Y a) (ha) :
    expansion (fun x => Y (x ^ Q)) a = ((S.expand Q hQ).shift a ha).fund * (Y a).map (PowerSeries.C (R := ℂ)) := by
  refine (expansion_eq (Y := fun x => Y (x ^ Q)) (fun i j => (hY i j).comp_of_eq (f := (· ^ Q)) (by fun_prop) fix) ?_ ha).trans (by rw [fix])
  have near := h.and (eventually_all.2 fun i => eventually_all.2 fun j => (hY i j).eventually_analyticAt)
  filter_upwards [((continuous_pow Q).tendsto' a a fix).eventually near] with x ⟨h, an⟩ i j
  have : deriv (fun x => Y (x ^ Q) i j) x = _ := ((an i j).differentiableAt.hasDerivAt.comp x (hasDerivAt_pow Q x)).deriv
  simp only [this, Sys.expand, expand_eval]
  rw [← mul_assoc, h, mul_comm]
  simp [Matrix.mul_apply, mul_sum, mul_assoc]

end PCurvatureTheory.Conjugate.Geometric
