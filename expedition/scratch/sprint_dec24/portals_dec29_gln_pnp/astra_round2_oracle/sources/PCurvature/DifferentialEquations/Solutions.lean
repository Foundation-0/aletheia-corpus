import PCurvature.DifferentialEquations.PicardSeries
import PCurvature.DifferentialEquations.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Module

noncomputable section
namespace PCurvatureTheory.Ode
open Matrix Polynomial Topology
variable {R ι κ μ : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [Fintype ι] {U : Set ℂ} {z z₀ : ℂ}

def Deriv (Y : ℂ → Matrix κ μ R) (D : Matrix κ μ R) (z : ℂ) : Prop := ∀ a b, HasDerivAt (Y · a b) (D a b) z

theorem Deriv.mul {Y : ℂ → Matrix κ ι R} {Z : ℂ → Matrix ι μ R} {D E} (hY : Deriv Y D z) (hZ : Deriv Z E z) :
    Deriv (fun z => Y z * Z z) (D * Z z + Y z * E) z := fun a b => by
  simp only [Matrix.add_apply, mul_apply, ← Finset.sum_add_distrib]
  exact .fun_sum fun c _ => (hY a c).mul (hZ c b)

theorem Deriv.const (c : Matrix κ μ R) (z : ℂ) : Deriv (fun _ => c) 0 z := fun _ _ => hasDerivAt_const _ _

theorem Deriv.congr {Y : ℂ → Matrix κ μ R} {D E} (h : Deriv Y D z) (e : D = E) : Deriv Y E z := e ▸ h

theorem Deriv.transpose {Y : ℂ → Matrix κ μ R} {D} (h : Deriv Y D z) : Deriv (fun z => (Y z)ᵀ) Dᵀ z := fun a b => h b a

theorem hasDerivAt_eval (p : R[X]) (z : ℂ) : HasDerivAt (fun z => p.eval (algebraMap ℂ R z)) ((derivative p).eval (algebraMap ℂ R z)) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.fun_add hq
  | monomial n c =>
    have : HasDerivAt (fun z => algebraMap ℂ R z) 1 z := by simpa [Algebra.algebraMap_eq_smul_one] using (hasDerivAt_id' z).smul_const (1 : R)
    simpa [derivative_monomial, mul_assoc] using (this.fun_pow n).const_mul c

def recip (S : Sys R ι) (z : ℂ) : R := Ring.inverse (S.q.eval (algebraMap ℂ R z))

def Sol (S : Sys R ι) (Y : ℂ → Matrix ι κ R) (z : ℂ) : Prop := Deriv Y (recip S z • (S.A.map (eval (algebraMap ℂ R z)) * Y z)) z

variable {S : Sys R ι} {Y Z : ℂ → Matrix ι κ R}

theorem Sol.mul_const [Fintype κ] (h : Sol S Y z) (c : Matrix κ μ R) : Sol S (Y · * c) z :=
  (Deriv.mul h (.const c z)).congr (by simp [Matrix.mul_assoc])

variable [CompleteSpace R]

omit [Fintype ι] in
theorem hasDerivAt_recip (h : IsUnit (S.q.eval (algebraMap ℂ R z))) (n : ℕ) :
    HasDerivAt (recip S · ^ n) (-(n * recip S z ^ (n + 1) * (derivative S.q).eval (algebraMap ℂ R z))) z := by
  refine (((hasFDerivAt_ringInverse (𝕜 := ℂ) h.unit).comp_hasDerivAt z (hasDerivAt_eval S.q z)).fun_pow n).congr_deriv ?_
  cases n <;> simp [recip, Ring.inverse_of_isUnit h]
  ring

variable [DecidableEq ι] (hU : IsOpen U) (hc : Convex ℝ U) (hq : ∀ z ∈ U, IsUnit (S.q.eval (algebraMap ℂ R z)))
include hU hq

theorem iteratedDeriv_sol (hY : ∀ z ∈ U, Sol S Y z) (n : ℕ) (a b) (hz : z ∈ U) :
    iteratedDeriv n (Y · a b) z = recip S z ^ n * ((higher S.q S.A n).map (eval (algebraMap ℂ R z)) * Y z) a b := by
  induction n generalizing z with
  | zero => simp [higher, Matrix.map_one]
  | succ n ih =>
    have H : Deriv (fun z => (higher S.q S.A n).map (eval (algebraMap ℂ R z))) (((higher S.q S.A n).map derivative).map (eval (algebraMap ℂ R z))) z :=
      fun _ _ => hasDerivAt_eval _ z
    have e (x : R) : (higher S.q S.A (n + 1)).map (eval x) = S.q.eval x • ((higher S.q S.A n).map derivative).map (eval x) -
        (n * (derivative S.q).eval x) • (higher S.q S.A n).map (eval x) + (higher S.q S.A n).map (eval x) * S.A.map (eval x) := by
      ext; simp [higher, mul_apply, eval_finsetSum]
    have u : recip S z * _ = 1 := Ring.inverse_mul_cancel _ (hq z hz)
    rw [iteratedDeriv_succ, (((hasDerivAt_recip (hq z hz) n).fun_mul (H.mul (hY z hz) a b)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun _ => ih)).deriv, e]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    linear_combination -(recip S z ^ n * (((higher S.q S.A n).map derivative).map (eval (algebraMap ℂ R z)) * Y z) a b) * u

include hc

open scoped Matrix.Norms.Operator in
theorem exists_sol (h₀ : z₀ ∈ U) : ∃ Y : ℂ → Matrix ι ι R, Y z₀ = 1 ∧ ∀ z ∈ U, IsUnit (Y z) ∧ Sol S Y z := by
  have d : DifferentiableOn ℂ (fun z a b => recip S z * (S.A a b).eval (algebraMap ℂ R z)) U :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b z hz => by
      simpa using ((hasDerivAt_recip (hq z hz) 1).fun_mul (hasDerivAt_eval (S.A a b) z)).differentiableAt.differentiableWithinAt
  obtain ⟨Y, Y₀, hY⟩ := @exists_solution (Matrix ι ι R) _ _ (inferInstanceAs (CompleteSpace (ι → ι → R))) U hU hc
    (fun z => recip S z • S.A.map (eval (algebraMap ℂ R z))) d z₀ h₀
  refine ⟨Y, Y₀, fun z hz => ⟨(hY z hz).1, fun a b => ?_⟩⟩
  rw [← Matrix.smul_mul]
  exact hasDerivAt_pi.1 ((hasDerivAt_pi (E' := fun _ => ι → R)).1 (hY z hz).2 a) b

theorem sol_unique (hY : ∀ z ∈ U, Sol S Y z) (hZ : ∀ z ∈ U, Sol S Z z) (h₀ : z₀ ∈ U) (e : Y z₀ = Z z₀) (hz : z ∈ U) : Y z = Z z := by
  obtain ⟨F, -, hF⟩ := exists_sol (S := ⟨S.q, -S.Aᵀ, S.unit⟩) hU hc hq h₀
  have k {Y : ℂ → Matrix ι κ R} (hY : ∀ z ∈ U, Sol S Y z) : (F z)ᵀ * Y z = (F z₀)ᵀ * Y z₀ := by
    ext a b
    refine const_of_deriv (f := fun z => ((F z)ᵀ * Y z) a b) hU hc (fun z hz => ((hF z hz).2.transpose.mul (hY z hz)).congr (E := 0) ?_ a b) h₀ hz
    simp [recip, Matrix.map_neg, transpose_map, Matrix.mul_assoc]
  have u := isUnit_det_transpose _ ((isUnit_iff_isUnit_det _).1 (hF z hz).1)
  rw [← nonsing_inv_mul_cancel_left _ (Y z) u, k hY, e, ← k hZ, nonsing_inv_mul_cancel_left _ _ u]

end PCurvatureTheory.Ode
