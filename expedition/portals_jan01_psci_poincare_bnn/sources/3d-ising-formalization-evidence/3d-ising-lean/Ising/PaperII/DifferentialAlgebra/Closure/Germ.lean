import Ising.PaperII.DifferentialAlgebra.Closure.Main
import Ising.Shared.HighField.Virial.Series

set_option autoImplicit false

/-!
# Analytic germs as formal germs (stage P2R)

Auxiliary file for `cor:physicalexclusion` (App. I l.531-549) and for the analytic convention of
l.348-354.

* `p2R_taylor c f`: the Taylor series of `f : ℂ → ℂ` at the point `c`, a formal power series in
  the local parameter `ξ - c`.
* `p2R_anAlg c`: the algebra of the functions analytic at `c`; `p2R_taylorHom c`: the Taylor
  expansion as a homomorphism of `ℂ`-algebras `p2R_anAlg c → ℂ⟦X⟧`, commuting with `d/dξ`
  (`p2R_taylor_deriv`) and injective on germs (`p2R_taylor_eq_zero_iff`).
* `p2R_germAt c f`: the germ of `f` at `c` as an element of the field of germs `ℂ((ξ - c))`.
* `p2R_germAt_DA`: if the germ of `f` at `c` is differentially algebraic over `ℂ(ξ)`, then `f`
  satisfies near `c` a differential equation `Q(f, f', …, f^{(n)}) = 0` with a nonzero polynomial
  `Q` with constant coefficients.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The Taylor series of `f` at `c`, in the local parameter `X = ξ - c`. -/
def p2R_taylor (c : ℂ) (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c

/-- The Taylor series at `c` is the Taylor series at `0` of the translated function. -/
theorem p2R_taylor_eq (c : ℂ) (f : ℂ → ℂ) :
    p2R_taylor c f = blockEq_series_taylor fun z ↦ f (c + z) := by
  ext n
  rw [p2R_taylor, blockEq_series_taylor, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  congr 1
  have h := congrFun (iteratedDeriv_comp_const_add n f c) 0
  rw [h, add_zero]

/-- A function analytic at `c` is, near `c`, the absolutely convergent sum of its Taylor
series. -/
theorem p2R_taylor_eval {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) :
    ∀ᶠ z in 𝓝 (0 : ℂ), BlockEqSeriesEval (p2R_taylor c f) z (f (c + z)) := by
  have hg : AnalyticAt ℂ (fun z ↦ f (c + z)) 0 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ c + z) 0 := by fun_prop
    exact AnalyticAt.comp_of_eq hf h1 (add_zero c)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have hd : DifferentiableOn ℂ (fun z ↦ f (c + z)) (Metric.ball 0 R) := fun z hz ↦
    (hball z hz).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  have hz' : ‖z‖ < R := mem_ball_zero_iff.mp hz
  rw [p2R_taylor_eq]
  exact ⟨blockEq_series_taylor_summable hd hz', blockEq_series_taylor_hasSum hd hz'⟩

/-- A power series that sums to `f(c + z)` near `z = 0` is the Taylor series of `f` at `c`. -/
theorem p2R_taylor_unique {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) {p : ℂ⟦X⟧}
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ PowerSeries.coeff n p * z ^ n) (f (c + z))) :
    p2R_taylor c f = p :=
  blockEq_series_eq_of_eventually ((p2R_taylor_eval hf).mono fun _ h ↦ h.2) hp

/-- The functions analytic at `c` form a `ℂ`-algebra. -/
def p2R_anAlg (c : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f c}
  mul_mem' hf hg := AnalyticAt.mul hf hg
  add_mem' hf hg := AnalyticAt.add hf hg
  algebraMap_mem' _ := analyticAt_const

/-- **The Taylor expansion at `c`** as a homomorphism of `ℂ`-algebras. -/
def p2R_taylorHom (c : ℂ) : p2R_anAlg c →ₐ[ℂ] ℂ⟦X⟧ :=
  AlgHom.ofLinearMap
    { toFun := fun f ↦ p2R_taylor c f
      map_add' := fun f g ↦ by
        refine p2R_taylor_unique (AnalyticAt.add f.2 g.2) ?_
        filter_upwards [p2R_taylor_eval f.2, p2R_taylor_eval g.2] with z h1 h2
        exact (blockEq_series_eval_add h1 h2).2
      map_smul' := fun a f ↦ by
        refine p2R_taylor_unique (analyticAt_const.mul f.2) ?_
        filter_upwards [p2R_taylor_eval f.2] with z h1
        rw [RingHom.id_apply, PowerSeries.smul_eq_C_mul]
        exact (blockEq_series_eval_mul (blockEq_series_eval_C a z) h1).2 }
    (by
      refine p2R_taylor_unique analyticAt_const (Eventually.of_forall fun z ↦ ?_)
      exact (blockEq_series_eval_one z).2)
    (fun f g ↦ by
      refine p2R_taylor_unique (AnalyticAt.mul f.2 g.2) ?_
      filter_upwards [p2R_taylor_eval f.2, p2R_taylor_eval g.2] with z h1 h2
      exact (blockEq_series_eval_mul h1 h2).2)

/-- The value of the Taylor homomorphism. -/
theorem p2R_taylorHom_apply (c : ℂ) (f : p2R_anAlg c) :
    p2R_taylorHom c f = p2R_taylor c f :=
  rfl

/-- The Taylor expansion commutes with the derivative. -/
theorem p2R_taylor_deriv (c : ℂ) (f : ℂ → ℂ) :
    p2R_taylor c (deriv f) = PowerSeries.derivative (p2R_taylor c f) := by
  ext n
  rw [PowerSeries.coeff_derivative, p2R_taylor, p2R_taylor, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, iteratedDeriv_succ', Nat.factorial_succ]
  have h1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp

/-- The Taylor expansions of the derivatives are the derivatives of the Taylor expansion. -/
theorem p2R_taylor_iteratedDeriv (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    p2R_taylor c (iteratedDeriv k f) = spread_iterDeriv k (p2R_taylor c f) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    rfl
  | succ k ih => rw [iteratedDeriv_succ, p2R_taylor_deriv, ih, spread_iterDeriv_succ]

/-- The Taylor series of a function analytic at `c` is zero if and only if the function vanishes
near `c`. -/
theorem p2R_taylor_eq_zero_iff {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) :
    p2R_taylor c f = 0 ↔ ∀ᶠ ξ in 𝓝 c, f ξ = 0 := by
  have htrans : Tendsto (fun ξ : ℂ ↦ ξ - c) (𝓝 c) (𝓝 0) := by
    have h1 : ContinuousAt (fun ξ : ℂ ↦ ξ - c) c := by fun_prop
    simpa using h1.tendsto
  have htrans' : Tendsto (fun z : ℂ ↦ c + z) (𝓝 0) (𝓝 c) := by
    have h1 : ContinuousAt (fun z : ℂ ↦ c + z) 0 := by fun_prop
    simpa using h1.tendsto
  constructor
  · intro h0
    filter_upwards [htrans.eventually (p2R_taylor_eval hf)] with ξ hξ
    have h1 := hξ.2
    rw [h0, add_sub_cancel] at h1
    simp only [map_zero, zero_mul] at h1
    exact h1.unique hasSum_zero
  · intro h0
    refine p2R_taylor_unique hf ?_
    filter_upwards [htrans'.eventually h0] with z hz
    rw [hz]
    simp

/-- Functions that agree near `c` have the same Taylor series at `c`. -/
theorem p2R_taylor_congr {c : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 c] g) :
    p2R_taylor c f = p2R_taylor c g := by
  ext n
  rw [p2R_taylor, p2R_taylor, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

/-- **The germ of `f` at `c`**, as an element of the field of germs `ℂ((ξ - c))`. -/
def p2R_germAt (c : ℂ) (f : ℂ → ℂ) : (p2R_laurent ℂ c).K :=
  p2R_ofPS ℂ c (p2R_taylor c f)

/-- The derivatives of the germ are the germs of the derivatives. -/
theorem p2R_germAt_iterate (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    (⇑(p2R_laurent ℂ c).d)^[n] (p2R_germAt c f) =
      p2R_ofPS ℂ c (spread_iterDeriv n (p2R_taylor c f)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, spread_iterDeriv_succ, p2R_ofPS_d]

/-- Derivatives of a function analytic at `c` are analytic at `c`. -/
theorem p2R_iteratedDeriv_analytic {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) c := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- The function `Q(f, f', f'', …)` for a polynomial `Q` with constant coefficients. -/
theorem p2R_taylor_aeval {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (Q : MvPolynomial ℕ ℂ) :
    AnalyticAt ℂ (fun ξ ↦ MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q) c ∧
      p2R_taylor c (fun ξ ↦ MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q) =
        MvPolynomial.aeval (fun k ↦ spread_iterDeriv k (p2R_taylor c f)) Q := by
  let j : ℕ → p2R_anAlg c := fun k ↦ ⟨iteratedDeriv k f, p2R_iteratedDeriv_analytic hf k⟩
  set F : p2R_anAlg c := MvPolynomial.aeval j Q with hF
  have h1 : (F : ℂ → ℂ) = fun ξ ↦ MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q := by
    funext ξ
    have h2 : (F : ℂ → ℂ) ξ = ((Pi.evalAlgHom ℂ (fun _ : ℂ ↦ ℂ) ξ).comp (p2R_anAlg c).val) F := rfl
    rw [h2, hF, MvPolynomial.comp_aeval_apply]
    rfl
  rw [← h1]
  refine ⟨F.2, ?_⟩
  rw [← p2R_taylorHom_apply, hF, MvPolynomial.comp_aeval_apply]
  congr 2
  funext k
  exact p2R_taylor_iteratedDeriv c f k

/-- **Differential algebraicity of an analytic germ.** If the germ of `f` at `c` is differentially
algebraic over `ℂ(ξ)`, then for some nonzero polynomial `Q` with constant coefficients
`Q(f, f', …) = 0` in a neighbourhood of `c`. -/
theorem p2R_germAt_DA {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c)
    (h : p2R_DAx (p2R_laurent ℂ c) (p2R_germAt c f)) :
    ∃ Q : MvPolynomial ℕ ℂ, Q ≠ 0 ∧
      ∀ᶠ ξ in 𝓝 c, MvPolynomial.aeval (fun k ↦ iteratedDeriv k f ξ) Q = 0 := by
  obtain ⟨Q, hQ0, hQ⟩ := (p2R_DAx_iff _).mp h
  refine ⟨Q, hQ0, ?_⟩
  obtain ⟨h1, h2⟩ := p2R_taylor_aeval hf Q
  refine (p2R_taylor_eq_zero_iff h1).mp ?_
  rw [h2]
  apply p2R_ofPS_injective ℂ c
  rw [map_zero, MvPolynomial.comp_aeval_apply, ← hQ]
  congr 2
  funext n
  exact (p2R_germAt_iterate c f n).symm

end

end Ising3D
