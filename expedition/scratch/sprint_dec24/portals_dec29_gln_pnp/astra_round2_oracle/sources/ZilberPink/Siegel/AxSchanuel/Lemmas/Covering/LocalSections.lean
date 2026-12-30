import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private lemma evP_derivative_ne_zero {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : evP P w y = 0) :
    evP (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => evP R w y) huv
  simp only [evP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem local_holomorphic_section_implication : C1a_of := by
  intro hC0 hC0i g m d e _ _ _ U Q w0 q0 hsol
  classical
  obtain ⟨hh, hΩ, hroot⟩ := hsol
  have hder : ∀ j, evP (Polynomial.derivative (Q.P j)) w0 (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => evP_derivative_ne_zero _ _ (Q.sep j) w0 _ hh (hroot j)
  choose y hyan hyw0 _ hyuniq using fun j => hC0 d (Q.P j) w0 _ (hroot j) (hder j)
  obtain ⟨f, hf⟩ := U.existsInjectiveFderiv q0.1 hΩ
  have hxan : AnalyticAt ℂ U.x q0.1 := U.an q0.1 hΩ
  have hφan : AnalyticAt ℂ (fun v (p : UpperTriangleIndex g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp hxan (f p)
  obtain ⟨ψ, hψan, hψφ, -⟩ := hC0i (UpperTriangleIndex g) (fun v p => U.x v (f p)) q0.1 hφan hf
  have hin : (fun w (p : UpperTriangleIndex g) => y (Sum.inl (f p)) w) w0 = fun p => U.x q0.1 (f p) := by
    funext p
    exact hyw0 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (hψan.comp_of_eq (analyticAt_pi_iff.mpr fun p => hyan _) hin) ?_
    exact analyticAt_pi_iff.mpr fun k => hyan _
  · refine Prod.ext ?_ (funext fun k => hyw0 (Sum.inr k))
    show ψ ((fun w (p : UpperTriangleIndex g) => y (Sum.inl (f p)) w) w0) = q0.1
    rw [hin]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × Fib g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (w0, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp hxan i).continuousAt).comp (x := (w0, q0))
          (f := fun p : (d → ℂ) × Fib g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (hyuniq j)
    have hback := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (w0, q0)) hψφ
    filter_upwards [hroots, hback] with p hp hψp hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := hψp.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end SiegelZilberPink.AxSchanuelOnArc
