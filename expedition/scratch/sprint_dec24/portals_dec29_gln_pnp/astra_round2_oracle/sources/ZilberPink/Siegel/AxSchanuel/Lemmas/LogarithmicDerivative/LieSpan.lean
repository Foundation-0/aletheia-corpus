import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private lemma dual_eq_sum_single {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma mem_of_forall_dual {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma analyticOnNhd_dual_apply {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : MatrixAnalyticOnNhd ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => dual_eq_sum_single f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma nash_dual_apply {d n : Type} [Fintype n] [DecidableEq n] (h0 : N0)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, Nash D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : Nash D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [dual_eq_sum_single f (F w)]
    simp [map_sum]
  unfold Nash
  rw [e]
  exact h

private lemma matrixDeriv_mem_of_eventually_mem {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : MatrixAnalyticOnNhd ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : entrywiseDirectionalDeriv ℂ F w v ∈ S := by
  refine mem_of_forall_dual S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact dual_eq_sum_single f (F y)
  have hzero : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique hzero)
  rw [dual_eq_sum_single]
  simpa [entrywiseDirectionalDeriv] using h2

private lemma lieCl_span {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : LieCl (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem B1_of_holds : B1_of := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D hArc hc hdet hone hNash
  obtain ⟨hom, hMC, hchain⟩ := hA d n c D hArc.openD hc hdet
  have hline : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • om c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (hArc.an u hu) (hArc.maps hu)
    rw [hone u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (hArc.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (hone t ht) p) q
    simp only [entrywiseDirectionalDeriv, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨u2, hu2, K, μ, hμ, hev⟩ := hB d n (om c) a Δ D hArc hom hNash
  have hw2 : a u2 ∈ D := hArc.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 u2, u ∈ Δ := hArc.isOpen.mem_nhds hu2
  have hnear : ∀ᶠ u in 𝓝 u2, ∀ j, om c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => om c i (a u2)) := by
    refine hC d n (om c) a u2 K μ (hArc.an u2 hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 hw2)) hμ hev ?_
    filter_upwards [hΔ] with u hu
    refine ⟨hline u hu, fun j => ?_⟩
    have hmc := hMC (a u) (hArc.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (entrywiseDirectionalDeriv ℂ (om c j) (a u) (Pi.single i 1) - entrywiseDirectionalDeriv ℂ (om c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (om c i (a u) * om c j (a u) - om c j (a u) * om c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [hmc i j]
      _ = (∑ i, deriv (fun t => a t i) u • om c i (a u)) * om c j (a u) -
          om c j (a u) * ∑ i, deriv (fun t => a t i) u • om c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [hline u hu, zero_mul, mul_zero, sub_zero]
  have hall : ∀ w ∈ D, ∀ j, om c j w ∈ Submodule.span ℂ (Set.range fun i => om c i (a u2)) := by
    intro w hw j
    refine mem_of_forall_dual _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (om c j w)) a u2 hArc.openD hArc.conv.isPreconnected
      (analyticOnNhd_dual_apply (om c j) D (hom j) f) (nash_dual_apply h0 D (om c j) (hNash j) f)
      (hArc.ind u2 hu2) ?_ w hw
    filter_upwards [hnear, hΔ] with u hn hu
    exact ⟨hArc.maps hu, hf _ (hn j)⟩
  have hder : ∀ i j, entrywiseDirectionalDeriv ℂ (om c j) (a u2) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => om c i (a u2)) := fun i j =>
    matrixDeriv_mem_of_eventually_mem _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 hw2))
      (Filter.eventually_of_mem (hArc.openD.mem_nhds hw2) fun y hy => hall y hy j)
  refine ⟨u2, hu2, hline u2 hu2, lieCl_span _ ?_, hall⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← hMC _ hw2 i j]
  exact sub_mem (hder i j) (hder j i)

end SiegelZilberPink.AxSchanuelOnArc
