import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private theorem aeval_val_apply {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def analyticAlgebraic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : N0) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ AlgOn D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, aF, eF⟩ ⟨G, hG, aG, eG⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G aF aG).2,
      fun w => by simp [eF, eG]⟩
  add_mem' := by
    rintro s t ⟨F, hF, aF, eF⟩ ⟨G, hG, aG, eG⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G aF aG).1,
      fun w => by simp [eF, eG]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem noZeroDivisors_analyticAlgebraic {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : N0) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (analyticAlgebraic D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hs, ht⟩ := hne
  obtain ⟨F, hF, -, eF⟩ := s.2
  obtain ⟨G, hG, -, eG⟩ := t.2
  obtain ⟨w0, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [eF, h]))
  have hGz : G =ᶠ[𝓝 (w0 : E)] 0 := by
    filter_upwards [(hF w0 w0.2).continuousAt.eventually_ne hw0, hD.mem_nhds w0.2] with w h1 h2
    have hprod := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, eF, eG, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at hprod
    exact hprod.resolve_left h1
  have hG0 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc w0.2 hGz
  exact ht (Subtype.ext (funext fun w => by simpa [eG] using hG0 w.2))

theorem algebraicRootImplication_holds : AlgebraicRootImplication := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨w0, hw0, hR⟩ hroot
  classical
  have hdom := noZeroDivisors_analyticAlgebraic a h0 hD hc
  let coords : d → analyticAlgebraic D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let gens : κ → analyticAlgebraic D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (analyticAlgebraic D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → analyticAlgebraic D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (analyticAlgebraic D a h0).val.toRingHom
  have hpoint : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have hcoords : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, hpoint, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_val_apply _ coords P w
  have hgens : ∀ w, (point w).comp (MvPolynomial.aeval gens).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, hpoint, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact aeval_val_apply _ gens P w
  have hvalue : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : analyticAlgebraic D a h0),
      (Polynomial.aeval x p).1 w = evP p (a w) (x.1 w) := by
    intro w p x
    rw [← hpoint, Polynomial.aeval_def, Polynomial.hom_eval₂, hcoords, evP, Polynomial.eval_map,
      hpoint]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (analyticAlgebraic D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, eF⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [hvalue, eF]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval gens).toRingHom with hf
  have hfmap : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, hgens]
  have hf0 : f ≠ 0 := by
    intro h
    apply hR
    rw [← hfmap ⟨w0, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) hf0
  refine ⟨g, hg0, fun w hw => ?_⟩
  have hmap := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, hcoords, Polynomial.map_mul, Polynomial.eval_mul, hfmap] at hmap
  rw [evP, hmap]
  have := hroot w hw
  rw [evP] at this
  rw [this, zero_mul]

end SiegelZilberPink.AxSchanuelOnArc
