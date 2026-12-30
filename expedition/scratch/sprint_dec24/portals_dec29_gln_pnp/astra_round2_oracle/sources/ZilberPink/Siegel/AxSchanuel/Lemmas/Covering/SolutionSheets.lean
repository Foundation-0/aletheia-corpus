import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

section
variable {g : ℕ} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma analyticAt_evP {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => evP P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => evP P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [evP, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma analyticAt_actF (hJ : J2g) {γ : Sp g} {q : Fib g e}
    (hd : (den γ.1 (sym q.1)).det ≠ 0) : AnalyticAt ℂ (actF (e := e) γ) q :=
  (((hJ g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma actF_inv_actF (hJ : J2g) {γ : Sp g} {q : Fib g e}
    (hd : (den γ.1 (sym q.1)).det ≠ 0) : actF γ⁻¹ (actF γ q) = q := by
  have h := (((hJ g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (hJ g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma sol_of_mem_sheets {U : Unif g m} {Q : SeparableEquationSystem d (m ⊕ e)} {p : Tot g d e}
    (hp : p ∈ sheets U Q) : Sol U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, hev⟩ := hp
  simpa [hσ] using hev.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma sol_actF {U : Unif g m} {Q : SeparableEquationSystem d (m ⊕ e)} {w : d → ℂ} {q : Fib g e} {γ : Sp g}
    (hγ : γ ∈ U.Γ) (hs : Sol U Q w q) : Sol U Q w (actF γ q) := by
  obtain ⟨hh, hΩ, hP⟩ := hs
  obtain ⟨hΩ', hx⟩ := U.stable γ hγ q.1 hΩ
  exact ⟨hh, hΩ', fun j => by simpa [actF, hx] using hP j⟩

private lemma sol_on_ball {U : Unif g m} {Q : SeparableEquationSystem d (m ⊕ e)} {w0 w1 : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → Fib g e} (hσ : AnalyticOnNhd ℂ σ (ball w0 r))
    (hΩ : ∀ w ∈ ball w0 r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball w0 r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : w1 ∈ ball w0 r) (hev : ∀ᶠ w in 𝓝 w1, Sol U Q w (σ w)) :
    ∀ w ∈ ball w0 r, Sol U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, hΩ w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => evP (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball w0 r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.an _ (hΩ w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine analyticAt_evP (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w0 r).isPreconnected
    hw1 (hev.mono fun w hw => hw.2.2 j)
  simpa using hzero hw

end

theorem C1_of_holds : C1_of := by
  intro hJ _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun w0 hw0 => ?_, fun p hp => ?_⟩
  · have hs := sol_of_mem_sheets hp
    exact ⟨hs.1, fun γ hγ => U.detDenominatorNeZero γ hγ _ hs.2.1⟩
  · have hs := sol_of_mem_sheets hp
    obtain ⟨σ, hσa, hσ, hev⟩ := hp
    have hd : (den γ.1 (sym (σ p.1).1)).det ≠ 0 := by
      rw [hσ]; exact U.detDenominatorNeZero γ hγ _ hs.2.1
    exact ⟨fun w => actF γ (σ w), (analyticAt_actF hJ hd).comp hσa, by simp [hσ],
      hev.mono fun w hw => sol_actF hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q w0 hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball w0 r, Sol U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨hb𝓑, hsol⟩, rfl⟩
      refine ⟨(hb b hb𝓑).1, fun w hw => ⟨b.1, (hb b hb𝓑).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using hsol w' hw'
    · intro p hp hp1
      have hs := sol_of_mem_sheets hp
      obtain ⟨γ, hγ, b, hb𝓑, hmem⟩ := hcov p.1 hp1 p.2 hs
      have hbOpen := (hb b hb𝓑).2.1
      have hbSol := fun w hw => ((hb b hb𝓑).2.2 w hw).2
      obtain ⟨σ, hσa, hσ, hev⟩ := hp
      have hd : (den γ.1 (sym (σ p.1).1)).det ≠ 0 := by
        rw [hσ]; exact U.detDenominatorNeZero γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => actF γ (σ w)) p.1 :=
        ((analyticAt_actF hJ hd).comp hσa).continuousAt
      have hnear : ∀ᶠ w in 𝓝 p.1, actF γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (hbOpen.mem_nhds (by simpa [hσ] using hmem))
      have hev' : ∀ᶠ w in 𝓝 p.1, Sol U Q w (b.1 w) := by
        filter_upwards [hnear, hev, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := sol_actF hγ hws
        rwa [← hbSol w hw _ hwb hsa]
      have hsolb := sol_on_ball (hb b hb𝓑).1 (fun w hw => ((hb b hb𝓑).2.2 w hw).1) hball hp1 hev'
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨hb𝓑, hsolb⟩, rfl⟩, ?_⟩
      rw [← hbSol p.1 hp1 _ hmem (sol_actF hγ hs), actF_inv_actF hJ (U.detDenominatorNeZero γ hγ _ hs.2.1)]
  · have hs := sol_of_mem_sheets hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, hb𝓑, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (actF γ) p.2 :=
      (analyticAt_actF hJ (U.detDenominatorNeZero γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (actF γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b hb𝓑).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, hqb'⟩ hww
    simp only at hww
    subst hww
    have hs1 := sol_of_mem_sheets hq
    have hs2 := sol_of_mem_sheets hq'
    have e1 := ((hb b hb𝓑).2.2 w hw).2 _ hqb (sol_actF hγ hs1)
    have e2 := ((hb b hb𝓑).2.2 w hw).2 _ hqb' (sol_actF hγ hs2)
    have hqq : q = q' :=
      calc q = actF γ⁻¹ (actF γ q) := (actF_inv_actF hJ (U.detDenominatorNeZero γ hγ _ hs1.2.1)).symm
        _ = actF γ⁻¹ (actF γ q') := by rw [e1, e2]
        _ = q' := actF_inv_actF hJ (U.detDenominatorNeZero γ hγ _ hs2.2.1)
    rw [hqq]

end SiegelZilberPink.AxSchanuelOnArc
