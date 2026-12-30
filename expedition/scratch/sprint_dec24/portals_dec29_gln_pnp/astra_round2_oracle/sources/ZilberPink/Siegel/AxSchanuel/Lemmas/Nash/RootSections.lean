import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma evP_eq_eval₂RingHom {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : evP P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [evP, Polynomial.eval_map]

private lemma evP_map_rename_inl {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    evP (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = evP P (fun i => w (.inl i)) y := by
  simp only [evP, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma algOn_of_algOn_inl {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : AlgOn D (fun w i => a w (.inl i)) φ) : AlgOn D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [evP_map_rename_inl]
    exact hz w hw

private lemma evP_eq_zero_of_dvd_pow {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : evP P w y = 0) : evP R w y = 0 := by
  rw [evP_eq_eval₂RingHom] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma equations_poly_ne_zero {d ι : Type} (Q : SeparableEquationSystem d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma equations_derivative_ne_zero_at_root {d ι : Type} (Q : SeparableEquationSystem d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : evP (Q.P j) w y = 0) :
    evP (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [evP_eq_eval₂RingHom] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def SeparableEquationSystem.comp {d ι κ : Type} (Q : SeparableEquationSystem d ι) (f : κ → ι) : SeparableEquationSystem d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma exists_point_eval_ne_zero_deriv_ne_zero {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, GermAlgebraicallyIndependent u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨ua, hua, hha⟩ : ∃ ua ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a ua) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) ua :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha ua hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne hha).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball ua r, a u i0 = a ua i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ua r).isPreconnected
      (fun v hv => ((analyticAt_pi_iff.1 (ha v (hball v hv).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v hv => hc v (hball v hv).2 (hball v hv).1) hu (mem_ball_self hr)
  have h0 := hG ua hua (MvPolynomial.X i0 - MvPolynomial.C (a ua i0)) (by
    filter_upwards [ball_mem_nhds ua hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a ua i0 + 1) h0
  simp at h1

theorem root_sections_implication : N6a_of := by
  intro hC0 hN1 hN3b g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : UpperTriangleIndex g ⊕ (m ⊕ NN g × NN g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, AlgOn (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact algOn_of_algOn_inl (hP.algα p)
    · exact algOn_of_algOn_inl (hP.coordinatesAlgebraicOnBall j)
    · exact hP.algG e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := hN3b (d1 ⊕ d2) (UpperTriangleIndex g ⊕ (m ⊕ NN g × NN g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, evP (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    evP_eq_zero_of_dvd_pow (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, GermAlgebraicallyIndependent u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.analyticOnNhdBall hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, hh1, hd1⟩ :=
    exists_point_eval_ne_zero_deriv_ne_zero hP.pos hP.analyticOnNhdBall hG Q.ne (.inl i0)
  have hroot : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), evP (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), evP (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    hC0 (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (equations_derivative_ne_zero_at_root Q j hh1 (hQz j u1 hu1))
  choose y hyan _ hyz hyu using hroot
  have hev : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ evP (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hh1).and
      (Filter.eventually_all.2 fun j => (hyan j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have hαc : ContinuousAt α u1 := (hP.anα u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp hαc
    · exact ((analyticAt_pi_iff.1 (U.an _ (C.sub hW))) j).continuousAt.comp hαc
    · have hGc : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [Conn.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.anμ _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.anG e.1 e.2 _ (C.sub hW)).continuousAt
      exact hGc.comp hαc
  have hval : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.analyticOnNhdBall u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (hyu j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.analyticOnNhdBall u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.analyticOnNhdBall u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne hd1).and (Filter.eventually_all.2 hval)))
  obtain ⟨δ, hδ, hΔball⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := SeparableEquationSystem.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    gm := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    arc :=
      { openD := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        an := fun u hu => hP.analyticOnNhdBall u (hΔball u hu).1
        maps := fun u hu => (hΔball u hu).2.1
        ind := fun u hu => hG u (hΔball u hu).1 }
    sub := fun u hu => (hΔball u hu).1
    existsDerivNeZero := fun u hu => ⟨i0, (hΔball u hu).2.2.1⟩
    anσ := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    anξ := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    matrixAnalytic₂ := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    nashσ := fun p => ⟨Q.P (.inl p), equations_poly_ne_zero Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    eqs := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (hΔball u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end SiegelZilberPink.AxSchanuelOnArc
