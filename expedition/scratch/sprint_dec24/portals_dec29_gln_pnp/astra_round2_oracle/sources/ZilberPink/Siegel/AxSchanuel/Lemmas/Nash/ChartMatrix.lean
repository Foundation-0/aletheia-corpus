import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def NashEntries {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, Nash D fun w => M w i j

private theorem nash_add (h0 : N0) {φ ψ : (d → ℂ) → ℂ} (hφ : Nash D φ) (hψ : Nash D ψ) :
    Nash D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem nash_mul (h0 : N0) {φ ψ : (d → ℂ) → ℂ} (hφ : Nash D φ) (hψ : Nash D ψ) :
    Nash D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem nash_const (h0 : N0) (z : ℂ) : Nash D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem nash_sum (h0 : N0) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, Nash D (f k)) : Nash D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nash_const h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact nash_add h0 (hf k) ih

private theorem det_adjugate_eval {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem nashEntries_mul (h0 : N0) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : NashEntries D A) (hB : NashEntries D B) :
    NashEntries D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact nash_sum h0 _ fun k => nash_mul h0 (hA i k) (hB k j)

private theorem nashEntries_sub (h0 : N0) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : NashEntries D A) (hB : NashEntries D B) : NashEntries D fun w => A w - B w := by
  intro i j
  have h := nash_add h0 (hA i j) (nash_mul h0 (nash_const h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem nashEntries_sum_smul (h0 : N0) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, Nash D (φ k)) (hB : ∀ k, NashEntries D (B k)) :
    NashEntries D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact nash_sum h0 _ fun k => nash_mul h0 (hφ k) (hB k i j)

private theorem nashEntries_inv (h0 : N0) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : NashEntries D A) (hdet : ∀ w ∈ D, (A w).det ≠ 0) :
    NashEntries D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, Nash D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : Nash D fun w => (A w).det := by
    simp only [fun w => (det_adjugate_eval (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : Nash D fun w => (A w).adjugate i j := by
    simp only [fun w => (det_adjugate_eval (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd hdet
  have h := nash_mul h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section Chart
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Unif g m} {v1 : SymmetricCoordinateSpace g}
  {C : Conn U v1} {α : ℂ → SymmetricCoordinateSpace g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem conn_G_analytic :
    MatrixAnalyticOnNhd ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v hv => ?_, fun v hv => ?_⟩
  · have h := ((C.anμ v hv).inv (C.ne v hv).1).mul (C.anG i j v (C.sub hv))
    exact h
  · simp [Conn.G, (C.ne v hv).1, (C.ne v hv).2]

private theorem chart_G_comp_analytic (X : Chart C α ρ a) :
    MatrixAnalyticOnNhd ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => conn_G_analytic.2 _ (X.memAndDetNeZero w hw).1⟩
  exact (conn_G_analytic.1 i j _ (X.memAndDetNeZero w hw).1).comp (X.ans w hw)

private theorem chart_dM_comp_eq_connection (X : Chart C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    entrywiseDirectionalDeriv ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have hsW := (X.memAndDetNeZero w hw).1
  have hchain : entrywiseDirectionalDeriv ℂ (fun y => C.G (X.s y)) w v = entrywiseDirectionalDeriv ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (conn_G_analytic.1 i j _ hsW).differentiableAt
    have hs := (X.ans w hw).differentiableAt
    simp only [entrywiseDirectionalDeriv, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ hsW _

private theorem chart_fderiv_x_comp (X : Chart C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : UpperTriangleIndex g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have hsW := (X.memAndDetNeZero w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.an _ (C.sub hsW)) (C.f k)).differentiableAt
  have hs := (X.ans w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.arc.openD.mem_nhds hw) fun y hy => (X.memAndDetNeZero y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem chart_logDeriv_eq (h1 : U1) (h2 : U2) [DecidableEq d1] [DecidableEq d2] (X : Chart C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    om X.c i w = entrywiseDirectionalDeriv ℂ X.gm w (Pi.single i 1) * (X.gm w)⁻¹ - X.gm w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.gm w)⁻¹ := by
  obtain ⟨hK, hKdet⟩ := chart_G_comp_analytic X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (hKdet w hw)
  have hinvK : MatrixAnalyticOnNhd ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 hKdet
  have hprod := ((h1 ℂ _ X.D).1 _ _ _ X.gm _ X.matrixAnalytic₂ hinvK).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (hKdet w hw)).1
  have hback : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold om Chart.c
  rw [hprod, hinv, chart_dM_comp_eq_connection X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, hback, Matrix.one_mul, sub_eq_add_neg]

private theorem chart_nash_roots (X : Chart C α ρ a) :
    (∀ j, Nash X.D fun w => X.ξ w j) ∧ NashEntries X.D X.gm := by
  have hne : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), hne _, fun w hw => (X.eqs w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), hne _, fun w hw => (X.eqs w hw).2 (.inr (p, q))⟩⟩

private theorem chart_nash_B (h2a : N2a) (h2b : N2b) (X : Chart C α ρ a) (k : UpperTriangleIndex g) :
    NashEntries X.D fun w => C.B k (X.s w) := by
  intro i j
  have hxan : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v hv =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.an v (C.sub hv)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.memAndDetNeZero w hw).1
  have hTne : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.arc.ne
    exact ⟨_, _, X.arc.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨w0, hw0, rfl⟩, hR0⟩, hRT⟩ := h2a (UpperTriangleIndex g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen hxan C.chart
    (C.anB k i j).continuousOn (C.algB k i j) hT hTne
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.memAndDetNeZero w hw).2.2 p
  have hξN := (chart_nash_roots X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (UpperTriangleIndex g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.arc.openD X.arc.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.anξ (C.f p), hξN (C.f p)⟩) ⟨w0, hw0, ?_⟩ ?_
  · rw [← hx w0 hw0]
    exact hR0
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show evP R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end Chart

theorem chart_matrix_implication : N7_of := by
  intro h1 h2 h0 h2a h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, hKdet⟩ := chart_G_comp_analytic X
  have hdetgm : ∀ w ∈ X.D, (X.gm w).det ≠ 0 := fun w hw => (X.memAndDetNeZero w hw).2.1
  have hinvK : MatrixAnalyticOnNhd ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 hKdet
  obtain ⟨hξN, hgmN⟩ := chart_nash_roots X
  have hopen : IsOpen X.D := X.arc.openD
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.gm _ X.matrixAnalytic₂ hinvK).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [Chart.c, hdetgm w hw, hKdet w hw]
  · intro u hu
    have hmem := X.arc.maps hu
    have hdet := hKdet _ hmem
    rw [X.vals u hu] at hdet
    simp only [Chart.c, (X.val u hu).2.2, X.vals u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  · intro i p q
    have hdgm : NashEntries X.D fun w => entrywiseDirectionalDeriv ℂ X.gm w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.gm w p q) _ hopen (X.matrixAnalytic₂ p q) (hgmN p q)
    have hdξ : ∀ k, Nash X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.anξ _)
        (hξN _)
    have key := nashEntries_sub h0 (nashEntries_mul h0 hdgm (nashEntries_inv h0 hgmN hdetgm))
      (nashEntries_mul h0 (nashEntries_mul h0 hgmN
        (nashEntries_sum_smul h0 hdξ fun k => chart_nash_B h2a h2b X k))
        (nashEntries_inv h0 hgmN hdetgm))
    obtain ⟨P, hP, hPD⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := chart_logDeriv_eq h1 h2 X w hw i
    simp only [chart_fderiv_x_comp X w hw] at h
    show evP P (id w) (om X.c i w p q) = 0
    rw [h]
    exact hPD w hw
  · intro w hw i hi
    rw [chart_logDeriv_eq h1 h2 X w hw i, hi]
    simp

end SiegelZilberPink.AxSchanuelOnArc
