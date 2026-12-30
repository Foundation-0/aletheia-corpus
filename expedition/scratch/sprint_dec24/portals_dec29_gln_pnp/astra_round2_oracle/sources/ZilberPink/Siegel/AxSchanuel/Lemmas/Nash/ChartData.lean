import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

section Nash

variable {d : Type}

private lemma analyticOnNhd_mvPolynomial_eval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma analyticOnNhd_evP [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => evP R (ξ w) (φ w)) D := by
  have expand : ∀ w, evP R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold evP
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticOnNhd_mvPolynomial_eval hξ _ w hw).mul ((hφ w hw).pow i)

private lemma analyticOnNhd_coordinate [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma nash_mvPolynomial_eval (n0 : N0) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, Nash D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    Nash D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma nash_coordinate (n0 : N0) (D : Set (d → ℂ)) (i : d) : Nash D fun w => w i := by
  show AlgOn D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma nash_evP (n0 : N0) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, Nash D fun w => ξ w k) (hφ : Nash D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : Nash D fun w => evP R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma nash_add (n0 : N0) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : Nash D φ)
    (hψ : Nash D ψ) : Nash D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma nash_mul (n0 : N0) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : Nash D φ)
    (hψ : Nash D ψ) : Nash D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma nash_const (n0 : N0) (D : Set (d → ℂ)) (c : ℂ) : Nash D fun _ => c := by
  show AlgOn D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma nash_sub (n0 : N0) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : Nash D φ)
    (hψ : Nash D ψ) : Nash D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using nash_add n0 hφ (nash_mul n0 (nash_const n0 D (-1)) hψ)

private lemma nash_sum (n0 : N0) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, Nash D (φ i)) : Nash D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nash_const n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact nash_add n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eq_zero_of_arc [Fintype d] (n1 : N1) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : ArcIn a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : Nash D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.openD hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end Nash

private lemma fderiv_eq_zero_of_coordinates {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma SeparableEquationSystem.polynomial_ne_zero {d ι : Type} (Q : SeparableEquationSystem d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section Chart

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Unif g m}
  {v1 : SymmetricCoordinateSpace g} {C : Conn U v1} {α : ℂ → SymmetricCoordinateSpace g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma Root.nash_value (X : Root C α ρ a) (j : m ⊕ NN g × NN g) :
    Nash X.D fun w => Sum.elim (X.ξ w) (fun e : NN g × NN g => X.gm w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.polynomial_ne_zero j, fun w hw => ?_⟩
  exact (X.eqs w hw).2 j

private lemma Root.analyticOnNhd_ξ (X : Root C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.anξ w hw) j

private lemma Root.analyticOnNhd_σ (X : Root C α ρ a) (p : UpperTriangleIndex g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.anσ w hw) p

private lemma Root.algOn_first_block (n0 : N0) (n1 : N1) (X : Root C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : Nash X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, evP R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    AlgOn X.D (fun w i => w (.inl i)) φ := by
  have han' := analyticOnNhd_evP (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => analyticOnNhd_coordinate (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := nash_evP (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => nash_coordinate n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, eq_zero_of_arc n1 X.arc han' hn' h0⟩

private lemma Root.nash_ξ (X : Root C α ρ a) (j : m) : Nash X.D fun w => X.ξ w j := by
  simpa using X.nash_value (.inl j)

private lemma Root.nash_gm (X : Root C α ρ a) (k l : NN g) : Nash X.D fun w => X.gm w k l := by
  simpa using X.nash_value (.inr (k, l))

private lemma Chart.nash_x_comp (n2a : N2a) (n2b : N2b) (X : Chart C α ρ a) (j : m) :
    Nash X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.arc.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.arc.maps hu0, rfl⟩
  have hanF : AnalyticOnNhd ℂ (fun v (p : UpperTriangleIndex g) => U.x v (C.f p)) C.W := fun v hv =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.an v (C.sub hv)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v hv =>
    (analyticAt_pi_iff.1 (U.an v (C.sub hv)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨w0, hw0, rfl⟩, hR0⟩, hR⟩ := n2a (UpperTriangleIndex g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen hanF C.chart hcont (C.coordinatesAlgebraic j)
    (Set.image_subset_iff.2 fun w hw => (X.memAndDetNeZero w hw).1) hT
  have hfξ : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.memAndDetNeZero w hw).2.2 p
  refine n2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (UpperTriangleIndex g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.arc.openD X.arc.conv.isPreconnected
    (fun i => analyticOnNhd_coordinate i)
    (fun k => ⟨X.analyticOnNhd_ξ (C.f k), X.nash_ξ (C.f k)⟩) ⟨w0, hw0, ?_⟩ ?_
  · rw [← hfξ w0 hw0]
    exact hR0
  · intro w hw
    show evP R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← hfξ w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma Chart.x_comp_s (n0 : N0) (n1 : N1) (n2a : N2a) (n2b : N2b) (X : Chart C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.an _ (C.sub (X.memAndDetNeZero w hw).1)) j).comp (X.ans w hw)).sub
      (X.analyticOnNhd_ξ j w hw)
  have hn := nash_sub n0 (X.nash_x_comp n2a n2b j) (X.nash_ξ j)
  refine sub_eq_zero.1 (eq_zero_of_arc n1 X.arc han hn (fun u hu => ?_) w hw)
  simp [X.vals u hu, (X.val u hu).2.1]

private lemma Chart.flag (n0 : N0) (n1 : N1) (hP : Pre C α ρ a) (X : Chart C α ρ a) :
    ∀ w ∈ X.D, (X.gm w).toBlocks₁₂ = sym (X.σ w) * (X.gm w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      Nash X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analyticOnNhd_σ _, X.nashσ _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analyticOnNhd_σ _, X.nashσ _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.gm w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.gm w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.matrixAnalytic₂ _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.matrixAnalytic₂ _ _ w hw))
  have hn : Nash X.D fun w => X.gm w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.gm w (.inr k) (.inr j) :=
    nash_sub n0 (X.nash_gm _ _) (nash_sum n0 _ fun k _ => nash_mul n0 (hsym k).2 (X.nash_gm _ _))
  have hz := eq_zero_of_arc n1 X.arc han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have hv : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) hv)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, Conn.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma Root.fderiv_eq_zero_of_first_block (n0 : N0) (n1 : N1) (n4 : N4)
    (X : Root C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : Nash X.D φ) (hψ : AlgOn (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (hval : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, hRz⟩ := hψ
  have halg := X.algOn_first_block n0 n1 han hn hR fun u hu => by
    rw [hval u hu]
    exact hRz u (X.sub hu)
  exact n4.2 d1 d2 X.D φ X.arc.openD han halg

private lemma Chart.fderiv_σ (n0 : N0) (n1 : N1) (n4 : N4) (hP : Pre C α ρ a)
    (X : Chart C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  fderiv_eq_zero_of_coordinates (X.anσ w hw).differentiableAt fun p =>
    X.fderiv_eq_zero_of_first_block n0 n1 n4 (X.analyticOnNhd_σ p) (X.nashσ p) (hP.algα p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma Chart.fderiv_s (n0 : N0) (n1 : N1) (n4 : N4) (hP : Pre C α ρ a)
    (X : Chart C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have hsW := (X.memAndDetNeZero w hw).1
  have hFd : DifferentiableAt ℂ (fun v (p : UpperTriangleIndex g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.an _ (C.sub hsW)) (C.f p)).differentiableAt
  have hsd : DifferentiableAt ℂ X.s w := (X.ans w hw).differentiableAt
  have heq : (fun v (p : UpperTriangleIndex g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.arc.openD.mem_nhds hw) fun y hy =>
      funext fun p => (X.memAndDetNeZero y hy).2.2 p
  have hξd : DifferentiableAt ℂ (fun y (p : UpperTriangleIndex g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.analyticOnNhd_ξ (C.f p) w hw).differentiableAt
  have hzero : fderiv ℂ (fun y (p : UpperTriangleIndex g) => X.ξ y (C.f p)) w z = 0 :=
    fderiv_eq_zero_of_coordinates hξd fun p =>
      X.fderiv_eq_zero_of_first_block n0 n1 n4 (X.analyticOnNhd_ξ (C.f p)) (X.nash_ξ (C.f p))
        (hP.coordinatesAlgebraicOnBall (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.chart _ hsW
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w hFd hsd, heq.fderiv_eq, hzero]

end Chart

theorem chart_data_along_arc_implication : N6c_of := by
  intro n0 n1 n2a n2b n4 g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.x_comp_s n0 n1 n2a n2b w hw, X.flag n0 n1 hP w hw, fun z hz =>
    ⟨X.fderiv_σ n0 n1 n4 hP w hw z hz, X.fderiv_s n0 n1 n4 hP w hw z hz⟩⟩

end SiegelZilberPink.AxSchanuelOnArc
