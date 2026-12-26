/- Reading edition
Using homogeneous scaling of polynomial evaluation and vanishing of homogeneous components
on cones, derives from the stated inputs that zero loci of bounded theta forms are closed
in the theta-function topology.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace Siegel2.AnalyticInputs2

private theorem eval_smul_of_isHomogeneous {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdDegreeEq : d.degree = k := by
    by_contra h
    exact (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hdDegreeEq]
  ring

private theorem eval_homogeneousComponent_eq_zero3 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ}
    {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (k : ℕ) :
    eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => ?_
    have hs0 := h s (Set.mem_compl_singleton_iff.1 hs)
    rw [← sum_homogeneousComponent P, map_sum] at hs0
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous j P), mul_comm]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]

end Siegel2.AnalyticInputs2

theorem Siegel2.AnalyticInputs2.bounded_theta_form_zero_locus_closed : Siegel2.coefficientNorm2 → Siegel2.BlockLieProducts → Siegel2.SecondAuxIndex → Siegel2.ProjectiveThetaImageInvariance → Siegel2.BoundedThetaFormZeroLocusClosed := by
  intro _ hLBound _ hAux2 g M 𝒯 hAux b u hu
  have hExistsBase : ∃ c', Base g M c' 𝒯 := by
    obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := hAux
    exact ⟨c', hB⟩
  obtain ⟨c', hB⟩ := hExistsBase
  refine ⟨{f | f ∈ thetaForms M ∧ ∀ τ ∈ siegelProof g, u τ = 0 → f τ = 0}, fun f hf => hf.1, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτ, hu0⟩
    exact ⟨hτ, fun f hf => hf.2 τ hτ hu0⟩
  rintro ⟨hτ, hf⟩
  refine ⟨hτ, ?_⟩
  obtain ⟨-, -, 𝔰, hFrame, hdom, -⟩ := (hLBound g τ).2.2.2 hτ
  obtain ⟨hWSpec, hws, -⟩ := (hLBound g τ).2.1 𝔰 hFrame
  have hValEq : lieLocus 𝔰 τ = siegelProof g := hws.symm.trans hdom
  have key := hAux2 g M 𝒯 hAux 𝔰 τ hWSpec Unit (fun _ => b) (fun _ => u) (fun _ => hu)
  simp only [hValEq] at key
  set A := cone2 (Sum.elim (fun _ => 1) fun _ : Unit => b)
    (Sum.elim (fun i τ => thetaConstantAtLevel M τ i) fun _ : Unit => u) (siegelProof g)
  let cut : MvPolynomial (LayeredIndex g M ⊕ Unit) ℂ → MvPolynomial (LayeredIndex g M) ℂ :=
    fun R => aeval (Sum.elim X fun _ => 0) R
  have hEvalCutEqAeval : ∀ R (y : LayeredIndex g M → ℂ), eval y (cut R) = aeval (Sum.elim y fun _ => 0) R := by
    intro R y
    induction R using MvPolynomial.induction_on with
    | C a => simp [cut]
    | add p q hp hq => simp_all [cut]
    | mul_X p i hp => cases i <;> simp_all [cut]
  have hMemZeroLocus : Sum.elim (thetaConstantAtLevel M τ) (fun _ => (0 : ℂ)) ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
    rw [mem_zeroLocus_iff]
    intro R hR
    rw [← hEvalCutEqAeval, ← sum_homogeneousComponent (cut R), map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine hf (fun τ' => eval (thetaConstantAtLevel M τ') (homogeneousComponent k (cut R)))
      ⟨⟨k, _, homogeneousComponent_isHomogeneous k _, fun _ => trivial, rfl⟩, ?_⟩
    intro τ' hτ' hu'
    refine eval_homogeneousComponent_eq_zero3 (fun s hs => ?_) k
    rw [hEvalCutEqAeval]
    refine (mem_vanishingIdeal_iff.1 hR) _ ⟨s, hs, τ', hτ', fun i => ?_⟩
    cases i <;> simp [hu']
  obtain ⟨T, hT, hTMem⟩ := hB.ratIndicator τ hτ
  obtain ⟨s, hs, τ', hτ', hx⟩ := key _ hMemZeroLocus ⟨T, hT, by simpa using hTMem⟩
  have hθ : thetaConstantAtLevel M τ = s • thetaConstantAtLevel M τ' := by
    funext i
    simpa using hx (.inl i)
  have hu' : u τ' = 0 := by
    have h0 := hx (.inr ())
    simp only [Sum.elim_inr] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hs)
  rw [hu.inv τ' hτ' τ hτ s hθ, hu', mul_zero]
