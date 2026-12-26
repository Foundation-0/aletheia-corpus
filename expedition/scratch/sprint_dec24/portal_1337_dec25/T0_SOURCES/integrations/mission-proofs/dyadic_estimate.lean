-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeUnitPlane.Proof_dyadic_estimate.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeUnitPlane

open Filter Prove2MeUnitPlane

namespace Prove2MeUnitPlane.Proof_dyadic_estimate

open MvPolynomial in
lemma L1 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (D : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < D) (I : Ideal (MvPolynomial ι R))
    (hI : ∀ i, (X i : MvPolynomial ι R)^D - g i ∈ I) : Module.Finite R (MvPolynomial ι R ⧸ I) := by
  classical
  let S : Set (ι →₀ ℕ) := {m | ∀ i, m i < D}
  have hS : S.Finite := by
    refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => D)).subset ?_
    intro m hm i
    exact (hm i).le
  let V : Submodule R (MvPolynomial ι R ⧸ I) :=
    Submodule.span R ((fun m => Ideal.Quotient.mk I (monomial m (1:R))) '' S)
  have claim : ∀ k : ℕ, ∀ p : MvPolynomial ι R, p.totalDegree < k → Ideal.Quotient.mk I p ∈ V := by
    intro k
    induction k with
    | zero => intro p hp; omega
    | succ k ih =>
      intro p hp
      rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
      refine Submodule.sum_mem _ fun v hv => ?_
      have hdeg := MvPolynomial.le_totalDegree hv
      have e1 : monomial v (coeff v p) = (coeff v p) • monomial v (1:R) := by
        rw [MvPolynomial.smul_monomial]; simp
      rw [e1]
      have e2 : Ideal.Quotient.mk I ((coeff v p) • monomial v (1:R)) = (coeff v p) • Ideal.Quotient.mk I (monomial v (1:R)) := rfl
      rw [e2]
      refine Submodule.smul_mem _ _ ?_
      by_cases hv2 : ∀ i, v i < D
      · exact Submodule.subset_span ⟨v, hv2, rfl⟩
      · push Not at hv2
        obtain ⟨i, hi⟩ := hv2
        let v' := v - Finsupp.single i D
        have hvv : v = Finsupp.single i D + v' := by
          rw [add_tsub_cancel_of_le]
          simpa using hi
        have e3 : monomial v (1:R) = X i ^ D * monomial v' 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, ← hvv]; simp
        have e4 : Ideal.Quotient.mk I (monomial v (1:R)) = Ideal.Quotient.mk I (g i * monomial v' 1) := by
          rw [Ideal.Quotient.eq, e3, ← sub_mul]
          exact I.mul_mem_right _ (hI i)
        rw [e4]
        apply ih
        have h1 := MvPolynomial.totalDegree_mul (g i) (monomial v' (1:R))
        have h2 : (monomial v' (1:R)).totalDegree ≤ v'.sum fun _ e => e := MvPolynomial.totalDegree_monomial_le _ _
        have h3 : (v.sum fun _ e => e) = D + v'.sum fun _ e => e := by
          conv_lhs => rw [hvv]
          rw [Finsupp.sum_add_index' (by simp) (by simp)]
          simp
        have := hg i
        omega
  refine ⟨⟨(hS.toFinset.image (fun m => Ideal.Quotient.mk I (monomial m (1:R)))), ?_⟩⟩
  rw [eq_top_iff]
  intro q _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have := claim _ p (Nat.lt_succ_self _)
  simpa [V] using this

lemma L0 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun h => MvPolynomial.eval (Function.update x i h) p) (MvPolynomial.eval x (MvPolynomial.pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x i) a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have h2 : HasDerivAt (fun h => Function.update x i h j) (MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial ι ℝ))) (x i) := by
      by_cases hij : j = i
      · subst hij
        simp only [Function.update_self, MvPolynomial.pderiv_X_self, map_one]
        exact hasDerivAt_id (x j)
      · simp only [Function.update_of_ne hij, MvPolynomial.pderiv_X_of_ne hij, map_zero]
        exact hasDerivAt_const (x i) (x j)
    have := hp.mul h2
    simp only [Function.update_eq_self] at this
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
    exact this

open MvPolynomial in
lemma L2 {ι : Type*} [Fintype ι] [DecidableEq ι] (E : MvPolynomial ι ℝ) (N : ℕ)
    (hN : ∀ i, (pderiv i E).totalDegree < 2*N-1) :
    ∃ G : Polynomial (Polynomial ℝ), G.Monic ∧ ∀ (σ : ℝ) (x : ι → ℝ),
      (∀ i, (2*N:ℝ) * x i^(2*N-1) + σ * eval x (pderiv i E) = 0) →
      G.evalEval σ (σ * eval x E + ∑ i, x i^(2*N)) = 0 := by
  let g : ι → MvPolynomial ι (Polynomial ℝ) := fun i =>
    C (-(Polynomial.X * Polynomial.C (1/(2*N:ℝ)))) * map Polynomial.C (pderiv i E)
  let I : Ideal (MvPolynomial ι (Polynomial ℝ)) := Ideal.span (Set.range fun i => X i ^ (2*N-1) - g i)
  have hfin : Module.Finite (Polynomial ℝ) (MvPolynomial ι (Polynomial ℝ) ⧸ I) := by
    refine L1 (2*N-1) g ?_ I fun i => Ideal.subset_span ⟨i, rfl⟩
    intro i
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine lt_of_le_of_lt ?_ (hN i)
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  let Ψ : MvPolynomial ι (Polynomial ℝ) := C Polynomial.X * map Polynomial.C E + ∑ i, X i ^ (2*N)
  obtain ⟨G, hG, hG0⟩ := IsIntegral.of_finite (Polynomial ℝ) (Ideal.Quotient.mk I Ψ)
  refine ⟨G, hG, fun σ x hx => ?_⟩
  let θ : MvPolynomial ι (Polynomial ℝ) →+* ℝ := eval₂Hom (Polynomial.evalRingHom σ) x
  have hmap : ∀ p : MvPolynomial ι ℝ, θ (map Polynomial.C p) = eval x p := by
    intro p
    simp only [θ, coe_eval₂Hom, eval₂_map]
    have : (Polynomial.evalRingHom σ).comp Polynomial.C = RingHom.id ℝ := by ext; simp
    rw [this]; rfl
  have hI : ∀ a ∈ I, θ a = 0 := by
    intro a ha
    have : I ≤ RingHom.ker θ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h2N : (2*N:ℝ) ≠ 0 := by
        have := hN i
        have : 0 < N := by omega
        positivity
      have h := hx i
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, g, map_mul, hmap]
      simp only [θ, coe_eval₂Hom, map_pow, eval₂_X, eval₂_C, map_neg, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      have h' : x i^(2*N-1) = -(σ * eval x (pderiv i E))/(2*N) := by
        rw [eq_div_iff h2N]; linarith
      rw [h']; ring
    exact this ha
  have key := congrArg (Ideal.Quotient.lift I θ hI) hG0
  rw [Polynomial.hom_eval₂, map_zero, Ideal.Quotient.lift_mk] at key
  have e1 : (Ideal.Quotient.lift I θ hI).comp (algebraMap (Polynomial ℝ) (MvPolynomial ι (Polynomial ℝ) ⧸ I)) = Polynomial.evalRingHom σ := by
    apply RingHom.ext
    intro r
    have : algebraMap (Polynomial ℝ) (MvPolynomial ι (Polynomial ℝ) ⧸ I) r = Ideal.Quotient.mk I (C r) := rfl
    rw [RingHom.comp_apply, this, Ideal.Quotient.lift_mk]
    simp [θ]
  have e2 : θ Ψ = σ * eval x E + ∑ i, x i^(2*N) := by
    simp only [Ψ, map_add, map_mul, hmap, map_sum, map_pow]
    simp [θ]
  rw [e1, e2, Polynomial.eval₂_evalRingHom] at key
  exact key

lemma PB (p : Polynomial ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ y : ℝ, 1 ≤ y → |p.eval y| ≤ C * y^k := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i|, by positivity, p.natDegree, fun y hy => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ y^i)]
  have : i ≤ p.natDegree := by simpa [Nat.lt_succ_iff] using hi
  gcongr

lemma PB2 (H : Polynomial (Polynomial ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ y s : ℝ, 1 ≤ y → 1 ≤ s →
    |H.evalEval y s| ≤ C * y^k * s^H.natDegree := by
  choose C hC k hk using fun i => PB (H.coeff i)
  refine ⟨∑ i ∈ Finset.range (H.natDegree+1), C i, Finset.sum_nonneg fun i _ => hC i, ∑ i ∈ Finset.range (H.natDegree+1), k i, fun y s hy hs => ?_⟩
  have e : H.evalEval y s = ∑ i ∈ Finset.range (H.natDegree+1), (H.coeff i).eval y * s^i := by
    rw [Polynomial.evalEval, Polynomial.eval_eq_sum_range (p := H), Polynomial.eval_finsetSum]
    simp
  rw [e, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s^i)]
  have h1 : i ≤ H.natDegree := by simpa [Nat.lt_succ_iff] using hi
  have h2 : k i ≤ ∑ i ∈ Finset.range (H.natDegree+1), k i := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi
  have h3 := hk i y hy
  have h4 : C i * y^(k i) ≤ C i * y^(∑ i ∈ Finset.range (H.natDegree+1), k i) := by
    have := hC i
    gcongr
  have := hC i
  have h5 : s^i ≤ s^H.natDegree := pow_le_pow_right₀ hs h1
  exact mul_le_mul (h3.trans h4) h5 (by positivity) (by positivity)

lemma PL (q : Polynomial ℝ) (hq : q ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in atTop, c ≤ |q.eval y| := by
  by_cases h : 0 < q.degree
  · exact ⟨1, one_pos, (Polynomial.abs_tendsto_atTop q h).eventually_ge_atTop 1⟩
  · have := Polynomial.eq_C_of_degree_le_zero (not_lt.mp h)
    have h0 : q.coeff 0 ≠ 0 := by
      intro h0; rw [h0] at this; simp at this; exact hq this
    refine ⟨|q.coeff 0|, by positivity, Eventually.of_forall fun y => ?_⟩
    rw [this]; simp

lemma L3 (G : Polynomial (Polynomial ℝ)) (hG : G ≠ 0) (y : ℝ → ℝ) (hy : Tendsto y atTop atTop)
    (h : ∀ σ : ℝ, 1 ≤ σ → G.evalEval σ (y σ) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∃ σ0 : ℝ, 1 ≤ σ0 ∧ ∀ σ, σ0 ≤ σ → σ ≤ C * y σ ^ k := by
  let H := Polynomial.Bivariate.swap G
  have hH : H ≠ 0 := by simpa [H] using hG
  have hH0 : ∀ σ : ℝ, 1 ≤ σ → H.evalEval (y σ) σ = 0 := by
    intro σ hσ
    rw [← h σ hσ]
    have := Polynomial.Bivariate.aevalAeval_swap (y σ) σ G
    simpa [Polynomial.aevalAeval, Polynomial.evalEval, Polynomial.eval₂_evalRingHom, Polynomial.aeval_def] using this
  obtain ⟨C, hC, k, hk⟩ := PB2 H.eraseLead
  obtain ⟨c, hc, hc2⟩ := PL H.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hH)
  have ev := (hy.eventually hc2).and ((hy.eventually_ge_atTop 1).and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨σ1, hσ1⟩ := eventually_atTop.mp ev
  refine ⟨(C+1)/c, by positivity, k, max σ1 1, le_max_right _ _, fun σ hσ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hσ1 σ ((le_max_left _ _).trans hσ)
  have e := hH0 σ a3
  have e2 : H.evalEval (y σ) σ = H.eraseLead.evalEval (y σ) σ + H.leadingCoeff.eval (y σ) * σ^H.natDegree := by
    have := congrArg (Polynomial.evalEval (y σ) σ) (Polynomial.eraseLead_add_C_mul_X_pow H)
    rw [← this]
    simp only [Polynomial.evalEval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [e2] at e
  have b := hk (y σ) σ a2 a3
  have hs : 0 < σ := by linarith
  have hyk : 0 < y σ ^ k := by positivity
  have e3 : |H.leadingCoeff.eval (y σ)| * σ^H.natDegree = |H.eraseLead.evalEval (y σ) σ| := by
    have : H.leadingCoeff.eval (y σ) * σ^H.natDegree = - H.eraseLead.evalEval (y σ) σ := by linarith
    rw [← abs_neg (H.eraseLead.evalEval (y σ) σ), ← this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ^H.natDegree)]
  by_cases h0 : H.natDegree = 0
  · exfalso
    have : H.eraseLead = 0 := by
      have := Polynomial.eraseLead_add_C_mul_X_pow H
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      simp
    rw [this, h0] at e3
    simp [Polynomial.evalEval] at e3
    rw [e3] at a1
    simp at a1
    linarith
  · have hd := Polynomial.eraseLead_natDegree_le H
    have b2 : C * y σ ^ k * σ^H.eraseLead.natDegree ≤ C * y σ^k * σ^(H.natDegree-1) := by
      gcongr
    have e4 : σ^H.natDegree = σ^(H.natDegree-1) * σ := by
      rw [← pow_succ]; congr 1; omega
    have b3 : c * (σ^(H.natDegree-1) * σ) ≤ C * y σ^k * σ^(H.natDegree-1) := by
      rw [← e4]
      calc _ ≤ |H.leadingCoeff.eval (y σ)| * σ^H.natDegree := by gcongr
        _ ≤ _ := by rw [e3]; exact b.trans b2
    have b4 : c * σ ≤ C * y σ^k := by
      have hp : 0 < σ^(H.natDegree-1) := by positivity
      refine le_of_mul_le_mul_right ?_ hp
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith

open MvPolynomial in
lemma L4 {ι : Type*} [Fintype ι] [DecidableEq ι] (E : MvPolynomial ι ℝ) (hE : ∀ x, 0 < eval x E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ, ∀ x, 1 ≤ C * eval x E * ∏ i, (1 + x i^2)^K := by
  let N : ℕ := (∑ i, (pderiv i E).totalDegree) + 1
  have hN1 : 1 ≤ N := by simp [N]
  have hN : ∀ i, (pderiv i E).totalDegree < 2*N-1 := by
    intro i
    have : (pderiv i E).totalDegree ≤ ∑ i, (pderiv i E).totalDegree :=
      Finset.single_le_sum (f := fun i => (pderiv i E).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let S : (ι → ℝ) → ℝ := fun x => ∑ i, x i^(2*N)
  have hev : ∀ a : ℝ, 0 ≤ a^(2*N) := fun a => by rw [pow_mul]; positivity
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun i _ => hev _
  have hcE : Continuous fun x => eval x E := MvPolynomial.continuous_eval E
  have hcS : Continuous S := by fun_prop
  have hout : ∀ R : ℝ, 1 ≤ R → ∀ x, x ∉ Set.Icc (fun _ : ι => -R) (fun _ => R) → R ≤ S x := by
    intro R hR x hx
    have : ∃ i, R < |x i| := by
      by_contra hcon
      push Not at hcon
      exact hx ⟨fun i => (abs_le.mp (hcon i)).1, fun i => (abs_le.mp (hcon i)).2⟩
    obtain ⟨i, hi⟩ := this
    calc R ≤ |x i| := hi.le
      _ ≤ |x i|^(2*N) := le_self_pow₀ (hR.trans hi.le) (by omega)
      _ = x i^(2*N) := by rw [pow_mul, sq_abs, ← pow_mul]
      _ ≤ S x := Finset.single_le_sum (f := fun i => x i^(2*N)) (fun i _ => hev _) (Finset.mem_univ i)
  have hmin : ∀ σ : ℝ, ∃ x, 1 ≤ σ → ∀ z, σ * eval x E + S x ≤ σ * eval z E + S z := by
    intro σ
    by_cases hσ : 1 ≤ σ
    swap
    · exact ⟨0, fun h => absurd h hσ⟩
    let R := σ * eval 0 E + S 0 + 1
    have hR : 1 ≤ R := by
      have := hE 0; have := hS0 0
      have : 0 ≤ σ * eval 0 E := by positivity
      simp only [R]; linarith
    have h0 : (0 : ι → ℝ) ∈ Set.Icc (fun _ : ι => -R) (fun _ => R) :=
      ⟨fun i => by simp; linarith, fun i => by simp; linarith⟩
    obtain ⟨x, hx, hx2⟩ := (isCompact_Icc (a := fun _ : ι => -R) (b := fun _ => R)).exists_isMinOn ⟨0, h0⟩
      (f := fun x => σ * eval x E + S x) (by fun_prop)
    refine ⟨x, fun _ z => ?_⟩
    by_cases hz : z ∈ Set.Icc (fun _ : ι => -R) (fun _ => R)
    · exact hx2 hz
    · have h1 := hout R hR z hz
      have h2 : σ * eval x E + S x ≤ σ * eval 0 E + S 0 := hx2 h0
      have h3 : 0 ≤ σ * eval z E := by have := hE z; positivity
      simp only [R] at h1
      linarith
  choose m hm using hmin
  let y : ℝ → ℝ := fun σ => σ * eval (m σ) E + S (m σ)
  obtain ⟨G, hG, hG2⟩ := L2 E N hN
  have hy : Tendsto y atTop atTop := by
    rw [tendsto_atTop]
    intro M
    let R := max M 1
    have hR : 1 ≤ R := le_max_right _ _
    have h0 : (0 : ι → ℝ) ∈ Set.Icc (fun _ : ι => -R) (fun _ => R) :=
      ⟨fun i => by simp; linarith, fun i => by simp; linarith⟩
    obtain ⟨x, hx, hx2⟩ := (isCompact_Icc (a := fun _ : ι => -R) (b := fun _ => R)).exists_isMinOn ⟨0, h0⟩
      (f := fun x => eval x E) (by fun_prop)
    filter_upwards [eventually_ge_atTop (max 1 (R / eval x E))] with σ hσ
    have h1 : 1 ≤ σ := (le_max_left _ _).trans hσ
    have h2 : R / eval x E ≤ σ := (le_max_right _ _).trans hσ
    rw [div_le_iff₀ (hE x)] at h2
    have hMR : M ≤ R := le_max_left _ _
    by_cases hz : m σ ∈ Set.Icc (fun _ : ι => -R) (fun _ => R)
    · have h3 : eval x E ≤ eval (m σ) E := hx2 hz
      have h4 : σ * eval x E ≤ σ * eval (m σ) E := by gcongr
      have := hS0 (m σ)
      simp only [y]; linarith
    · have h3 := hout R hR _ hz
      have : 0 ≤ σ * eval (m σ) E := by have := hE (m σ); positivity
      simp only [y]; linarith
  have hroot : ∀ σ : ℝ, 1 ≤ σ → G.evalEval σ (y σ) = 0 := by
    intro σ hσ
    apply hG2
    intro i
    have hd1 := (L0 E (m σ) i).const_mul σ
    have hd2 := L0 (∑ j, (X j : MvPolynomial ι ℝ)^(2*N)) (m σ) i
    have hd := hd1.add hd2
    have hloc : IsLocalMin ((fun h => σ * eval (Function.update (m σ) i h) E) + fun h => eval (Function.update (m σ) i h) (∑ j, (X j : MvPolynomial ι ℝ)^(2*N))) (m σ i) := by
      refine Eventually.of_forall fun h => ?_
      have := hm σ hσ (Function.update (m σ) i h)
      simpa [S] using this
    have h0 := hloc.hasDerivAt_eq_zero hd
    have e : eval (m σ) (pderiv i (∑ j, (X j : MvPolynomial ι ℝ)^(2*N))) = (2*N:ℝ) * m σ i^(2*N-1) := by
      rw [map_sum, map_sum, Finset.sum_eq_single i]
      · rw [Derivation.leibniz_pow]; simp
      · intro j _ hj
        rw [Derivation.leibniz_pow, pderiv_X_of_ne hj]; simp
      · simp
    rw [e] at h0
    linarith
  obtain ⟨C, hC, k, σ0, hσ0, hbig⟩ := L3 G hG.ne_zero y hy hroot
  refine ⟨C + σ0, by linarith, N * k, fun x => ?_⟩
  have hSx := hS0 x
  let Y := S x + 1
  have hY : 1 ≤ Y := by simp only [Y]; linarith
  have hYk : 1 ≤ Y^k := one_le_pow₀ hY
  let σ := (C + σ0) * Y^k
  have hσ : σ0 ≤ σ := by simp only [σ]; nlinarith
  have h1 := hbig σ hσ
  have hσ1 : 1 ≤ σ := hσ0.trans hσ
  have h2 : Y < y σ := by
    by_contra hcon
    push Not at hcon
    have hy0 : 0 ≤ y σ := by
      have := hE (m σ); have := hS0 (m σ); simp only [y]; positivity
    have : y σ^k ≤ Y^k := by gcongr
    have : C * y σ^k ≤ C * Y^k := by gcongr
    simp only [σ] at h1
    nlinarith
  have h3 : 1 ≤ σ * eval x E := by
    have := hm σ hσ1 x
    simp only [y, Y] at h2
    linarith
  have h4 : Y ≤ ∏ i, (1 + x i^2)^N := by
    have : ∀ s : Finset ι, ∑ i ∈ s, x i^(2*N) + 1 ≤ ∏ i ∈ s, (1 + x i^2)^N := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have q1 : 1 + x a^(2*N) ≤ (1 + x a^2)^N := by
          rw [pow_mul]
          have := pow_add_pow_le (zero_le_one' ℝ) (sq_nonneg (x a)) (by omega : N ≠ 0)
          simpa using this
        have q2 : 0 ≤ ∑ i ∈ s, x i^(2*N) := Finset.sum_nonneg fun i _ => hev _
        have q3 := hev (x a)
        calc _ ≤ (1 + x a^(2*N)) * (∑ i ∈ s, x i^(2*N) + 1) := by nlinarith
          _ ≤ _ := by gcongr
    exact this _
  have h5 : Y^k ≤ ∏ i, (1 + x i^2)^(N*k) := by
    calc Y^k ≤ (∏ i, (1 + x i^2)^N)^k := by gcongr
      _ = _ := by rw [← Finset.prod_pow]; simp_rw [← pow_mul]
  have hEx := hE x
  calc 1 ≤ σ * eval x E := h3
    _ = (C+σ0) * eval x E * Y^k := by simp only [σ]; ring
    _ ≤ _ := by gcongr

lemma cfin (n : ℕ) : {k : ℕ | ∃ x : Config n, Function.Injective x ∧ (contacts x).card = k}.Nonempty ∧
    BddAbove {k : ℕ | ∃ x : Config n, Function.Injective x ∧ (contacts x).card = k} := by
  constructor
  · refine ⟨_, fun i _ => (i:ℝ), ?_, rfl⟩
    intro i j h
    have h2 : ((i:ℕ):ℝ) = ((j:ℕ):ℝ) := congrFun h 0
    exact Fin.ext (by exact_mod_cast h2)
  · refine ⟨(pairs n).card, ?_⟩
    rintro k ⟨x, _, rfl⟩
    exact Finset.card_le_card (by unfold contacts; exact Finset.filter_subset _ _)

lemma opt_ge {n : ℕ} (x : Config n) (hx : Function.Injective x) : (contacts x).card ≤ optimum n :=
  le_csSup (cfin n).2 ⟨x, hx, rfl⟩

lemma opt_att (n : ℕ) : ∃ x : Config n, Function.Injective x ∧ (contacts x).card = optimum n :=
  Nat.sSup_mem (cfin n).1 (cfin n).2

lemma sq_nonneg' (p q : Point) : 0 ≤ Prove2MeUnitPlane.sq p q := by unfold Prove2MeUnitPlane.sq; positivity

lemma sq_eq_zero' {p q : Point} : Prove2MeUnitPlane.sq p q = 0 ↔ p = q := by
  unfold Prove2MeUnitPlane.sq
  constructor
  · intro h
    have h1 : p 0 - q 0 = 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    have h2 : p 1 - q 1 = 0 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    funext i
    fin_cases i
    · simpa [sub_eq_zero] using h1
    · simpa [sub_eq_zero] using h2
  · rintro rfl; simp

lemma inj_iff {n : ℕ} (x : Config n) : Function.Injective x ↔ ∀ e ∈ pairs n, sq (x e.1) (x e.2) ≠ 0 := by
  constructor
  · intro h e he h0
    have := h (sq_eq_zero'.mp h0)
    simp [pairs] at he
    exact absurd this he.ne
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact h (i,j) (by simp [pairs, hl]) (sq_eq_zero'.mpr hij)
    · exact h (j,i) (by simp [pairs, hl]) (sq_eq_zero'.mpr hij.symm)

open MvPolynomial in
lemma L5a (n : ℕ) (G : Finset (Fin n × Fin n)) (hG : G ⊆ pairs n) (hF : optimum n < G.card) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ, ∀ x : Config n, Function.Injective x →
      1 ≤ C * (∑ e ∈ G, (sq (x e.1) (x e.2) - 1)^2) * ((1 + (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹)^2)^K * ∏ i, ∏ j, (1 + x i j^2)^K) := by
  classical
  let r : Fin n × Fin n → MvPolynomial (Option (Fin n × Fin 2)) ℝ := fun e =>
    (X (some (e.1, 0)) - X (some (e.2, 0)))^2 + (X (some (e.1, 1)) - X (some (e.2, 1)))^2
  let E := ∑ e ∈ G, (r e - 1)^2 + (X none * ∏ e ∈ pairs n, r e - 1)^2
  have hr : ∀ z e, eval z (r e) = sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) := by
    intro z e; simp [r, Prove2MeUnitPlane.sq]
  have hEv : ∀ z, eval z E = ∑ e ∈ G, (sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) - 1)^2 +
      (z none * ∏ e ∈ pairs n, sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) - 1)^2 := by
    intro z
    simp only [E, map_add, map_sum, map_pow, map_sub, map_mul, map_prod, hr, map_one, eval_X]
  have hE : ∀ z, 0 < eval z E := by
    intro z
    rw [hEv]
    by_contra hcon
    push Not at hcon
    have h1 : 0 ≤ ∑ e ∈ G, (sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) - 1)^2 := by positivity
    have h2 := sq_nonneg (z none * ∏ e ∈ pairs n, sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) - 1)
    have h3 : ∑ e ∈ G, (sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) - 1)^2 = 0 := by linarith
    have h4 : (z none * ∏ e ∈ pairs n, sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) - 1)^2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h3
    let x : Config n := fun i j => z (some (i, j))
    have hinj : Function.Injective x := by
      rw [inj_iff]
      intro e he h0
      have : ∏ e ∈ pairs n, sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) = 0 :=
        Finset.prod_eq_zero he h0
      rw [this] at h4
      norm_num at h4
    have hsub : G ⊆ contacts x := by
      intro e he
      unfold contacts
      rw [Finset.mem_filter]
      refine ⟨hG he, ?_⟩
      have := pow_eq_zero_iff (two_ne_zero) |>.mp (h3 e he)
      simp only [x]
      linarith
    have := Finset.card_le_card hsub
    have := opt_ge x hinj
    omega
  obtain ⟨C, hC, K, hK⟩ := L4 E hE
  refine ⟨C, hC, K, fun x hx => ?_⟩
  let z : Option (Fin n × Fin 2) → ℝ := fun o => o.elim (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹) (fun p => x p.1 p.2)
  have h := hK z
  have e1 : eval z E = ∑ e ∈ G, (sq (x e.1) (x e.2) - 1)^2 := by
    rw [hEv]
    have : z none * ∏ e ∈ pairs n, sq (fun j => z (some (e.1, j))) (fun j => z (some (e.2, j))) = 1 := by
      change (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹) * ∏ e ∈ pairs n, sq (x e.1) (x e.2) = 1
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun e he => inv_mul_cancel₀ ((inj_iff x).mp hx e he)
    rw [this]
    simp [z]
  rw [e1, Fintype.prod_option, Fintype.prod_prod_type] at h
  exact h

lemma L5 (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ, ∀ x : Config n, Function.Injective x →
    ∀ G ⊆ pairs n, optimum n < G.card →
      1 ≤ C * (∑ e ∈ G, (sq (x e.1) (x e.2) - 1)^2) * ((1 + (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹)^2)^K * ∏ i, ∏ j, (1 + x i j^2)^K) := by
  classical
  have h : ∀ G : Finset (Fin n × Fin n), ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ, G ⊆ pairs n → optimum n < G.card → ∀ x : Config n, Function.Injective x →
      1 ≤ C * (∑ e ∈ G, (sq (x e.1) (x e.2) - 1)^2) * ((1 + (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹)^2)^K * ∏ i, ∏ j, (1 + x i j^2)^K) := by
    intro G
    by_cases h1 : G ⊆ pairs n
    · by_cases h2 : optimum n < G.card
      · obtain ⟨C, hC, K, hK⟩ := L5a n G h1 h2
        exact ⟨C, hC, K, fun _ _ => hK⟩
      · exact ⟨1, le_rfl, 0, fun _ h => absurd h h2⟩
    · exact ⟨1, le_rfl, 0, fun h => absurd h h1⟩
  choose C hC K hK using h
  have hCs : 1 ≤ ∑ G, C G :=
    (hC ∅).trans (Finset.single_le_sum (f := C) (fun G _ => zero_le_one.trans (hC G)) (Finset.mem_univ _))
  refine ⟨∑ G, C G, hCs, ∑ G, K G, fun x hx G h1 h2 => ?_⟩
  · refine (hK G h1 h2 x hx).trans ?_
    have a1 : C G ≤ ∑ G, C G := Finset.single_le_sum (f := C) (fun G _ => zero_le_one.trans (hC G)) (Finset.mem_univ _)
    have a2 : K G ≤ ∑ G, K G := Finset.single_le_sum (f := K) (fun G _ => Nat.zero_le _) (Finset.mem_univ _)
    have := hC G
    have a3 : ∏ i, ∏ j, (1 + x i j^2)^(K G) ≤ ∏ i, ∏ j, (1 + x i j^2)^(∑ G, K G) := by
      refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
      exact pow_le_pow_right₀ (by nlinarith [sq_nonneg (x i j)]) a2
    have a4 : (1 + (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹)^2)^(K G) ≤ (1 + (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹)^2)^(∑ G, K G) :=
      pow_le_pow_right₀ (by nlinarith [sq_nonneg (∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹)]) a2
    have a5 : 0 ≤ ∑ e ∈ G, (sq (x e.1) (x e.2) - 1)^2 := by positivity
    have a6 : 0 ≤ ∑ G, C G := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_right a1 a5) (mul_le_mul a4 a3 (by positivity) (by positivity)) (by positivity) (mul_nonneg a6 a5)

lemma expb (q : ℕ) (r : ℝ) (hr : 0 ≤ r) : (1 + r^2)^q * Real.exp (-r) ≤ (2*q).factorial * Real.exp 1 := by
  have h1 : (1 + r^2)^q ≤ (1+r)^(2*q) := by
    rw [pow_mul]; gcongr; nlinarith
  have h2 := Real.pow_div_factorial_le_exp (1+r) (by linarith) (2*q)
  rw [div_le_iff₀ (by positivity)] at h2
  calc _ ≤ (Real.exp (1+r) * (2*q).factorial) * Real.exp (-r) := by gcongr; exact h1.trans h2
    _ = (2*q).factorial * (Real.exp (1+r) * Real.exp (-r)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

lemma onele {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ e ∈ s, 1 ≤ f e) : 1 ≤ ∏ e ∈ s, f e :=
  Finset.prod_induction f (fun a => 1 ≤ a) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl h

lemma onep {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) : 1 + (∏ e ∈ s, f e)^2 ≤ 2 * ∏ e ∈ s, (1 + (f e)^2) := by
  have h1 : 1 ≤ ∏ e ∈ s, (1 + (f e)^2) := onele _ _ fun e _ => by nlinarith [sq_nonneg (f e)]
  have h2 : (∏ e ∈ s, f e)^2 ≤ ∏ e ∈ s, (1 + (f e)^2) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun e _ => sq_nonneg _) fun e _ => by linarith
  linarith

lemma kernel_nonneg {t : ℝ} (ht : 0 < t) (r : ℝ) : 0 ≤ kernel t r := by
  unfold kernel
  split_ifs
  · exact le_rfl
  · positivity

lemma L6 (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Config n,
    ∏ e ∈ pairs n, kernel t (sq (x e.1) (x e.2)) ≤ C * (t⁻¹)^(optimum n) * ∏ i, ∏ j, (1 + x i j^2)^K := by
  classical
  obtain ⟨C, hC, K, hK⟩ := L5 n
  let m := (pairs n).card
  let c := ((2*(K*m)).factorial : ℝ) * Real.exp 1
  have hc : 0 < c := by positivity
  have hC0 : 0 < C := by linarith
  refine ⟨(C * (m+1))^m * (2^(K*m) * c^m), by positivity, K*m, fun t ht ht1 x => ?_⟩
  by_cases hx : Function.Injective x
  swap
  · rw [inj_iff] at hx
    push Not at hx
    obtain ⟨e, he, h0⟩ := hx
    rw [Finset.prod_eq_zero he (by rw [h0]; simp [kernel])]
    positivity
  have hr := (inj_iff x).mp hx
  have hr0 : ∀ e ∈ pairs n, 0 < sq (x e.1) (x e.2) := fun e he => lt_of_le_of_ne (sq_nonneg' _ _) (hr e he).symm
  let ρ := ∏ e ∈ pairs n, (sq (x e.1) (x e.2))⁻¹
  let P := ∏ i, ∏ j, (1 + x i j^2)^K
  have hP : 1 ≤ P := onele _ _ fun i _ => onele _ _ fun j _ => one_le_pow₀ (by nlinarith [sq_nonneg (x i j)])
  let W := (1+ρ^2)^K * P
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [sq_nonneg ρ])) hP
  let Q := C * (m+1) * W
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (by linarith)) hW
  let S := (pairs n).filter fun e => (sq (x e.1) (x e.2) - 1)^2 * Q < 1
  have hS : S.card ≤ optimum n := by
    by_contra hcon
    push Not at hcon
    have h1 := hK x hx S (Finset.filter_subset _ _) hcon
    have h2 : ∑ e ∈ S, (sq (x e.1) (x e.2) - 1)^2 * Q ≤ ∑ e ∈ S, 1 :=
      Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2.le
    rw [← Finset.sum_mul] at h2
    have h3 : (S.card : ℝ) ≤ m := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h4 : ∑ e ∈ S, (1:ℝ) = S.card := by simp
    rw [h4] at h2
    change 1 ≤ C * _ * W at h1
    have h5 : (∑ e ∈ S, (sq (x e.1) (x e.2) - 1)^2) * Q = (m+1) * (C * (∑ e ∈ S, (sq (x e.1) (x e.2) - 1)^2) * W) := by
      simp only [Q]; ring
    rw [h5] at h2
    nlinarith
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hk : ∀ e ∈ pairs n, kernel t (sq (x e.1) (x e.2)) ≤ Real.exp (-(sq (x e.1) (x e.2))⁻¹) * ((if e ∈ S then t⁻¹ else 1) * Q) := by
    intro e he
    have hre := hr0 e he
    unfold kernel
    rw [if_neg hre.ne', div_eq_mul_inv, neg_div, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    split_ifs with heS
    · calc _ ≤ t⁻¹ := by
            apply inv_anti₀ ht; nlinarith [sq_nonneg (sq (x e.1) (x e.2) - 1)]
        _ ≤ t⁻¹ * Q := le_mul_of_one_le_right (by positivity) hQ
    · have h1 : 1 ≤ (sq (x e.1) (x e.2) - 1)^2 * Q := by
        by_contra hh
        push Not at hh
        exact heS (Finset.mem_filter.mpr ⟨he, hh⟩)
      rw [one_mul, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
  refine (Finset.prod_le_prod (fun e _ => kernel_nonneg ht _) hk).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hfe : (pairs n).filter (fun e => e ∈ S) = S := by
    ext e; simp [S]
  rw [hfe]
  have b1 : t⁻¹^S.card ≤ t⁻¹^(optimum n) := pow_le_pow_right₀ hti hS
  have b2 : (∏ e ∈ pairs n, Real.exp (-(sq (x e.1) (x e.2))⁻¹)) * (1+ρ^2)^(K*m) ≤ 2^(K*m) * c^m := by
    have := onep (pairs n) (fun e => (sq (x e.1) (x e.2))⁻¹)
    calc _ ≤ (∏ e ∈ pairs n, Real.exp (-(sq (x e.1) (x e.2))⁻¹)) * (2 * ∏ e ∈ pairs n, (1 + ((sq (x e.1) (x e.2))⁻¹)^2))^(K*m) := by
          gcongr
      _ = 2^(K*m) * ∏ e ∈ pairs n, ((1 + ((sq (x e.1) (x e.2))⁻¹)^2)^(K*m) * Real.exp (-(sq (x e.1) (x e.2))⁻¹)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]; ring
      _ ≤ 2^(K*m) * ∏ e ∈ pairs n, c := by
          gcongr with e he
          exact expb _ _ (inv_nonneg.mpr (hr0 e he).le)
      _ = _ := by rw [Finset.prod_const]
  have b3 : P^m = ∏ i, ∏ j, (1 + x i j^2)^(K*m) := by
    simp only [P, ← Finset.prod_pow, ← pow_mul]
  have hP0 : 0 < P := by linarith
  calc _ ≤ (∏ e ∈ pairs n, Real.exp (-(sq (x e.1) (x e.2))⁻¹)) * (t⁻¹^(optimum n) * Q^m) := by gcongr
    _ = (C*(m+1))^m * ((∏ e ∈ pairs n, Real.exp (-(sq (x e.1) (x e.2))⁻¹)) * (1+ρ^2)^(K*m)) * t⁻¹^(optimum n) * P^m := by
        simp only [Q, W, mul_pow, ← pow_mul]; ring
    _ ≤ (C*(m+1))^m * (2^(K*m) * c^m) * t⁻¹^(optimum n) * P^m := by gcongr
    _ = _ := by rw [b3]

open MeasureTheory in
lemma gauss1 (K : ℕ) : Integrable (fun x : ℝ => (1 + x^2)^K * Real.exp (-x^2/2)) := by
  have h : ∀ m : ℕ, Integrable (fun x : ℝ => (x^2)^m * Real.exp (-x^2/2)) := by
    intro m
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := ((2*m : ℕ) : ℝ)) (by have : (0:ℝ) ≤ ((2*m:ℕ):ℝ) := Nat.cast_nonneg _; linarith)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_natCast, pow_mul]
    congr 2; ring
  have e : (fun x : ℝ => (1 + x^2)^K * Real.exp (-x^2/2)) = fun x => ∑ m ∈ Finset.range (K+1), (K.choose m : ℝ) * ((x^2)^m * Real.exp (-x^2/2)) := by
    funext x
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp; ring
  rw [e]
  exact integrable_finsetSum _ fun m _ => (h m).const_mul _

lemma weight_eq (p : Point) : Real.exp (-Prove2MeUnitPlane.sq p 0 / 2) / (2 * Real.pi) = (2*Real.pi)⁻¹ * ∏ j, Real.exp (-(p j)^2/2) := by
  rw [Fin.prod_univ_two, ← Real.exp_add]
  unfold Prove2MeUnitPlane.sq
  rw [div_eq_inv_mul]
  congr 2
  simp; ring

open MeasureTheory in
lemma domint (n K : ℕ) : Integrable (fun x : Config n => (∏ i : Fin n, Real.exp (-Prove2MeUnitPlane.sq (x i) 0 / 2) / (2 * Real.pi)) * ∏ i, ∏ j, (1 + x i j^2)^K) := by
  have h1 : Integrable (fun p : Point => (2*Real.pi)⁻¹ * ∏ j, ((1 + (p j)^2)^K * Real.exp (-(p j)^2/2))) :=
    (Integrable.fintype_prod (f := fun (_ : Fin 2) (x : ℝ) => (1 + x^2)^K * Real.exp (-x^2/2)) fun _ => gauss1 K).const_mul _
  have h2 := Integrable.fintype_prod (ι := Fin n) (f := fun (_ : Fin n) (p : Point) => (2*Real.pi)⁻¹ * ∏ j, ((1 + (p j)^2)^K * Real.exp (-(p j)^2/2))) (fun _ => h1)
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weight_eq, Finset.prod_mul_distrib]; ring

lemma sq_cont {n : ℕ} (i j : Fin n) : Continuous fun x : Config n => Prove2MeUnitPlane.sq (x i) (x j) := by
  unfold Prove2MeUnitPlane.sq; fun_prop

lemma sq0_cont {n : ℕ} (i : Fin n) : Continuous fun x : Config n => Prove2MeUnitPlane.sq (x i) 0 := by
  unfold Prove2MeUnitPlane.sq; fun_prop

lemma kernel_meas (t : ℝ) : Measurable (kernel t) := by
  unfold kernel
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

lemma intgd_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Config n) : 0 ≤ (∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi)) *
    ∏ e ∈ pairs n, kernel t (sq (x e.1) (x e.2)) :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => kernel_nonneg ht _)

open MeasureTheory in
lemma intgd_int (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : Integrable (fun x : Config n => (∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi)) *
    ∏ e ∈ pairs n, kernel t (sq (x e.1) (x e.2))) := by
  obtain ⟨C, hC, K, hK⟩ := L6 n
  refine Integrable.mono' ((domint n K).const_mul (C * (t⁻¹)^(optimum n))) ?_ (Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_ ?_
    · refine Finset.measurable_prod _ fun i _ => ?_
      have := (sq0_cont i).measurable
      fun_prop
    · exact Finset.measurable_prod _ fun e _ => (kernel_meas t).comp (sq_cont e.1 e.2).measurable
  · rw [Real.norm_of_nonneg (intgd_nonneg ht x)]
    have h0 : 0 ≤ ∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi) := Finset.prod_nonneg fun _ _ => by positivity
    calc _ ≤ _ := mul_le_mul_of_nonneg_left (hK t ht ht1 x) h0
      _ = _ := by ring

open MeasureTheory in
lemma upper (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → gaussian n t ≤ C * (t⁻¹)^(optimum n) := by
  obtain ⟨C, hC, K, hK⟩ := L6 n
  let J := ∫ x : Config n, (∏ i : Fin n, Real.exp (-Prove2MeUnitPlane.sq (x i) 0 / 2) / (2 * Real.pi)) * ∏ i, ∏ j, (1 + x i j^2)^K
  have hJ : 0 ≤ J := integral_nonneg fun x => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  refine ⟨C * (J+1), by positivity, fun t ht ht1 => ?_⟩
  have h1 : gaussian n t ≤ ∫ x : Config n, (C * (t⁻¹)^(optimum n)) * ((∏ i : Fin n, Real.exp (-Prove2MeUnitPlane.sq (x i) 0 / 2) / (2 * Real.pi)) * ∏ i, ∏ j, (1 + x i j^2)^K) := by
    unfold gaussian
    refine integral_mono (intgd_int n ht ht1) ((domint n K).const_mul _) fun x => ?_
    have h0 : 0 ≤ ∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi) := Finset.prod_nonneg fun _ _ => by positivity
    calc _ ≤ _ := mul_le_mul_of_nonneg_left (hK t ht ht1 x) h0
      _ = _ := by ring
  rw [integral_const_mul] at h1
  refine h1.trans ?_
  change C * t⁻¹^(optimum n) * J ≤ _
  have : 0 < C * t⁻¹^(optimum n) := by positivity
  nlinarith

lemma mem_contacts {n : ℕ} (x : Config n) (e : Fin n × Fin n) : e ∈ contacts x ↔ e.1 < e.2 ∧ Prove2MeUnitPlane.sq (x e.1) (x e.2) = 1 := by
  unfold contacts pairs; simp

lemma opt_two (n : ℕ) (hn : 2 ≤ n) : 1 ≤ optimum n := by
  let x : Config n := fun i => ![(i.val:ℝ), 0]
  have hx : Function.Injective x := by
    intro i j h
    have h2 : ((i:ℕ):ℝ) = ((j:ℕ):ℝ) := congrFun h 0
    exact Fin.ext (by exact_mod_cast h2)
  refine le_trans ?_ (opt_ge x hx)
  rw [Nat.succ_le_iff, Finset.card_pos]
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [mem_contacts]
  constructor
  · simp
  · simp [x, Prove2MeUnitPlane.sq]

lemma exists_avoid (S : Set Point) (hS : S.Finite) : ∃ v : Point, (v 0)^2 + (v 1)^2 = 1 ∧ v ∉ S := by
  let f : ℝ → Point := fun a => ![a, Real.sqrt (1 - a^2)]
  have hf : Function.Injective f := fun a b h => congrFun h 0
  have h1 : (f '' Set.Icc 0 1).Infinite := (Set.Icc_infinite one_pos).image hf.injOn
  obtain ⟨v, ⟨a, ha, rfl⟩, hv⟩ := (h1.sdiff hS).nonempty
  refine ⟨f a, ?_, hv⟩
  have : 0 ≤ 1 - a^2 := by nlinarith [ha.1, ha.2]
  simp [f, Real.sq_sqrt this]

lemma opt_append (n m : ℕ) (x : Config n) (y : Config m) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (T : Finset (Fin n × Fin m)) (hT : ∀ e ∈ T, Prove2MeUnitPlane.sq (x e.1) (y e.2) = 1) :
    (contacts x).card + (contacts y).card + T.card ≤ optimum (n+m) := by
  classical
  let z : Config (n+m) := Fin.append x y
  have hz : Function.Injective z := by
    intro i j h
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simp only [z, Fin.append_left] at h; rw [hx h]
      | right j => simp only [z, Fin.append_left, Fin.append_right] at h; exact absurd h (hxy _ _)
    | right i => induction j using Fin.addCases with
      | left j => simp only [z, Fin.append_left, Fin.append_right] at h; exact absurd h.symm (hxy _ _)
      | right j => simp only [z, Fin.append_right] at h; rw [hy h]
  refine le_trans ?_ (opt_ge z hz)
  let A := (contacts x).image fun e => (Fin.castAdd m e.1, Fin.castAdd m e.2)
  let B := (contacts y).image fun e => (Fin.natAdd n e.1, Fin.natAdd n e.2)
  let D := T.image fun e => (Fin.castAdd m e.1, Fin.natAdd n e.2)
  have hA : A.card = (contacts x).card := Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp [Fin.ext_iff] at h ⊢; exact h)
  have hB : B.card = (contacts y).card := Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp [Fin.ext_iff] at h ⊢; exact h)
  have hD : D.card = T.card := Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp [Fin.ext_iff] at h ⊢; exact h)
  have dAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [A, B, Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1; obtain ⟨b, _, h⟩ := h2
    simp [Fin.ext_iff] at h; omega
  have dABD : Disjoint (A ∪ B) D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [A, B, D, Finset.mem_image, Finset.mem_union] at h1 h2
    obtain ⟨b, _, rfl⟩ := h2
    rcases h1 with ⟨a, _, h⟩ | ⟨a, _, h⟩ <;> simp [Fin.ext_iff] at h <;> omega
  rw [← hA, ← hB, ← hD, ← Finset.card_union_of_disjoint dAB, ← Finset.card_union_of_disjoint dABD]
  apply Finset.card_le_card
  intro e he
  simp only [A, B, D, Finset.mem_image, Finset.mem_union] at he
  rw [mem_contacts]
  rcases he with (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  · rw [mem_contacts] at h
    exact ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp h.1; simp only [Fin.val_castAdd]; exact this), by simpa [z] using h.2⟩
  · rw [mem_contacts] at h
    exact ⟨Fin.lt_def.mpr (by have := Fin.lt_def.mp h.1; simp only [Fin.val_natAdd]; omega), by simpa [z] using h.2⟩
  · refine ⟨?_, by simpa [z] using hT a h⟩
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

lemma opt_double (n : ℕ) : 2 * optimum n + n ≤ optimum (n+n) := by
  classical
  obtain ⟨x, hx, hc⟩ := opt_att n
  obtain ⟨v, hv, hvS⟩ := exists_avoid (Set.range fun p : Fin n × Fin n => x p.1 - x p.2) (Set.finite_range _)
  have h := opt_append n n x (fun i => x i - v) hx (fun i j h => hx (sub_left_injective h)) (fun i j h => hvS ⟨(j, i), by simp [h]⟩)
    (Finset.univ.image fun i => (i, i)) (by
      intro e he
      simp only [Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      simp only [Prove2MeUnitPlane.sq, Pi.sub_apply]
      rw [← hv]; ring)
  have e1 : contacts (fun i => x i - v) = contacts x := by
    ext e
    rw [mem_contacts, mem_contacts]
    simp [Prove2MeUnitPlane.sq]
  rw [e1, hc, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)] at h
  simp at h
  omega

lemma opt_mono {n m : ℕ} (h : n ≤ m) : optimum n ≤ optimum m := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    obtain ⟨x, hx, hc⟩ := opt_att (n+k)
    obtain ⟨v, _, hvS⟩ := exists_avoid (Set.range x) (Set.finite_range _)
    have h := opt_append (n+k) 1 x (fun _ => v) hx (fun i j _ => Subsingleton.elim _ _) (fun i j h => hvS ⟨i, h⟩) ∅ (by simp)
    rw [hc] at h
    have : n + (k+1) = n+k+1 := by omega
    rw [this]; omega

lemma opt_pow (k : ℕ) : k * 2^k ≤ 2 * optimum (2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := opt_double (2^k)
    have e : 2^(k+1) = 2^k + 2^k := by ring
    rw [e]
    nlinarith

lemma opt_super (k n : ℕ) (hn : 2^k ≤ n) : k * n ≤ 4 * optimum n := by
  have hn0 : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  have h1 : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h2 := Nat.pow_log_le_self 2 hn0
  have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h4 := opt_pow (Nat.log 2 n)
  have h5 := opt_mono h2
  rw [pow_succ] at h3
  calc k * n ≤ Nat.log 2 n * (2^(Nat.log 2 n) * 2) := Nat.mul_le_mul h1 h3.le
    _ = 2 * (Nat.log 2 n * 2^(Nat.log 2 n)) := by ring
    _ ≤ 2 * (2 * optimum (2^Nat.log 2 n)) := by omega
    _ ≤ 4 * optimum n := by omega

noncomputable def rcfg {n : ℕ} (y : Config n) (p : Fin n) (T0 T1 a : ℝ) : Config n := fun i =>
  ![T0 + (Real.sqrt (1-a^2) * (y i 0 - y p 0) - a * (y i 1 - y p 1)),
    T1 + (a * (y i 0 - y p 0) + Real.sqrt (1-a^2) * (y i 1 - y p 1))]

lemma rc_sq {n : ℕ} (y : Config n) (p : Fin n) (T0 T1 a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (i j : Fin n) :
    Prove2MeUnitPlane.sq (rcfg y p T0 T1 a i) (rcfg y p T0 T1 a j) = Prove2MeUnitPlane.sq (y i) (y j) := by
  have hc : Real.sqrt (1-a^2)^2 = 1 - a^2 := Real.sq_sqrt (by nlinarith)
  simp only [Prove2MeUnitPlane.sq, rcfg, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((y i 0 - y j 0)^2 + (y i 1 - y j 1)^2) * hc

lemma rc_bd {n : ℕ} (y : Config n) (p : Fin n) : ∃ R : ℝ, 1 ≤ R ∧ ∀ T0 T1 a : ℝ, 0 ≤ T0 → T0 ≤ 1 → 0 ≤ T1 → T1 ≤ 1 →
    0 ≤ a → a ≤ 1 → ∀ i j, |rcfg y p T0 T1 a i j| ≤ R := by
  refine ⟨1 + ∑ i, (|y i 0 - y p 0| + |y i 1 - y p 1|), by
    have : 0 ≤ ∑ i, (|y i 0 - y p 0| + |y i 1 - y p 1|) := by positivity
    linarith, fun T0 T1 a h1 h2 h3 h4 h5 h6 i j => ?_⟩
  have hs : |y i 0 - y p 0| + |y i 1 - y p 1| ≤ ∑ i, (|y i 0 - y p 0| + |y i 1 - y p 1|) :=
    Finset.single_le_sum (f := fun i => |y i 0 - y p 0| + |y i 1 - y p 1|) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hc0 := Real.sqrt_nonneg (1-a^2)
  have hc1 : Real.sqrt (1-a^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have m : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → |c * u| ≤ |u| := fun c u hc hc1 => by
    rw [abs_mul, abs_of_nonneg hc]; nlinarith [abs_nonneg u]
  have a1 := abs_le.mp (m _ (y i 0 - y p 0) hc0 hc1)
  have a2 := abs_le.mp (m _ (y i 1 - y p 1) hc0 hc1)
  have a3 := abs_le.mp (m _ (y i 0 - y p 0) h5 h6)
  have a4 := abs_le.mp (m _ (y i 1 - y p 1) h5 h6)
  rw [abs_le]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · simp only [rcfg, Matrix.cons_val_zero]
    constructor <;> linarith [a1.1, a1.2, a4.1, a4.2]
  · simp only [rcfg, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]

lemma nat_sep {s : ℝ} (hs : 0 < s) {k l : ℕ} (h : |3*s*k - 3*s*l| < 2*s) : k = l := by
  by_contra hne
  have h1 : (1:ℝ) ≤ |(k:ℝ) - l| := by
    have : (1:ℤ) ≤ |(k:ℤ) - l| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
    exact_mod_cast this
  have h2 : |3*s*k - 3*s*l| = 3*s*|(k:ℝ)-l| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  rw [h2] at h
  nlinarith

lemma ball_coord {n : ℕ} {x g : Config n} {s : ℝ} (hs : 0 < s) (h : x ∈ Metric.ball g s) (i : Fin n) (j : Fin 2) : |x i j - g i j| < s := by
  rw [Metric.mem_ball, dist_pi_lt_iff hs] at h
  have := h i
  rw [dist_pi_lt_iff hs] at this
  simpa [Real.dist_eq] using this j

lemma rc_sep {n : ℕ} (y : Config n) (p q : Fin n) (hpq : Prove2MeUnitPlane.sq (y p) (y q) = 1) {s : ℝ} (hs : 0 < s) (k k' : ℕ × ℕ × ℕ)
    (x : Config n) (h : x ∈ Metric.ball (rcfg y p (3*s*k.1) (3*s*k.2.1) (3*s*k.2.2)) s)
    (h' : x ∈ Metric.ball (rcfg y p (3*s*k'.1) (3*s*k'.2.1) (3*s*k'.2.2)) s) : k = k' := by
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨l1, l2, l3⟩ := k'
  have key : ∀ i j, |rcfg y p (3*s*k1) (3*s*k2) (3*s*k3) i j - rcfg y p (3*s*l1) (3*s*l2) (3*s*l3) i j| < 2*s := by
    intro i j
    have a := abs_lt.mp (ball_coord hs h i j)
    have b := abs_lt.mp (ball_coord hs h' i j)
    simp only at a b
    rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have e1 : k1 = l1 := by
    apply nat_sep hs
    simpa [rcfg] using key p 0
  have e2 : k2 = l2 := by
    apply nat_sep hs
    simpa [rcfg] using key p 1
  subst e1 e2
  have f0 := key q 0
  have f1 := key q 1
  simp only [rcfg, Matrix.cons_val_zero, Matrix.cons_val_one] at f0 f1
  have e3 : k3 = l3 := by
    apply nat_sep hs
    set c := Real.sqrt (1-(3*s*k3)^2)
    set c' := Real.sqrt (1-(3*s*l3)^2)
    set a := 3*s*(k3:ℝ)
    set a' := 3*s*(l3:ℝ)
    unfold Prove2MeUnitPlane.sq at hpq
    have g0 := sq_lt_sq' (abs_lt.mp f0).1 (abs_lt.mp f0).2
    have g1 := sq_lt_sq' (abs_lt.mp f1).1 (abs_lt.mp f1).2
    have g2 : (a-a')^2 < 8*s^2 := by
      have : ((c-c')^2 + (a-a')^2) * ((y p 0 - y q 0)^2 + (y p 1 - y q 1)^2) < 8*s^2 := by nlinarith
      rw [hpq] at this
      nlinarith [sq_nonneg (c-c')]
    by_contra hcon
    push Not at hcon
    have hne : k3 ≠ l3 := by
      rintro rfl
      simp [a, a'] at hcon
      linarith
    have h1 : (1:ℝ) ≤ |(k3:ℝ) - l3| := by
      have : (1:ℤ) ≤ |(k3:ℤ) - l3| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast this
    have h2 : (a-a')^2 = 9*s^2*|(k3:ℝ)-l3|^2 := by
      rw [sq_abs]; simp only [a, a']; ring
    have h3 : 1 ≤ |(k3:ℝ)-l3|^2 := one_le_pow₀ h1
    have h4 : 0 < s^2 := by positivity
    rw [h2] at g2
    nlinarith
  rw [e3]

lemma sq_close {n : ℕ} {x g : Config n} {s R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hx : x ∈ Metric.ball g s) (hg : ∀ i j, |g i j| ≤ R) (i j : Fin n) :
    |Prove2MeUnitPlane.sq (x i) (x j) - Prove2MeUnitPlane.sq (g i) (g j)| ≤ 16*(R+1)*s := by
  have key : ∀ l : Fin 2, |(x i l - x j l)^2 - (g i l - g j l)^2| ≤ 8*(R+1)*s := by
    intro l
    have a := abs_lt.mp (ball_coord hs hx i l)
    have b := abs_lt.mp (ball_coord hs hx j l)
    have c := abs_le.mp (hg i l)
    have d := abs_le.mp (hg j l)
    have e : (x i l - x j l)^2 - (g i l - g j l)^2 = ((x i l - g i l) - (x j l - g j l)) * ((x i l - x j l) + (g i l - g j l)) := by ring
    rw [e, abs_mul]
    have f1 : |(x i l - g i l) - (x j l - g j l)| ≤ 2*s := by
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have f2 : |(x i l - x j l) + (g i l - g j l)| ≤ 4*(R+1) := by
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
    calc _ ≤ (2*s) * (4*(R+1)) := mul_le_mul f1 f2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h0 := abs_le.mp (key 0)
  have h1 := abs_le.mp (key 1)
  unfold Prove2MeUnitPlane.sq
  rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma pt_lower (n : ℕ) (y : Config n) (hy : Function.Injective y) (hc : (contacts y).card = optimum n) (R : ℝ) (hR : 1 ≤ R) :
    ∃ v : ℝ, 0 < v ∧ ∃ s1 : ℝ, 0 < s1 ∧ s1 ≤ 1 ∧ ∀ s, 0 < s → s ≤ s1 → ∀ g : Config n, (∀ i j, |g i j| ≤ R) →
      (∀ i j, Prove2MeUnitPlane.sq (g i) (g j) = Prove2MeUnitPlane.sq (y i) (y j)) → ∀ x ∈ Metric.ball g s,
      v * ((s^2)⁻¹)^(optimum n) ≤ (∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi)) *
        ∏ e ∈ pairs n, kernel (s^2) (sq (x e.1) (x e.2)) := by
  classical
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ e ∈ pairs n, ρ ≤ Prove2MeUnitPlane.sq (y e.1) (y e.2) := by
    have hpos : ∀ e ∈ pairs n, 0 < Prove2MeUnitPlane.sq (y e.1) (y e.2) := fun e he =>
      lt_of_le_of_ne (sq_nonneg' _ _) ((inj_iff y).mp hy e he).symm
    by_cases hne : (pairs n).Nonempty
    · obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image (pairs n) (fun e => Prove2MeUnitPlane.sq (y e.1) (y e.2)) hne
      exact ⟨min 1 (Prove2MeUnitPlane.sq (y e0.1) (y e0.2)), lt_min one_pos (hpos e0 he0), min_le_left _ _, fun e he => (min_le_right _ _).trans (hmin e he)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, le_rfl, by simp [hne]⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hρ
  let L := 16*(R+1)
  have hL : 0 < L := by simp only [L]; linarith
  let B := 8*(R+1)^2
  have hB : 0 < B := by positivity
  let κ := Real.exp (-(2/ρ)) / (1 + L^2 + (B+1)^2)
  have hκ : 0 < κ := by positivity
  let ω := Real.exp (-(R+1)^2) / (2*Real.pi)
  have hω : 0 < ω := by positivity
  refine ⟨ω^n * κ^(pairs n).card, by positivity, min 1 (ρ/(2*L)), lt_min one_pos (by positivity), min_le_left _ _, fun s hs hs1 g hg hgy x hx => ?_⟩
  have hs1' : s ≤ 1 := hs1.trans (min_le_left _ _)
  have hs2 : L * s ≤ ρ/2 := by
    have := hs1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hxb : ∀ i j, |x i j| ≤ R+1 := by
    intro i j
    have a := abs_lt.mp (ball_coord hs hx i j)
    have b := abs_le.mp (hg i j)
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hw : ω^n ≤ ∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi) := by
    have : ω^n = ∏ i : Fin n, ω := by simp
    rw [this]
    refine Finset.prod_le_prod (fun _ _ => hω.le) fun i _ => ?_
    simp only [ω]
    gcongr
    have a := sq_le_sq' (abs_le.mp (hxb i 0)).1 (abs_le.mp (hxb i 0)).2
    have b := sq_le_sq' (abs_le.mp (hxb i 1)).1 (abs_le.mp (hxb i 1)).2
    simp only [Prove2MeUnitPlane.sq, Pi.zero_apply, sub_zero]
    linarith
  have ht : 0 < s^2 := by positivity
  have ht1 : s^2 ≤ 1 := pow_le_one₀ hs.le hs1'
  have hk : ∀ e ∈ pairs n, κ * (if e ∈ contacts y then (s^2)⁻¹ else 1) ≤ kernel (s^2) (sq (x e.1) (x e.2)) := by
    intro e he
    have cl := abs_le.mp (sq_close hs hs1' hx hg e.1 e.2)
    rw [hgy] at cl
    have hr1 := hρ e he
    set r := Prove2MeUnitPlane.sq (x e.1) (x e.2) with hr
    change -(L*s) ≤ _ ∧ _ ≤ L*s at cl
    have hrρ : ρ/2 ≤ r := by linarith [cl.1]
    have hr0 : 0 < r := by linarith
    have hrB : r ≤ B := by
      have a := abs_le.mp (hxb e.1 0); have b := abs_le.mp (hxb e.2 0)
      have a' := abs_le.mp (hxb e.1 1); have b' := abs_le.mp (hxb e.2 1)
      have q1 : (x e.1 0 - x e.2 0)^2 ≤ (2*(R+1))^2 := sq_le_sq' (by linarith [a.1, b.2]) (by linarith [a.2, b.1])
      have q2 : (x e.1 1 - x e.2 1)^2 ≤ (2*(R+1))^2 := sq_le_sq' (by linarith [a'.1, b'.2]) (by linarith [a'.2, b'.1])
      rw [hr]; simp only [Prove2MeUnitPlane.sq, B]; linarith
    have hex : Real.exp (-(2/ρ)) ≤ Real.exp (-1/r) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hr0 hρ0]
      linarith
    unfold kernel
    rw [if_neg hr0.ne']
    have hD : 0 < 1 + L^2 + (B+1)^2 := by positivity
    have hden : 0 < s^2 + (r-1)^2 := by positivity
    have hq : (if e ∈ contacts y then (s^2)⁻¹ else 1) * (s^2 + (r-1)^2) ≤ 1 + L^2 + (B+1)^2 := by
      split_ifs with hec
      · rw [((mem_contacts y e).mp hec).2] at cl
        have : (r-1)^2 ≤ (L*s)^2 := sq_le_sq' cl.1 cl.2
        rw [inv_mul_le_iff₀ ht]
        have h3 : 0 ≤ (B+1)^2 := by positivity
        nlinarith
      · have : (r-1)^2 ≤ (B+1)^2 := sq_le_sq' (by linarith) (by linarith)
        nlinarith [sq_nonneg L]
    rw [le_div_iff₀ hden]
    calc _ = Real.exp (-(2/ρ)) * (((if e ∈ contacts y then (s^2)⁻¹ else 1) * (s^2 + (r-1)^2)) / (1 + L^2 + (B+1)^2)) := by
          simp only [κ]; ring
      _ ≤ Real.exp (-(2/ρ)) * 1 := by
          gcongr
          exact (div_le_one hD).mpr hq
      _ ≤ _ := by rw [mul_one]; exact hex
  have hkp : κ^(pairs n).card * ((s^2)⁻¹)^(optimum n) ≤ ∏ e ∈ pairs n, kernel (s^2) (sq (x e.1) (x e.2)) := by
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod (fun e _ => ?_) hk)
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← hc]
      congr 3
      ext e
      rw [Finset.mem_filter, mem_contacts]
      simp [pairs]
    · split_ifs <;> positivity
  calc _ = ω^n * (κ^(pairs n).card * ((s^2)⁻¹)^(optimum n)) := by ring
    _ ≤ _ := mul_le_mul hw hkp (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

open MeasureTheory in
lemma lower (n : ℕ) (hn : 2 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 →
    c * ((s^2)⁻¹)^(optimum n) * s^(2*n) * (s⁻¹)^3 ≤ gaussian n (s^2) := by
  classical
  obtain ⟨y, hy, hc⟩ := opt_att n
  have h1 : (contacts y).Nonempty := by
    rw [← Finset.card_pos, hc]; exact opt_two n hn
  obtain ⟨e0, he0⟩ := h1
  have hpq := ((mem_contacts y e0).mp he0).2
  obtain ⟨R, hR, hRb⟩ := rc_bd y e0.1
  obtain ⟨v, hv, s1, hs1, hs11, hpt⟩ := pt_lower n y hy hc R hR
  let μ0 := (volume (Metric.ball (0 : Config n) 1)).toReal
  have hμ0 : 0 < μ0 := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨v * μ0 * (1/12)^3, by positivity, min s1 (1/12), lt_min hs1 (by norm_num), fun s hs hss => ?_⟩
  have hsa : s ≤ s1 := hss.trans (min_le_left _ _)
  have hsb : s ≤ 1/12 := hss.trans (min_le_right _ _)
  let M := ⌊1/(6*s)⌋₊
  have hM1 : (M:ℝ) ≤ 1/(6*s) := Nat.floor_le (by positivity)
  have hM2 : 1/(6*s) < M + 1 := Nat.lt_floor_add_one _
  have hM3 : 1/12 * s⁻¹ ≤ M := by
    have e : 1/(6*s) = 1/6 * s⁻¹ := by field_simp
    have : 12 ≤ s⁻¹ := by rw [le_inv_comm₀ (by norm_num) hs]; linarith
    linarith
  have hM4 : ∀ k : ℕ, k < M → 0 ≤ 3*s*k ∧ 3*s*k ≤ 1 := by
    intro k hk
    have hk' : (k:ℝ) ≤ M := by exact_mod_cast hk.le
    have h2 := hk'.trans hM1
    rw [le_div_iff₀ (by positivity)] at h2
    exact ⟨by positivity, by linarith⟩
  let I : Finset (ℕ × ℕ × ℕ) := Finset.range M ×ˢ Finset.range M ×ˢ Finset.range M
  let g : ℕ × ℕ × ℕ → Config n := fun k => rcfg y e0.1 (3*s*k.1) (3*s*k.2.1) (3*s*k.2.2)
  let U : Set (Config n) := ⋃ k ∈ I, Metric.ball (g k) s
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball
  have hball : ∀ k, volume.real (Metric.ball (g k) s) = s^(2*n) * μ0 := by
    intro k
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 2
    simp [Module.finrank_pi_fintype]; ring
  have hUv : volume.real U = (M:ℝ)^3 * (s^(2*n) * μ0) := by
    rw [measureReal_biUnion_finset]
    · simp only [hball, Finset.sum_const, I, Finset.card_product, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    · intro k _ k' _ hkk
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      exact hkk (rc_sep y e0.1 e0.2 hpq hs k k' x hx hx')
    · exact fun _ _ => measurableSet_ball
  have hUfin : volume U ≠ ⊤ := by
    refine ((measure_biUnion_finset_le _ _).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top
  let w := v * ((s^2)⁻¹)^(optimum n)
  have hw : 0 < w := by positivity
  have hint : ∫ x, U.indicator (fun _ => w) x = volume.real U * w := by
    rw [integral_indicator_const _ hUm, smul_eq_mul]
  have hle : ∫ x, U.indicator (fun _ => w) x ≤ gaussian n (s^2) := by
    unfold gaussian
    refine integral_mono ((integrable_indicator_iff hUm).mpr (integrableOn_const hUfin)) (intgd_int n (by positivity) (pow_le_one₀ hs.le (hsa.trans hs11))) fun x => ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      simp only [U, Set.mem_iUnion] at hx
      obtain ⟨k, hk, hx⟩ := hx
      simp only [I, Finset.mem_product, Finset.mem_range] at hk
      have q1 := hM4 _ hk.1
      have q2 := hM4 _ hk.2.1
      have q3 := hM4 _ hk.2.2
      exact hpt s hs hsa (g k) (hRb _ _ _ q1.1 q1.2 q2.1 q2.2 q3.1 q3.2) (rc_sq y e0.1 _ _ _ q3.1 q3.2) x hx
    · rw [Set.indicator_of_notMem hx]
      exact intgd_nonneg (by positivity) x
  rw [hint, hUv] at hle
  refine le_trans ?_ hle
  calc _ = (1/12 * s⁻¹)^3 * (s^(2*n) * μ0) * w := by simp only [w]; ring
    _ ≤ _ := by gcongr

lemma quot (n : ℕ) (hn : 2 ≤ n) : ∃ a b : ℝ, ∀ᶠ j : ℕ in atTop,
    (optimum n : ℝ) - n + 3/2 + a / j ≤ Real.log (gaussian n ((1 / 2 : ℝ)^j)) / (Real.log 2 * j) ∧
    Real.log (gaussian n ((1 / 2 : ℝ)^j)) / (Real.log 2 * j) ≤ optimum n + b / j := by
  obtain ⟨C, hC, hu⟩ := upper n
  obtain ⟨c, hc, s0, hs0, hl⟩ := lower n hn
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log c / Real.log 2, Real.log C / Real.log 2, ?_⟩
  have ht0 : Tendsto (fun j : ℕ => (1/2:ℝ)^j) atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht0.eventually (gt_mem_nhds (show (0:ℝ) < s0^2 by positivity)), eventually_ge_atTop 1] with j hj hj1
  have hjr : (0:ℝ) < j := by exact_mod_cast hj1
  set t : ℝ := (1/2:ℝ)^j with ht
  have htp : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlt : Real.log t = - (j * Real.log 2) := by
    rw [ht, Real.log_pow, one_div, Real.log_inv]; ring
  let s := Real.sqrt t
  have hsp : 0 < s := Real.sqrt_pos.mpr htp
  have hss : s^2 = t := Real.sq_sqrt htp.le
  have hsle : s ≤ s0 := by
    refine (Real.sqrt_le_sqrt hj.le).trans ?_
    rw [Real.sqrt_sq hs0.le]
  have hls : Real.log s = - (j * Real.log 2)/2 := by
    rw [← hlt, ← hss, Real.log_pow]; push_cast; ring
  have h1 := hl s hsp hsle
  have hpos : 0 < c * ((s^2)⁻¹)^(optimum n) * s^(2*n) * (s⁻¹)^3 := by positivity
  have h2 := Real.log_le_log hpos h1
  rw [hss] at h2 h1 hpos
  have h3 := Real.log_le_log (hpos.trans_le h1) (hu t htp ht1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, hlt] at h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv, hlt, hls] at h2
  push_cast at h2
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h2
    field_simp
    ring
  · rw [div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    field_simp
    ring

lemma part1 (n : ℕ) (hn : 2 ≤ n) : (optimum n : ℝ) - n + 3/2 ≤ dyadic n ∧ dyadic n ≤ (optimum n : ℝ) := by
  obtain ⟨a, b, h⟩ := quot n hn
  have ha : Tendsto (fun j : ℕ => (optimum n : ℝ) - n + 3/2 + a / j) atTop (nhds ((optimum n : ℝ) - n + 3/2)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat a).const_add ((optimum n : ℝ) - n + 3/2)
  have hb : Tendsto (fun j : ℕ => (optimum n : ℝ) + b / j) atTop (nhds (optimum n : ℝ)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat b).const_add (optimum n : ℝ)
  have bu : IsBoundedUnder (· ≤ ·) atTop (fun j : ℕ => Real.log (gaussian n ((1 / 2 : ℝ)^j)) / (Real.log 2 * j)) :=
    hb.isBoundedUnder_le.mono_le (h.mono fun j hj => hj.2)
  have bl : IsBoundedUnder (· ≥ ·) atTop (fun j : ℕ => Real.log (gaussian n ((1 / 2 : ℝ)^j)) / (Real.log 2 * j)) :=
    ha.isBoundedUnder_ge.mono_ge (h.mono fun j hj => hj.1)
  constructor
  · rw [← ha.limsup_eq]
    exact limsup_le_limsup (h.mono fun j hj => hj.1) ha.isBoundedUnder_ge.isCoboundedUnder_le bu
  · rw [← hb.limsup_eq]
    exact limsup_le_limsup (h.mono fun j hj => hj.2) bl.isCoboundedUnder_le hb.isBoundedUnder_le

lemma part2 : Tendsto (fun n : ℕ => (optimum n : ℝ) / dyadic n) atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ => (n:ℝ) / optimum n) atTop (nhds 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => lt_of_lt_of_le ha (by positivity)
    · intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (4/ε)
      have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
      filter_upwards [eventually_ge_atTop (2^k), eventually_ge_atTop 2] with n hn hn2
      have h1 : (k:ℝ) * n ≤ 4 * optimum n := by exact_mod_cast opt_super k n hn
      have h2 : (0:ℝ) < optimum n := by exact_mod_cast opt_two n hn2
      rw [div_lt_iff₀ h2]
      rw [div_lt_iff₀ hε] at hk
      have hn0 : (0:ℝ) < n := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith
  have h1 : Tendsto (fun n : ℕ => dyadic n / optimum n) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1 - (n:ℝ) / optimum n) (h := fun _ => (1:ℝ)) (by simpa using h0.const_sub 1) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h2 : (0:ℝ) < optimum n := by exact_mod_cast opt_two n hn
      rw [le_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
      linarith [(part1 n hn).1]
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h2 : (0:ℝ) < optimum n := by exact_mod_cast opt_two n hn
      rw [div_le_one h2]
      exact (part1 n hn).2
  have := h1.inv₀ one_ne_zero
  simpa using this

end Prove2MeUnitPlane.Proof_dyadic_estimate

open Prove2MeUnitPlane.Proof_dyadic_estimate

theorem Prove2MeUnitPlane.dyadic_estimate :
    (∀ n : ℕ, 2 ≤ n →
      (optimum n : ℝ) - n + 3/2 ≤ dyadic n ∧ dyadic n ≤ (optimum n : ℝ)) ∧
    Tendsto (fun n : ℕ => (optimum n : ℝ) / dyadic n) atTop (nhds 1) := ⟨part1, part2⟩
