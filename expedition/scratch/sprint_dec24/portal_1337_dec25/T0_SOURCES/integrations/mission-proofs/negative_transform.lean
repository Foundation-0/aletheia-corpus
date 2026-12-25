-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeMalek.Proof_negative_transform.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeMalek

open Prove2MeMalek

open scoped BigOperators

namespace Prove2MeMalek.Proof_negative_transform

open Polynomial in
lemma msprod_coeff (s : Multiset ℝ) :
    ((s.map (fun μ => (1 + C μ * X : ℝ[X]))).prod).coeff 0 = 1 ∧
    ((s.map (fun μ => (1 + C μ * X : ℝ[X]))).prod).coeff 1 = s.sum := by
  induction s using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, ih.1]; simp
    · rw [add_mul, one_mul, Polynomial.coeff_add, ih.2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih.1]; ring

lemma msprod_le (s : Multiset ℝ) (hs : ∀ μ ∈ s, 0 ≤ μ) (t c : ℝ) (ht : 0 ≤ t) (hc : 0 < c) :
    (s.map (fun μ => 1 + μ * t)).prod ≤
      c ^ (Multiset.card s) * Real.exp ((Multiset.card s + s.sum * t) / c - Multiset.card s) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun μ h => hs μ (Multiset.mem_cons_of_mem h))
    have ha := hs a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 : 1 + a * t ≤ c * Real.exp ((1 + a * t) / c - 1) := by
      have := Real.add_one_le_exp ((1 + a * t) / c - 1)
      calc 1 + a * t = c * ((1 + a * t) / c - 1 + 1) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h0 : 0 ≤ (s.map (fun μ => 1 + μ * t)).prod := by
      apply Multiset.prod_nonneg
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
      have := hs μ (Multiset.mem_cons_of_mem hμ)
      positivity
    calc _ ≤ (c * Real.exp ((1 + a * t) / c - 1)) * (c ^ (Multiset.card s) * Real.exp ((Multiset.card s + s.sum * t) / c - Multiset.card s)) := by
          apply mul_le_mul h1 ih' h0; positivity
      _ = c ^ (Multiset.card s + 1) * (Real.exp ((1 + a * t) / c - 1) * Real.exp ((Multiset.card s + s.sum * t) / c - Multiset.card s)) := by ring
      _ = _ := by
          rw [← Real.exp_add]; push_cast; congr 2; field_simp; ring

open Polynomial in
lemma real_factor (p : ℝ[X]) (h0 : p.coeff 0 ≠ 0)
    (hr : ∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re ≤ 0) :
    ∃ s : Multiset ℝ, (∀ μ ∈ s, 0 ≤ μ) ∧ Multiset.card s = p.natDegree ∧
      p = C (p.coeff 0) * (s.map (fun μ => (1 + C μ * X : ℝ[X]))).prod := by
  set q := p.map (algebraMap ℝ ℂ) with hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at h0
  have hq0 : q ≠ 0 := by
    rw [hq]; exact (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp0
  have hsp : q.Splits := IsAlgClosed.splits q
  have hfac := hsp.eq_prod_roots
  have hroot : ∀ r ∈ q.roots, r.im = 0 ∧ r.re < 0 := by
    intro r hr'
    have h1 := (Polynomial.mem_roots hq0).1 hr'
    have h2 : aeval r p = 0 := by
      rw [Polynomial.IsRoot, hq, Polynomial.eval_map_algebraMap] at h1; exact h1
    obtain ⟨h3, h4⟩ := hr r h2
    refine ⟨h3, lt_of_le_of_ne h4 ?_⟩
    intro h5
    have : r = 0 := Complex.ext h5 h3
    subst this
    apply h0
    have h6 : aeval ((0:ℝ):ℂ) p = 0 := by simpa using h2
    have : ((p.eval 0 : ℝ) : ℂ) = 0 := by
      rw [← h6]
      exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (0:ℝ) p).symm
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact_mod_cast this
  refine ⟨q.roots.map (fun r => -1 / r.re), ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 hμ
    exact (div_pos_of_neg_of_neg (by norm_num) (hroot r hr').2).le
  · rw [Multiset.card_map, ← hsp.natDegree_eq_card_roots, hq, Polynomial.natDegree_map]
  · have key : p = C p.leadingCoeff * (q.roots.map (fun r => (X - C r.re : ℝ[X]))).prod := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      rw [Polynomial.map_mul, Polynomial.map_multiset_prod, Multiset.map_map]
      rw [← hq]
      conv_lhs => rw [hfac]
      congr 1
      · rw [hq, Polynomial.leadingCoeff_map]; simp
      · congr 1
        apply Multiset.map_congr rfl
        intro r hr'
        have : ((r.re : ℝ) : ℂ) = r := Complex.ext (by simp) (by simp [(hroot r hr').1])
        simp [this]
    have key2 : ∀ s : Multiset ℂ, (∀ r ∈ s, r.re < 0) →
        ∃ c : ℝ, (s.map (fun r => (X - C r.re : ℝ[X]))).prod
          = C c * ((s.map (fun r => -1 / r.re)).map (fun μ => (1 + C μ * X : ℝ[X]))).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; exact ⟨1, by simp⟩
      | cons a s ih =>
        intro h
        obtain ⟨c, hc⟩ := ih (fun r hr' => h r (Multiset.mem_cons_of_mem hr'))
        have ha := h a (Multiset.mem_cons_self a s)
        refine ⟨-a.re * c, ?_⟩
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [hc]
        have : (X - C a.re : ℝ[X]) = C (-a.re) * (1 + C (-1 / a.re) * X) := by
          rw [mul_add, ← mul_assoc, ← C_mul]
          have : -a.re * (-1 / a.re) = 1 := by
            have := ha.ne
            field_simp
          rw [this]; simp; ring
        rw [this, C_mul]; ring
    obtain ⟨c, hc⟩ := key2 q.roots (fun r h => (hroot r h).2)
    rw [hc, ← mul_assoc, ← C_mul] at key
    have h7 : p.coeff 0 = p.leadingCoeff * c := by
      conv_lhs => rw [key]
      rw [Polynomial.coeff_C_mul, (msprod_coeff _).1, mul_one]
    rw [h7]; exact key

open Polynomial in
lemma gurvits_uni (n : ℕ) (hn : 1 ≤ n) (p : ℝ[X]) (hd : p.natDegree ≤ n)
    (hr : ∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re ≤ 0) (hc : ∀ i, 0 ≤ p.coeff i)
    (K : ℝ) (hK : 0 ≤ K) (h : ∀ t : ℝ, 0 < t → K * t ≤ p.eval t) :
    K * (((n:ℝ) - 1) / n) ^ (n - 1) ≤ p.coeff 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG0 : 0 ≤ ((n:ℝ) - 1) / n := div_nonneg (by linarith) (by linarith)
  have hG1 : (((n:ℝ) - 1) / n) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ hG0 ((div_le_one (by linarith)).2 (by linarith))
  by_cases h0 : p.coeff 0 = 0
  · have h1 : K ≤ p.coeff 1 := by
      have hdiv : p = X * p.divX := by
        conv_lhs => rw [← Polynomial.X_mul_divX_add p, h0]
        simp
      have h2 : ∀ t : ℝ, 0 < t → K ≤ p.divX.eval t := by
        intro t ht
        have := h t ht
        rw [hdiv, Polynomial.eval_mul, Polynomial.eval_X, mul_comm] at this
        exact le_of_mul_le_mul_left this ht
      have h3 : Filter.Tendsto (fun t => p.divX.eval t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.divX.eval 0)) :=
        (p.divX.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      have h4 := ge_of_tendsto h3 (Filter.eventually_of_mem self_mem_nhdsWithin h2)
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX] at h4
      simpa using h4
    calc _ ≤ K * 1 := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨s, hs, hcard, hp⟩ := real_factor p h0 hr
    have hp0 : 0 < p.coeff 0 := lt_of_le_of_ne (hc 0) (Ne.symm h0)
    have hc1 : p.coeff 1 = p.coeff 0 * s.sum := by
      conv_lhs => rw [hp]
      rw [Polynomial.coeff_C_mul, (msprod_coeff _).2]
    have hev : ∀ t, p.eval t = p.coeff 0 * (s.map (fun μ => 1 + μ * t)).prod := by
      intro t
      conv_lhs => rw [hp]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      simp
    have hS : 0 ≤ s.sum := Multiset.sum_nonneg hs
    have hbd : ∀ t : ℝ, 0 ≤ t → p.eval t ≤ p.coeff 0 * (1 + s.sum * t / n) ^ n := by
      intro t ht
      rw [hev]
      apply mul_le_mul_of_nonneg_left _ hp0.le
      have hcpos : 0 < 1 + s.sum * t / n := by positivity
      have := msprod_le (s + Multiset.replicate (n - Multiset.card s) 0) (by
        intro μ hμ
        rcases Multiset.mem_add.1 hμ with h | h
        · exact hs μ h
        · rw [Multiset.eq_of_mem_replicate h]) t _ ht hcpos
      have hcn : Multiset.card s + (n - Multiset.card s) = n := by omega
      simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
        zero_mul, add_zero, one_pow, mul_one, Multiset.card_add, Multiset.card_replicate, hcn,
        Multiset.sum_add, Multiset.sum_replicate, smul_zero] at this
      have he : ((n:ℝ) + s.sum * t) / (1 + s.sum * t / n) - n = 0 := by
        have : (n:ℝ) + s.sum * t = n * (1 + s.sum * t / n) := by field_simp
        rw [this]; field_simp; ring
      rw [he, Real.exp_zero, mul_one] at this
      exact this
    rcases hS.eq_or_lt with hS0 | hSpos
    · -- sum zero : p bounded by constant
      have hKz : K ≤ 0 := by
        by_contra hK'
        push Not at hK'
        have h1 := h (p.coeff 0 / K + 1) (by positivity)
        have h2 := hbd (p.coeff 0 / K + 1) (by positivity)
        rw [← hS0] at h2
        simp at h2
        have : K * (p.coeff 0 / K + 1) = p.coeff 0 + K := by field_simp
        linarith
      have : K = 0 := le_antisymm hKz hK
      rw [this, zero_mul]; exact hc 1
    · rcases Nat.eq_or_lt_of_le hn with h1 | h1
      · subst h1
        simp only [le_refl, Nat.sub_self, pow_zero, mul_one]
        by_contra hcon
        push Not at hcon
        rw [hc1] at hcon
        have hdpos : 0 < K - p.coeff 0 * s.sum := by linarith
        have h2 := h (p.coeff 0 / (K - p.coeff 0 * s.sum) + 1) (by positivity)
        have h3 := hbd (p.coeff 0 / (K - p.coeff 0 * s.sum) + 1) (by positivity)
        simp at h3
        have : (K - p.coeff 0 * s.sum) * (p.coeff 0 / (K - p.coeff 0 * s.sum) + 1) = p.coeff 0 + (K - p.coeff 0 * s.sum) := by field_simp
        nlinarith
      · have hn2 : (1:ℝ) < n := by exact_mod_cast h1
        have hnm : 0 < (n:ℝ) - 1 := by linarith
        set t := (n:ℝ) / (s.sum * (n - 1)) with ht
        have htp : 0 < t := by positivity
        have h2 := (h t htp).trans (hbd t htp.le)
        have e1 : 1 + s.sum * t / n = (((n:ℝ) - 1) / n)⁻¹ := by
          rw [ht]; field_simp; ring
        rw [e1, inv_pow] at h2
        have hGp : 0 < ((n:ℝ) - 1) / n := by positivity
        have e2 : (((n:ℝ) - 1) / n) ^ n = (((n:ℝ) - 1) / n) ^ (n-1) * (((n:ℝ) - 1) / n) := by
          rw [← pow_succ]; congr 1; omega
        have h3 : K * t * (((n:ℝ) - 1) / n) ^ n ≤ p.coeff 0 := by
          rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h2
        rw [hc1]
        have e3 : t * (((n:ℝ) - 1) / n) * s.sum = 1 := by rw [ht]; field_simp
        calc K * (((n:ℝ) - 1) / n) ^ (n - 1) = (K * t * (((n:ℝ) - 1) / n) ^ n) * s.sum := by
              rw [e2]; linear_combination (-(K * (((n:ℝ) - 1) / n) ^ (n-1))) * e3
          _ ≤ _ := by gcongr

def HS {m : ℕ} (P : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z P ≠ 0

noncomputable def slice {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) : MvPolynomial (Fin m) ℝ :=
  (MvPolynomial.finSuccEquiv ℝ m P).coeff 1

lemma aeval_hom {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (r : ℕ) (hP : P.IsHomogeneous r) (c : ℂ) (z : Fin m → ℂ) :
    MvPolynomial.aeval (fun i => c * z i) P = c ^ r * MvPolynomial.aeval z P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h := hP (MvPolynomial.mem_support_iff.1 hd)
  have h2 : ∑ i, d i = r := by
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

lemma aeval_cons {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (t : ℂ) (z : Fin m → ℂ) :
    MvPolynomial.aeval (Fin.cons t z : Fin (m+1) → ℂ) P =
     Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ m P).map (MvPolynomial.aeval z).toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

lemma fse_pderiv {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ)  :
    MvPolynomial.finSuccEquiv ℝ m (MvPolynomial.pderiv 0 P) = Polynomial.derivative (MvPolynomial.finSuccEquiv ℝ m P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, map_mul, Polynomial.derivative_mul, map_add, smul_eq_mul, hp]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]; ring
    · simp [MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.pderiv_X]; ring

lemma aeval_ofReal' {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.aeval (fun i => (x i : ℂ)) P = ((MvPolynomial.eval x P : ℝ) : ℂ) := by
  have := MvPolynomial.aeval_algebraMap_apply (B := ℂ) x P
  simpa [Function.comp_def, MvPolynomial.aeval_eq_eval] using this

lemma eval_pos' {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (hc : ∀ d, 0 ≤ P.coeff d) (hP : P ≠ 0)
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) : 0 < MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq']
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hP
  apply Finset.sum_pos
  · intro e he
    have h1 : 0 < P.coeff e := lt_of_le_of_ne (hc e) (Ne.symm (MvPolynomial.mem_support_iff.1 he))
    exact mul_pos h1 (Finset.prod_pos fun i _ => pow_pos (hx i) _)
  · exact ⟨d, MvPolynomial.mem_support_iff.2 hd⟩

lemma eval_nonneg' {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (hc : ∀ d, 0 ≤ P.coeff d)
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) : 0 ≤ MvPolynomial.eval x P := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (eval_pos' P hc hP x hx).le

lemma imag_roots (p : Polynomial ℂ) (h : ∀ s, p.eval s = 0 → s.re = 0) :
    ‖p.eval 0‖ ≤ ‖p.eval 1‖ := by
  by_cases hp : p = 0
  · simp [hp]
  have hfac := (IsAlgClosed.splits p).eq_prod_roots
  have hr : ∀ s ∈ p.roots, s.re = 0 := fun s hs => h s ((Polynomial.mem_roots hp).1 hs)
  have key : ∀ S : Multiset ℂ, (∀ s ∈ S, s.re = 0) →
      ‖((S.map (fun x => Polynomial.X - Polynomial.C x)).prod).eval 0‖ ≤
      ‖((S.map (fun x => Polynomial.X - Polynomial.C x)).prod).eval 1‖ := by
    intro S
    induction S using Multiset.induction with
    | empty => intro _; simp
    | cons a s ih =>
      intro h'
      have ih' := ih (fun r hr' => h' r (Multiset.mem_cons_of_mem hr'))
      have ha := h' a (Multiset.mem_cons_self a s)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul]
      apply mul_le_mul _ ih' (norm_nonneg _) (norm_nonneg _)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [ha]
  rw [hfac]
  simp only [Polynomial.eval_mul, norm_mul, Polynomial.eval_C]
  exact mul_le_mul_of_nonneg_left (key _ hr) (norm_nonneg _)

lemma eval_aeval_poly {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (f : Fin m → Polynomial ℂ) (s : ℂ) :
    (MvPolynomial.aeval f P).eval s = MvPolynomial.aeval (fun i => (f i).eval s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X]

lemma hs_modulus {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (r : ℕ) (hP : P.IsHomogeneous r) (hs : HS P)
    (z : Fin m → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ‖MvPolynomial.aeval (fun i => (((z i).re : ℝ) : ℂ)) P‖ ≤ ‖MvPolynomial.aeval z P‖ := by
  set p : Polynomial ℂ := MvPolynomial.aeval
    (fun i => Polynomial.C (((z i).re : ℝ) : ℂ) + Polynomial.C (Complex.I * (z i).im) * Polynomial.X) P with hp
  have hev : ∀ s, p.eval s = MvPolynomial.aeval (fun i => (((z i).re : ℝ) : ℂ) + Complex.I * (z i).im * s) P := by
    intro s
    rw [hp, eval_aeval_poly]
    congr 2
    funext i
    simp
  have h0 : p.eval 0 = MvPolynomial.aeval (fun i => (((z i).re : ℝ) : ℂ)) P := by
    rw [hev]; simp
  have h1 : p.eval 1 = MvPolynomial.aeval z P := by
    rw [hev]; congr 2; funext i
    apply Complex.ext <;> simp
  rw [← h0, ← h1]
  apply imag_roots
  intro s hs0
  by_contra hre
  have hs00 : s ≠ 0 := by rintro rfl; simp at hre
  have key : ∀ ε : ℝ, 0 < ((ε : ℂ) * s⁻¹).re → False := by
    intro ε hε
    apply hs (fun i => ((ε : ℂ) * s⁻¹) * ((((z i).re : ℝ) : ℂ) + Complex.I * (z i).im * s))
    · intro i
      have : ((ε : ℂ) * s⁻¹) * ((((z i).re : ℝ) : ℂ) + Complex.I * (z i).im * s)
        = ((ε : ℂ) * s⁻¹) * (((z i).re : ℝ) : ℂ) + ((ε * (z i).im : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp
      rw [this, Complex.add_re, Complex.re_mul_ofReal]
      have h3 : (((ε * (z i).im : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [h3, add_zero]
      exact mul_pos hε (hz i)
    · rw [aeval_hom P r hP, ← hev, hs0, mul_zero]
  have hn : 0 < Complex.normSq s := Complex.normSq_pos.2 hs00
  apply key s.re
  rw [Complex.re_ofReal_mul, Complex.inv_re, ← mul_div_assoc]
  exact div_pos (mul_self_pos.2 hre) hn

lemma slice_coeff_nonneg {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (hc : ∀ d, 0 ≤ P.coeff d) (i : ℕ) :
    ∀ d, 0 ≤ ((MvPolynomial.finSuccEquiv ℝ m P).coeff i).coeff d := by
  intro d
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  exact hc _

lemma aeval_cons_real {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (t : ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval (Fin.cons t x : Fin (m+1) → ℝ) P =
     Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ m P).map (MvPolynomial.eval x)) :=
  MvPolynomial.eval_eq_eval_mv_eval' x t P

lemma slice_lin {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (hc : ∀ d, 0 ≤ P.coeff d)
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) (t : ℝ) (ht : 0 < t) :
    t * MvPolynomial.eval x (slice P) ≤ MvPolynomial.eval (Fin.cons t x : Fin (m+1) → ℝ) P := by
  rw [aeval_cons_real]
  set G := (MvPolynomial.finSuccEquiv ℝ m P).map (MvPolynomial.eval x) with hG
  have hG1 : ∀ i, 0 ≤ G.coeff i := by
    intro i; rw [hG, Polynomial.coeff_map]
    exact eval_nonneg' _ (slice_coeff_nonneg P hc i) x hx
  have h1 : MvPolynomial.eval x (slice P) = G.coeff 1 := by rw [hG, Polynomial.coeff_map]; rfl
  rw [h1, Polynomial.eval_eq_sum_range' (n := G.natDegree + 2) (by omega)]
  have := Finset.single_le_sum (f := fun i => G.coeff i * t ^ i) (s := Finset.range (G.natDegree + 2))
    (fun i _ => mul_nonneg (hG1 i) (pow_nonneg ht.le i)) (Finset.mem_range.2 (by omega : 1 < G.natDegree + 2))
  simp only [pow_one] at this
  linarith

lemma cons_re {m : ℕ} (t : ℂ) (z : Fin m → ℂ) :
    (fun i => (((Fin.cons t z : Fin (m+1) → ℂ) i).re : ℂ)) = (fun i => (((Fin.cons t.re (fun i => (z i).re) : Fin (m+1) → ℝ) i : ℝ) : ℂ)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma hs_pderiv {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (r : ℕ) (hP : P.IsHomogeneous r) (hs : HS P)
    (hc : ∀ d, 0 ≤ P.coeff d) (hne : slice P ≠ 0) : HS (MvPolynomial.pderiv 0 P) := by
  intro w hw
  obtain ⟨t, z, rfl⟩ : ∃ t z, w = (Fin.cons t z : Fin (m+1) → ℂ) := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  have ht : 0 < t.re := by simpa using hw 0
  have hz : ∀ i, 0 < (z i).re := fun i => by simpa using hw i.succ
  rw [aeval_cons, fse_pderiv, ← Polynomial.derivative_map]
  set g := (MvPolynomial.finSuccEquiv ℝ m P).map (MvPolynomial.aeval z).toRingHom with hg
  have hgev : ∀ s, g.eval s = MvPolynomial.aeval (Fin.cons s z : Fin (m+1) → ℂ) P := fun s => (aeval_cons P s z).symm
  have hroot : ∀ s, g.eval s = 0 → s.re ≤ 0 := by
    intro s h0
    by_contra hcon
    push Not at hcon
    rw [hgev] at h0
    refine hs _ ?_ h0
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hcon
    · simpa using hz j
  have hq : 0 < MvPolynomial.eval (fun i => (z i).re) (slice P) :=
    eval_pos' _ (slice_coeff_nonneg P hc 1) hne _ hz
  have hdeg : 0 < g.degree := by
    by_contra hcon
    push Not at hcon
    have hC := Polynomial.eq_C_of_degree_le_zero hcon
    set c := g.coeff 0
    set T : ℝ := (‖c‖ + 1) / MvPolynomial.eval (fun i => (z i).re) (slice P) with hT
    have hTp : 0 < T := by positivity
    have h1 := hs_modulus P r hP hs (Fin.cons (T:ℂ) z : Fin (m+1) → ℂ) (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hTp
      · simpa using hz j)
    rw [cons_re, aeval_ofReal', ← hgev, hC, Polynomial.eval_C] at h1
    have h2 := slice_lin P hc _ hz T hTp
    simp only [Complex.ofReal_re, Complex.norm_real] at h1
    have h3 := (le_abs_self _).trans h1
    have h4 : T * MvPolynomial.eval (fun i => (z i).re) (slice P) = ‖c‖ + 1 := by
      rw [hT]; field_simp
    linarith
  intro h0
  have hg0 : g ≠ 0 := by rintro h; rw [h] at hdeg; simp at hdeg
  have hmem : t ∈ (Polynomial.derivative g).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    refine ⟨?_, by simpa using h0⟩
    intro hd
    have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hd
    have h5 := Polynomial.natDegree_pos_iff_degree_pos.2 hdeg
    omega
  have h6 := Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg hmem
  have h7 : convexHull ℝ (g.rootSet ℂ) ⊆ {s : ℂ | s.re ≤ 0} := by
    apply convexHull_min
    · intro s hs'
      rw [Polynomial.mem_rootSet] at hs'
      exact hroot s (by simpa using hs'.2)
    · exact convex_halfSpace_re_le 0
  have h8 : t.re ≤ 0 := h7 h6
  linarith

lemma hs_slice {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (r : ℕ) (hP : P.IsHomogeneous r) (hs : HS P)
    (hc : ∀ d, 0 ≤ P.coeff d) (hne : slice P ≠ 0) : HS (slice P) := by
  intro z hz h0
  have hD := hs_pderiv P r hP hs hc hne
  have hq : 0 < MvPolynomial.eval (fun i => (z i).re) (slice P) :=
    eval_pos' _ (slice_coeff_nonneg P hc 1) hne _ hz
  set g1 := (Polynomial.derivative (MvPolynomial.finSuccEquiv ℝ m P)).map (MvPolynomial.aeval z).toRingHom with hg1
  set g2 := (Polynomial.derivative (MvPolynomial.finSuccEquiv ℝ m P)).map (MvPolynomial.eval (fun i => (z i).re)) with hg2
  have h1 : ∀ t : ℝ, 0 < t → g2.eval t ≤ ‖g1.eval (t:ℂ)‖ := by
    intro t ht
    have h1 := hs_modulus _ _ hP.pderiv hD (Fin.cons (t:ℂ) z : Fin (m+1) → ℂ) (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht
      · simpa using hz j)
    rw [cons_re, aeval_ofReal', aeval_cons, aeval_cons_real, fse_pderiv] at h1
    simp only [Complex.ofReal_re, Complex.norm_real] at h1
    exact (le_abs_self _).trans h1
  have c1 : Filter.Tendsto (fun t : ℝ => g2.eval t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g2.eval 0)) :=
    (g2.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have c2 : Filter.Tendsto (fun t : ℝ => ‖g1.eval (t:ℂ)‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖g1.eval ((0:ℝ):ℂ)‖) := by
    have : Continuous (fun t : ℝ => ‖g1.eval (t:ℂ)‖) := (g1.continuous.comp Complex.continuous_ofReal).norm
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := le_of_tendsto_of_tendsto c1 c2 (Filter.eventually_of_mem self_mem_nhdsWithin h1)
  have e1 : g2.eval 0 = MvPolynomial.eval (fun i => (z i).re) (slice P) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hg2, Polynomial.coeff_map, Polynomial.coeff_derivative]
    simp [slice]
  have e2 : g1.eval ((0:ℝ):ℂ) = MvPolynomial.aeval z (slice P) := by
    rw [Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero, hg1, Polynomial.coeff_map, Polynomial.coeff_derivative]
    simp [slice]
  rw [e1, e2, h0, norm_zero] at h2
  linarith

lemma real_roots {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (r : ℕ) (hP : P.IsHomogeneous r) (hs : HS P)
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) (z : ℂ)
    (hz : Polynomial.aeval z ((MvPolynomial.finSuccEquiv ℝ m P).map (MvPolynomial.eval x)) = 0) :
    z.im = 0 ∧ z.re ≤ 0 := by
  have h1 : MvPolynomial.aeval (Fin.cons z (fun i => (x i : ℂ)) : Fin (m+1) → ℂ) P = 0 := by
    rw [aeval_cons, ← hz, ← Polynomial.eval_map_algebraMap, Polynomial.map_map]
    congr 2
    ext i <;> simp
  by_contra hcon
  have hz0 : z ≠ 0 := by rintro rfl; simp at hcon
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hlt : -‖z‖ < z.re := by
    have h2 := Complex.abs_re_le_norm z
    rcases (neg_le_of_abs_le h2).lt_or_eq with h | h
    · exact h
    · exfalso; apply hcon
      have h3 := Complex.sq_norm z
      rw [Complex.normSq_apply, show ‖z‖ = - z.re by linarith] at h3
      refine ⟨?_, by linarith⟩
      have : z.im * z.im = 0 := by nlinarith
      simpa using this
  set c : ℂ := (‖z‖ : ℂ) + (starRingEnd ℂ) z with hcdef
  apply hs (fun i => c * (Fin.cons z (fun i => (x i : ℂ)) : Fin (m+1) → ℂ) i)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h3 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h3
      simp [hcdef, Complex.add_re, Complex.mul_re]
      nlinarith
    · simp only [Fin.cons_succ, Complex.re_mul_ofReal]
      apply mul_pos _ (hx j)
      simp [hcdef]; linarith
  · rw [aeval_hom P r hP, h1, mul_zero]

theorem slice_cap {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℝ) (hP : P.IsHomogeneous (m+1)) (hs : HS P)
    (hc : ∀ d, 0 ≤ P.coeff d) (K : ℝ) (hK : 0 ≤ K) (x : Fin m → ℝ) (hx : ∀ i, 0 < x i)
    (h : ∀ t : ℝ, 0 < t → K * t ≤ MvPolynomial.eval (Fin.cons t x : Fin (m+1) → ℝ) P) :
    K * ((m:ℝ) / (m+1)) ^ m ≤ MvPolynomial.eval x (slice P) := by
  have := gurvits_uni (m+1) (by omega) ((MvPolynomial.finSuccEquiv ℝ m P).map (MvPolynomial.eval x))
    (by
      refine Polynomial.natDegree_map_le.trans ?_
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hP.totalDegree_le)
    (real_roots P _ hP hs x hx)
    (fun i => by
      rw [Polynomial.coeff_map]
      exact eval_nonneg' _ (slice_coeff_nonneg P hc i) x hx) K hK
    (fun t ht => by rw [← aeval_cons_real]; exact h t ht)
  rw [Polynomial.coeff_map] at this
  simpa [slice] using this

theorem gurvits (m : ℕ) : ∀ (P : MvPolynomial (Fin m) ℝ), P.IsHomogeneous m → HS P →
    (∀ d, 0 ≤ P.coeff d) → ∀ K : ℝ, 0 ≤ K →
    (∀ x : Fin m → ℝ, (∀ i, 0 < x i) → K * ∏ i, x i ≤ MvPolynomial.eval x P) →
    K * ((m.factorial : ℝ) / (m:ℝ)^m) ≤ P.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) := by
  induction m with
  | zero =>
    intro P hP hs hc K hK h
    have h1 := h (fun _ => 1) (fun _ => one_pos)
    rw [MvPolynomial.eq_C_of_isEmpty P] at h1 ⊢
    simp at h1 ⊢
    convert h1 using 2
    exact if_pos (Subsingleton.elim _ _)
  | succ m ih =>
    intro P hP hs hc K hK h
    have hcoef : P.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) =
        (slice P).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) := by
      rw [slice, MvPolynomial.finSuccEquiv_coeff_coeff]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hcap : ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
        K * ((m:ℝ) / (m+1)) ^ m * ∏ i, x i ≤ MvPolynomial.eval x (slice P) := by
      intro x hx
      have := slice_cap P hP hs hc (K * ∏ i, x i) (mul_nonneg hK (Finset.prod_nonneg fun i _ => (hx i).le)) x hx (by
        intro t ht
        have := h (Fin.cons t x) (by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using ht
          · simpa using hx j)
        rw [Fin.prod_univ_succ] at this
        simp only [Fin.cons_zero, Fin.cons_succ] at this
        linarith)
      linarith
    rw [hcoef]
    by_cases hne : slice P = 0
    · have h1 := hcap (fun _ => 1) (fun _ => one_pos)
      rw [hne] at h1 ⊢
      simp only [Finset.prod_const_one, mul_one, map_zero] at h1
      rcases hK.eq_or_lt with hK0 | hKp
      · rw [← hK0]; simp
      · exfalso
        have : 0 < K * ((m:ℝ) / (m+1)) ^ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simpa using hKp
          · have : (0:ℝ) < m := by exact_mod_cast hm
            positivity
        linarith
    · have := ih (slice P) (hP.finSuccEquiv_coeff_isHomogeneous 1 m (by omega)) (hs_slice P _ hP hs hc hne)
        (slice_coeff_nonneg P hc 1) _ (by positivity) hcap
      refine le_trans (le_of_eq ?_) this
      rw [Nat.factorial_succ]
      push_cast
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have : (0:ℝ) < m := by exact_mod_cast hm
        rw [div_pow]
        field_simp
        ring

lemma min_of_deriv_sign (f f' : ℝ → ℝ) (a p : ℝ) (ha : 0 < a ∧ a < 1) (hp : 0 < p ∧ p < 1)
    (hd : ∀ x, 0 < x → x < 1 → HasDerivAt f (f' x) x)
    (hs : ∀ x, 0 < x → x < 1 → 0 ≤ (x - a) * f' x) : f a ≤ f p := by
  rcases lt_trichotomy a p with h | h | h
  · obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (hd x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => hd x (by linarith [hx.1]) (by linarith [hx.2]))
    have h1 := hs c (by linarith [hc.1]) (by linarith [hc.2])
    have h2 : 0 ≤ f' c := nonneg_of_mul_nonneg_right h1 (by linarith [hc.1])
    rw [hc2] at h2
    rw [le_div_iff₀ (by linarith)] at h2
    linarith
  · rw [h]
  · obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (hd x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => hd x (by linarith [hx.1]) (by linarith [hx.2]))
    have h1 := hs c (by linarith [hc.1]) (by linarith [hc.2])
    have h2 : f' c ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [hc.2]
    rw [hc2] at h2
    have h3 : 0 < a - p := by linarith
    rw [div_le_iff₀ h3] at h2
    linarith

lemma pinsker (a p : ℝ) (ha : 0 < a ∧ a < 1) (hp : 0 < p ∧ p < 1) :
    2 * (a - p)^2 ≤ a * (Real.log a - Real.log p) + (1 - a) * (Real.log (1 - a) - Real.log (1 - p)) := by
  have := min_of_deriv_sign (fun x => -a * Real.log x - (1 - a) * Real.log (1 - x) - 2 * (x - a)^2)
    (fun x => (x - a) * (1 / (x * (1 - x)) - 4)) a p ha hp (by
      intro x h0 h1
      have h1' : 1 - x ≠ 0 := by linarith
      have e1 := (Real.hasDerivAt_log h0.ne').const_mul (-a)
      have e2 := (((hasDerivAt_id x).const_sub 1).log h1').const_mul (1 - a)
      have e3 := (((hasDerivAt_id x).sub_const a).pow 2).const_mul 2
      refine HasDerivAt.congr_deriv ((e1.sub e2).sub e3) ?_
      simp only [id]
      field_simp
      ring) (by
      intro x h0 h1
      have h2 : 0 < x * (1 - x) := mul_pos h0 (by linarith)
      have h3 : 4 ≤ 1 / (x * (1 - x)) := by
        rw [le_div_iff₀ h2]; nlinarith [sq_nonneg (2 * x - 1)]
      have : (x - a) * ((x - a) * (1 / (x * (1 - x)) - 4)) = (x - a)^2 * (1 / (x * (1 - x)) - 4) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg _) (by linarith))
  simp only [sub_self] at this
  nlinarith

lemma ent_lower (u p : ℝ) (hu : 0 < u ∧ u < 1) (hp : 0 < p ∧ p < 1) :
    (1 - u) * Real.log (1 - u) - (1 + Real.log (1 - u)) * (p - u) + (p - u)^2 / 2 ≤
      (1 - p) * Real.log (1 - p) := by
  have := min_of_deriv_sign (fun x => (1 - x) * Real.log (1 - x) - (x - u)^2 / 2 + (1 + Real.log (1 - u)) * (x - u))
    (fun x => Real.log (1 - u) - Real.log (1 - x) - (x - u)) u p hu hp (by
      intro x h0 h1
      have h1' : 1 - x ≠ 0 := by linarith
      have e0 := (hasDerivAt_id x).const_sub 1
      have e1 := e0.mul (e0.log h1')
      have e2 := (((hasDerivAt_id x).sub_const u).pow 2).div_const 2
      have e3 := ((hasDerivAt_id x).sub_const u).const_mul (1 + Real.log (1 - u))
      refine HasDerivAt.congr_deriv ((e1.sub e2).add e3) ?_
      simp only [id]
      field_simp
      ring) (by
      intro x h0 h1
      have hx : 0 < 1 - x := by linarith
      have hu' : 0 < 1 - u := by linarith [hu.2]
      rcases le_total u x with h | h
      · apply mul_nonneg (by linarith)
        have h2 := Real.log_le_sub_one_of_pos (div_pos hx hu')
        rw [Real.log_div hx.ne' hu'.ne'] at h2
        have h3 : (1 - x) / (1 - u) - 1 ≤ -(x - u) := by
          rw [div_sub_one hu'.ne', div_le_iff₀ hu']; nlinarith [hu.1]
        linarith
      · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        have h2 := Real.log_le_sub_one_of_pos (div_pos hu' hx)
        rw [Real.log_div hu'.ne' hx.ne'] at h2
        have h3 : (1 - u) / (1 - x) - 1 ≤ (x - u) := by
          rw [div_sub_one hx.ne', div_le_iff₀ hx]; nlinarith
        linarith)
  simp only [sub_self] at this
  nlinarith

lemma point_bound (u a p : ℝ) (hu : 0 < u ∧ u < 1) (ha : 0 < a ∧ a < 1) (hp : 0 < p ∧ p < 1) :
    (1 - u) * Real.log (1 - u) - (1 + Real.log (1 - u)) * (p - u) + 2/5 * (a - u)^2 ≤
     a * (Real.log a - Real.log p) + (1 - a) * (Real.log (1 - a) - Real.log (1 - p)) +
      (1 - p) * Real.log (1 - p) := by
  have h1 := pinsker a p ha hp
  have h2 := ent_lower u p hu hp
  nlinarith [sq_nonneg (4 * (a - p) - (p - u))]

/-- choice of the balancing point -/
lemma exists_balance (n : ℕ) (hn : 2 ≤ n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ t : ℝ, 0 < t ∧ ∑ i, a i * t / (b i + a i * t) = 1 := by
  set T := ∑ i, b i / a i with hT
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hTp : 0 < T := Finset.sum_pos (fun i _ => div_pos (hb i) (ha i)) Finset.univ_nonempty
  have hc : ContinuousOn (fun t : ℝ => ∑ i, a i * t / (b i + a i * t)) (Set.Icc 0 T) := by
    apply continuousOn_finset_sum
    intro i _
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := mul_nonneg (ha i).le ht.1
    linarith [hb i]
  have h1 : (1:ℝ) ≤ ∑ i, a i * T / (b i + a i * T) := by
    have : ∀ i ∈ Finset.univ, (1/2 : ℝ) ≤ a i * T / (b i + a i * T) := by
      intro i _
      have h2 : b i / a i ≤ T := Finset.single_le_sum (f := fun i => b i / a i)
        (fun j _ => (div_pos (hb j) (ha j)).le) (Finset.mem_univ i)
      rw [div_le_iff₀ (ha i)] at h2
      rw [le_div_iff₀ (by have := mul_pos (ha i) hTp; linarith [hb i])]
      linarith
    have h3 := Finset.sum_le_sum this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨t, ht, ht2⟩ := intermediate_value_Icc hTp.le hc (⟨by simp, h1⟩ : (1:ℝ) ∈ Set.Icc _ _)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ht2⟩
  rintro rfl
  simp at ht2

lemma slice_amgm (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (hs : ∑ i, p i = 1) :
    Real.exp (∑ i, (1 - p i) * Real.log (1 - p i)) ≤ (∏ i, (1 - p i)) * ∑ i, p i / (1 - p i) := by
  have h1 := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := p)
    (p := fun i => (1 - p i)⁻¹) (fun i _ => (hp i).1.le) hs
    (fun i _ => Set.mem_Ioi.2 (inv_pos.2 (by linarith [(hp i).2])))
  simp only [smul_eq_mul, Real.log_inv] at h1
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hs; simp at hs
  have h3 : 0 < ∑ i, p i * (1 - p i)⁻¹ :=
    Finset.sum_pos (fun i _ => mul_pos (hp i).1 (inv_pos.2 (by linarith [(hp i).2]))) hne
  have h4 : ∏ i, (1 - p i) = Real.exp (∑ i, Real.log (1 - p i)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (by linarith [(hp i).2])).symm
  simp only [div_eq_mul_inv]
  rw [h4, ← Real.exp_log h3, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h5 : ∑ i, (1 - p i) * Real.log (1 - p i) = ∑ i, Real.log (1 - p i) + ∑ i, p i * -Real.log (1 - p i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h5]
  linarith

/-- one row -/
lemma row_kl (m : ℕ) (a : ℝ) (r x : Fin m → ℝ) (t : ℝ) (ha : 0 < a) (ht : 0 < t) (hm : 0 < m)
    (hr : ∀ j, 0 < r j) (hx : ∀ j, 0 < x j) (hs : a + ∑ j, r j = 1) :
    a * (Real.log a - Real.log (a * t / (∑ j, r j * x j + a * t))) +
      (1 - a) * (Real.log (1 - a) - Real.log (1 - a * t / (∑ j, r j * x j + a * t))) ≤
    Real.log (∑ j, r j * x j + a * t) - (a * Real.log t + ∑ j, r j * Real.log (x j)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hR : 0 < ∑ j, r j := Finset.sum_pos (fun j _ => hr j) hne
  have hb : 0 < ∑ j, r j * x j := Finset.sum_pos (fun j _ => mul_pos (hr j) (hx j)) hne
  set b := ∑ j, r j * x j with hbdef
  have h1a : 1 - a = ∑ j, r j := by linarith
  have h1 := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := fun j => r j / (1 - a))
    (p := x) (fun j _ => div_nonneg (hr j).le (by rw [h1a]; exact hR.le))
    (by rw [← Finset.sum_div, h1a, div_self hR.ne'])
    (fun i _ => Set.mem_Ioi.2 (hx i))
  simp only [smul_eq_mul] at h1
  have h1p : 0 < 1 - a := by rw [h1a]; exact hR
  have e1 : ∑ j, r j / (1 - a) * Real.log (x j) = (∑ j, r j * Real.log (x j)) / (1 - a) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, r j / (1 - a) * x j = b / (1 - a) := by
    rw [hbdef, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, div_le_iff₀ h1p, Real.log_div hb.ne' h1p.ne'] at h1
  have hat : 0 < a * t := mul_pos ha ht
  have hy : 0 < b + a * t := by linarith
  have e3 : 1 - a * t / (b + a * t) = b / (b + a * t) := by field_simp; ring
  rw [e3, Real.log_div hat.ne' hy.ne', Real.log_div hb.ne' hy.ne', Real.log_mul ha.ne' ht.ne']
  nlinarith

/-- pointwise entropy hypothesis with constant c -/
def PB (u c : ℝ) : Prop := ∀ a p : ℝ, (0 < a ∧ a < 1) → (0 < p ∧ p < 1) →
    (1 - u) * Real.log (1 - u) - (1 + Real.log (1 - u)) * (p - u) + c * (a - u)^2 ≤
     a * (Real.log a - Real.log p) + (1 - a) * (Real.log (1 - a) - Real.log (1 - p)) +
      (1 - p) * Real.log (1 - p)

/-- the optimized slice estimate, for a product of linear forms -/
lemma slice_gain (m : ℕ) (hm : 0 < m) (c : ℝ) (hpb : PB (1 / ((m:ℝ)+1)) c) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hpos : ∀ i j, 0 < A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) (x : Fin m → ℝ) (hx : ∀ j, 0 < x j) :
    ((m:ℝ) / (m+1)) ^ m * Real.exp (c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2) * ∏ j, x j ≤
      (∏ i, ∑ j : Fin m, A i j.succ * x j) * ∑ i, A i 0 / (∑ j : Fin m, A i j.succ * x j) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set b : Fin (m+1) → ℝ := fun i => ∑ j : Fin m, A i j.succ * x j with hbdef
  have hb : ∀ i, 0 < b i := fun i => Finset.sum_pos (fun j _ => mul_pos (hpos i _) (hx j)) hne
  obtain ⟨t, ht, hts⟩ := exists_balance (m+1) (by omega) (fun i => A i 0) b (fun i => hpos i 0) hb
  have hat : ∀ i, 0 < A i 0 * t := fun i => mul_pos (hpos i 0) ht
  have hy : ∀ i, 0 < b i + A i 0 * t := fun i => by linarith [hb i, hat i]
  set p : Fin (m+1) → ℝ := fun i => A i 0 * t / (b i + A i 0 * t) with hpdef
  have hp : ∀ i, 0 < p i ∧ p i < 1 := fun i =>
    ⟨div_pos (hat i) (hy i), (div_lt_one (hy i)).2 (by linarith [hb i])⟩
  have hrow' : ∀ i, A i 0 + ∑ j : Fin m, A i j.succ = 1 := fun i => by rw [← hrow i, Fin.sum_univ_succ]
  have ha : ∀ i, 0 < A i 0 ∧ A i 0 < 1 := fun i =>
    ⟨hpos i 0, by have := Finset.sum_pos (fun (j : Fin m) _ => hpos i j.succ) hne; linarith [hrow' i]⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hu : 0 < 1 / ((m:ℝ)+1) ∧ 1 / ((m:ℝ)+1) < 1 :=
    ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpb (A i 0) (p i) (ha i) (hp i))
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    row_kl m (A i 0) (fun j => A i j.succ) x t (hpos i 0) ht hm (fun j => hpos i _) hx (hrow' i))
  have h3 := slice_amgm (m+1) p hp hts
  have e1 : ∑ i, ((1 - 1 / ((m:ℝ)+1)) * Real.log (1 - 1 / ((m:ℝ)+1)) - (1 + Real.log (1 - 1 / ((m:ℝ)+1))) * (p i - 1 / ((m:ℝ)+1)) + c * (A i 0 - 1 / ((m:ℝ)+1))^2)
      = m * Real.log (m / (m+1)) + c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hts]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 1 - 1 / ((m:ℝ)+1) = m / (m+1) := by field_simp; ring
    rw [this]; push_cast
    have h9 : ((m:ℝ)+1) * (1 / ((m:ℝ)+1)) = 1 := by field_simp
    have h10 : ((m:ℝ)+1) * (m / ((m:ℝ)+1)) = m := by field_simp
    linear_combination Real.log (m / (m+1)) * h10 + (1 + Real.log (m / (m+1))) * h9
  have e2 : ∑ i, (Real.log (∑ j : Fin m, A i j.succ * x j + A i 0 * t) - (A i 0 * Real.log t + ∑ j : Fin m, A i j.succ * Real.log (x j)))
      = ∑ i, Real.log (b i + A i 0 * t) - (Real.log t + ∑ j, Real.log (x j)) := by
    have e2' : ∑ i, ∑ j : Fin m, A i j.succ * Real.log (x j) = ∑ j, Real.log (x j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hcol, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hcol 0, one_mul, e2']
  rw [e1, Finset.sum_add_distrib] at h1
  rw [e2] at h2
  have h4 : m * Real.log (m / (m+1)) + c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2 + (Real.log t + ∑ j, Real.log (x j))
      ≤ ∑ i, (1 - p i) * Real.log (1 - p i) + ∑ i, Real.log (b i + A i 0 * t) := by
    have := h1.trans (add_le_add_left h2 _)
    linarith
  have h5 := Real.exp_le_exp.2 h4
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log ht, Real.exp_sum Finset.univ (fun j => Real.log (x j)), Real.exp_sum Finset.univ (fun i => Real.log (b i + A i 0 * t))] at h5
  have e3 : Real.exp (m * Real.log (m / (m+1))) = ((m:ℝ) / (m+1)) ^ m := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
  have e4 : ∏ j, Real.exp (Real.log (x j)) = ∏ j, x j := Finset.prod_congr rfl fun j _ => Real.exp_log (hx j)
  have e5 : ∏ i, Real.exp (Real.log (b i + A i 0 * t)) = ∏ i, (b i + A i 0 * t) :=
    Finset.prod_congr rfl fun j _ => Real.exp_log (hy j)
  rw [e3, e4, e5] at h5
  have hYp : 0 < ∏ i, (b i + A i 0 * t) := Finset.prod_pos fun i _ => hy i
  have h6 := h5.trans (mul_le_mul_of_nonneg_right h3 hYp.le)
  have e6 : ∀ i, 1 - p i = b i / (b i + A i 0 * t) := fun i => by
    have := (hy i).ne'
    simp only [hpdef]; field_simp; ring
  have e7 : (∏ i, (1 - p i)) * ∏ i, (b i + A i 0 * t) = ∏ i, b i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [e6]; exact div_mul_cancel₀ _ (hy i).ne'
  have e8 : ∑ i, p i / (1 - p i) = t * ∑ i, A i 0 / b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e6]
    have := (hy i).ne'
    have := (hb i).ne'
    simp only [hpdef]; field_simp
  have h7 : t * (((m:ℝ) / (m+1)) ^ m * Real.exp (c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2) * ∏ j, x j) ≤
      t * ((∏ i, b i) * ∑ i, A i 0 / b i) := by
    calc _ = _ := by ring
      _ ≤ _ := h6
      _ = ((∏ i, (1 - p i)) * ∏ i, (b i + A i 0 * t)) * ∑ i, p i / (1 - p i) := by ring
      _ = _ := by rw [e7, e8]; ring
  exact le_of_mul_le_mul_left h7 ht

noncomputable def prodPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∏ i, ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j

lemma prodPoly_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    prodPoly A = ∑ f : Fin n → Fin n, MvPolynomial.monomial (∑ i, Finsupp.single (f i) 1) (∏ i, A i (f i)) := by
  rw [prodPoly, Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MvPolynomial.monomial_sum_index]
  rw [Finset.prod_mul_distrib, map_prod]
  rfl

lemma prodPoly_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (prodPoly A).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) = A.permanent := by
  rw [prodPoly_expand, MvPolynomial.coeff_sum, ← Matrix.permanent_transpose, Matrix.permanent]
  symm
  apply Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
  · intro σ _ τ _ h; exact Equiv.coe_fn_injective h
  · intro σ _; simp
  · intro f _ hf
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    apply hf
    have hsurj : Function.Surjective f := by
      intro j
      have h1 := DFunLike.congr_fun h j
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.equivFunOnFinite_symm_apply_apply] at h1
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero (fun i _ => by rw [Finsupp.single_apply, if_neg (hcon i)])] at h1
      omega
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 hsurj)), by simp, rfl⟩
  · intro σ _
    rw [MvPolynomial.coeff_monomial, if_pos]
    · rfl
    · ext j
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [Finset.sum_eq_single (σ.symm j)]
      · simp
      · intro i _ hi
        rw [Finsupp.single_apply, if_neg]
        rintro rfl; simp at hi
      · simp

lemma prodPoly_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (d) :
    0 ≤ (prodPoly A).coeff d := by
  rw [prodPoly_expand, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun f _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hA _ _
  · exact le_rfl

lemma prodPoly_hom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (prodPoly A).IsHomogeneous n := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) (fun _ => 1) (fun i _ => by
      apply MvPolynomial.IsHomogeneous.sum
      intro j _
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j))
  simpa [prodPoly] using this

lemma prodPoly_hs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) : HS (prodPoly A) := by
  intro z hz h
  rw [prodPoly, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  have h2 := congrArg Complex.re hi
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Complex.re_sum,
    Complex.coe_algebraMap, Complex.re_ofReal_mul, Complex.zero_re] at h2
  have : 0 < ∑ j, A i j * (z j).re :=
    Finset.sum_pos (fun j _ => mul_pos (hA i j) (hz j)) ⟨i, Finset.mem_univ i⟩
  linarith

open Polynomial in
lemma prod_lin_coeff_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) (hb : ∀ i, b i ≠ 0) :
    (∏ i ∈ s, (C (b i) + C (a i) * X)).coeff 0 = ∏ i ∈ s, b i ∧
    (∏ i ∈ s, (C (b i) + C (a i) * X)).coeff 1 = (∏ i ∈ s, b i) * ∑ i ∈ s, a i / b i := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, ih.1]; simp
    · rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih.2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih.1]
      have := hb i
      field_simp
      ring

lemma prodPoly_slice_eval (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (x : Fin m → ℝ)
    (hb : ∀ i, (∑ j : Fin m, A i j.succ * x j) ≠ 0) :
    MvPolynomial.eval x (slice (prodPoly A)) =
      (∏ i, ∑ j : Fin m, A i j.succ * x j) * ∑ i, A i 0 / (∑ j : Fin m, A i j.succ * x j) := by
  rw [slice, ← Polynomial.coeff_map]
  rw [← (prod_lin_coeff_one Finset.univ (fun i => A i 0) _ hb).2]
  congr 1
  rw [prodPoly, map_prod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  have hC : ∀ a : ℝ, MvPolynomial.finSuccEquiv ℝ m (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
    intro a; simp [MvPolynomial.finSuccEquiv_apply]
  simp only [map_add, map_sum, map_mul, hC, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_X, Polynomial.map_C,
    MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [add_comm]

theorem per_lower_pos (m : ℕ) (hm : 0 < m) (c : ℝ) (hpb : PB (1 / ((m:ℝ)+1)) c) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hpos : ∀ i j, 0 < A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) :
    Real.exp (c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)) ≤ A.permanent := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc := prodPoly_nonneg A (fun i j => (hpos i j).le)
  have hcap : ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
      ((m:ℝ) / (m+1)) ^ m * Real.exp (c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2) * ∏ j, x j ≤
        MvPolynomial.eval x (slice (prodPoly A)) := by
    intro x hx
    rw [prodPoly_slice_eval m A x (fun i => (Finset.sum_pos (fun j _ => mul_pos (hpos i _) (hx j)) hne).ne')]
    exact slice_gain m hm c hpb A hpos hrow hcol x hx
  have hnz : slice (prodPoly A) ≠ 0 := by
    intro h
    have := hcap (fun _ => 1) (fun _ => one_pos)
    rw [h] at this
    simp only [Finset.prod_const_one, mul_one, map_zero] at this
    have h2 : 0 < ((m:ℝ) / (m+1)) ^ m * Real.exp (c * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2) := by positivity
    linarith
  have h1 := gurvits m (slice (prodPoly A)) ((prodPoly_hom A).finSuccEquiv_coeff_isHomogeneous 1 m (by omega))
    (hs_slice _ _ (prodPoly_hom A) (prodPoly_hs A hpos) hc hnz) (slice_coeff_nonneg _ hc 1) _ (by positivity) hcap
  have hcoef : (slice (prodPoly A)).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) = A.permanent := by
    rw [← prodPoly_coeff, slice, MvPolynomial.finSuccEquiv_coeff_coeff]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hcoef] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [Nat.factorial_succ, div_pow]
  push_cast
  generalize Real.exp _ = E
  field_simp
  ring

def Kr {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
  fun f h => ∏ a, M a (f a) (h a)

def Ctr {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, ∑ i, (∑ j, M i j * v j)^2 ≤ ∑ i, (v i)^2

lemma Kr_mul {n k : ℕ} (M N : Fin k → Matrix (Fin n) (Fin n) ℝ) : Kr M * Kr N = Kr (fun a => M a * N a) := by
  ext f h
  simp only [Kr, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

lemma Kr_transpose {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    (Kr M).transpose = Kr (fun a => (M a).transpose) := rfl

lemma sum_fin_cons {n k : ℕ} (F : (Fin (k+1) → Fin n) → ℝ) :
    ∑ f, F f = ∑ i, ∑ f' : Fin k → Fin n, F (Fin.cons i f') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin n)) _ _ (fun x => rfl)).symm

lemma Kr_con {n : ℕ} (k : ℕ) : ∀ (M : Fin k → Matrix (Fin n) (Fin n) ℝ), (∀ a, Ctr (M a)) → Ctr (Kr M) := by
  induction k with
  | zero => intro M _ v; simp [Kr]
  | succ k ih =>
    intro M hM v
    rw [sum_fin_cons, sum_fin_cons]
    have e : ∀ i (f' : Fin k → Fin n), ∑ h, Kr M (Fin.cons i f') h * v h
        = ∑ l, M 0 i l * ∑ h' : Fin k → Fin n, Kr (fun a => M a.succ) f' h' * v (Fin.cons l h') := by
      intro i f'
      rw [sum_fin_cons]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [Kr, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [e]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ f' : Fin k → Fin n, ∑ l, (∑ h' : Fin k → Fin n, Kr (fun a => M a.succ) f' h' * v (Fin.cons l h'))^2 :=
          Finset.sum_le_sum fun f' _ => hM 0 _
      _ = ∑ l, ∑ f' : Fin k → Fin n, (∑ h' : Fin k → Fin n, Kr (fun a => M a.succ) f' h' * v (Fin.cons l h'))^2 :=
          Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun l _ => ih _ (fun a => hM a.succ) _

/-- indicator of injective tuples -/
noncomputable def gi {n k : ℕ} (f : Fin k → Fin n) : ℝ := by
  classical exact if Function.Injective f then 1 else 0

noncomputable def Form {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ f, ∑ h, gi f * Kr M f h * gi h

noncomputable def nsq {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ f, (∑ h, Kr M f h * gi h)^2

lemma form_mul_le {n k : ℕ} (M N : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Form (fun a => M a * N a) ≤ (nsq (fun a => (M a).transpose) + nsq N) / 2 := by
  have e : Form (fun a => M a * N a) = ∑ e, (∑ f, Kr (fun a => (M a).transpose) e f * gi f) * (∑ h, Kr N e h * gi h) := by
    rw [Form, ← Kr_mul]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun f _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun f _ => ?_
    have : Kr (fun a => (M a).transpose) e h = Kr M h e := rfl
    first
      | (rw [this]; ring)
      | (have : Kr (fun a => (M a).transpose) e f = Kr M f e := rfl
         rw [this]; ring)
  rw [e, nsq, nsq, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun e _ => ?_
  nlinarith [sq_nonneg ((∑ f, Kr (fun a => (M a).transpose) e f * gi f) - (∑ h, Kr N e h * gi h))]

lemma nsq_eq {n k : ℕ} (N : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    nsq N = Form (fun a => (N a).transpose * N a) := by
  rw [Form, ← Kr_mul, nsq]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, sq]
  symm
  rw [Finset.sum_congr rfl (fun f _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : ∀ x y, Kr (fun a => (N a).transpose) x y = Kr N y x := fun x y => rfl
  simp only [h1]
  first
    | exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    | (rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring)

lemma nsq_mul_le {n k : ℕ} (M N : Fin k → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ a, Ctr (M a)) :
    nsq (fun a => M a * N a) ≤ nsq N := by
  have := Kr_con k M hM (fun e => ∑ h, Kr N e h * gi h)
  refine le_trans (le_of_eq ?_) this
  rw [nsq, ← Kr_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma gi_perm {n k : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin k → Fin n) : gi (fun a => π (f a)) = gi f := by
  classical
  unfold gi
  have : Function.Injective (fun a => π (f a)) ↔ Function.Injective f :=
    π.injective.of_comp_iff f
  simp only [this]

/-- marginal form at coordinate b -/
noncomputable def Mar {n k : ℕ} (P : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin k) (i l : Fin n) : ℝ :=
  Form (Function.update P b (Matrix.single i l 1))

lemma Mar_perm {n k : ℕ} (P : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin k) (π : Equiv.Perm (Fin n))
    (hP : ∀ a i l, P a (π i) (π l) = P a i l) (i l : Fin n) : Mar P b (π i) (π l) = Mar P b i l := by
  unfold Mar Form
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) π) _ _ fun f => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) π) _ _ fun h => ?_
  have e : ∀ f : Fin k → Fin n, (Equiv.arrowCongr (Equiv.refl (Fin k)) π) f = fun a => π (f a) := fun f => rfl
  rw [e, e, gi_perm, gi_perm]
  congr 2
  unfold Kr
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hab : a = b
  · subst hab
    simp [Matrix.single_apply]
  · simp [Function.update_of_ne hab, hP]

lemma form_update {n k : ℕ} (P : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin k) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Form (Function.update P b Z) = ∑ i, ∑ l, Z i l * Mar P b i l := by
  have key : ∀ (Z : Matrix (Fin n) (Fin n) ℝ) f h, Kr (Function.update P b Z) f h =
      Z (f b) (h b) * ∏ a ∈ Finset.univ.erase b, P a (f a) (h a) := by
    intro Z f h
    unfold Kr
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  unfold Mar Form
  simp only [key, Finset.mul_sum]
  symm
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (f b), Finset.sum_eq_single (h b)]
  · simp [Matrix.single_apply]; ring
  · intro l _ hl
    simp [Matrix.single_apply, hl]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [Matrix.single_apply, hi]
  · simp

lemma mar_const {n k : ℕ} (P : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin k)
    (hP : ∀ (π : Equiv.Perm (Fin n)) a i l, P a (π i) (π l) = P a i l) :
    ∃ α β : ℝ, ∀ i l, Mar P b i l = if i = l then α else β := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact ⟨0, 0, fun i => i.elim0⟩
    · have : n = 1 := by omega
      subst this
      exact ⟨Mar P b 0 0, 0, fun i l => by rw [Subsingleton.elim i 0, Subsingleton.elim l 0]; simp⟩
  · let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
    refine ⟨Mar P b z z, Mar P b z o, fun i l => ?_⟩
    split_ifs with h
    · subst h
      have := Mar_perm P b (Equiv.swap z i) (hP _) z z
      rwa [Equiv.swap_apply_left] at this
    · have h1 := Mar_perm P b ((Equiv.swap ((Equiv.swap z i) o) l) * (Equiv.swap z i)) (hP _) z o
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
      rw [Equiv.swap_apply_of_ne_of_ne _ h] at h1
      · exact h1
      · intro h2
        have : (Equiv.swap z i) z = (Equiv.swap z i) o := by rw [Equiv.swap_apply_left]; exact h2
        exact hzo ((Equiv.swap z i).injective this)

noncomputable def Jm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / (n:ℝ)
noncomputable def Qm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i = j then 1 else 0) - 1 / (n:ℝ)
noncomputable def fro {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, (X i j)^2

noncomputable def Pj {n k : ℕ} (U : Finset (Fin k)) (X : Matrix (Fin n) (Fin n) ℝ) : Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun a => if a ∈ U then X else Jm n

lemma Pj_perm {n k : ℕ} (U : Finset (Fin k)) (π : Equiv.Perm (Fin n)) (a : Fin k) (i l : Fin n) :
    Pj U (Qm n) a (π i) (π l) = Pj U (Qm n) a i l := by
  by_cases h : a ∈ U <;> simp [Pj, h, Qm, Jm]

/-- replacing one Q by a zero-row-sum positive form scales by trace -/
lemma form_trace {n k : ℕ} (hn : 2 ≤ n) (U : Finset (Fin k)) (b : Fin k) (hb : b ∈ U)
    (Z : Matrix (Fin n) (Fin n) ℝ) (hZ : ∀ i, ∑ l, Z i l = 0) :
    Form (Function.update (Pj U (Qm n)) b Z) = (∑ i, Z i i) * (Form (Pj U (Qm n)) / ((n:ℝ) - 1)) := by
  obtain ⟨α, β, h⟩ := mar_const (Pj U (Qm n)) b (fun π => Pj_perm U π)
  have key : ∀ Z : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ l, Z i l = 0) →
      Form (Function.update (Pj U (Qm n)) b Z) = (∑ i, Z i i) * (α - β) := by
    intro Z hZ
    rw [form_update, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ l, Z i l * Mar (Pj U (Qm n)) b i l = (if i = l then Z i l * (α - β) else 0) + Z i l * β := by
      intro l; rw [h]; split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hZ]
    simp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hQ : Form (Pj U (Qm n)) = ((n:ℝ) - 1) * (α - β) := by
    have h1 := key (Qm n) (fun i => by simp [Qm]; field_simp; simp)
    have h2 : Function.update (Pj U (Qm n)) b (Qm n) = Pj U (Qm n) := by
      rw [Function.update_eq_self_iff]; simp [Pj, hb]
    rw [h2] at h1
    rw [h1]
    congr 1
    simp [Qm]
    field_simp
  rw [key Z hZ, hQ]
  have : (n:ℝ) - 1 ≠ 0 := by linarith
  field_simp

lemma con_stoch {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) (c : ℝ) (v : Fin n → ℝ) :
    ∑ i, (∑ j, A i j * v j - c)^2 ≤ ∑ j, (v j - c)^2 := by
  have h1 : ∀ i, (∑ j, A i j * v j - c)^2 ≤ ∑ j, A i j * (v j - c)^2 := by
    intro i
    have h2 : 0 ≤ ∑ j, A i j * (v j - ∑ l, A i l * v l)^2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)
    set μ := ∑ l, A i l * v l with hμ
    have e1 : ∀ d : ℝ, ∑ j, A i j * (v j - d)^2 = ∑ j, A i j * (v j)^2 - 2 * d * μ + d^2 := by
      intro d
      have : ∀ j, A i j * (v j - d)^2 = A i j * (v j)^2 - 2 * d * (A i j * v j) + d^2 * A i j := fun j => by ring
      simp only [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrow, mul_one]
    rw [e1] at h2 ⊢
    nlinarith
  calc _ ≤ ∑ i, ∑ j, A i j * (v j - c)^2 := Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol, one_mul]

lemma mean_sq {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ j, (v j - (∑ l, v l) / n)^2 = ∑ j, (v j)^2 - n * ((∑ l, v l) / n)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set μ := (∑ l, v l) / n with hμ
  have h : ∑ l, v l = n * μ := by rw [hμ]; field_simp
  have : ∀ j, (v j - μ)^2 = (v j)^2 - 2 * μ * v j + μ^2 := fun j => by ring
  simp only [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  simp
  ring

lemma con_sub {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) : Ctr (A - Jm n) := by
  intro v
  have h1 := con_stoch A h0 hrow hcol ((∑ l, v l) / n) v
  rw [mean_sq hn] at h1
  have e : ∀ i, ∑ j, (A - Jm n) i j * v j = ∑ j, A i j * v j - (∑ l, v l) / n := by
    intro i
    simp only [Matrix.sub_apply, Jm, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp only [e]
  have : (0:ℝ) ≤ n * ((∑ l, v l) / n)^2 := by positivity
  linarith

lemma con_one {n : ℕ} : Ctr (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro v; simp [Matrix.one_apply]

lemma con_Q {n : ℕ} (hn : 0 < n) : Ctr (Qm n) := by
  have := con_sub hn (1 : Matrix (Fin n) (Fin n) ℝ) (fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun i => by simp [Matrix.one_apply]) (fun i => by simp [Matrix.one_apply])
  convert this using 1
  ext i j; simp [Qm, Jm, Matrix.one_apply]

lemma con_J {n : ℕ} (hn : 0 < n) : Ctr (Jm n) := by
  intro v
  have h2 := mean_sq hn v
  have h3 : 0 ≤ ∑ j, (v j - (∑ l, v l) / n)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Jm, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 / (n:ℝ) * ∑ i, v i = (∑ l, v l) / n := by ring
  rw [this]; linarith

/-- zero margins -/
def ZM {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop := (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0)

lemma ZM.mulQ {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (h : ZM X) : X * Qm n = X := by
  ext i j
  simp [Matrix.mul_apply, Qm, mul_sub, ← Finset.sum_mul, h.1]

lemma ZM.Qmul {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (h : ZM X) : Qm n * X = X := by
  ext i j
  simp [Matrix.mul_apply, Qm, sub_mul, ← Finset.mul_sum, h.2]

lemma ZM_Q {n : ℕ} (hn : 0 < n) : ZM (Qm n) := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor <;> intro i <;> simp [Qm] <;> field_simp <;> simp

lemma JJ {n : ℕ} (hn : 0 < n) : Jm n * Jm n = Jm n := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i j; simp [Matrix.mul_apply, Jm]; field_simp

lemma nsq_single {n k : ℕ} (hn : 2 ≤ n) (U : Finset (Fin k)) (b : Fin k) (hb : b ∈ U)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : ZM X) :
    nsq (Function.update (Pj U (Qm n)) b X) = fro X * (Form (Pj U (Qm n)) / ((n:ℝ) - 1)) := by
  have hn0 : 0 < n := by omega
  rw [nsq_eq]
  have e : (fun a => (Function.update (Pj U (Qm n)) b X a).transpose * (Function.update (Pj U (Qm n)) b X a))
      = Function.update (Pj U (Qm n)) b (X.transpose * X) := by
    funext a
    by_cases hab : a = b
    · subst hab; simp
    · rw [Function.update_of_ne hab, Function.update_of_ne hab]
      unfold Pj
      split_ifs
      · have : (Qm n).transpose = Qm n := by ext i j; simp [Qm, eq_comm]
        rw [this, (ZM_Q hn0).mulQ]
      · have : (Jm n).transpose = Jm n := rfl
        rw [this, JJ hn0]
  rw [e, form_trace hn U b hb]
  · congr 1
    unfold fro
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, sq]
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hX.1]

lemma form_bound {n k : ℕ} (hn : 2 ≤ n) (U : Finset (Fin k)) (hU : 2 ≤ U.card)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : ZM X) (hc : Ctr X) :
    Form (Pj U X) ≤ fro X * (Form (Pj U (Qm n)) / ((n:ℝ) - 1)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < U.card)
  have hXt : ZM X.transpose := ⟨hX.2, hX.1⟩
  have hQt : (Qm n).transpose = Qm n := by ext i j; simp [Qm, eq_comm]
  have hJt : (Jm n).transpose = Jm n := rfl
  -- N = L * R
  have e1 : Pj U X = fun c => (Function.update (Pj U (Qm n)) a X c) * (Function.update (Pj U X) a (Qm n) c) := by
    funext c
    by_cases hc' : c = a
    · subst hc'; simp [Pj, ha, hX.mulQ]
    · rw [Function.update_of_ne hc', Function.update_of_ne hc']
      unfold Pj
      split_ifs
      · exact hX.Qmul.symm
      · exact (JJ hn0).symm
  have e2 : (Function.update (Pj U X) a (Qm n)) = fun c => (Function.update (Function.update (Pj U X) a (Qm n)) b 1 c) *
      (Function.update (Pj U (Qm n)) b X c) := by
    funext c
    by_cases hc' : c = b
    · subst hc'; simp [Function.update_of_ne (Ne.symm hab), Pj, hb]
    · rw [Function.update_of_ne hc', Function.update_of_ne hc']
      by_cases hc2 : c = a
      · subst hc2; simp [Pj, ha, (ZM_Q hn0).mulQ]
      · rw [Function.update_of_ne hc2]
        unfold Pj
        split_ifs
        · exact hX.mulQ.symm
        · exact (JJ hn0).symm
  have h1 := form_mul_le (Function.update (Pj U (Qm n)) a X) (Function.update (Pj U X) a (Qm n))
  rw [← e1] at h1
  have e3 : (fun c => (Function.update (Pj U (Qm n)) a X c).transpose) = Function.update (Pj U (Qm n)) a X.transpose := by
    funext c
    by_cases hc' : c = a
    · subst hc'; simp
    · rw [Function.update_of_ne hc', Function.update_of_ne hc']
      unfold Pj
      split_ifs
      · exact hQt
      · exact hJt
  rw [e3, nsq_single hn U a ha _ hXt] at h1
  have h2 : nsq (Function.update (Pj U X) a (Qm n)) ≤ nsq (Function.update (Pj U (Qm n)) b X) := by
    conv_lhs => rw [e2]
    apply nsq_mul_le
    intro c
    by_cases hc' : c = b
    · subst hc'; simpa using con_one
    · rw [Function.update_of_ne hc']
      by_cases hc2 : c = a
      · subst hc2; simpa using con_Q hn0
      · rw [Function.update_of_ne hc2]
        unfold Pj
        split_ifs
        · exact hc
        · exact con_J hn0
  rw [nsq_single hn U b hb _ hX] at h2
  have e4 : fro X.transpose = fro X := by unfold fro; rw [Finset.sum_comm]; rfl
  rw [e4] at h1
  linarith

lemma form_card_one {n k : ℕ} (hn : 2 ≤ n) (b : Fin k)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : ZM X) : Form (Pj {b} X) = 0 := by
  have hconst : ∀ (π : Equiv.Perm (Fin n)) (a : Fin k) (i l : Fin n), (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) a (π i) (π l) = (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) a i l := fun _ _ _ _ => rfl
  have e : Pj {b} X = Function.update (fun _ => Jm n) b X := by
    funext a
    by_cases h : a = b
    · subst h; simp [Pj]
    · simp [Pj, h]
  have hdep : ∀ i i' l l', Mar (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) b i l = Mar (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) b i' l' := by
    have step : ∀ i l (π τ : Equiv.Perm (Fin n)), Mar (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) b (π i) (τ l) = Mar (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) b i l := by
      intro i l π τ
      unfold Mar Form
      symm
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) π) _ _ fun f => ?_
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) τ) _ _ fun h => ?_
      have e : ∀ (π : Equiv.Perm (Fin n)) (f : Fin k → Fin n), (Equiv.arrowCongr (Equiv.refl (Fin k)) π) f = fun a => π (f a) := fun π f => rfl
      rw [e, e, gi_perm, gi_perm]
      congr 2
      unfold Kr
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases hab : a = b
      · subst hab
        simp [Matrix.single_apply]
      · simp [Function.update_of_ne hab, Jm]
    intro i i' l l'
    have := step i' l' (Equiv.swap i' i) (Equiv.swap l' l)
    simpa using this
  rw [e, form_update]
  let z : Fin n := ⟨0, by omega⟩
  have : ∀ i l, X i l * Mar (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) b i l = X i l * Mar (fun _ => Jm n : Fin k → Matrix (Fin n) (Fin n) ℝ) b z z := fun i l => by rw [hdep i z l z]
  simp only [this, ← Finset.sum_mul, hX.1]
  simp

lemma form_expand {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Form (fun _ : Fin k => t • X + Jm n) = ∑ U : Finset (Fin k), t ^ U.card * Form (Pj U X) := by
  unfold Form
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  symm
  have : Kr (fun _ : Fin k => t • X + Jm n) f h = ∑ U : Finset (Fin k), t ^ U.card * Kr (Pj U X) f h := by
    unfold Kr
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_add]
    simp only [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_prod_compl U, Finset.compl_eq_univ_sdiff]
    congr 1
    · exact Finset.prod_congr rfl fun a ha => by simp [Pj, ha]
    · exact Finset.prod_congr rfl fun a ha => by simp [Pj, (Finset.mem_sdiff.1 ha).2]
  rw [this, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun U _ => by ring

/-- the transformed upper bound -/
theorem upper_bound {n k : ℕ} (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) (hX : ZM X) (hc : Ctr X)
    (s : ℝ) (hs : 0 ≤ s) :
    Form (fun _ : Fin k => s • (-X) + Jm n) - Form (fun _ : Fin k => Jm n) ≤
      fro X / ((n:ℝ) - 1) * (Form (fun _ : Fin k => s • (Qm n) + Jm n) - Form (fun _ : Fin k => Jm n)) := by
  have h0 : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Pj (∅ : Finset (Fin k)) Y = fun _ => Jm n := by
    intro Y; funext a; simp [Pj]
  have hX' : ZM (-X) := ⟨fun i => by simp [hX.1], fun i => by simp [hX.2]⟩
  have hc' : Ctr (-X) := by
    intro v; have := hc v; simpa using this
  have hf : fro (-X) = fro X := by simp [fro]
  rw [form_expand, form_expand]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k))), ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
  simp only [Finset.card_empty, pow_zero, one_mul, h0, add_sub_cancel_left]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have hne : U ≠ ∅ := Finset.ne_of_mem_erase hU
  have hcard : 1 ≤ U.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
  rcases Nat.eq_or_lt_of_le hcard with h1 | h1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h1.symm
    rw [form_card_one hn b _ hX', form_card_one hn b _ (ZM_Q (by omega))]
    simp
  · have := form_bound hn U h1 (-X) hX' hc'
    rw [hf] at this
    calc _ ≤ s ^ U.card * (fro X * (Form (Pj U (Qm n)) / ((n:ℝ) - 1))) := by gcongr
      _ = _ := by ring

lemma inj_sum {n k : ℕ} (F : (Fin k → Fin n) → ℝ) :
    ∑ f, gi f * F f = ∑ S : Index n k, ∑ σ : Equiv.Perm (Fin k),
      F (fun a => ((S.val.orderIsoOfFin S.property (σ a) : S.val) : Fin n)) := by
  classical
  rw [← Fintype.sum_prod_type']
  symm
  apply Finset.sum_of_injOn (fun (x : Index n k × Equiv.Perm (Fin k)) (a : Fin k) =>
    ((x.1.val.orderIsoOfFin x.1.property (x.2 a) : x.1.val) : Fin n))
  · rintro ⟨S, σ⟩ _ ⟨T, τ⟩ _ h
    simp only at h
    have hS : S = T := by
      apply Subtype.ext
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi⟩ := (S.val.orderIsoOfFin S.property).surjective ⟨v, hv⟩
        have := congrFun h (σ.symm i)
        simp only [Equiv.apply_symm_apply, hi] at this
        rw [this]; exact Subtype.property _
      · intro hv
        obtain ⟨i, hi⟩ := (T.val.orderIsoOfFin T.property).surjective ⟨v, hv⟩
        have := congrFun h (τ.symm i)
        simp only [Equiv.apply_symm_apply, hi] at this
        rw [← this]; exact Subtype.property _
    subst hS
    congr 1
    ext a
    have := congrFun h a
    have h2 := (S.val.orderIsoOfFin S.property).injective (Subtype.ext this)
    rw [h2]
  · intro x _; simp
  · intro f _ hf
    unfold gi
    rw [if_neg, zero_mul]
    intro hinj
    apply hf
    have hcard : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have hmem : ∀ a, f a ∈ Finset.univ.image f := fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)
    let e := (Finset.univ.image f).orderIsoOfFin hcard
    have hi : Function.Injective (fun a => e.symm ⟨f a, hmem a⟩) := by
      intro a b hab
      have := e.symm.injective hab
      exact hinj (congrArg Subtype.val this)
    refine ⟨(⟨_, hcard⟩, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi)), by simp, ?_⟩
    funext a
    change ((e (e.symm ⟨f a, hmem a⟩) : _) : Fin n) = f a
    rw [e.apply_symm_apply]
  · rintro ⟨S, σ⟩ _
    have : Function.Injective (fun a => ((S.val.orderIsoOfFin S.property (σ a) : S.val) : Fin n)) := by
      intro a b hab
      exact σ.injective ((S.val.orderIsoOfFin S.property).injective (Subtype.ext hab))
    simp only
    unfold gi
    rw [if_pos this, one_mul]

lemma form_eq_sub {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Form (fun _ : Fin k => M) = (k.factorial : ℝ) * subpermanents M k := by
  have e1 : Form (fun _ : Fin k => M) = ∑ f, gi f * ∑ h, gi h * Kr (fun _ : Fin k => M) f h := by
    unfold Form
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [e1, inj_sum, subpermanents, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [inj_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have : ∀ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), Kr (fun _ : Fin k => M)
      (fun a => ((S.val.orderIsoOfFin S.property (σ a) : S.val) : Fin n))
      (fun a => ((T.val.orderIsoOfFin T.property (τ a) : T.val) : Fin n)) =
      Matrix.permanent (fun (i j : Fin k) => M (S.val.orderIsoOfFin S.property i) (T.val.orderIsoOfFin T.property j)) := by
    intro σ
    unfold Matrix.permanent
    refine Fintype.sum_equiv ((Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulLeft σ)) _ _ fun τ => ?_
    unfold Kr
    refine Fintype.prod_equiv τ _ _ fun a => ?_
    simp
  rw [Finset.sum_congr rfl (fun σ _ => this σ)]
  simp [Fintype.card_perm]

lemma gi_card {n k : ℕ} : ∑ f : Fin k → Fin n, gi f = (n.descFactorial k : ℝ) := by
  classical
  unfold gi
  rw [Finset.sum_boole]
  have := Fintype.card_embedding_eq (α := Fin k) (β := Fin n)
  simp only [Fintype.card_fin] at this
  rw [← this, ← Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)), Fintype.card_subtype]

lemma form_J {n k : ℕ} : Form (fun _ : Fin k => Jm n) = (n.descFactorial k : ℝ)^2 / (n:ℝ)^k := by
  unfold Form
  have : ∀ f h : Fin k → Fin n, gi f * Kr (fun _ : Fin k => Jm n) f h * gi h = gi f * (gi h * (1 / (n:ℝ)^k)) := by
    intro f h
    simp [Kr, Jm]; ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, gi_card]
  ring

lemma agree_card {n k : ℕ} (U : Finset (Fin k)) (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∑ h : Fin k → Fin n, (if ∀ a ∈ U, f a = h a then gi h else 0) ≤ ((n - U.card).descFactorial (k - U.card) : ℝ) := by
  classical
  have e : ∀ h : Fin k → Fin n, (if ∀ a ∈ U, f a = h a then gi h else 0) =
      if ((∀ a ∈ U, f a = h a) ∧ Function.Injective h) then (1:ℝ) else 0 := by
    intro h; unfold gi; split_ifs <;> simp_all
  simp only [e]
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  have hc : Fintype.card ({a // a ∉ U} ↪ {v // v ∉ U.image f}) = (n - U.card).descFactorial (k - U.card) := by
    rw [Fintype.card_embedding_eq]
    congr 1
    · rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ hf, Fintype.card_fin]
    · rw [Fintype.card_subtype_compl]; simp
  rw [← hc]
  norm_cast
  refine Fintype.card_le_of_injective (fun h => ⟨fun a => ⟨h.1 a.1, ?_⟩, ?_⟩) ?_
  · intro hmem
    obtain ⟨b, hb, hb2⟩ := Finset.mem_image.1 hmem
    rw [h.2.1 b hb] at hb2
    have := h.2.2 hb2
    exact a.2 (this ▸ hb)
  · intro a b hab
    simp only [Subtype.mk.injEq] at hab
    exact Subtype.ext (h.2.2 hab)
  · intro h h' heq
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ U
    · rw [← h.2.1 a ha, ← h'.2.1 a ha]
    · have := DFunLike.congr_fun heq ⟨a, ha⟩
      exact congrArg Subtype.val this

lemma form_Q_le {n k : ℕ} (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Form (fun _ : Fin k => s • (Qm n) + Jm n) ≤ (n.descFactorial k : ℝ) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (s^j * ((1-s)/n)^(k-j) * ((n-j).descFactorial (k-j) : ℝ)) := by
  classical
  have hc : 0 ≤ (1 - s) / (n:ℝ) := div_nonneg (by linarith) (by positivity)
  have key : ∀ f h : Fin k → Fin n, Kr (fun _ : Fin k => s • (Qm n) + Jm n) f h =
      ∑ U : Finset (Fin k), s^U.card * ((1-s)/n)^(k - U.card) * (if ∀ a ∈ U, f a = h a then 1 else 0) := by
    intro f h
    unfold Kr
    have : ∀ a : Fin k, (s • (Qm n) + Jm n) (f a) (h a) = (if f a = h a then s else 0) + (1-s)/n := by
      intro a
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Qm, Jm]
      split_ifs <;> ring
    simp only [this]
    rw [Finset.prod_add]
    simp only [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_ite_zero, Finset.prod_const, Finset.prod_const, Finset.card_univ_diff, Fintype.card_fin]
    split_ifs <;> ring
  have h1 : ∀ f : Fin k → Fin n, ∑ h, gi f * Kr (fun _ : Fin k => s • (Qm n) + Jm n) f h * gi h ≤
      gi f * ∑ U : Finset (Fin k), s^U.card * ((1-s)/n)^(k - U.card) * ((n - U.card).descFactorial (k - U.card) : ℝ) := by
    intro f
    by_cases hf : Function.Injective f
    · have hg : gi f = 1 := by unfold gi; rw [if_pos hf]
      simp only [hg, one_mul, key, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun U _ => ?_
      have := agree_card U f hf
      calc _ = s^U.card * ((1-s)/n)^(k - U.card) * ∑ h : Fin k → Fin n, (if ∀ a ∈ U, f a = h a then gi h else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            split_ifs <;> ring
        _ ≤ _ := by gcongr
    · have hg : gi f = 0 := by unfold gi; rw [if_neg hf]
      simp [hg]
  refine (Finset.sum_le_sum fun f _ => h1 f).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, gi_card]
  congr 1
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun j => s^j * ((1-s)/n)^(k-j) * ((n-j).descFactorial (k-j) : ℝ))]
  simp

/-- Upper bound for the transform in all degrees -/
theorem transform_upper {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ) :
    (k.factorial : ℝ) * subpermanents (negativeTransform A) k ≤ (n.descFactorial k : ℝ)^2 / (n:ℝ)^k +
      fro (A - Jm n) / ((n:ℝ) - 1) * ((n.descFactorial k : ℝ) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((1/((n:ℝ)-1))^j * ((1-1/((n:ℝ)-1))/n)^(k-j) * ((n-j).descFactorial (k-j) : ℝ))
       - (n.descFactorial k : ℝ)^2 / (n:ℝ)^k) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have hs : 0 ≤ 1 / ((n:ℝ) - 1) := by apply div_nonneg <;> linarith
  have hs1 : 1 / ((n:ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hZ : ZM (A - Jm n) := by
    constructor
    · intro i; simp [Jm, hA.2.1, hn0]
    · intro i; simp [Jm, hA.2.2, hn0]
  have h1 := upper_bound (k := k) hn (A - Jm n) hZ (con_sub (by omega) A hA.1 hA.2.1 hA.2.2) (1 / ((n:ℝ) - 1)) hs
  have e : (1 / ((n:ℝ) - 1)) • (-(A - Jm n)) + Jm n = negativeTransform A := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul, Jm, negativeTransform]
    field_simp
    ring
  rw [e, form_eq_sub, form_J] at h1
  have h2 := form_Q_le (n := n) (k := k) _ hs hs1
  have h3 : 0 ≤ fro (A - Jm n) / ((n:ℝ) - 1) := by
    apply div_nonneg _ (by linarith)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 ((n.descFactorial k : ℝ)^2 / (n:ℝ)^k)) h3
  linarith

lemma per_lower (m : ℕ) (hm : 0 < m) (c : ℝ) (hpb : PB (1 / ((m:ℝ)+1)) c)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hA : DoublyStochastic A) (j : Fin (m+1)) :
    Real.exp (c * ∑ i, (A i j - 1 / ((m:ℝ)+1))^2) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)) ≤ A.permanent := by
  set σ := Equiv.swap 0 j with hσ
  let B : ℝ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun ε i l => (1 - ε) * A i (σ l) + ε * (1 / ((m:ℝ)+1))
  have hmp : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have h1 : ∀ ε : ℝ, ε ∈ Set.Ioo (0:ℝ) 1 → Real.exp (c * ∑ i, (B ε i 0 - 1 / ((m:ℝ)+1))^2) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)) ≤ (B ε).permanent := by
    intro ε hε
    apply per_lower_pos m hm c hpb
    · intro i l
      have h2 := mul_nonneg (by linarith [hε.2] : 0 ≤ 1 - ε) (hA.1 i (σ l))
      have h3 : 0 < ε * (1 / ((m:ℝ)+1)) := mul_pos hε.1 (by positivity)
      simp only [B]; linarith
    · intro i
      simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Equiv.sum_comp σ (fun l => A i l), hA.2.1]
      simp; field_simp; ring
    · intro l
      simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hA.2.2]
      simp; field_simp; ring
  have c1 : Continuous (fun ε : ℝ => Real.exp (c * ∑ i, (B ε i 0 - 1 / ((m:ℝ)+1))^2) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1))) := by
    simp only [B]; fun_prop
  have c2 : Continuous (fun ε : ℝ => (B ε).permanent) := by
    simp only [B]; unfold Matrix.permanent; fun_prop
  have h2 := le_of_tendsto_of_tendsto ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((c2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)) h1)
  have e : B 0 = A.submatrix id σ := by ext i l; simp [B]
  have e2 : (B 0).permanent = A.permanent := by rw [e]; first | exact Matrix.permanent_permute_rows σ A | exact Matrix.permanent_permute_cols σ A
  rw [e2] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [B, hσ]

lemma per_avg (m : ℕ) (hm : 0 < m) (c : ℝ) (hpb : PB (1 / ((m:ℝ)+1)) c)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hA : DoublyStochastic A) :
    (1 + c / ((m:ℝ)+1) * fro (A - Jm (m+1))) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)) ≤ A.permanent := by
  have hmp : (0:ℝ) < (m:ℝ) + 1 := by positivity
  set d := ((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1) with hd
  have hdp : 0 < d := by positivity
  have h1 : ∀ j ∈ Finset.univ, (1 + c * ∑ i, (A i j - 1 / ((m:ℝ)+1))^2) * d ≤ A.permanent := by
    intro j _
    refine le_trans ?_ (per_lower m hm c hpb A hA j)
    apply mul_le_mul_of_nonneg_right _ hdp.le
    linarith [Real.add_one_le_exp (c * ∑ i, (A i j - 1 / ((m:ℝ)+1))^2)]
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have e : ∑ j, ∑ i, (A i j - 1 / ((m:ℝ)+1))^2 = fro (A - Jm (m+1)) := by
    unfold fro; rw [Finset.sum_comm]; simp [Jm]
  rw [e] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  have : ((m:ℝ)+1) * ((1 + c / ((m:ℝ)+1) * fro (A - Jm (m+1))) * d) ≤ ((m:ℝ)+1) * A.permanent := by
    refine le_trans (le_of_eq ?_) h2
    field_simp
  exact le_of_mul_le_mul_left this hmp

lemma sub_full {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : subpermanents A n = A.permanent := by
  unfold subpermanents
  have huniq : ∀ S : Index n n, S = ⟨Finset.univ, by simp⟩ := by
    intro S; apply Subtype.ext
    exact Finset.eq_univ_of_card _ (by rw [S.2]; simp)
  rw [Fintype.sum_eq_single (⟨Finset.univ, by simp⟩ : Index n n) (fun S h => absurd (huniq S) h),
    Fintype.sum_eq_single (⟨Finset.univ, by simp⟩ : Index n n) (fun S h => absurd (huniq S) h)]
  let e : Equiv.Perm (Fin n) := (Finset.orderIsoOfFin (Finset.univ : Finset (Fin n)) (by simp)).toEquiv.trans
    (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have : (fun (i j : Fin n) => A ((Finset.orderIsoOfFin (Finset.univ : Finset (Fin n)) (by simp) i : (Finset.univ : Finset (Fin n))) : Fin n)
      ((Finset.orderIsoOfFin (Finset.univ : Finset (Fin n)) (by simp) j : (Finset.univ : Finset (Fin n))) : Fin n)) = (A.submatrix id e).submatrix e id := by
    ext i j; rfl
  rw [this]
  unfold Matrix.permanent
  simp only [Matrix.submatrix_apply, id]
  refine Fintype.sum_equiv ((Equiv.permCongr e)) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp

/-- full degree, given scalar bounds -/
lemma full_case (m : ℕ) (hm : 0 < m) (c : ℝ) (hpb : PB (1 / ((m:ℝ)+1)) c)
    (hsc : ∑ j ∈ Finset.range (m+1+1), ((m+1).choose j : ℝ) * ((1/(m:ℝ))^j * ((1-1/(m:ℝ))/((m:ℝ)+1))^(m+1-j) * ((m+1-j).factorial : ℝ))
      ≤ (1 + c * m / ((m:ℝ)+1)) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)))
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hA : DoublyStochastic A) :
    subpermanents (negativeTransform A) (m+1) ≤ subpermanents A (m+1) := by
  have h1 := transform_upper (by omega : 2 ≤ m+1) A hA (m+1)
  have h2 := per_avg m hm c hpb A hA
  rw [sub_full A]
  refine le_trans ?_ h2
  have e1 : (((m+1:ℕ):ℝ) - 1) = m := by push_cast; ring
  rw [e1] at h1
  simp only [Nat.descFactorial_self] at h1
  have e2 : ((m+1:ℕ):ℝ) = (m:ℝ)+1 := by push_cast; ring
  simp only [e2] at h1
  set S := ∑ j ∈ Finset.range (m+1+1), ((m+1).choose j : ℝ) * ((1/(m:ℝ))^j * ((1-1/(m:ℝ))/((m:ℝ)+1))^(m+1-j) * ((m+1-j).factorial : ℝ)) with hS
  set d := ((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1) with hd
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hF : (0:ℝ) < ((m+1).factorial : ℝ) := by positivity
  set r := fro (A - Jm (m+1)) with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have e3 : ((m+1).factorial : ℝ)^2 / ((m:ℝ)+1)^(m+1) = ((m+1).factorial : ℝ) * d := by rw [hd]; ring
  rw [e3] at h1
  have h3 : ((m+1).factorial : ℝ) * subpermanents (negativeTransform A) (m+1) ≤ ((m+1).factorial : ℝ) * (d + r / m * (S - d)) := by
    refine h1.trans (le_of_eq ?_); ring
  have h4 := le_of_mul_le_mul_left h3 hF
  refine h4.trans ?_
  have h5 : r / m * (S - d) ≤ r / m * (c * m / ((m:ℝ)+1) * d) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  refine (add_le_add_right h5 d).trans (le_of_eq ?_)
  field_simp

lemma scal5 (m : ℕ) (hm : 4 ≤ m) :
    ∑ j ∈ Finset.range (m+1+1), ((m+1).choose j : ℝ) * ((1/(m:ℝ))^j * ((1-1/(m:ℝ))/((m:ℝ)+1))^(m+1-j) * ((m+1-j).factorial : ℝ))
      ≤ (1 + 2/5 * m / ((m:ℝ)+1)) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)) := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  set d := ((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1) with hd
  have hdp : 0 < d := by positivity
  set w := 1 - 1/(m:ℝ) with hw
  have hw2 : w = ((m:ℝ) - 1) / m := by rw [hw]; field_simp
  have hwp : 0 < w := by rw [hw2]; apply div_pos <;> linarith
  set z := ((m:ℝ)+1) / (m - 1) with hz
  have hm1 : (0:ℝ) < m - 1 := by linarith
  have hzp : 0 ≤ z := by positivity
  have h1 : ∀ j ∈ Finset.range (m+1+1), ((m+1).choose j : ℝ) * ((1/(m:ℝ))^j * (w/((m:ℝ)+1))^(m+1-j) * ((m+1-j).factorial : ℝ))
      = d * w^(m+1) * (z^j / (j.factorial : ℝ)) := by
    intro j hj
    have hj' : j ≤ m+1 := by have := Finset.mem_range.1 hj; omega
    have e1 : ((m+1).choose j : ℝ) = ((m+1).factorial : ℝ) / ((j.factorial : ℝ) * ((m+1-j).factorial : ℝ)) := Nat.cast_choose ℝ hj'
    have e2 : w^(m+1) = w^(m+1-j) * w^j := by rw [← pow_add]; congr 1; omega
    have e3 : ((m:ℝ)+1)^(m+1) = ((m:ℝ)+1)^(m+1-j) * ((m:ℝ)+1)^j := by rw [← pow_add]; congr 1; omega
    have e4 : (1/(m:ℝ)) = w * z / ((m:ℝ)+1) := by rw [hw2, hz]; field_simp
    rw [e1, hd, e2, e3, e4, div_pow, div_pow, mul_pow]
    have : ((m+1-j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h2 := Real.sum_le_exp_of_nonneg hzp (m+1+1)
  set y := 1 / ((m:ℝ) - 1) with hy
  have hyp : 0 ≤ y := by positivity
  have h3 : 2 * y / (y + 2) ≤ Real.log (1 + y) := Real.le_log_one_add_of_nonneg hyp
  have h4 : w = Real.exp (-Real.log (1 + y)) := by
    rw [Real.exp_neg, Real.exp_log (by linarith), hw2, hy]; field_simp; ring
  have h5 : w^(m+1) * Real.exp z ≤ Real.exp (((m:ℝ)+1) / ((m-1) * (2*m-1))) := by
    rw [h4, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e5 : ((m:ℝ)+1) / ((m-1) * (2*m-1)) = -(((m:ℝ)+1) * (2 * y / (y+2))) + z := by
      have : (2*(m:ℝ)-1) ≠ 0 := by linarith
      have h7 : y + 2 = (2*m-1)/(m-1) := by rw [hy]; field_simp; ring
      have h8 : 2 * y / (y + 2) = 2 / (2*m-1) := by rw [h7, hy]; field_simp
      have h9 : z = ((m:ℝ)+1) * (2*m-1) / ((m-1) * (2*m-1)) := by rw [hz, mul_div_mul_right _ _ this]
      have h10 : 2 / (2*(m:ℝ)-1) = (m-1) * 2 / ((m-1) * (2*m-1)) := by rw [mul_div_mul_left _ _ hm1.ne']
      rw [h8, h9, h10]; ring
    rw [e5]; push_cast
    nlinarith
  set x := ((m:ℝ)+1) / ((m-1) * (2*m-1)) with hx
  have hB : x * (7*m+5) ≤ 2*m := by
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ (by apply mul_pos <;> linarith)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m - 4) (by linarith : (0:ℝ) ≤ m), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ m - 4) (by linarith : (0:ℝ) ≤ m)) (by linarith : (0:ℝ) ≤ m)]
  have h6 : Real.exp x ≤ 1 + 2/5 * m / ((m:ℝ)+1) := by
    have h8 := Real.add_one_le_exp (-x)
    have h9 : 0 < 1 - x := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h10 : Real.exp x * (1 - x) ≤ 1 := by
      have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x]
    have h11 : 1 ≤ (1 + 2/5 * m / ((m:ℝ)+1)) * (1 - x) := by
      have e : 1 + 2/5 * m / ((m:ℝ)+1) = (7*m+5) / (5*(m+1)) := by field_simp; ring
      rw [e, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    exact le_of_mul_le_mul_right (h10.trans h11) h9
  calc _ ≤ d * w^(m+1) * Real.exp z := by gcongr
    _ = d * (w^(m+1) * Real.exp z) := by ring
    _ ≤ d * (1 + 2/5 * m / ((m:ℝ)+1)) := by gcongr; exact h5.trans h6
    _ = _ := by ring

lemma full5 {n : ℕ} (hn : 5 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) :
    subpermanents (negativeTransform A) n ≤ subpermanents A n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (4:ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
  apply full_case m (by omega) (2/5) _ (scal5 m (by omega)) A hA
  intro a p ha hp
  exact point_bound _ a p ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩ ha hp

lemma per_succ {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    M.permanent = ∑ p, M p 0 * Matrix.permanent (Matrix.of fun i j : Fin n => M (Equiv.swap 0 p i.succ) j.succ) := by
  unfold Matrix.permanent
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ fun σ => ?_
  obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  rw [Fin.prod_univ_succ]
  simp

lemma per1 (M : Matrix (Fin 1) (Fin 1) ℝ) : M.permanent = M 0 0 := by
  rw [Matrix.permanent_unique]; rfl

lemma per2 (M : Matrix (Fin 2) (Fin 2) ℝ) : M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  rw [per_succ, Fin.sum_univ_two, per1, per1]
  have h1 : (Equiv.swap (0 : Fin 2) 1) (Fin.succ (0 : Fin 1)) = 0 := by decide
  simp only [Matrix.of_apply, h1, Equiv.swap_self, Equiv.refl_apply]
  rfl

lemma per3 (M : Matrix (Fin 3) (Fin 3) ℝ) : M.permanent =
   M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) + M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) + M 2 0 * (M 1 1 * M 0 2 + M 0 1 * M 1 2) := by
  rw [per_succ, Fin.sum_univ_three, per2, per2, per2]
  have h1 : (Equiv.swap (0 : Fin 3) 1) (Fin.succ (0 : Fin 2)) = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1) (Fin.succ (1 : Fin 2)) = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 3) 2) (Fin.succ (0 : Fin 2)) = 1 := by decide
  have h4 : (Equiv.swap (0 : Fin 3) 2) (Fin.succ (1 : Fin 2)) = 0 := by decide
  have h5 : Fin.succ (0 : Fin 2) = 1 := rfl
  have h6 : Fin.succ (1 : Fin 2) = 2 := rfl
  have h7 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have h8 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have h9 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have h10 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  simp only [Matrix.of_apply, Equiv.swap_self, Equiv.refl_apply, h5, h6, h7, h8, h9, h10]

lemma per4 (M : Matrix (Fin 4) (Fin 4) ℝ) : M.permanent =
   M 0 0 * Matrix.permanent (Matrix.of fun i j : Fin 3 => M (![1,2,3] i) (![1,2,3] j)) +
   M 1 0 * Matrix.permanent (Matrix.of fun i j : Fin 3 => M (![0,2,3] i) (![1,2,3] j)) +
   M 2 0 * Matrix.permanent (Matrix.of fun i j : Fin 3 => M (![1,0,3] i) (![1,2,3] j)) +
   M 3 0 * Matrix.permanent (Matrix.of fun i j : Fin 3 => M (![1,2,0] i) (![1,2,3] j)) := by
  rw [per_succ, Fin.sum_univ_four]
  have h0 : ∀ j : Fin 3, j.succ = (![1,2,3] j : Fin 4) := by decide
  have h1 : ∀ j : Fin 3, (Equiv.swap (0 : Fin 4) 1) j.succ = (![0,2,3] j : Fin 4) := by decide
  have h2 : ∀ j : Fin 3, (Equiv.swap (0 : Fin 4) 2) j.succ = (![1,0,3] j : Fin 4) := by decide
  have h3 : ∀ j : Fin 3, (Equiv.swap (0 : Fin 4) 3) j.succ = (![1,2,0] j : Fin 4) := by decide
  simp only [h1, h2, h3, Equiv.swap_self, Equiv.refl_apply]
  simp only [h0]

lemma ds_form {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) :
    ZM (A - Jm n) ∧ A = (1:ℝ) • (A - Jm n) + Jm n ∧
    negativeTransform A = (-(1/((n:ℝ)-1))) • (A - Jm n) + Jm n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  refine ⟨⟨?_, ?_⟩, by simp, ?_⟩
  · intro i; simp [Jm, hA.2.1, hn0]
  · intro i; simp [Jm, hA.2.2, hn0]
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Jm, negativeTransform]
    field_simp
    ring

lemma inj2 {n : ℕ} (g : Fin 2 → Fin n) : Function.Injective g ↔ g 0 ≠ g 1 := by
  constructor
  · intro h e
    have := h e
    exact absurd this (by decide)
  · intro h a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h | exact absurd hab.symm h

lemma form_two {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hX : ZM X) :
    Form (fun _ : Fin 2 => X) = fro X := by
  have hg : ∀ i i' : Fin n, gi (Fin.cons i (Fin.cons i' (fun x => x.elim0)) : Fin 2 → Fin n) = 1 - (if i = i' then 1 else 0) := by
    intro i i'
    have h2 : (Fin.cons i (Fin.cons i' (fun x => x.elim0)) : Fin 2 → Fin n) 0 = i := rfl
    have h3 : (Fin.cons i (Fin.cons i' (fun x => x.elim0)) : Fin 2 → Fin n) 1 = i' := rfl
    unfold gi
    by_cases h : i = i'
    · rw [if_neg (fun hh => (inj2 _).1 hh (by rw [h2, h3]; exact h)), if_pos h]; ring
    · rw [if_pos ((inj2 _).2 (by rw [h2, h3]; exact h)), if_neg h]; ring
  have hu : ∀ F : (Fin 0 → Fin n) → ℝ, ∑ f, F f = F (fun x => x.elim0) := by
    intro F
    rw [Fintype.sum_unique]; exact congrArg F (Subsingleton.elim _ _)
  unfold Form
  simp only [sum_fin_cons, hu, hg]
  have hk : ∀ i i' l l' : Fin n, Kr (fun _ : Fin 2 => X) (Fin.cons i (Fin.cons i' (fun x => x.elim0))) (Fin.cons l (Fin.cons l' (fun x => x.elim0))) = X i l * X i' l' := by
    intro i i' l l'
    unfold Kr; rw [Fin.prod_univ_two]; rfl
  simp only [hk]
  have h1 : ∀ i i', ∑ l, ∑ l', (1 - (if i = i' then (1:ℝ) else 0)) * (X i l * X i' l') * (1 - (if l = l' then 1 else 0))
      = - ((1 - (if i = i' then (1:ℝ) else 0)) * ∑ l, X i l * X i' l) := by
    intro i i'
    simp only [mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∑ l, ∑ l', (1 - (if i = i' then (1:ℝ) else 0)) * (X i l * X i' l') = 0 := by
      simp only [← Finset.mul_sum, hX.1]; simp
    simp only [Finset.mul_sum]
    linarith
  simp only [h1]
  have h2 : ∀ i, ∑ i', -((1 - (if i = i' then (1:ℝ) else 0)) * ∑ l, X i l * X i' l) = ∑ l, (X i l)^2 := by
    intro i
    simp only [sub_mul, one_mul, ite_mul, zero_mul, neg_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hX.2]
    simp [sq]
  simp only [h2]
  rfl

lemma small_k {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ 2) :
    subpermanents (negativeTransform A) k ≤ subpermanents A k := by
  obtain ⟨hZ, e1, e2⟩ := ds_form hn A hA
  have hf : (0:ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ hf
  rw [← form_eq_sub, ← form_eq_sub, e2]
  conv_rhs => rw [e1]
  rw [form_expand, form_expand]
  refine Finset.sum_le_sum fun U _ => ?_
  have hc : U.card ≤ k := by simpa using Finset.card_le_univ U
  have hcc : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rcases hcc with h | h | h
  · simp [h]
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h
    rw [form_card_one hn b _ hZ]; simp
  · have hk2 : k = 2 := by omega
    subst hk2
    have hU : U = Finset.univ := Finset.eq_univ_of_card _ (by rw [h]; simp)
    have e3 : Pj U (A - Jm n) = fun _ : Fin 2 => (A - Jm n) := by funext a; simp [Pj, hU]
    rw [e3, form_two _ hZ, h]
    have hr : 0 ≤ fro (A - Jm n) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    apply mul_le_mul_of_nonneg_right _ hr
    rw [neg_sq, one_pow]
    apply pow_le_one₀ (div_nonneg (by norm_num) (by linarith))
    rw [div_le_one (by linarith)]; linarith

lemma row3 (x y z : ℝ) (h : x + y + z = 0) (hx : -(1/3) ≤ x) (hy : -(1/3) ≤ y) (hz : -(1/3) ≤ z) :
    0 ≤ x^2 + y^2 + z^2 + 6 * (x^3 + y^3 + z^3) := by
  have hz' : z = -(x+y) := by linarith
  have key : ∀ x y z : ℝ, x + y + z = 0 → -(1/3) ≤ x → 0 ≤ y * z → 0 ≤ x^2 + y^2 + z^2 + 6 * (x^3 + y^3 + z^3) := by
    intro x y z h hx hyz
    have hx' : x = -(y+z) := by linarith
    have h1 : 0 ≤ (y*z) * (3*x+1) := mul_nonneg hyz (by linarith)
    have : x^2 + y^2 + z^2 + 6 * (x^3 + y^3 + z^3) = 6 * ((y*z)*(3*x+1)) + 2*(y-z)^2 := by rw [hx']; ring
    rw [this]; positivity
  rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2
  · have := key z x y (by linarith) hz (mul_nonneg h1 h2); linarith
  · rcases le_total 0 z with h3 | h3
    · have := key y x z (by linarith) hy (mul_nonneg h1 h3); linarith
    · exact key x y z h hx (mul_nonneg_of_nonpos_of_nonpos h2 h3)
  · rcases le_total 0 z with h3 | h3
    · exact key x y z h hx (mul_nonneg h2 h3)
    · have := key y x z (by linarith) hy (mul_nonneg_of_nonpos_of_nonpos h1 h3); linarith
  · have := key z x y (by linarith) hz (mul_nonneg_of_nonpos_of_nonpos h1 h2); linarith

lemma per3_expand (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : ZM X) (t : ℝ) :
    (t • X + Jm 3).permanent = 2/9 + t^2 * fro X / 6 + t^3 * (2/3 * ∑ i, ∑ j, (X i j)^3) := by
  have r0 := hX.1 0; have r1 := hX.1 1; have c0 := hX.2 0; have c1 := hX.2 1; have c2 := hX.2 2
  simp only [Fin.sum_univ_three] at r0 r1 c0 c1 c2
  have e1 : X 0 2 = -(X 0 0 + X 0 1) := by linarith
  have e2 : X 1 2 = -(X 1 0 + X 1 1) := by linarith
  have e3 : X 2 0 = -(X 0 0 + X 1 0) := by linarith
  have e4 : X 2 1 = -(X 0 1 + X 1 1) := by linarith
  have e5 : X 2 2 = X 0 0 + X 0 1 + X 1 0 + X 1 1 := by linarith
  rw [per3, fro]
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Jm, e1, e2, e3, e4, e5]
  push_cast
  ring

lemma case33 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : DoublyStochastic A) :
    subpermanents (negativeTransform A) 3 ≤ subpermanents A 3 := by
  obtain ⟨hZ, e1, e2⟩ := ds_form (by norm_num) A hA
  rw [sub_full, sub_full, e2]
  conv_rhs => rw [e1]
  rw [per3_expand _ hZ, per3_expand _ hZ]
  have hl : ∀ i j, -(1/3) ≤ (A - Jm 3) i j := fun i j => by
    have := hA.1 i j; simp only [Matrix.sub_apply, Jm]; push_cast; linarith
  have h : ∀ i, 0 ≤ ∑ j, ((A - Jm 3) i j)^2 + 6 * ∑ j, ((A - Jm 3) i j)^3 := by
    intro i
    have h1 := hZ.1 i
    simp only [Fin.sum_univ_three] at h1 ⊢
    exact row3 _ _ _ h1 (hl _ _) (hl _ _) (hl _ _)
  have h2 := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  change 0 ≤ fro (A - Jm 3) + _ at h2
  push_cast
  linarith

lemma sub_codim {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    subpermanents M n = ∑ i, ∑ j, Matrix.permanent (Matrix.of fun a b : Fin n => M (Fin.succAbove i a) (Fin.succAbove j b)) := by
  have hc : ∀ i : Fin (n+1), (Finset.univ.erase i).card = n := fun i => by simp
  have hbij : Function.Bijective (fun i : Fin (n+1) => (⟨Finset.univ.erase i, hc i⟩ : Index (n+1) n)) := by
    constructor
    · intro i j h
      have h1 : Finset.univ.erase i = Finset.univ.erase j := congrArg Subtype.val h
      by_contra hne
      have : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
      rw [← h1] at this; simp at this
    · intro S
      have : (S.val)ᶜ.card = 1 := by rw [Finset.card_compl, S.2]; simp
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 this
      refine ⟨i, Subtype.ext ?_⟩
      have : S.val = ({i} : Finset (Fin (n+1)))ᶜ := by rw [← hi, compl_compl]
      simp only [this]
      ext v; simp
  have he : ∀ (i : Fin (n+1)) (a : Fin n), (((Finset.univ.erase i).orderIsoOfFin (hc i) a : _) : Fin (n+1)) = i.succAbove a := by
    intro i a
    have := Finset.orderEmbOfFin_unique (hc i) (f := i.succAbove) (fun x => by simp [Fin.succAbove_ne]) (Fin.strictMono_succAbove i)
    rw [Finset.coe_orderIsoOfFin_apply, ← this]
  unfold subpermanents
  rw [← Function.Bijective.sum_comp hbij]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Function.Bijective.sum_comp hbij]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [he]
  rfl

lemma low4 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : DoublyStochastic A) :
    0 ≤ fro (A - Jm 4) + 4 * ∑ i, ∑ j, ((A - Jm 4) i j)^3 := by
  unfold fro
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  have h : -(1/4) ≤ (A - Jm 4) i j := by
    have := hA.1 i j; simp only [Matrix.sub_apply, Jm]; push_cast; linarith
  have : ((A - Jm 4) i j)^2 + 4 * ((A - Jm 4) i j)^3 = ((A - Jm 4) i j)^2 * (1 + 4 * (A - Jm 4) i j) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (by linarith)

lemma zm4 (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ZM X) :
    X 0 3 = -(X 0 0 + X 0 1 + X 0 2) ∧ X 1 3 = -(X 1 0 + X 1 1 + X 1 2) ∧ X 2 3 = -(X 2 0 + X 2 1 + X 2 2) ∧
    X 3 0 = -(X 0 0 + X 1 0 + X 2 0) ∧ X 3 1 = -(X 0 1 + X 1 1 + X 2 1) ∧ X 3 2 = -(X 0 2 + X 1 2 + X 2 2) ∧
    X 3 3 = X 0 0 + X 0 1 + X 0 2 + X 1 0 + X 1 1 + X 1 2 + X 2 0 + X 2 1 + X 2 2 := by
  have r0 := hX.1 0; have r1 := hX.1 1; have r2 := hX.1 2
  have c0 := hX.2 0; have c1 := hX.2 1; have c2 := hX.2 2; have c3 := hX.2 3
  simp only [Fin.sum_univ_four] at r0 r1 r2 c0 c1 c2 c3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 2000000 in
lemma per4_expand (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ZM X) (t : ℝ) :
    (t • X + Jm 4).permanent = 3/32 + t^2 * fro X / 16 + t^3 * (∑ i, ∑ j, (X i j)^3) / 6 + t^4 * X.permanent := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := zm4 X hX
  have hJ : ∀ i j, Jm 4 i j = 1/4 := fun i j => by norm_num [Jm]
  rw [per4, per4, fro]
  simp only [per3, Matrix.of_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, e3, e4, e5, e6, e7]
  ring

def s1f (N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := N 0 0 + N 0 1 + N 0 2 + N 1 0 + N 1 1 + N 1 2 + N 2 0 + N 2 1 + N 2 2
def s2f (N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  N 0 0 * (N 1 1 + N 1 2 + N 2 1 + N 2 2) + N 0 1 * (N 1 0 + N 1 2 + N 2 0 + N 2 2) + N 0 2 * (N 1 0 + N 1 1 + N 2 0 + N 2 1)
  + N 1 0 * (N 2 1 + N 2 2) + N 1 1 * (N 2 0 + N 2 2) + N 1 2 * (N 2 0 + N 2 1)

lemma per3_shift (N : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Matrix.permanent (Matrix.of fun a b : Fin 3 => t * N a b + 1/4) = 3/32 + t/8 * s1f N + t^2/4 * s2f N + t^3 * N.permanent := by
  rw [per3, per3, s1f, s2f]
  simp only [Matrix.of_apply]
  ring

set_option maxHeartbeats 2000000 in
lemma t143 (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ZM X) :
    ∑ i : Fin 4, ∑ j : Fin 4, s1f (Matrix.of fun a b : Fin 3 => X (Fin.succAbove i a) (Fin.succAbove j b)) = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := zm4 X hX
  have s0 : ∀ a : Fin 3, (0 : Fin 4).succAbove a = ![1,2,3] a := by decide
  have s1 : ∀ a : Fin 3, (1 : Fin 4).succAbove a = ![0,2,3] a := by decide
  have s2 : ∀ a : Fin 3, (2 : Fin 4).succAbove a = ![0,1,3] a := by decide
  have s3 : ∀ a : Fin 3, (3 : Fin 4).succAbove a = ![0,1,2] a := by decide
  simp only [per3, s1f, s2f, Matrix.of_apply, Fin.sum_univ_four, s0, s1, s2, s3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, e3, e4, e5, e6, e7]
  ring

set_option maxHeartbeats 2000000 in
lemma t243 (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ZM X) :
    ∑ i : Fin 4, ∑ j : Fin 4, s2f (Matrix.of fun a b : Fin 3 => X (Fin.succAbove i a) (Fin.succAbove j b)) = 2 * fro X := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := zm4 X hX
  have s0 : ∀ a : Fin 3, (0 : Fin 4).succAbove a = ![1,2,3] a := by decide
  have s1 : ∀ a : Fin 3, (1 : Fin 4).succAbove a = ![0,2,3] a := by decide
  have s2 : ∀ a : Fin 3, (2 : Fin 4).succAbove a = ![0,1,3] a := by decide
  have s3 : ∀ a : Fin 3, (3 : Fin 4).succAbove a = ![0,1,2] a := by decide
  rw [fro]
  simp only [per3, s1f, s2f, Matrix.of_apply, Fin.sum_univ_four, s0, s1, s2, s3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, e3, e4, e5, e6, e7]
  ring

set_option maxHeartbeats 2000000 in
lemma t343 (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ZM X) :
    ∑ i : Fin 4, ∑ j : Fin 4, Matrix.permanent (Matrix.of fun a b : Fin 3 => X (Fin.succAbove i a) (Fin.succAbove j b)) = 2/3 * ∑ i, ∑ j, (X i j)^3 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := zm4 X hX
  have s0 : ∀ a : Fin 3, (0 : Fin 4).succAbove a = ![1,2,3] a := by decide
  have s1 : ∀ a : Fin 3, (1 : Fin 4).succAbove a = ![0,2,3] a := by decide
  have s2 : ∀ a : Fin 3, (2 : Fin 4).succAbove a = ![0,1,3] a := by decide
  have s3 : ∀ a : Fin 3, (3 : Fin 4).succAbove a = ![0,1,2] a := by decide
  simp only [per3, s1f, s2f, Matrix.of_apply, Fin.sum_univ_four, s0, s1, s2, s3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, e3, e4, e5, e6, e7]
  ring

lemma sub43_expand (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ZM X) (t : ℝ) :
    subpermanents (t • X + Jm 4) 3 = 3/2 + t^2 * fro X / 2 + t^3 * (2/3 * ∑ i, ∑ j, (X i j)^3) := by
  have hJ : ∀ i j, Jm 4 i j = 1/4 := fun i j => by norm_num [Jm]
  rw [sub_codim]
  have key : ∀ i j : Fin 4, Matrix.permanent (Matrix.of fun a b : Fin 3 => (t • X + Jm 4) (Fin.succAbove i a) (Fin.succAbove j b)) =
      3/32 + t/8 * s1f (Matrix.of fun a b : Fin 3 => X (Fin.succAbove i a) (Fin.succAbove j b)) + t^2/4 * s2f (Matrix.of fun a b : Fin 3 => X (Fin.succAbove i a) (Fin.succAbove j b)) + t^3 * Matrix.permanent (Matrix.of fun a b : Fin 3 => X (Fin.succAbove i a) (Fin.succAbove j b)) := by
    intro i j
    rw [← per3_shift]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ, Matrix.of_apply]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [t143 X hX, t243 X hX, t343 X hX]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma case43 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : DoublyStochastic A) :
    subpermanents (negativeTransform A) 3 ≤ subpermanents A 3 := by
  obtain ⟨hZ, e1, e2⟩ := ds_form (by norm_num) A hA
  rw [e2]
  conv_rhs => rw [e1]
  rw [sub43_expand _ hZ, sub43_expand _ hZ]
  have h := low4 A hA
  have hr : 0 ≤ fro (A - Jm 4) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  push_cast
  linarith

lemma case44 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : DoublyStochastic A) :
    subpermanents (negativeTransform A) 4 ≤ subpermanents A 4 := by
  obtain ⟨hZ, e1, e2⟩ := ds_form (by norm_num) A hA
  have hp := per_avg 3 (by norm_num) (2/5) (by
    intro a p ha hp
    exact point_bound _ a p (by norm_num) ha hp) A hA
  rw [sub_full, sub_full, e2]
  have h2 := per4_expand _ hZ 1
  rw [← e1] at h2
  rw [h2] at hp ⊢
  rw [per4_expand _ hZ]
  have h := low4 A hA
  have hr : 0 ≤ fro (A - Jm 4) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  change (1 + 2/5/(((3:ℕ):ℝ)+1) * fro (A - Jm 4)) * _ ≤ _ at hp
  generalize (∑ i, ∑ j, ((A - Jm 4) i j)^3) = C at *
  generalize fro (A - Jm 4) = R at *
  generalize (A - Jm 4).permanent = P at *
  norm_num [Nat.factorial] at hp ⊢
  linarith


lemma scal5x (m : ℕ) (hm : 4 ≤ m) :
    ∑ j ∈ Finset.range (m+1+1), ((m+1).choose j : ℝ) * ((1/(m:ℝ))^j * ((1-1/(m:ℝ))/((m:ℝ)+1))^(m+1-j) * ((m+1-j).factorial : ℝ))
      ≤ Real.exp (((m:ℝ)+1) / ((m-1) * (2*m-1))) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1)) := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  set d := ((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1) with hd
  have hdp : 0 < d := by positivity
  set w := 1 - 1/(m:ℝ) with hw
  have hw2 : w = ((m:ℝ) - 1) / m := by rw [hw]; field_simp
  have hwp : 0 < w := by rw [hw2]; apply div_pos <;> linarith
  set z := ((m:ℝ)+1) / (m - 1) with hz
  have hm1 : (0:ℝ) < m - 1 := by linarith
  have hzp : 0 ≤ z := by positivity
  have h1 : ∀ j ∈ Finset.range (m+1+1), ((m+1).choose j : ℝ) * ((1/(m:ℝ))^j * (w/((m:ℝ)+1))^(m+1-j) * ((m+1-j).factorial : ℝ))
      = d * w^(m+1) * (z^j / (j.factorial : ℝ)) := by
    intro j hj
    have hj' : j ≤ m+1 := by have := Finset.mem_range.1 hj; omega
    have e1 : ((m+1).choose j : ℝ) = ((m+1).factorial : ℝ) / ((j.factorial : ℝ) * ((m+1-j).factorial : ℝ)) := Nat.cast_choose ℝ hj'
    have e2 : w^(m+1) = w^(m+1-j) * w^j := by rw [← pow_add]; congr 1; omega
    have e3 : ((m:ℝ)+1)^(m+1) = ((m:ℝ)+1)^(m+1-j) * ((m:ℝ)+1)^j := by rw [← pow_add]; congr 1; omega
    have e4 : (1/(m:ℝ)) = w * z / ((m:ℝ)+1) := by rw [hw2, hz]; field_simp
    rw [e1, hd, e2, e3, e4, div_pow, div_pow, mul_pow]
    have : ((m+1-j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h2 := Real.sum_le_exp_of_nonneg hzp (m+1+1)
  set y := 1 / ((m:ℝ) - 1) with hy
  have hyp : 0 ≤ y := by positivity
  have h3 : 2 * y / (y + 2) ≤ Real.log (1 + y) := Real.le_log_one_add_of_nonneg hyp
  have h4 : w = Real.exp (-Real.log (1 + y)) := by
    rw [Real.exp_neg, Real.exp_log (by linarith), hw2, hy]; field_simp; ring
  have h5 : w^(m+1) * Real.exp z ≤ Real.exp (((m:ℝ)+1) / ((m-1) * (2*m-1))) := by
    rw [h4, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e5 : ((m:ℝ)+1) / ((m-1) * (2*m-1)) = -(((m:ℝ)+1) * (2 * y / (y+2))) + z := by
      have : (2*(m:ℝ)-1) ≠ 0 := by linarith
      have h7 : y + 2 = (2*m-1)/(m-1) := by rw [hy]; field_simp; ring
      have h8 : 2 * y / (y + 2) = 2 / (2*m-1) := by rw [h7, hy]; field_simp
      have h9 : z = ((m:ℝ)+1) * (2*m-1) / ((m-1) * (2*m-1)) := by rw [hz, mul_div_mul_right _ _ this]
      have h10 : 2 / (2*(m:ℝ)-1) = (m-1) * 2 / ((m-1) * (2*m-1)) := by rw [mul_div_mul_left _ _ hm1.ne']
      rw [h8, h9, h10]; ring
    rw [e5]; push_cast
    nlinarith
  calc _ ≤ d * w^(m+1) * Real.exp z := by gcongr
    _ = d * (w^(m+1) * Real.exp z) := by ring
    _ ≤ d * Real.exp (((m:ℝ)+1) / ((m-1) * (2*m-1))) := by gcongr
    _ = _ := by ring

noncomputable def Bs (s : ℝ) (K : ℕ) (v : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (K+1), (K.choose i : ℝ) * s^i * (1-s)^(K-i) * v i

lemma Bs_succ (s : ℝ) (K : ℕ) (v : ℕ → ℝ) : Bs s (K+1) v = (1-s) * Bs s K v + s * Bs s K (fun i => v (i+1)) := by
  unfold Bs
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range (K+1), ((K+1).choose (i+1) : ℝ) * s^(i+1) * (1-s)^(K+1-(i+1)) * v (i+1) =
      s * ((K.choose i : ℝ) * s^i * (1-s)^(K-i) * v (i+1)) + (K.choose (i+1) : ℝ) * s^(i+1) * (1-s)^(K-i) * v (i+1) := by
    intro i _
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ Finset.range (K+1), (1-s) * ((K.choose i : ℝ) * s^i * (1-s)^(K-i) * v i) =
      ∑ i ∈ Finset.range (K+1), (K.choose (i+1) : ℝ) * s^(i+1) * (1-s)^(K-i) * v (i+1) + (1-s)^(K+1) * v 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => (K.choose (i+1) : ℝ) * s^(i+1) * (1-s)^(K-i) * v (i+1))]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : K - i = (K - (i+1)) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, pow_succ]; ring
    · simp; ring
  rw [h2]
  simp
  ring

lemma Bs_mono_step (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (K : ℕ) (v : ℕ → ℝ) (hv : ∀ i, i ≤ K → v i ≤ v (i+1)) :
    Bs s K v ≤ Bs s (K+1) v := by
  rw [Bs_succ]
  have : Bs s K v ≤ Bs s K (fun i => v (i+1)) := by
    unfold Bs
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 := hv i (by have := Finset.mem_range.1 hi; omega)
    have h3 : 0 ≤ (K.choose i : ℝ) * s^i * (1-s)^(K-i) := by
      have : 0 ≤ 1 - s := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left h2 h3
  nlinarith

lemma Bs_mono (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (N : ℕ) (v : ℕ → ℝ) (hv : ∀ i, i < N → v i ≤ v (i+1)) (K : ℕ) (hK : K ≤ N) :
    Bs s K v ≤ Bs s N v := by
  induction N with
  | zero => rw [Nat.le_zero.1 hK]
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hK with h | h
    · rw [h]
    · exact (ih (fun i hi => hv i (by omega)) (by omega)).trans (Bs_mono_step s h0 h1 N v (fun i hi => hv i (by omega)))

lemma Bs_two (s : ℝ) (K : ℕ) (u : ℕ → ℝ) (h0 : u 0 = 1) (h1 : u 1 = 1) :
    Bs s (K+2) u - 1 = s^2 * (((K:ℝ)+2) * (K+1)) * Bs s K (fun i => (u (i+2) - 1) / (((i:ℝ)+2) * (i+1))) := by
  have e1 : Bs s (K+2) (fun _ => 1) = 1 := by
    unfold Bs
    have := (add_pow s (1-s) (K+2)).symm
    simp only [add_sub_cancel, one_pow] at this
    refine Eq.trans ?_ this
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : Bs s (K+2) u - 1 = Bs s (K+2) (fun i => u i - 1) := by
    conv_lhs => rw [← e1]
    unfold Bs
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  unfold Bs
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, h0, h1, sub_self, mul_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ((K+2).choose (i+1+1) : ℝ) * (((i:ℝ)+2) * (i+1)) = ((K:ℝ)+2) * (K+1) * (K.choose i : ℝ) := by
    have a1 : (K+1+1) * (K+1).choose (i+1) = (K+1+1).choose (i+1+1) * (i+1+1) := Nat.add_one_mul_choose_eq (K+1) (i+1)
    have a2 : (K+1) * K.choose i = (K+1).choose (i+1) * (i+1) := Nat.add_one_mul_choose_eq K i
    have b1 : ((K:ℝ)+1+1) * ((K+1).choose (i+1) : ℝ) = ((K+1+1).choose (i+1+1) : ℝ) * ((i:ℝ)+1+1) := by exact_mod_cast a1
    have b2 : ((K:ℝ)+1) * (K.choose i : ℝ) = ((K+1).choose (i+1) : ℝ) * ((i:ℝ)+1) := by exact_mod_cast a2
    linear_combination (-((i:ℝ)+1)) * b1 - ((K:ℝ)+2) * b2
  have hp : ((i:ℝ)+2) * (i+1) ≠ 0 := by positivity
  have e3 : K + 2 - (i+1+1) = K - i := by omega
  rw [e3, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff hp]
  linear_combination (s^(i+1+1) * (1-s)^(K-i) * (u (i+2) - 1)) * hc

noncomputable def ur (n j : ℕ) : ℝ := (n:ℝ)^j / (n.descFactorial j : ℝ)

lemma ur_succ (n j : ℕ) (hj : j < n) : ur n (j+1) = ur n j * (n / ((n:ℝ) - j)) := by
  unfold ur
  rw [Nat.descFactorial_succ, pow_succ]
  push_cast [Nat.cast_sub hj.le]
  have h1 : (0:ℝ) < (n:ℝ) - j := by have : (j:ℝ) < n := by exact_mod_cast hj
                                    linarith
  have h2 : (n.descFactorial j : ℝ) ≠ 0 := by
    have := Nat.descFactorial_pos.2 hj.le |>.ne'
    exact_mod_cast this
  field_simp

lemma ur_bound (n j : ℕ) (hj : j ≤ n) (hn : 0 < n) : 1 ≤ ur n j ∧ ur n j * (2*n - (j:ℝ)*(j-1)) ≤ 2*n := by
  induction j with
  | zero => simp [ur]
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hjn : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0:ℝ) ≤ j := by positivity
    have h1 : (0:ℝ) < (n:ℝ) - j := by linarith
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [ur_succ n j (by omega)]
    constructor
    · have : 1 ≤ n / ((n:ℝ) - j) := by rw [le_div_iff₀ h1]; linarith
      nlinarith
    · push_cast
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ h1]
      have h3 : 0 ≤ ur n j * n * (j*(j*(j-1))) ∨ j = 0 := by
        rcases Nat.eq_zero_or_pos j with h | h
        · right; exact h
        · left
          have : (1:ℝ) ≤ j := by exact_mod_cast h
          have : 0 ≤ (j:ℝ) - 1 := by linarith
          have : 0 ≤ ur n j := by linarith
          positivity
      rcases h3 with h3 | h3
      · have h4 := mul_le_mul_of_nonneg_right i2 h1.le
        nlinarith
      · subst h3
        have : ur n 0 = 1 := by simp [ur]
        rw [this]; push_cast; nlinarith

lemma vr_mono (n i : ℕ) (hi : i + 2 < n) :
    (ur n (i+2) - 1) / (((i:ℝ)+2) * (i+1)) ≤ (ur n (i+1+2) - 1) / ((((i+1:ℕ):ℝ)+2) * (((i+1:ℕ):ℝ)+1)) := by
  obtain ⟨h1, h2⟩ := ur_bound n (i+2) hi.le (by omega)
  have e : i + 1 + 2 = (i+2) + 1 := by omega
  rw [e, ur_succ n (i+2) hi]
  push_cast at h2 ⊢
  have hin : (i:ℝ) + 2 < n := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := by positivity
  have h3 : (0:ℝ) < (n:ℝ) - (i+2) := by linarith
  generalize ur n (i+2) = r at *
  have e2 : r * (n / ((n:ℝ) - (i+2))) - 1 = (r * n - (n - (i+2))) / ((n:ℝ) - (i+2)) := by field_simp
  rw [e2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (r - 1) * (((n:ℝ) - (i+2)) * (i+3)) ≤ (r * n - (n - (i+2))) * (i+1) := by nlinarith
  have := mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ i+2)
  nlinarith

lemma scal_conv {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n) (s : ℝ) :
    (n.descFactorial k : ℝ) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (s^j * ((1-s)/n)^(k-j) * ((n-j).descFactorial (k-j) : ℝ))
    = Bs s k (ur n) * ((n.descFactorial k : ℝ)^2 / (n:ℝ)^k) := by
  unfold Bs
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
  have hn0 : (n:ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                             exact_mod_cast this
  have h1 : (n.descFactorial k : ℝ) = ((n-j).descFactorial (k-j) : ℝ) * (n.descFactorial j : ℝ) := by
    exact_mod_cast (Nat.descFactorial_mul_descFactorial hjk).symm
  have h2 : (n.descFactorial j : ℝ) ≠ 0 := by
    have := (Nat.descFactorial_pos.2 (hjk.trans hk)).ne'
    exact_mod_cast this
  have h3 : (n:ℝ)^k = (n:ℝ)^(k-j) * (n:ℝ)^j := by rw [← pow_add]; congr 1; omega
  unfold ur
  rw [h3, h1, div_pow]
  field_simp

/-- scalar comparison b_{n,k} <= 5/(4n^2) -/
theorem scal_mid {n : ℕ} (hn : 5 ≤ n) (k : ℕ) (hk3 : 3 ≤ k) (hk : k < n) :
    (n.descFactorial k : ℝ) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((1/((n:ℝ)-1))^j * ((1-1/((n:ℝ)-1))/n)^(k-j) * ((n-j).descFactorial (k-j) : ℝ))
    ≤ (1 + ((n:ℝ)-1) * (5/(4*(n:ℝ)^2) * ((k:ℝ)*(k-1)/(n*(n-1))))) * ((n.descFactorial k : ℝ)^2 / (n:ℝ)^k) := by
  by_cases h7 : n < 7
  · interval_cases n <;> interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.choose]
  have hn7 : (7:ℝ) ≤ n := by exact_mod_cast (by omega : 7 ≤ n)
  have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hs0 : 0 ≤ 1/((n:ℝ)-1) := by positivity
  have hs1 : 1/((n:ℝ)-1) ≤ 1 := by rw [div_le_one hn1]; linarith
  have hD : 0 < (n.descFactorial k : ℝ)^2 / (n:ℝ)^k := by
    have : (0:ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.2 hk.le
    have : (0:ℝ) < n := by linarith
    positivity
  rw [scal_conv (by omega) k hk.le]
  apply mul_le_mul_of_nonneg_right _ hD.le
  set s := 1/((n:ℝ)-1) with hs
  have u0 : ur n 0 = 1 := by simp [ur]
  have u1 : ur n 1 = 1 := by
    have : (n:ℝ) ≠ 0 := by intro h; linarith
    simp [ur, this]
  -- value at k = n
  have hfull : Bs s n (ur n) ≤ 1 + 5/(4*(n:ℝ)^2) * (n-1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have hm : (6:ℝ) ≤ m := by push_cast at hn7; linarith
    have h1 := scal5x m (by omega)
    have h2 := scal_conv (n := m+1) (by omega) (m+1) le_rfl s
    have e1 : s = 1/(m:ℝ) := by rw [hs]; push_cast; ring
    rw [← e1] at h1
    simp only [Nat.descFactorial_self] at h2
    push_cast at h2 ⊢
    set x := ((m:ℝ)+1) / ((m-1) * (2*m-1)) with hx
    have hF : (0:ℝ) < ((m+1).factorial : ℝ) := by positivity
    have hd : (0:ℝ) < ((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1) := by positivity
    have h3 : Bs s (m+1) (ur (m+1)) ≤ Real.exp x := by
      have h4 := mul_le_mul_of_nonneg_left h1 hF.le
      rw [h2] at h4
      have e2 : Bs s (m+1) (ur (m+1)) * (((m+1).factorial : ℝ)^2 / ((m:ℝ)+1)^(m+1)) = Bs s (m+1) (ur (m+1)) * (((m+1).factorial : ℝ) * (((m+1).factorial : ℝ) / ((m:ℝ)+1)^(m+1))) := by ring
      rw [e2, mul_left_comm (((m+1).factorial : ℝ)) (Real.exp x)] at h4
      exact le_of_mul_le_mul_right h4 (by positivity)
    refine h3.trans ?_
    set g := 5/(4*((m:ℝ)+1)^2) * ((m:ℝ)+1-1) with hg
    have hg2 : g = 5*m/(4*((m:ℝ)+1)^2) := by rw [hg]; ring
    have hg0 : 0 ≤ g := by rw [hg2]; positivity
    have hB : x * (1+g) ≤ g := by
      have e3 : 1 + g = (4*((m:ℝ)+1)^2 + 5*m)/(4*((m:ℝ)+1)^2) := by rw [hg2]; field_simp
      rw [e3, hg2, hx, div_mul_div_comm, div_le_div_iff₀ (by apply mul_pos; apply mul_pos <;> linarith; positivity) (by positivity)]
      have : ((m:ℝ)+1) * (4*((m:ℝ)+1)^2 + 5*m) ≤ 5*m*((m-1)*(2*m-1)) := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m - 6) (by linarith : (0:ℝ) ≤ m), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ m - 6) (by linarith : (0:ℝ) ≤ m)) (by linarith : (0:ℝ) ≤ m)]
      have h5 := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 4*((m:ℝ)+1)^2)
      linarith
    have h8 := Real.add_one_le_exp (-x)
    have h9 : 0 < 1 - x := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h10 : Real.exp x * (1 - x) ≤ 1 := by
      have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x]
    exact le_of_mul_le_mul_right (h10.trans (by nlinarith)) h9
  obtain ⟨K, rfl⟩ : ∃ K, k = K+2 := ⟨k-2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  have h1 := Bs_two s K (ur (N+2)) u0 u1
  have h2 := Bs_two s N (ur (N+2)) u0 u1
  have h3 := Bs_mono s hs0 hs1 N (fun i => (ur (N+2) (i+2) - 1) / (((i:ℝ)+2) * (i+1))) (fun i hi => vr_mono (N+2) i (by omega)) K (by omega)
  set BK := Bs s K (fun i => (ur (N+2) (i+2) - 1) / (((i:ℝ)+2) * (i+1)))
  set BN := Bs s N (fun i => (ur (N+2) (i+2) - 1) / (((i:ℝ)+2) * (i+1)))
  push_cast at hfull hn1 hn7 ⊢
  have hN : (0:ℝ) ≤ N := by positivity
  have hK : (0:ℝ) ≤ K := by positivity
  have h4 : s^2 * (((N:ℝ)+2)*(N+1)) * BN ≤ 5/(4*((N:ℝ)+2)^2) * (N+2-1) := by linarith
  have h5 : s^2 * BN ≤ 5/(4*((N:ℝ)+2)^2) / (N+2) := by
    rw [le_div_iff₀ (by linarith)]
    have : (s^2 * BN * ((N:ℝ)+2)) * (N+1) ≤ 5/(4*((N:ℝ)+2)^2) * (N+1) := by
      calc _ = s^2 * (((N:ℝ)+2)*(N+1)) * BN := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    exact le_of_mul_le_mul_right this (by linarith)
  have h6 : s^2 * BK ≤ s^2 * BN := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
  have h8 := mul_le_mul_of_nonneg_left (h6.trans h5) (by positivity : (0:ℝ) ≤ ((K:ℝ)+2)*(K+1))
  have e : ((N:ℝ)+2-1) * (5/(4*((N:ℝ)+2)^2) * (((K:ℝ)+2)*(K+2-1)/((N+2)*(N+2-1)))) = ((K:ℝ)+2)*(K+1) * (5/(4*((N:ℝ)+2)^2) / (N+2)) := by
    have : (N:ℝ)+2-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  linarith


def AS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ S then A i j else 1

noncomputable def Pk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ S : Index n k, prodPoly (AS A S.val)

lemma Pk_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (d) :
    0 ≤ (Pk A k).coeff d := by
  rw [Pk, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun S _ => prodPoly_nonneg _ (fun i j => ?_) d
  unfold AS; split_ifs
  · exact hA i j
  · norm_num

lemma Pk_hom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : (Pk A k).IsHomogeneous n :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => prodPoly_hom _

lemma perm_sum {n : ℕ} (F : (Fin n → Fin n) → ℝ) :
    ∑ τ : Equiv.Perm (Fin n), F τ = ∑ g : Fin n → Fin n, gi g * F g := by
  apply Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
  · intro σ _ τ _ h; exact Equiv.coe_fn_injective h
  · intro σ _; simp
  · intro f _ hf
    unfold gi
    rw [if_neg, zero_mul]
    intro h
    exact hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 h), by simp, rfl⟩
  · intro σ _
    unfold gi
    rw [if_pos σ.injective, one_mul]

lemma fib_le {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (e : Fin k → Fin n)
    (heS : ∀ i ∈ S, ∃ a, e a = i) (heS' : ∀ a, e a ∈ S) (he : Function.Injective e) (Φ : (Fin k → Fin n) → ℝ) (hΦ : ∀ h, 0 ≤ Φ h) :
    ∑ g : Fin n → Fin n, gi g * Φ (fun a => g (e a)) ≤ ((n-k).factorial : ℝ) * ∑ h, gi h * Φ h := by
  classical
  have e1 : ∀ g : Fin n → Fin n, gi g * Φ (fun a => g (e a)) = ∑ h, if (fun a => g (e a)) = h then gi g * Φ h else 0 := by
    intro g; rw [Finset.sum_ite_eq]; simp
  simp only [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hex : ∃ g0 : Fin n → Fin n, Function.Injective g0 ∧ (fun a => g0 (e a)) = h
  · obtain ⟨g0, h0, rfl⟩ := hex
    have h1 := agree_card S g0 h0
    rw [hS, Nat.descFactorial_self] at h1
    have h2 : gi (fun a => g0 (e a)) = 1 := by unfold gi; exact if_pos (h0.comp he)
    rw [h2, one_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 (hΦ _))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : ((fun a => g (e a)) = fun a => g0 (e a)) ↔ ∀ a ∈ S, g0 a = g a := by
      constructor
      · intro hh a ha
        obtain ⟨b, rfl⟩ := heS a ha
        exact (congrFun hh b).symm
      · intro hh; funext a; exact (hh _ (heS' a)).symm
    simp only [this]
    split_ifs <;> simp
  · refine le_trans (le_of_eq ?_) (mul_nonneg (by positivity) (mul_nonneg ?_ (hΦ h)))
    · refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with hh
      · have : gi g = 0 := by
          unfold gi; rw [if_neg]; intro hg; exact hex ⟨g, hg, hh⟩
        rw [this, zero_mul]
      · rfl
    · unfold gi; split_ifs <;> norm_num

lemma Pk_coeff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    (Pk A k).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) ≤ ((n-k).factorial : ℝ) * subpermanents A k := by
  have hf : (0:ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ hf
  rw [mul_left_comm, ← form_eq_sub]
  have e1 : Form (fun _ : Fin k => A) = ∑ f, gi f * ∑ h, gi h * Kr (fun _ : Fin k => A) f h := by
    unfold Form
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [e1, inj_sum, Pk, MvPolynomial.coeff_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [prodPoly_coeff]
  set e : Fin k → Fin n := fun a => ((S.val.orderIsoOfFin S.property a : S.val) : Fin n) with he
  have hinj : Function.Injective e := fun a b hab => (S.val.orderIsoOfFin S.property).injective (Subtype.ext hab)
  have hmem : ∀ a, e a ∈ S.val := fun a => Subtype.property _
  have hsurj : ∀ i ∈ S.val, ∃ a, e a = i := fun i hi => by
    obtain ⟨a, ha⟩ := (S.val.orderIsoOfFin S.property).surjective ⟨i, hi⟩
    exact ⟨a, by rw [he]; simp only [ha]⟩
  have hper : (AS A S.val).permanent = ∑ g : Fin n → Fin n, gi g * ∏ a, A (e a) (g (e a)) := by
    rw [← perm_sum (fun g => ∏ a, A (e a) (g (e a))), ← Matrix.permanent_transpose]
    unfold Matrix.permanent
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.transpose_apply, AS]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    symm
    apply Finset.prod_bij (fun a _ => e a)
    · intro a _; simpa using hmem a
    · intro a _ b _ h; exact hinj h
    · intro i hi
      obtain ⟨a, ha⟩ := hsurj i (by simpa using hi)
      exact ⟨a, Finset.mem_univ _, ha⟩
    · intro a _; rfl
  have h1 := fib_le S.val S.property e hsurj hmem hinj (fun h => ∏ a, A (e a) (h a)) (fun h => Finset.prod_nonneg fun a _ => hA _ _)
  have h2 : ∀ σ : Equiv.Perm (Fin k), ∑ h, gi h * Kr (fun _ : Fin k => A) (fun a => e (σ a)) h = ∑ h : Fin k → Fin n, gi h * ∏ a, A (e a) (h a) := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun h => ?_
    have e3 : (Equiv.arrowCongr σ (Equiv.refl (Fin n))) h = fun a => h (σ.symm a) := rfl
    rw [e3]
    congr 1
    · unfold gi
      have : Function.Injective (fun a => h (σ.symm a)) ↔ Function.Injective h := σ.symm.injective_comp h
      simp only [this]
    · unfold Kr
      refine Fintype.prod_equiv σ _ _ fun a => ?_
      simp
  have h3 : ∑ σ : Equiv.Perm (Fin k), ∑ h, gi h * Kr (fun _ : Fin k => A) (fun a => ((S.val.orderIsoOfFin S.property (σ a) : S.val) : Fin n)) h
      = (k.factorial : ℝ) * ∑ h : Fin k → Fin n, gi h * ∏ a, A (e a) (h a) := by
    rw [Finset.sum_congr rfl (fun σ _ => h2 σ)]
    simp [Fintype.card_perm]
  rw [h3, hper]
  have := mul_le_mul_of_nonneg_left h1 hf.le
  linarith

lemma gl_iter (N : ℕ) : ∀ (p : Polynomial ℂ), (∀ s, p.eval s = 0 → s.re < 0) → N ≤ p.natDegree → p ≠ 0 →
    ∀ s, (Polynomial.derivative^[N] p).eval s = 0 → s.re < 0 := by
  induction N with
  | zero => intro p hp _ _ s hs; exact hp s hs
  | succ N ih =>
    intro p hp hN hp0 s hs
    rw [Function.iterate_succ_apply] at hs
    have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
    have hd0 : Polynomial.derivative p ≠ 0 := by
      intro h
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h
      omega
    refine ih (Polynomial.derivative p) ?_ ?_ hd0 s hs
    · intro t ht
      have h6 := Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg
        ((Polynomial.mem_rootSet).2 ⟨hd0, by simpa using ht⟩)
      have h7 : convexHull ℝ (p.rootSet ℂ) ⊆ {s : ℂ | s.re < 0} := by
        apply convexHull_min
        · intro s hs'
          rw [Polynomial.mem_rootSet] at hs'
          exact hp s (by simpa using hs'.2)
        · exact convex_halfSpace_re_lt 0
      exact h7 h6
    · rw [Polynomial.natDegree_derivative]; omega

lemma esymm_ne {n : ℕ} (k : ℕ) (hk : k ≤ n) (y : Fin n → ℂ) (hy : ∀ i, 0 < (y i).re) :
    ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, y i ≠ 0 := by
  intro h0
  set p : Polynomial ℂ := ∏ i, (Polynomial.X + Polynomial.C (y i)) with hp
  have hmon : p.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
  have hdeg : p.natDegree = n := by
    rw [hp, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]; simp
  have hc : p.coeff (n-k) = 0 := by
    have h1 := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) y (k := n-k) (by simp)
    rw [hp, h1]
    have : (Finset.univ : Finset (Fin n)).card - (n-k) = k := by simp; omega
    rw [this]; exact h0
  have := gl_iter (n-k) p (by
    intro s hs
    rw [hp, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hs
    obtain ⟨i, _, hi⟩ := hs
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hi
    have : s = - y i := by linear_combination hi
    rw [this, Complex.neg_re]; linarith [hy i]) (by omega) hmon.ne_zero 0 (by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, hc]; simp)
  simp at this

lemma Pk_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (z : Fin n → ℂ) :
    MvPolynomial.aeval z (Pk A k) = (∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, ∑ j, (A i j : ℂ) * z j) * (∑ j, z j)^(n-k) := by
  rw [Pk, map_sum, Finset.sum_mul]
  rw [← Finset.sum_subtype (Finset.powersetCard k Finset.univ) (p := fun S : Finset (Fin n) => S.card = k) (by intro S; simp [Finset.mem_powersetCard])
    (fun S => MvPolynomial.aeval z (prodPoly (AS A S)))]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S.card = k := (Finset.mem_powersetCard.1 hS).2
  rw [prodPoly, map_prod]
  have : ∀ i, MvPolynomial.aeval z (∑ j, MvPolynomial.C (AS A S i j) * MvPolynomial.X j) = if i ∈ S then ∑ j, (A i j : ℂ) * z j else ∑ j, z j := by
    intro i
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Complex.coe_algebraMap, AS]
    split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const]
  congr 1
  · refine Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · congr 1
    have : (Finset.univ.filter (fun i => i ∉ S)) = Sᶜ := by ext; simp
    rw [this, Finset.card_compl, hS']; simp

lemma Pk_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (Pk A k) = (∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, ∑ j, A i j * x j) * (∑ j, x j)^(n-k) := by
  have h1 := Pk_aeval A k (fun i => (x i : ℂ))
  rw [aeval_ofReal'] at h1
  exact_mod_cast h1

lemma Pk_hs {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) (k : ℕ) (hk : k ≤ n) : HS (Pk A k) := by
  intro z hz
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [Pk_aeval]
  apply mul_ne_zero
  · apply esymm_ne k hk
    intro i
    rw [Complex.re_sum]
    refine Finset.sum_pos (fun j _ => ?_) hne
    rw [Complex.re_ofReal_mul]
    exact mul_pos (hA i j) (hz j)
  · apply pow_ne_zero
    intro h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum, Complex.zero_re] at h2
    have := Finset.sum_pos (fun j (_ : j ∈ Finset.univ) => hz j) hne
    linarith

/-- written proof (18) -/
lemma poly18 (s : ℝ) (hs : 0 ≤ s) : 0 < 56*s^3 + 59*s^2 - 118*s + 38 := by
  have h1 : 56*s^3 + 59*s^2 - 118*s + 38 = 56*((s - 5/9)^2*(s + 10/9)) + (59*s^2 - 1786/27*s + 13702/729) := by ring
  have h2 : 0 < 59*s^2 - 1786/27*s + 13702/729 := by nlinarith [sq_nonneg (s - 893/1593)]
  have h3 : 0 ≤ 56*((s - 5/9)^2*(s + 10/9)) := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- written proof (13): the numerical slice bound. `D0^2 = d0`, `D^2 = d`, `ch = cosh(R/2)`, `sh = sinh(R/2)`,
`pm = max p_i`, `r^2 = (n-1)/n`. -/
lemma slice_num (n D0 D F ch sh pm r : ℝ) (hn : 5 ≤ n) (hD0 : 0 ≤ D0) (hD : 0 ≤ D)
    (hr0 : 0 ≤ r) (hr : r^2 = (n-1)/n) (hD0r : D0 ≤ r)
    (hch : 1 ≤ ch) (hsh : sh^2 = ch^2 - 1) (hsh0 : 0 ≤ sh) (hpm0 : 0 ≤ pm)
    (hF : 2 * Real.log (1 + 2/n*(ch-1)) ≤ F)
    (hpm : pm ≤ 1/n + r*D) (hroot : D0 ≤ D + Real.sqrt pm * sh) :
    5/(4*n) * D0^2 ≤ F + D^2/2 := by
  have hn0 : 0 < n := by linarith
  set y := 2/n*(ch-1) with hy
  have hy0 : 0 ≤ y := mul_nonneg (by positivity) (by linarith)
  have hlog := Real.le_log_one_add_of_nonneg hy0
  have hF1 : 4*y ≤ F*(y+2) := by
    have h1 : 2*(2*y/(y+2)) ≤ F := by linarith
    have h2 : 2*(2*y/(y+2)) = 4*y/(y+2) := by ring
    rw [h2, div_le_iff₀ (by linarith)] at h1
    exact h1
  have hF0 : 0 ≤ F := by
    by_contra h
    push Not at h
    nlinarith
  by_contra hcon
  push Not at hcon
  have hD0p : 0 < D0 := by
    rcases hD0.eq_or_lt with h | h
    · rw [← h] at hcon
      have := sq_nonneg D
      norm_num at hcon
      linarith
    · exact h
  obtain ⟨s, hs⟩ : ∃ s, D = s * D0 := ⟨D/D0, by field_simp⟩
  have hs0 : 0 ≤ s := by
    by_contra h
    push Not at h
    nlinarith
  have hr1 : r^2 ≤ 1 := by rw [hr, div_le_one hn0]; linarith
  have hd1 : D0^2 ≤ 1 := (pow_le_pow_left₀ hD0 hD0r 2).trans hr1
  have hd0 : 0 < D0^2 := by positivity
  set d := D0^2 with hd
  set w := 5/4 - n*s^2/2 with hw
  have hFw : n * F < d * w := by
    have h1 := mul_lt_mul_of_pos_left hcon hn0
    have h2 : n * (5/(4*n) * d) = 5/4*d := by field_simp
    rw [h2, hs] at h1
    have h3 : (s*D0)^2 = s^2*d := by rw [hd]; ring
    rw [h3] at h1
    rw [hw]; nlinarith
  have hwp : 0 < w := by
    by_contra h
    push Not at h
    have : d*w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le h
    have : 0 ≤ n*F := by positivity
    linarith
  have hw54 : w ≤ 5/4 := by rw [hw]; have : 0 ≤ n*s^2 := by positivity
                            linarith
  have hdw : d*w ≤ 5/4 := by nlinarith
  have hF5 : 5*F ≤ n*F := mul_le_mul_of_nonneg_right hn hF0
  have hF4 : F ≤ 1/4 := by linarith
  have hs1 : s < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ s^2 := by nlinarith
    rw [hw] at hwp
    have h5 : 5*1 ≤ n*s^2 := mul_le_mul hn this (by norm_num) hn0.le
    linarith
  have hyF : y ≤ 8/15*F := by
    have : y*F ≤ y*(1/4) := mul_le_mul_of_nonneg_left hF4 hy0
    linarith
  have hc1 : ch - 1 ≤ 4/15*(d*w) := by
    have h1 : n*y = 2*(ch-1) := by rw [hy]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hyF hn0.le
    linarith
  have hsh2 : sh^2 ≤ 28/45*(d*w) := by
    have h1 : sh^2 = (ch-1)^2 + 2*(ch-1) := by rw [hsh]; ring
    have h2 : (ch-1)^2 ≤ (4/15*(d*w))^2 := by
      apply pow_le_pow_left₀ (by linarith) hc1
    have h3 : (d*w)^2 ≤ 5/4*(d*w) := by
      have : 0 ≤ d*w := by positivity
      nlinarith
    rw [h1]; nlinarith
  have hpm2 : n*pm ≤ 1 + (n-1)*s := by
    have h1 : r*D ≤ s*r^2 := by
      have := mul_le_mul_of_nonneg_left hD0r (mul_nonneg hr0 hs0)
      rw [hs]; linarith
    rw [hr] at h1
    have h2 := mul_le_mul_of_nonneg_left (hpm.trans (add_le_add_right h1 (1/n))) hn0.le
    have h3 : n*(1/n + s*((n-1)/n)) = 1 + (n-1)*s := by field_simp
    linarith
  have hm : d*(1-s)^2 ≤ pm*sh^2 := by
    have h1 : D0*(1-s) ≤ Real.sqrt pm * sh := by rw [hs] at hroot; linarith
    have h2 : 0 ≤ D0*(1-s) := mul_nonneg hD0 (by linarith)
    have h3 := pow_le_pow_left₀ h2 h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hpm0] at h3
    exact h3
  have hm2 : n*(d*(1-s)^2) ≤ (1+(n-1)*s)*(28/45*(d*w)) := by
    calc n*(d*(1-s)^2) ≤ n*(pm*sh^2) := mul_le_mul_of_nonneg_left hm hn0.le
      _ = (n*pm)*sh^2 := by ring
      _ ≤ _ := mul_le_mul hpm2 hsh2 (sq_nonneg _) (by nlinarith)
  have hm3 : n*(1-s)^2 ≤ (1+(n-1)*s)*(28/45*w) := by
    have : d*(n*(1-s)^2) ≤ d*((1+(n-1)*s)*(28/45*w)) := by linarith
    exact le_of_mul_le_mul_left this hd0
  have hp := poly18 s hs0
  have hq : 0 ≤ s^2*(1-s) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ s^3 := by positivity
  -- n(1-s)^2 - (28/45)(1+(n-1)s) w  = n*[...]
  have e : n*(1-s)^2 - (1+(n-1)*s)*(28/45*w) = n*((1-s)^2 - 28/45*(5/4*s - s^2*(1-s)/2)) - 28/45*(5/4)*(1-s) + 28/45*(n^2*s^3/2) := by
    rw [hw]; ring
  have e5 : 5*((1-s)^2 - 28/45*(5/4*s - s^2*(1-s)/2)) - 28/45*(5/4)*(1-s) + 28/45*(25*s^3/2) = 5*((56*s^3 + 59*s^2 - 118*s + 38)/45) + 0 := by
    ring
  have hT : 0 ≤ 28/45*(5/4)*(1-s) := mul_nonneg (by norm_num) (by linarith)
  have key : 0 < n*((1-s)^2 - 28/45*(5/4*s - s^2*(1-s)/2)) - 28/45*(5/4)*(1-s) + 28/45*(n^2*s^3/2) := by
    have h5 : 0 < 5*((1-s)^2 - 28/45*(5/4*s - s^2*(1-s)/2)) - 28/45*(5/4)*(1-s) + 28/45*(25*s^3/2) := by rw [e5]; linarith
    -- multiply by n/5 and use n ≥ 5
    have h6 := mul_pos (by positivity : 0 < n/5) h5
    have h7 : 0 ≤ (n/5 - 1)*(28/45*(5/4)*(1-s)) := mul_nonneg (by linarith) hT
    have h8 : 0 ≤ 28/45*(s^3/2)*(n*(n-5)) := mul_nonneg (by positivity) (mul_nonneg hn0.le (by linarith))
    have h9 : n*((1-s)^2 - 28/45*(5/4*s - s^2*(1-s)/2)) - 28/45*(5/4)*(1-s) + 28/45*(n^2*s^3/2)
        = n/5*(5*((1-s)^2 - 28/45*(5/4*s - s^2*(1-s)/2)) - 28/45*(5/4)*(1-s) + 28/45*(25*s^3/2))
          + (n/5 - 1)*(28/45*(5/4)*(1-s)) + 28/45*(s^3/2)*(n*(n-5)) := by ring
    rw [h9]; linarith
  linarith

/-- written proof (12) -/
lemma pmax_bound {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℝ) (hs : ∑ i, p i = 1) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r^2 = ((n:ℝ)-1)/n) (i : Fin n) :
    p i ≤ 1/n + r * Real.sqrt (∑ j, (p j - 1/n)^2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set d := ∑ j, (p j - 1/n)^2 with hd
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h0 : ∑ j, (p j - 1/n) = 0 := by
    rw [Finset.sum_sub_distrib, hs]; simp; field_simp; ring
  have h1 : (p i - 1/n) + ∑ j ∈ Finset.univ.erase i, (p j - 1/n) = 0 := by
    rw [Finset.add_sum_erase _ (fun j => p j - 1/(n:ℝ)) (Finset.mem_univ i)]; exact h0
  have h2 : (p i - 1/n)^2 + ∑ j ∈ Finset.univ.erase i, (p j - 1/n)^2 = d :=
    Finset.add_sum_erase _ (fun j => (p j - 1/(n:ℝ))^2) (Finset.mem_univ i)
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => p j - 1/(n:ℝ))
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one] at h3
  have h4 : ∑ j ∈ Finset.univ.erase i, (p j - 1/(n:ℝ)) = -(p i - 1/n) := by linarith
  have h5 : ∑ j ∈ Finset.univ.erase i, (p j - 1/(n:ℝ))^2 = d - (p i - 1/n)^2 := by linarith
  rw [h4, h5, neg_sq] at h3
  have h6 : (p i - 1/n)^2 ≤ (r * Real.sqrt d)^2 := by
    rw [mul_pow, Real.sq_sqrt hd0, hr, div_mul_eq_mul_div, le_div_iff₀ hn0]
    linarith
  have h7 := abs_le_of_sq_le_sq h6 (mul_nonneg hr0 (Real.sqrt_nonneg _))
  linarith [(le_abs_self (p i - 1/(n:ℝ))).trans h7]

/-- triangle inequality in coordinates -/
lemma l2_tri {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (∑ i, (u i + v i)^2) ≤ Real.sqrt (∑ i, (u i)^2) + Real.sqrt (∑ i, (v i)^2) := by
  have hu : 0 ≤ ∑ i, (u i)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  have e : ∑ i, (u i + v i)^2 = ∑ i, (u i)^2 + 2 * ∑ i, u i * v i + ∑ i, (v i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-- written proof (11): likelihood ratios in [l, l E^2] -/
lemma lik_bound {n : ℕ} (c : ℝ) (p p0 : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hs0 : ∑ i, p0 i = 1)
    (l E pm : ℝ) (hE : 1 ≤ E) (h1 : ∀ i, l * p i ≤ p0 i) (h2 : ∀ i, p0 i ≤ l * E^2 * p i) (hpm : ∀ i, p i ≤ pm) (hpm0 : 0 ≤ pm) :
    Real.sqrt (∑ i, (p0 i - c)^2) ≤ Real.sqrt (∑ i, (p i - c)^2) + Real.sqrt pm * ((E - 1/E)/2) := by
  have hE0 : 0 < E := by linarith
  have hsh : 0 ≤ (E - 1/E)/2 := by
    have : 1/E ≤ 1 := by rw [div_le_one hE0]; exact hE
    linarith
  have key : ∑ i, (p0 i - p i)^2 ≤ pm * ((E - 1/E)/2)^2 := by
    have a1 : ∀ i, (p0 i - p i)^2 ≤ pm * ((l*E^2 + l) * p0 i - l*(l*E^2) * p i - 2 * p0 i + p i) := by
      intro i
      have b1 : 0 ≤ (p0 i - l * p i) * (l * E^2 * p i - p0 i) := mul_nonneg (by linarith [h1 i]) (by linarith [h2 i])
      -- (p0)^2 <= (l E^2 + l) p0 p - l^2 E^2 p^2
      have b2 : (p0 i - p i)^2 ≤ p i * ((l*E^2 + l) * p0 i - l*(l*E^2) * p i - 2 * p0 i + p i) := by nlinarith
      have b3 : 0 ≤ (l*E^2 + l) * p0 i - l*(l*E^2) * p i - 2 * p0 i + p i := by
        by_contra h
        push Not at h
        have := mul_neg_of_pos_of_neg (hp i) h
        have := sq_nonneg (p0 i - p i)
        linarith
      exact b2.trans (mul_le_mul_of_nonneg_right (hpm i) b3)
    refine (Finset.sum_le_sum fun i _ => a1 i).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hpm0
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs, hs0]
    have : ((E - 1/E)/2)^2 - ((l*E^2 + l) * 1 - l*(l*E^2) * 1 - 2 * 1 + 1) = (l*E - (E + 1/E)/2)^2 := by
      field_simp; ring
    have := sq_nonneg (l*E - (E + 1/E)/2)
    linarith
  have h3 := l2_tri (fun i => p i - c) (fun i => p0 i - p i)
  have e : ∀ i, (p i - c) + (p0 i - p i) = p0 i - c := fun i => by ring
  simp only [e] at h3
  refine h3.trans (add_le_add_right ?_ _)
  calc _ ≤ Real.sqrt (pm * ((E - 1/E)/2)^2) := Real.sqrt_le_sqrt key
    _ = _ := by rw [Real.sqrt_mul hpm0, Real.sqrt_sq hsh]

/-- written proof (10)-(13),(19) from root data: `lam` roots at x, `lam0` roots at 1, both paired. -/
lemma slice_core (n : ℕ) (hn : 5 ≤ n) (H0 K u v E : ℝ) (lam lam0 : Fin n → ℝ) (hK : 0 < K)
    (hu : 0 < u) (hE : 1 ≤ E) (hv : v = u * E^2) (hl : ∀ i, 0 < lam i) (hl0 : ∀ i, 0 < lam0 i)
    (h1 : ∀ i, u * lam0 i ≤ lam i) (h2 : ∀ i, lam i ≤ v * lam0 i) (hs0 : ∑ i, 1 / (1 + lam0 i) = 1)
    (hcap : ∀ t : ℝ, 0 < t → K * t * (1 + 2/n*((E + 1/E)/2 - 1))^2 ≤ H0 * ∏ i, (1 + t / lam i)) :
    K * Real.exp (((n:ℝ) - 1) * Real.log (1 - 1/n)) * Real.exp (5/(4*n) * ∑ i, (1 / (1 + lam0 i) - 1/n)^2) ≤ H0 * ∑ i, 1 / lam i := by
  have hn5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hE0 : 0 < E := by linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t, ht, hts⟩ := exists_balance n (by omega) (fun _ => 1) lam (fun _ => one_pos) hl
  simp only [one_mul] at hts
  set p : Fin n → ℝ := fun i => t / (lam i + t) with hpdef
  set p0 : Fin n → ℝ := fun i => 1 / (1 + lam0 i) with hp0def
  have hlt : ∀ i, 0 < lam i + t := fun i => by linarith [hl i]
  have hl1 : ∀ i, 0 < 1 + lam0 i := fun i => by linarith [hl0 i]
  have hp : ∀ i, 0 < p i ∧ p i < 1 := fun i => ⟨div_pos ht (hlt i), (div_lt_one (hlt i)).2 (by linarith [hl i])⟩
  have hp0 : ∀ i, 0 < p0 i ∧ p0 i < 1 := fun i => ⟨div_pos one_pos (hl1 i), (div_lt_one (hl1 i)).2 (by linarith [hl0 i])⟩
  have hut : u ≤ t := by
    by_contra h
    push Not at h
    have : ∑ i, p i < ∑ i, p0 i := Finset.sum_lt_sum_of_nonempty hne fun i _ => by
      simp only [hpdef, hp0def]
      rw [div_lt_div_iff₀ (hlt i) (hl1 i)]
      nlinarith [h1 i, hl0 i, mul_lt_mul_of_pos_right h (hl0 i)]
    rw [hts, hs0] at this; exact lt_irrefl _ this
  have htv : t ≤ v := by
    by_contra h
    push Not at h
    have : ∑ i, p0 i < ∑ i, p i := Finset.sum_lt_sum_of_nonempty hne fun i _ => by
      simp only [hpdef, hp0def]
      rw [div_lt_div_iff₀ (hl1 i) (hlt i)]
      nlinarith [h2 i, hl0 i, mul_lt_mul_of_pos_right h (hl0 i)]
    rw [hts, hs0] at this; exact lt_irrefl _ this
  have r1 : ∀ i, u / t * p i ≤ p0 i := fun i => by
    have : u / t * p i = u / (lam i + t) := by simp only [hpdef]; field_simp
    rw [this]; simp only [hp0def]
    rw [div_le_div_iff₀ (hlt i) (hl1 i)]; linarith [h1 i]
  have r2 : ∀ i, p0 i ≤ u / t * E^2 * p i := fun i => by
    have : u / t * E^2 * p i = v / (lam i + t) := by rw [hv]; simp only [hpdef]; field_simp
    rw [this]; simp only [hp0def]
    rw [div_le_div_iff₀ (hl1 i) (hlt i)]; linarith [h2 i]
  set r := Real.sqrt (((n:ℝ)-1)/n) with hrdef
  have hr : r^2 = ((n:ℝ)-1)/n := Real.sq_sqrt (div_nonneg (by linarith) hn0.le)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set d := ∑ i, (p i - 1/n)^2 with hd
  set d0 := ∑ i, (p0 i - 1/n)^2 with hd0
  have hdn : 0 ≤ d := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hd0n : 0 ≤ d0 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpm := pmax_bound (by omega) p hts r hr0 hr
  have hpm0 : 0 ≤ 1/n + r * Real.sqrt d := by positivity
  have hlik := lik_bound (1/n) p p0 (fun i => (hp i).1) hts hs0 (u/t) E _ hE r1 r2 hpm hpm0
  have hd0r : Real.sqrt d0 ≤ r := by
    apply Real.sqrt_le_sqrt
    have e : d0 = ∑ i, (p0 i)^2 - 1/n := by
      have : ∀ i, (p0 i - 1/n)^2 = (p0 i)^2 - 2/n * p0 i + 1/n^2 := fun i => by ring
      rw [hd0]; simp only [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs0]
      simp; field_simp; ring
    have h3 : ∑ i, (p0 i)^2 ≤ ∑ i, p0 i := Finset.sum_le_sum fun i _ => by nlinarith [(hp0 i).1, (hp0 i).2]
    rw [hs0] at h3
    have : ((n:ℝ)-1)/n = 1 - 1/n := by field_simp
    rw [e, this]; linarith
  have hE1 : 1/E ≤ 1 := by rw [div_le_one hE0]; exact hE
  have hch : 1 ≤ (E + 1/E)/2 := by
    have : (E + 1/E)/2 - 1 = (E-1)^2/(2*E) := by field_simp; ring
    have : 0 ≤ (E-1)^2/(2*E) := by positivity
    linarith
  set y := 1 + 2/n*((E + 1/E)/2 - 1) with hy
  have hy1 : 0 < y := by
    have : 0 ≤ 2/n*((E + 1/E)/2 - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hnum := slice_num n (Real.sqrt d0) (Real.sqrt d) (2 * Real.log y) ((E + 1/E)/2) ((E - 1/E)/2) _ r hn5
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hr0 hr hd0r hch (by field_simp; ring) (by linarith) hpm0 le_rfl le_rfl hlik
  rw [Real.sq_sqrt hd0n, Real.sq_sqrt hdn] at hnum
  have hent := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ent_lower (1/n) (p i) ⟨by positivity, by rw [div_lt_one hn0]; linarith⟩ (hp i)
  have e1 : ∑ i, ((1 - 1/(n:ℝ)) * Real.log (1 - 1/n) - (1 + Real.log (1 - 1/n)) * (p i - 1/n) + (p i - 1/n)^2/2) = ((n:ℝ)-1) * Real.log (1 - 1/n) + d/2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hts, ← Finset.sum_div, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h9 : (n:ℝ) * (1/n) = 1 := by field_simp
    rw [hd]
    linear_combination (- Real.log (1 - 1/n) + (1 + Real.log (1 - 1/n))) * h9
  rw [e1] at hent
  have ham := slice_amgm n p hp hts
  have e2 : (∏ i, (1 - p i)) * ∏ i, (1 + t / lam i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    have := (hl i).ne'; have := (hlt i).ne'
    simp only [hpdef]; field_simp; ring
  have e3 : ∑ i, p i / (1 - p i) = t * ∑ i, 1 / lam i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : 1 - p i = lam i / (lam i + t) := by have := (hlt i).ne'; simp only [hpdef]; field_simp; ring
    have := (hl i).ne'; have := (hlt i).ne'
    rw [h3]; simp only [hpdef]; field_simp
  have hq : 0 < ∏ i, (1 - p i) := Finset.prod_pos fun i _ => by linarith [(hp i).2]
  have hS : 0 < ∑ i, 1 / lam i := Finset.sum_pos (fun i _ => div_pos one_pos (hl i)) hne
  have h5 : Real.exp (((n:ℝ) - 1) * Real.log (1 - 1/n)) * Real.exp (5/(4*n) * d0) ≤ y^2 * ((∏ i, (1 - p i)) * (t * ∑ i, 1 / lam i)) := by
    have : y^2 = Real.exp (2 * Real.log y) := by
      rw [two_mul, Real.exp_add, Real.exp_log hy1, sq]
    rw [← e3]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ham (sq_nonneg y))
    rw [this, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc _ = K * (Real.exp (((n:ℝ) - 1) * Real.log (1 - 1/n)) * Real.exp (5/(4*n) * d0)) := by ring
    _ ≤ K * (y^2 * ((∏ i, (1 - p i)) * (t * ∑ i, 1 / lam i))) := mul_le_mul_of_nonneg_left h5 hK.le
    _ = (K * t * y^2) * ((∏ i, (1 - p i)) * ∑ i, 1 / lam i) := by ring
    _ ≤ (H0 * ∏ i, (1 + t / lam i)) * ((∏ i, (1 - p i)) * ∑ i, 1 / lam i) := mul_le_mul_of_nonneg_right (hcap t ht) (by positivity)
    _ = H0 * ((∏ i, (1 - p i)) * ∏ i, (1 + t / lam i)) * ∑ i, 1 / lam i := by ring
    _ = _ := by rw [e2, mul_one]

noncomputable def Es {ι K : Type*} [DecidableEq ι] [CommSemiring K] (k : ℕ) (s : Finset ι) (y : ι → K) : K :=
  ∑ S ∈ s.powersetCard k, ∏ i ∈ S, y i

lemma Es_zero {ι K : Type*} [DecidableEq ι] [CommSemiring K] (s : Finset ι) (y : ι → K) : Es 0 s y = 1 := by
  simp [Es]

lemma Es_insert {ι K : Type*} [DecidableEq ι] [CommSemiring K] (k : ℕ) (s : Finset ι) (a : ι) (ha : a ∉ s) (y : ι → K) :
    Es (k+1) (insert a s) y = Es (k+1) s y + y a * Es k s y := by
  unfold Es
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_insert]
      exact fun h => ha ((Finset.mem_powersetCard.1 hS).1 h)
    · intro S hS T hT h
      have h1 : a ∉ S := fun h => ha ((Finset.mem_powersetCard.1 hS).1 h)
      have h2 : a ∉ T := fun h => ha ((Finset.mem_powersetCard.1 hT).1 h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
      exact congrArg (fun U => U.erase a) h
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 hS'
    exact ha ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self a T))

lemma Es_erase {ι K : Type*} [DecidableEq ι] [CommSemiring K] (k : ℕ) (s : Finset ι) (a : ι) (ha : a ∈ s) (y : ι → K) :
    Es (k+1) s y = Es (k+1) (s.erase a) y + y a * Es k (s.erase a) y := by
  conv_lhs => rw [← Finset.insert_erase ha]
  exact Es_insert k _ a (Finset.notMem_erase a s) y

lemma Es_sum {ι K : Type*} [DecidableEq ι] [Field K] (k : ℕ) (s : Finset ι) (y : ι → K) :
    ((k:K)+1) * Es (k+1) s y = ∑ a ∈ s, y a * Es k (s.erase a) y := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have : Finset.powersetCard (k+1) (∅:Finset ι) = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
    simp [Es, this]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.erase_insert hb, Es_insert k s b hb]
    cases k with
    | zero =>
      have := ih 0
      simp only [Es_zero] at this ⊢
      linear_combination this
    | succ k =>
      have e : ∀ a ∈ s, y a * Es (k+1) ((insert b s).erase a) y = y a * Es (k+1) (s.erase a) y + y b * (y a * Es k (s.erase a) y) := by
        intro a ha
        have hab : b ≠ a := fun h => hb (h ▸ ha)
        rw [Finset.erase_insert_of_ne hab, Es_insert k _ b (fun h => hb (Finset.mem_of_mem_erase h))]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih k, ← ih (k+1)]
      push_cast; ring

lemma Es_pos {ι : Type*} [DecidableEq ι] (k : ℕ) (s : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 < y i) (hk : k ≤ s.card) :
    0 < Es k s y := by
  unfold Es
  refine Finset.sum_pos (fun S hS => Finset.prod_pos fun i hi => hy i ((Finset.mem_powersetCard.1 hS).1 hi)) ?_
  exact Finset.powersetCard_nonempty.2 hk

lemma Es_im {ι : Type*} [DecidableEq ι] (y : ι → ℂ) (k : ℕ) : ∀ (s : Finset ι), (∀ i ∈ s, 0 < (y i).im) → k ≤ s.card →
    Es k s y ≠ 0 ∧ ∀ j, k = j+1 → 0 < (Es (j+1) s y / Es j s y).im := by
  induction k with
  | zero => intro s _ _; refine ⟨by simp [Es_zero], fun j hj => by omega⟩
  | succ k ih =>
    intro s hs hk
    have h0 := (ih s hs (by omega)).1
    have hinv : ∀ z : ℂ, 0 < z.im → 0 < (-z⁻¹).im := by
      intro z hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      rw [Complex.neg_im, Complex.inv_im]
      have := Complex.normSq_pos.2 hz0
      have : 0 < z.im / Complex.normSq z := div_pos hz this
      rw [neg_div, neg_neg]; exact this
    have hterm : ∀ a ∈ s, 0 < (y a * Es k (s.erase a) y / Es k s y).im := by
      intro a ha
      have hya := hs a ha
      have hya0 : y a ≠ 0 := by intro h; rw [h] at hya; simp at hya
      cases k with
      | zero => simpa [Es_zero] using hya
      | succ j =>
        have hc : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
        obtain ⟨g1, g2⟩ := ih (s.erase a) (fun i hi => hs i (Finset.mem_of_mem_erase hi)) (by omega)
        have g3 := g2 j rfl
        have g4 : Es j (s.erase a) y ≠ 0 := by intro h; rw [h] at g3; simp at g3
        have e := Es_erase j s a ha y
        have h5 : y a * Es (j+1) (s.erase a) y / Es (j+1) s y = -((-(y a)⁻¹ + -(Es (j+1) (s.erase a) y / Es j (s.erase a) y)⁻¹)⁻¹) := by
          rw [e] at h0 ⊢
          have h6 : (-(y a)⁻¹ + -(Es (j+1) (s.erase a) y / Es j (s.erase a) y)⁻¹) = -((Es (j+1) (s.erase a) y + y a * Es j (s.erase a) y) / (y a * Es (j+1) (s.erase a) y)) := by
            field_simp; ring
          rw [h6, inv_neg, neg_neg, inv_div]
        rw [h5]
        apply hinv
        rw [Complex.add_im]
        exact add_pos (hinv _ hya) (hinv _ g3)
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    have h7 : 0 < (Es (k+1) s y / Es k s y).im := by
      have h8 : Es (k+1) s y / Es k s y = (((1:ℝ)/((k:ℝ)+1) : ℝ) : ℂ) * ∑ a ∈ s, y a * Es k (s.erase a) y / Es k s y := by
        have hk1 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        rw [← Finset.sum_div, ← Es_sum]; push_cast; field_simp
      rw [h8, Complex.im_ofReal_mul, Complex.im_sum]
      exact mul_pos (by positivity) (Finset.sum_pos hterm hne)
    refine ⟨fun h => by rw [h] at h7; simp at h7, fun j hj => ?_⟩
    obtain rfl : k = j := by omega
    exact h7

lemma sorted_of_arctan {n : ℕ} (l l' : Fin n → ℝ) (hl : Monotone l) (hl' : Monotone l')
    (h : ∀ T ε : ℝ, 0 < ε → ∑ i, Real.arctan ((T + l i)/ε) ≤ ∑ i, Real.arctan ((T + l' i)/ε)) (i : Fin n) : l i ≤ l' i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ : ∃ M, M = (l i + l' i)/2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (l i - l' i)/2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hlim : Filter.Tendsto (fun x : ℝ => ((n:ℝ)+1) * Real.arctan x) Filter.atTop (nhds (((n:ℝ)+1) * (Real.pi/2))) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul _
  have hlt : ((n:ℝ)-1) * (Real.pi/2) < ((n:ℝ)+1) * (Real.pi/2) := by nlinarith [Real.pi_pos]
  obtain ⟨X, hX1, hX2⟩ := ((hlim.eventually (lt_mem_nhds hlt)).and (Filter.eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = δ / X := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact div_pos hδ0 hX2
  have key := h (-M) ε hε
  have hXe : X * ε = δ := by rw [hεd]; field_simp
  have b1 : ∑ j, (if j < i then -(Real.pi/2) else Real.arctan X) ≤ ∑ j, Real.arctan ((-M + l j)/ε) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact (Real.neg_pi_div_two_lt_arctan _).le
    · apply Real.arctan_strictMono.monotone
      rw [le_div_iff₀ hε, hXe]
      have := hl (not_lt.1 hj); linarith
  have b2 : ∑ j, Real.arctan ((-M + l' j)/ε) ≤ ∑ j, (if j ≤ i then -Real.arctan X else Real.pi/2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · rw [← Real.arctan_neg]
      apply Real.arctan_strictMono.monotone
      rw [div_le_iff₀ hε, neg_mul, hXe]
      have := hl' hj; linarith
    · exact (Real.arctan_lt_pi_div_two _).le
  have b3 := b1.trans (key.trans b2)
  have c1 : ∑ j : Fin n, (if j < i then -(Real.pi/2) else Real.arctan X) = -((i:ℕ):ℝ) * (Real.pi/2) + ((n:ℝ) - (i:ℕ)) * Real.arctan X := by
    have : ∀ j : Fin n, (if j < i then -(Real.pi/2) else Real.arctan X) = Real.arctan X + (if j < i then -(Real.pi/2) - Real.arctan X else 0) := fun j => by split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    have : (Finset.univ.filter (fun j => j < i)).card = (i:ℕ) := by
      rw [← Fin.card_Iio i]; congr 1; ext j; simp
    rw [this]; simp; ring
  have c2 : ∑ j : Fin n, (if j ≤ i then -Real.arctan X else Real.pi/2) = -((i:ℕ)+1:ℝ) * Real.arctan X + ((n:ℝ) - (i:ℕ) - 1) * (Real.pi/2) := by
    have : ∀ j : Fin n, (if j ≤ i then -Real.arctan X else Real.pi/2) = Real.pi/2 + (if j ≤ i then -(Real.pi/2) - Real.arctan X else 0) := fun j => by split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    have : (Finset.univ.filter (fun j => j ≤ i)).card = (i:ℕ)+1 := by
      rw [← Fin.card_Iic i]; congr 1; ext j; simp
    rw [this]; simp; ring
  rw [c1, c2] at b3
  nlinarith

lemma sorted_exists (M : Multiset ℝ) (n : ℕ) (h : Multiset.card M = n) : ∃ l : Fin n → ℝ, Monotone l ∧ M = Finset.univ.val.map l := by
  subst h
  let f : Fin (M.sort (· ≤ ·)).length → ℝ := (M.sort (· ≤ ·)).get
  have hlen : (M.sort (· ≤ ·)).length = Multiset.card M := Multiset.length_sort _
  have hf : Monotone f := by
    have := Multiset.pairwise_sort M (· ≤ ·)
    rw [List.pairwise_iff_get] at this
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact this i j h
    · rw [h]
  have hM : M = Finset.univ.val.map f := by
    have : (Finset.univ : Finset (Fin (M.sort (· ≤ ·)).length)).val.map f = (M.sort (· ≤ ·) : Multiset ℝ) := by
      rw [Fin.univ_val_map, List.ofFn_get]
    rw [this, Multiset.sort_eq]
  clear_value f
  revert f
  rw [hlen]
  intro f hf hM
  exact ⟨f, hf, hM⟩

/-- phase of a real-rooted product -/
lemma phase_prod (M : Multiset ℝ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (M.map (fun l => (((T + l : ℝ) : ℂ) + ε * Complex.I))).prod =
      r * Complex.I ^ (Multiset.card M) * Complex.exp (-((M.map (fun l => Real.arctan ((T + l)/ε))).sum : ℝ) * Complex.I) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons a M ih =>
    obtain ⟨r, hr, h⟩ := ih
    refine ⟨r * (ε * √(1 + ((T+a)/ε)^2)), by positivity, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, h, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have e : (((T + a : ℝ) : ℂ) + ε * Complex.I) = ((ε * √(1 + ((T+a)/ε)^2) : ℝ) : ℂ) * Complex.I * Complex.exp (-(Real.arctan ((T+a)/ε) : ℝ) * Complex.I) := by
      have h2 : (-(Real.arctan ((T+a)/ε) : ℝ) * Complex.I : ℂ) = ((-Real.arctan ((T+a)/ε) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
      have hs : √(1 + ((T+a)/ε)^2) ≠ 0 := by positivity
      apply Complex.ext
      · simp; field_simp
      · simp; field_simp
    rw [e, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
    push_cast; ring

lemma arctan_lim (M : Multiset ℝ) (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun T => (M.map (fun l => Real.arctan ((T + l)/ε))).sum) Filter.atTop (nhds (Multiset.card M * (Real.pi/2))) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have : Filter.Tendsto (fun T : ℝ => Real.arctan ((T + a)/ε)) Filter.atTop (nhds (Real.pi/2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        ((Filter.tendsto_atTop_add_const_right _ a Filter.tendsto_id).atTop_div_const hε)
    convert this.add ih using 2
    push_cast; ring

lemma arctan_cont (M : Multiset ℝ) (ε : ℝ) :
    Continuous (fun T => (M.map (fun l => Real.arctan ((T + l)/ε))).sum) := by
  induction M using Multiset.induction_on with
  | empty => simp; exact continuous_const
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (Real.continuous_arctan.comp (by fun_prop)).add ih

/-- phase comparison: if the ratio of two real-rooted products stays in the lower half plane, arctan sums are ordered. -/
lemma phase_compare (M M' : Multiset ℝ) (hc : Multiset.card M = Multiset.card M') (c : ℝ) (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ T : ℝ, ((c:ℂ) * (M'.map (fun l => (((T + l : ℝ) : ℂ) + ε * Complex.I))).prod / (M.map (fun l => (((T + l : ℝ) : ℂ) + ε * Complex.I))).prod).im < 0) (T : ℝ) :
    (M.map (fun l => Real.arctan ((T + l)/ε))).sum ≤ (M'.map (fun l => Real.arctan ((T + l)/ε))).sum := by
  set D : ℝ → ℝ := fun T => (M'.map (fun l => Real.arctan ((T + l)/ε))).sum - (M.map (fun l => Real.arctan ((T + l)/ε))).sum with hD
  have hcont : Continuous D := (arctan_cont M' ε).sub (arctan_cont M ε)
  have hlim : Filter.Tendsto D Filter.atTop (nhds 0) := by
    have := (arctan_lim M' ε hε).sub (arctan_lim M ε hε)
    rwa [hc, sub_self] at this
  have hsin : ∀ T, 0 < Real.sin (D T) := by
    intro T
    have h1 := h T
    obtain ⟨r, hr, e⟩ := phase_prod M T ε hε
    obtain ⟨r', hr', e'⟩ := phase_prod M' T ε hε
    rw [e, e', ← hc] at h1
    have e3 : (c:ℂ) * (r' * Complex.I ^ (Multiset.card M) * Complex.exp (-((M'.map (fun l => Real.arctan ((T + l)/ε))).sum : ℝ) * Complex.I)) / (r * Complex.I ^ (Multiset.card M) * Complex.exp (-((M.map (fun l => Real.arctan ((T + l)/ε))).sum : ℝ) * Complex.I)) = ((c * r'/r : ℝ) : ℂ) * Complex.exp (((-D T : ℝ) : ℂ) * Complex.I) := by
      have e4 : (((-D T : ℝ) : ℂ) * Complex.I) = -((M'.map (fun l => Real.arctan ((T + l)/ε))).sum : ℝ) * Complex.I - (-((M.map (fun l => Real.arctan ((T + l)/ε))).sum : ℝ) * Complex.I) := by
        simp only [hD]; push_cast; ring
      rw [e4, Complex.exp_sub]
      have hI : Complex.I ^ (Multiset.card M) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hexp := Complex.exp_ne_zero (-((M.map (fun l => Real.arctan ((T + l)/ε))).sum : ℝ) * Complex.I)
      push_cast
      field_simp
    rw [e3, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at h1
    have : 0 < c * r'/r := by positivity
    by_contra h5
    push Not at h5
    nlinarith
  have : 0 ≤ D T := by
    by_contra hcon
    push Not at hcon
    have h1 : D T ≤ -Real.pi := by
      by_contra h2
      push Not at h2
      exact absurd (hsin T) (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le hcon.le h2.le))
    obtain ⟨T', hT', hT2⟩ := ((hlim.eventually (lt_mem_nhds (show -Real.pi < 0 by linarith [Real.pi_pos]))).and (Filter.eventually_ge_atTop T)).exists
    obtain ⟨T3, _, h3⟩ := intermediate_value_Icc hT2 hcont.continuousOn ⟨h1, hT'.le⟩
    have := hsin T3
    rw [h3] at this; simp at this
  simp only [hD] at this; linarith

lemma par_super (a b c d u : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : c + d ≤ u) :
    a*c/(a+c) + b*d/(b+d) ≤ (a+b)*u/(a+b+u) := by
  have h1 : (a+b)*(c+d)/(a+b+(c+d)) ≤ (a+b)*u/(a+b+u) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_nonneg (mul_pos (add_pos ha hb) (add_pos ha hb)).le (sub_nonneg.2 hu)]
  refine le_trans ?_ h1
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (add_pos (add_pos ha hb) (add_pos hc hd)).le (sq_nonneg (a*d - b*c)), sq_nonneg (a*d-b*c)]

/-- Marcus–Lopes superadditivity -/
lemma Es_super {ι : Type*} [DecidableEq ι] (x y : ι → ℝ) (k : ℕ) : ∀ (s : Finset ι), (∀ i ∈ s, 0 < x i) → (∀ i ∈ s, 0 < y i) → k + 1 ≤ s.card →
    Es (k+1) s x / Es k s x + Es (k+1) s y / Es k s y ≤ Es (k+1) s (fun i => x i + y i) / Es k s (fun i => x i + y i) := by
  induction k with
  | zero =>
    intro s hx hy hk
    have h : ∀ z : ι → ℝ, Es (0+1) s z = ∑ a ∈ s, z a := fun z => by
      have := Es_sum 0 s z
      simpa [Es_zero] using this
    simp only [Es_zero, h, div_one, Finset.sum_add_distrib]; exact le_rfl
  | succ k ih =>
    intro s hx hy hk
    have hxy : ∀ i ∈ s, 0 < (fun i => x i + y i) i := fun i hi => add_pos (hx i hi) (hy i hi)
    have hform : ∀ z : ι → ℝ, (∀ i ∈ s, 0 < z i) → Es (k+1+1) s z / Es (k+1) s z = 1/((k:ℝ)+2) *
        ∑ a ∈ s, z a * (Es (k+1) (s.erase a) z / Es k (s.erase a) z) / (z a + Es (k+1) (s.erase a) z / Es k (s.erase a) z) := by
      intro z hz
      have h1 := Es_sum (k+1) s z
      push_cast at h1
      have h0 := Es_pos (k+1) s z hz (by omega)
      have h2 : Es (k+1+1) s z = 1/((k:ℝ)+2) * ∑ a ∈ s, z a * Es (k+1) (s.erase a) z := by
        rw [← h1]; field_simp; ring
      rw [h2, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hc : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
      have hz' : ∀ i ∈ s.erase a, 0 < z i := fun i hi => hz i (Finset.mem_of_mem_erase hi)
      have h3 := Es_pos k (s.erase a) z hz' (by omega)
      have h4 := Es_pos (k+1) (s.erase a) z hz' (by omega)
      have h5 := hz a ha
      rw [Es_erase k s a ha z]
      have : 0 < Es (k+1) (s.erase a) z + z a * Es k (s.erase a) z := by positivity
      field_simp
      ring
    rw [hform x hx, hform y hy, hform _ hxy, ← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun a ha => ?_
    have hc : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
    have hx' : ∀ i ∈ s.erase a, 0 < x i := fun i hi => hx i (Finset.mem_of_mem_erase hi)
    have hy' : ∀ i ∈ s.erase a, 0 < y i := fun i hi => hy i (Finset.mem_of_mem_erase hi)
    exact par_super _ _ _ _ _ (hx a ha) (hy a ha)
      (div_pos (Es_pos (k+1) _ x hx' (by omega)) (Es_pos k _ x hx' (by omega)))
      (div_pos (Es_pos (k+1) _ y hy' (by omega)) (Es_pos k _ y hy' (by omega)))
      (ih (s.erase a) hx' hy' (by omega))

lemma Es_smul {ι K : Type*} [DecidableEq ι] [Field K] (k : ℕ) (s : Finset ι) (c : K) (y : ι → K) :
    Es k s (fun i => c * y i) = c^k * Es k s y := by
  unfold Es
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hS).2]

lemma Es_perm {n : ℕ} (k : ℕ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Es k Finset.univ (fun i => y (σ i)) = Es k Finset.univ y := by
  unfold Es
  refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS; simpa [Finset.mem_powersetCard] using hS
  · intro S _ T _ h; exact Finset.map_injective _ h
  · intro T hT
    refine ⟨T.map σ.symm.toEmbedding, by simpa [Finset.mem_powersetCard] using hT, ?_⟩
    ext i; simp
  · intro S _; simp

lemma Es_ratio_concave {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) :
    ConcaveOn ℝ {y : Fin n → ℝ | ∀ i, 0 < y i} (fun y => Es (k+1) Finset.univ y / Es k Finset.univ y) := by
  have hh : ∀ (c : ℝ) (y : Fin n → ℝ), 0 < c → Es (k+1) Finset.univ (fun i => c * y i) / Es k Finset.univ (fun i => c * y i) = c * (Es (k+1) Finset.univ y / Es k Finset.univ y) := by
    intro c y hc
    rw [Es_smul, Es_smul, pow_succ]
    field_simp
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simpa using hy i
    · have := mul_pos h (hx i)
      have := mul_nonneg hb (hy i).le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with h | h
    · subst h; have : b = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with h' | h'
    · subst h'; have : a = 1 := by linarith
      subst this; simp
    have := Es_super (fun i => a * x i) (fun i => b * y i) k Finset.univ (fun i _ => mul_pos h (hx i)) (fun i _ => mul_pos h' (hy i)) (by simpa using hk)
    rw [hh a x h, hh b y h'] at this
    exact this

lemma Es_ratio_ds {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ doublyStochastic ℝ (Fin n))
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    Es (k+1) Finset.univ z / Es k Finset.univ z ≤ Es (k+1) Finset.univ (fun i => ∑ j, A i j * z j) / Es k Finset.univ (fun i => ∑ j, A i j * z j) := by
  obtain ⟨w, hw, hw1, hwA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have := (Es_ratio_concave k hk).le_map_sum (t := Finset.univ) (w := w) (p := fun σ : Equiv.Perm (Fin n) => fun i => z (σ i))
    (fun σ _ => hw σ) hw1 (fun σ _ i => hz _)
  simp only [Es_perm] at this
  rw [← Finset.sum_smul, hw1, one_smul] at this
  have e : (∑ σ, w σ • fun i => z (σ i)) = fun i => ∑ j, A i j * z j := by
    funext i
    rw [← hwA]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rwa [e] at this

lemma Es_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ doublyStochastic ℝ (Fin n))
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (hAz : ∀ i, 0 < ∑ j, A i j * z j) (k : ℕ) (hk : k ≤ n) :
    Es k Finset.univ z ≤ Es k Finset.univ (fun i => ∑ j, A i j * z j) := by
  induction k with
  | zero => simp [Es_zero]
  | succ k ih =>
    have h1 := Es_ratio_ds k hk A hA z hz
    have p1 := Es_pos k Finset.univ z (fun i _ => hz i) (by simp; omega)
    have p2 := Es_pos k Finset.univ _ (fun i _ => hAz i) (by simp; omega)
    have p3 := Es_pos (k+1) Finset.univ z (fun i _ => hz i) (by simp; omega)
    have h2 := ih (by omega)
    rw [div_le_div_iff₀ p1 p2] at h1
    have h3 : Es (k+1) Finset.univ z * Es k Finset.univ z ≤ Es (k+1) Finset.univ (fun i => ∑ j, A i j * z j) * Es k Finset.univ z :=
      (mul_le_mul_of_nonneg_left h2 p3.le).trans h1
    exact le_of_mul_le_mul_right h3 p1

lemma Es_const {n : ℕ} (k : ℕ) (c : ℝ) : Es k (Finset.univ : Finset (Fin n)) (fun _ => c) = (n.choose k : ℝ) * c^k := by
  unfold Es
  rw [Finset.sum_congr rfl (fun S hS => by rw [Finset.prod_const, (Finset.mem_powersetCard.1 hS).2])]
  simp

/-- Maclaurin-type chain: normalized E_{k+r} ≤ E_k * mean^r. -/
lemma Es_chain {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (k r : ℕ) (hk : k + r ≤ n) :
    Es (k+r) Finset.univ z * (n.choose k : ℝ) ≤ Es k Finset.univ z * (n.choose (k+r) : ℝ) * ((∑ j, z j)/n)^r := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    set μ := (∑ j, z j)/n with hμ
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hμ0 : 0 < μ := div_pos (Finset.sum_pos (fun i _ => hz i) hne) hn'
    have hJ : (Matrix.of (fun _ _ => 1/(n:ℝ)) : Matrix (Fin n) (Fin n) ℝ) ∈ doublyStochastic ℝ (Fin n) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun _ _ => by simp, fun _ => ?_, fun _ => ?_⟩ <;> simp <;> field_simp
    have h2 := Es_ratio_ds (k+r) (by omega) _ hJ z hz
    have e : (fun i : Fin n => ∑ j, (Matrix.of (fun _ _ => 1/(n:ℝ)) : Matrix (Fin n) (Fin n) ℝ) i j * z j) = fun _ => μ := by
      funext i; simp only [Matrix.of_apply]; rw [← Finset.mul_sum, hμ]; ring
    rw [e, Es_const, Es_const] at h2
    have p1 := Es_pos (k+r) Finset.univ z (fun i _ => hz i) (by simp; omega)
    have c1 : (0:ℝ) < n.choose (k+r) := by exact_mod_cast Nat.choose_pos (by omega)
    have c2 : (0:ℝ) < n.choose (k+r+1) := by exact_mod_cast Nat.choose_pos (by omega)
    have c3 : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_div_iff₀ p1 (by positivity)] at h2
    have h3 : Es (k+r+1) Finset.univ z * n.choose (k+r) ≤ n.choose (k+r+1) * μ * Es (k+r) Finset.univ z := by
      have hp : (0:ℝ) < μ^(k+r) := by positivity
      apply le_of_mul_le_mul_right _ hp
      calc _ = _ := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    apply le_of_mul_le_mul_right _ c1
    calc Es (k+(r+1)) Finset.univ z * n.choose k * n.choose (k+r) = (Es (k+r+1) Finset.univ z * n.choose (k+r)) * n.choose k := by rw [← add_assoc]; ring
      _ ≤ (n.choose (k+r+1) * μ * Es (k+r) Finset.univ z) * n.choose k := mul_le_mul_of_nonneg_right h3 c3.le
      _ = (n.choose (k+r+1) * μ) * (Es (k+r) Finset.univ z * n.choose k) := by ring
      _ ≤ (n.choose (k+r+1) * μ) * (Es k Finset.univ z * (n.choose (k+r) : ℝ) * μ^r) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [← add_assoc, pow_succ]; ring

lemma swap_cs {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (i j : Fin n) (hn : 2 ≤ n) (E : ℝ) (hE : 1 ≤ E) (h : z j = z i * E^2) :
    ((n:ℝ) * (1 + 2/n*((E + 1/E)/2 - 1)))^2 ≤ (∑ l, z l) * ∑ l, 1 / z l := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE0 : 0 < E := by linarith
  set σ := Equiv.swap i j with hσ
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => √(z l)) (fun l => √(1 / z (σ l)))
  have e1 : ∑ l, (√(z l))^2 = ∑ l, z l := Finset.sum_congr rfl fun l _ => Real.sq_sqrt (hz l).le
  have e2 : ∑ l, (√(1 / z (σ l)))^2 = ∑ l, 1 / z l := by
    rw [Finset.sum_congr rfl fun l _ => Real.sq_sqrt (one_div_pos.2 (hz (σ l))).le]
    exact Equiv.sum_comp σ (fun l => 1 / z l)
  rw [e1, e2] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  have hval : ∀ l, √(z l) * √(1 / z (σ l)) = 1 + ((if l = i then 1/E - 1 else 0) + (if l = j then E - 1 else 0)) := by
    intro l
    rw [← Real.sqrt_mul (hz l).le]
    have hi := hz i
    by_cases hij : i = j
    · subst hij
      have hE1 : E = 1 := by
        have : E^2 = 1 := by
          have : z i * E^2 = z i * 1 := by linarith
          exact mul_left_cancel₀ hi.ne' this
        nlinarith
      subst hE1
      have : z l * (1 / z l) = 1 := by have := (hz l).ne'; field_simp
      simp [hσ, (hz l).ne']
    · by_cases hl : l = i
      · subst hl
        rw [hσ, Equiv.swap_apply_left, h, if_pos rfl, if_neg hij]
        rw [show z l * (1 / (z l * E^2)) = (1/E)^2 by field_simp, Real.sqrt_sq (by positivity)]; ring
      · by_cases hl' : l = j
        · subst hl'
          rw [hσ, Equiv.swap_apply_right, h, if_neg hl, if_pos rfl]
          rw [show z i * E^2 * (1 / z i) = E^2 by field_simp, Real.sqrt_sq hE0.le]; ring
        · rw [hσ, Equiv.swap_apply_of_ne_of_ne hl hl', if_neg hl, if_neg hl']
          have := (hz l).ne'
          rw [show z l * (1 / z l) = 1 by field_simp]; simp
  simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp
  field_simp; ring

lemma Es_map {ι K L : Type*} [DecidableEq ι] [CommSemiring K] [CommSemiring L] (f : K →+* L) (k : ℕ) (s : Finset ι) (y : ι → K) :
    f (Es k s y) = Es k s (fun i => f (y i)) := by
  simp [Es, map_sum, map_prod]

lemma Es_empty {ι K : Type*} [DecidableEq ι] [CommSemiring K] (k : ℕ) (y : ι → K) : Es (k+1) (∅ : Finset ι) y = 0 := by
  have : Finset.powersetCard (k+1) (∅:Finset ι) = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
  simp [Es, this]

open Polynomial in
lemma prod_jet {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, (1 + C (a i) * X : ℝ[X])).coeff 0 = 1 ∧ (∏ i ∈ s, (1 + C (a i) * X : ℝ[X])).coeff 1 = ∑ i ∈ s, a i ∧
    2 * (∏ i ∈ s, (1 + C (a i) * X : ℝ[X])).coeff 2 = (∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert b s hb ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have g0 : ∀ P : ℝ[X], ((1 + C (a b) * X) * P).coeff 0 = P.coeff 0 := fun P => by
      rw [add_mul, one_mul, mul_assoc]; simp
    have g1 : ∀ (P : ℝ[X]) (n : ℕ), ((1 + C (a b) * X) * P).coeff (n+1) = P.coeff (n+1) + a b * P.coeff n := fun P n => by
      rw [add_mul, one_mul, mul_assoc]; simp [coeff_X_mul]
    rw [Finset.prod_insert hb, Finset.sum_insert hb, Finset.sum_insert hb]
    refine ⟨by rw [g0, h0], by rw [g1 _ 0, zero_add, h1, h0]; ring, ?_⟩
    rw [g1 _ 1, h1]; linear_combination h2

open Polynomial in
lemma Es_jet {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (s : Finset ι) :
    (∀ k, (Es k s (fun i => (1 + C (a i) * X : ℝ[X]))).coeff 0 = (s.card.choose k : ℝ)) ∧
    (∀ k, (Es (k+1) s (fun i => (1 + C (a i) * X : ℝ[X]))).coeff 1 = ((s.card-1).choose k : ℝ) * ∑ i ∈ s, a i) ∧
    (Es 1 s (fun i => (1 + C (a i) * X : ℝ[X]))).coeff 2 = 0 ∧
    (∀ k, 2 * (Es (k+2) s (fun i => (1 + C (a i) * X : ℝ[X]))).coeff 2 = ((s.card-2).choose k : ℝ) * ((∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k => ?_, fun k => ?_, ?_, fun k => ?_⟩
    · cases k with
      | zero => simp [Es_zero]
      | succ k => simp [Es_empty]
    · simp [Es_empty]
    · rw [show 1 = 0+1 from rfl, Es_empty]; simp
    · rw [Es_empty (k+1)]; simp
  | insert b s hb ih =>
    obtain ⟨h0, h1, h1', h2⟩ := ih
    have g0 : ∀ P : ℝ[X], ((1 + C (a b) * X) * P).coeff 0 = P.coeff 0 := fun P => by
      rw [add_mul, one_mul, mul_assoc]; simp
    have g1 : ∀ (P : ℝ[X]) (n : ℕ), ((1 + C (a b) * X) * P).coeff (n+1) = P.coeff (n+1) + a b * P.coeff n := fun P n => by
      rw [add_mul, one_mul, mul_assoc]; simp [coeff_X_mul]
    have hc : (insert b s).card = s.card + 1 := Finset.card_insert_of_notMem hb
    refine ⟨fun k => ?_, fun k => ?_, ?_, fun k => ?_⟩
    · cases k with
      | zero => simp [Es_zero]
      | succ k =>
        rw [Es_insert k s b hb, coeff_add, g0, h0, h0, hc, Nat.choose_succ_succ]; push_cast; ring
    · rw [Es_insert k s b hb, coeff_add, g1 _ 0, h1, h0, hc, Finset.sum_insert hb, Nat.add_sub_cancel]
      cases k with
      | zero => simp [Es_zero, coeff_one]; ring
      | succ k =>
        rw [zero_add, h1]
        rcases Nat.eq_zero_or_pos s.card with h | h
        · rw [Finset.card_eq_zero.1 h]; simp
        · obtain ⟨m, hm⟩ : ∃ m, s.card = m+1 := ⟨s.card-1, by omega⟩
          rw [hm, Nat.add_sub_cancel, Nat.choose_succ_succ]; push_cast; ring
    · rw [show (1:ℕ) = 0+1 from rfl, Es_insert 0 s b hb, coeff_add, g1 _ 1, Es_zero, h1']
      simp [coeff_one]
    · rw [Es_insert (k+1) s b hb, coeff_add, g1 _ 1, h1 k, hc, Finset.sum_insert hb, Finset.sum_insert hb]
      have e2 := h2 k
      cases k with
      | zero =>
        rw [zero_add, h1']; simp only [Nat.choose_zero_right] at *; push_cast at *
        linear_combination e2
      | succ k =>
        have e3 := h2 k
        rcases Nat.lt_or_ge s.card 2 with h | h
        · rcases Nat.lt_or_ge s.card 1 with h' | h'
          · have hs : s = ∅ := Finset.card_eq_zero.1 (by omega)
            subst hs
            simp [Es_empty]
          · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
            simp at e2 e3 ⊢
            rw [e2, e3]; simp
        · obtain ⟨m, hm⟩ : ∃ m, s.card = m+2 := ⟨s.card-2, by omega⟩
          rw [hm] at e2 e3 ⊢
          simp only [Nat.add_sub_cancel, show m + 2 + 1 - 2 = m+1 by omega, show m+2-1 = m+1 by omega] at e2 e3 ⊢
          have hch : ((m+1).choose (k+1) : ℝ) = (m.choose k : ℝ) + (m.choose (k+1) : ℝ) := by
            rw [Nat.choose_succ_succ]; push_cast; rfl
          rw [hch]
          linear_combination e2 + e3

lemma sq_exp {n : ℕ} (hn : 0 < n) (N : ℝ) (hN : N = n) (f : Fin n → ℝ) (h : ∑ i, f i = 1) : ∑ i, (f i - 1/N)^2 = ∑ i, (f i)^2 - 1/N := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : ∀ i, (f i - 1/N)^2 = (f i)^2 - 2/N * f i + 1/N^2 := fun i => by ring
  simp only [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  subst hN
  simp; field_simp; ring

open Polynomial in
lemma moments (n k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ n) (a l : Fin n → ℝ) (c : ℝ) (ha1 : ∑ i, a i = 1) (hl : ∀ i, 0 < l i)
    (h : ∀ t : ℝ, Es k Finset.univ (fun i => (1 - a i) + a i * t) * (t + ((n:ℝ) - 1))^(n-k) = c * ∏ i, (t + l i)) :
    ∑ i, 1/(1 + l i) = 1 ∧ ∑ i, (1/(1 + l i) - 1/n)^2 = (k:ℝ)*(k-1)/((n:ℝ)*(n-1)) * ∑ i, (a i - 1/n)^2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n-k, by omega⟩
  rw [Nat.add_sub_cancel_left] at h
  have hnr : ((k + r : ℕ) : ℝ) = (k:ℝ) + r := by push_cast; ring
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk2
  have hr' : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hN : (0:ℝ) < (k:ℝ) + r := by linarith
  have hN1 : (0:ℝ) < (k:ℝ) + r - 1 := by linarith
  have hexpa := sq_exp (by omega) ((k + r : ℕ) : ℝ) rfl a ha1
  have hexpp := sq_exp (n := k+r) (by omega) ((k + r : ℕ) : ℝ) rfl (fun i => 1/(1 + l i))
  rw [hnr] at h hexpa hexpp ⊢
  set N : ℝ := (k:ℝ) + r with hNd
  set c' := c * ∏ i, (1 + l i) with hc'
  have hpoly : Es k Finset.univ (fun i => (1 + C (a i) * X : ℝ[X])) * (C (N^r) * ∏ i ∈ Finset.range r, (1 + C ((fun _ => 1/N) i) * X)) = C c' * ∏ i, (1 + C (1/(1 + l i)) * X) := by
    apply Polynomial.funext
    intro s
    have h1 := h (1 + s)
    have e1 : (Es k Finset.univ (fun i => (1 + C (a i) * X : ℝ[X]))).eval s = Es k Finset.univ (fun i => (1 - a i) + a i * (1 + s)) := by
      rw [← Polynomial.coe_evalRingHom, Es_map]
      congr 1; funext i; simp; ring
    have e2 : (1 + s + (N - 1))^r = N^r * (1 + 1/N*s)^r := by rw [← mul_pow]; congr 1; field_simp; ring
    have e3 : ∏ i, (1 + s + l i) = (∏ i, (1 + l i)) * ∏ i, (1 + 1/(1 + l i) * s) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hl i
      field_simp
      ring
    rw [e2, e3] at h1
    rw [eval_mul, e1, eval_mul, eval_mul, eval_prod, eval_prod]
    simp only [eval_add, eval_mul, eval_one, eval_C, eval_X, Finset.prod_const, Finset.card_range]
    rw [h1, hc']; ring
  obtain ⟨j0, j1, -, j2⟩ := Es_jet a Finset.univ
  obtain ⟨q0, q1, q2⟩ := prod_jet (Finset.range r) (fun _ => 1/N)
  obtain ⟨p0, p1, p2⟩ := prod_jet Finset.univ (fun i => 1/(1 + l i))
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  have b0 := congrArg (fun P : ℝ[X] => P.coeff 0) hpoly
  have b1 := congrArg (fun P : ℝ[X] => P.coeff 1) hpoly
  have b2 := congrArg (fun P : ℝ[X] => P.coeff 2) hpoly
  have m0 : ∀ P Q : ℝ[X], (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := fun P Q => mul_coeff_zero P Q
  have m1 : ∀ P Q : ℝ[X], (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := fun P Q => by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
  have m2 : ∀ P Q : ℝ[X], (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := fun P Q => by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
  simp only [coeff_C_mul] at b0 b1 b2
  rw [m0, coeff_C_mul] at b0
  rw [m1, coeff_C_mul, coeff_C_mul] at b1
  rw [m2, coeff_C_mul, coeff_C_mul, coeff_C_mul] at b2
  have j0' := j0 (k+2)
  have j1' : (Es (k+2) Finset.univ (fun i => (1 + C (a i) * X : ℝ[X]))).coeff 1 = _ := j1 (k+1)
  have j2' := j2 k
  rw [ha1] at j1' j2'
  simp only [Finset.card_univ, Fintype.card_fin] at j0' j1' j2'
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at q1 q2
  rw [j0', q0, p0] at b0
  rw [j0', q0, q1, p1, j1'] at b1
  rw [j0', q0, q1, j1'] at b2
  have n1 : ((k+2:ℕ):ℝ) = (k:ℝ) + 2 := by push_cast; ring
  rw [n1] at hNd hk' ⊢
  have c1 : N * ((k + 2 + r - 1).choose (k+1) : ℝ) = ((k+2+r).choose (k+2) : ℝ) * ((k:ℝ)+2) := by
    have := Nat.add_one_mul_choose_eq (k+1+r) (k+1)
    rw [show k + 2 + r - 1 = k+1+r by omega, show k + 2 + r = (k+1+r).succ by omega]
    have h3 := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h3
    rw [hNd]; push_cast; linear_combination h3
  have c2 : (N - 1) * ((k + 2 + r - 2).choose k : ℝ) = ((k+2+r-1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    have := Nat.add_one_mul_choose_eq (k+r) k
    rw [show k + 2 + r - 2 = k+r by omega, show k + 2 + r - 1 = (k+r).succ by omega]
    have h3 := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h3
    rw [hNd]; push_cast; linear_combination h3
  have hC : (0:ℝ) < ((k+2+r).choose (k+2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hG : (0:ℝ) < N^r := by positivity
  generalize ((k+2+r).choose (k+2) : ℝ) = C0 at *
  have c1' : ((k + 2 + r - 1).choose (k+1) : ℝ) = C0 * (((k:ℝ)+2)/N) := by field_simp; linarith
  have c2' : ((k + 2 + r - 2).choose k : ℝ) = C0 * (((k:ℝ)+2)*((k:ℝ)+1)/(N*(N-1))) := by
    rw [c1'] at c2; field_simp at c2 ⊢; linarith
  rw [c1'] at b1 b2
  rw [c2'] at j2'
  have hCG : (0:ℝ) < C0 * N^r := mul_pos hC hG
  have hcc : c' = C0 * N^r := by linarith
  rw [hcc] at b1 b2
  have hr2 : (r:ℝ) = N - (k+2) := by rw [hNd]; ring
  have P1 : ∑ i, 1/(1 + l i) = 1 := by
    apply mul_left_cancel₀ hCG.ne'
    rw [← b1, hr2]; field_simp; ring
  refine ⟨P1, ?_⟩
  rw [hexpp P1, hexpa]
  rw [P1] at p2
  have h9 : 1 - ∑ i, (1/(1 + l i))^2 = (((k:ℝ)+2)*((k:ℝ)+1)/(N*(N-1))) * (1 - ∑ i, (a i)^2) + 2 * (((k:ℝ)+2)/N) * (r * (1/N)) + ((r * (1/N))^2 - r * (1/N)^2) := by
    apply mul_left_cancel₀ hCG.ne'
    linear_combination (-(C0 * N^r)) * p2 - 2 * b2 + N^r * j2' + (C0 * N^r) * q2
  have h10 : ∑ i, (1/(1 + l i))^2 = 1 - ((((k:ℝ)+2)*((k:ℝ)+1)/(N*(N-1))) * (1 - ∑ i, (a i)^2) + 2 * (((k:ℝ)+2)/N) * (r * (1/N)) + ((r * (1/N))^2 - r * (1/N)^2)) := by linarith
  rw [h10, hr2]
  field_simp
  ring

/-- `M` is the multiset of (negated) roots of `t ↦ e_k(b + a t)`. -/
def IsRt {n : ℕ} (k : ℕ) (a b : Fin n → ℝ) (M : Multiset ℝ) : Prop :=
  Multiset.card M = k ∧ (∀ l ∈ M, 0 < l) ∧
    ∀ z : ℂ, Es k Finset.univ (fun i => (b i : ℂ) + a i * z) = (Es k Finset.univ a : ℝ) * (M.map (fun l : ℝ => z + (l:ℂ))).prod

open Polynomial in
lemma isRt_exists {n : ℕ} (k : ℕ) (hk : k ≤ n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : ∃ M, IsRt k a b M := by
  set q : ℂ[X] := Es k Finset.univ (fun i => C (b i : ℂ) + C (a i : ℂ) * X) with hq
  have hev : ∀ z : ℂ, q.eval z = Es k Finset.univ (fun i => (b i : ℂ) + a i * z) := by
    intro z
    rw [hq, ← Polynomial.coe_evalRingHom, Es_map]; simp
  have hL : ((Es k Finset.univ a : ℝ) : ℂ) = Es k Finset.univ (fun i => (a i : ℂ)) := by
    have := Es_map Complex.ofRealHom k Finset.univ a
    simpa using this
  have hLp : 0 < Es k Finset.univ a := Es_pos k _ a (fun i _ => ha i) (by simpa using hk)
  have hd1 : ∀ i, (C (b i : ℂ) + C (a i : ℂ) * X).natDegree ≤ 1 := fun i => by
    rw [add_comm]; exact natDegree_linear_le
  have hdeg : q.natDegree ≤ k := by
    rw [hq, Es]
    refine natDegree_sum_le_of_forall_le _ _ fun S hS => ?_
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => hd1 i).trans ?_
    simp [(Finset.mem_powersetCard.1 hS).2]
  have hco : q.coeff k = (Es k Finset.univ a : ℝ) := by
    rw [hL, hq, Es, Es, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun S hS => ?_
    have := coeff_prod_of_natDegree_le (s := S) (f := fun i => C (b i : ℂ) + C (a i : ℂ) * X) (n := 1) (fun i _ => hd1 i)
    rw [(Finset.mem_powersetCard.1 hS).2, mul_one] at this
    rw [this]; simp [coeff_C]
  have hco0 : q.coeff k ≠ 0 := by rw [hco]; exact_mod_cast hLp.ne'
  have hnd : q.natDegree = k := le_antisymm hdeg (le_natDegree_of_ne_zero hco0)
  have hq0 : q ≠ 0 := by intro h; rw [h] at hco0; simp at hco0
  have hroot : ∀ r ∈ q.roots, r.im = 0 ∧ r.re < 0 := by
    intro r hr
    have h1 : q.eval r = 0 := (mem_roots hq0).1 hr
    rw [hev] at h1
    have him : r.im = 0 := by
      rcases lt_trichotomy r.im 0 with h | h | h
      · exfalso
        have h2 := (Es_im (fun i => (-1:ℂ) * ((b i : ℂ) + a i * r)) k Finset.univ (fun i _ => by
          simp; exact mul_neg_of_pos_of_neg (ha i) h) (by simpa using hk)).1
        rw [Es_smul, h1, mul_zero] at h2; exact h2 rfl
      · exact h
      · exfalso
        exact (Es_im (fun i => ((b i : ℂ) + a i * r)) k Finset.univ (fun i _ => by
          simp; exact mul_pos (ha i) h) (by simpa using hk)).1 h1
    refine ⟨him, ?_⟩
    by_contra hcon
    push Not at hcon
    have h3 : 0 < Es k Finset.univ (fun i => b i + a i * r.re) :=
      Es_pos k _ _ (fun i _ => add_pos_of_pos_of_nonneg (hb i) (mul_nonneg (ha i).le hcon)) (by simpa using hk)
    have h4 := Es_map Complex.ofRealHom k Finset.univ (fun i => b i + a i * r.re)
    have h5 : ((r.re : ℝ) : ℂ) = r := Complex.ext rfl (by simp [him])
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul, h5] at h4
    rw [h1] at h4
    exact h3.ne' (by exact_mod_cast h4)
  have hsp : q.Splits := IsAlgClosed.splits q
  refine ⟨q.roots.map (fun r => -r.re), ?_, ?_, ?_⟩
  · rw [Multiset.card_map, ← hnd]; exact hsp.natDegree_eq_card_roots.symm
  · intro l hl
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hl
    linarith [(hroot r hr).2]
  · intro z
    rw [← hev]
    conv_lhs => rw [hsp.eq_prod_roots]
    rw [eval_mul, eval_C, eval_multiset_prod, leadingCoeff, hnd, hco, Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r hr => ?_
    have h5 : ((r.re : ℝ) : ℂ) = r := Complex.ext rfl (by simp [(hroot r hr).1])
    simp only [Function.comp, eval_sub, eval_X, eval_C, Complex.ofReal_neg, h5]; ring

lemma isRt_unique {n : ℕ} (k : ℕ) (hk : k ≤ n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (M M' : Multiset ℝ)
    (h : IsRt k a b M) (h' : IsRt k a b M') : M = M' := by
  have hLp : 0 < Es k Finset.univ a := Es_pos k _ a (fun i _ => ha i) (by simpa using hk)
  have hLc : ((Es k Finset.univ a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
  have key : ∀ M : Multiset ℝ, ((M.map (fun l : ℝ => -(l:ℂ))).map (fun r => Polynomial.X - Polynomial.C r)).prod.roots = M.map (fun l : ℝ => -(l:ℂ)) :=
    fun M => Polynomial.roots_multiset_prod_X_sub_C _
  have hP : ((M.map (fun l : ℝ => -(l:ℂ))).map (fun r => Polynomial.X - Polynomial.C r)).prod = ((M'.map (fun l : ℝ => -(l:ℂ))).map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.funext
    intro z
    have h1 := (h.2.2 z).symm.trans (h'.2.2 z)
    have h2 := mul_left_cancel₀ hLc h1
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod]
    simpa [Multiset.map_map, Function.comp_def] using h2
  have h3 := key M
  rw [hP, key M'] at h3
  exact (Multiset.map_injective (fun x y hxy => by simpa using hxy) h3).symm

lemma isRt_step {n : ℕ} (k : ℕ) (hk : k ≤ n) (hk0 : 1 ≤ k) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (i : Fin n) (s : ℝ) (hs : 0 < s)
    (M M' : Multiset ℝ) (h : IsRt k a b M) (h' : IsRt k a (Function.update b i (b i + s)) M') (T ε : ℝ) (hε : 0 < ε) :
    (M.map (fun l => Real.arctan ((T + l)/ε))).sum ≤ (M'.map (fun l => Real.arctan ((T + l)/ε))).sum := by
  refine phase_compare M M' (h.1.trans h'.1.symm) 1 one_pos ε hε (fun T => ?_) T
  have hLp : 0 < Es k Finset.univ a := Es_pos k _ a (fun i _ => ha i) (by simpa using hk)
  have hLc : ((Es k Finset.univ a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
  set z : ℂ := (T:ℂ) + ε * Complex.I with hz
  have e : ∀ M : Multiset ℝ, (M.map (fun l => (((T + l : ℝ) : ℂ) + ε * Complex.I))).prod = (M.map (fun l : ℝ => z + (l:ℂ))).prod := by
    intro M; congr 1; refine Multiset.map_congr rfl fun l _ => ?_
    rw [hz]; push_cast; ring
  rw [e, e]
  have h1 := h.2.2 z
  have h2 := h'.2.2 z
  set y : Fin n → ℂ := fun j => (b j : ℂ) + a j * z with hy
  have hyim : ∀ j, 0 < (y j).im := by
    intro j; simp [hy, hz]; exact mul_pos (ha j) hε
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  set F := Finset.univ.erase i with hF
  have hcard : F.card = n - 1 := by rw [hF, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
  have hLn := (Es_im y j F (fun i _ => hyim i) (by omega)).1
  have hy' : Es (j+1) Finset.univ (fun l => ((Function.update b i (b i + s)) l : ℂ) + a l * z) = Es (j+1) Finset.univ y + s * Es j F y := by
    rw [Es_erase j _ i (Finset.mem_univ i), Es_erase j _ i (Finset.mem_univ i) y]
    have hc : ∀ r, Es r F (fun l => ((Function.update b i (b i + s)) l : ℂ) + a l * z) = Es r F y := by
      intro r
      refine Finset.sum_congr rfl fun S hS => Finset.prod_congr rfl fun l hl => ?_
      have : l ≠ i := Finset.ne_of_mem_erase ((Finset.mem_powersetCard.1 hS).1 hl)
      show ((Function.update b i (b i + s)) l : ℂ) + a l * z = y l
      rw [Function.update_of_ne this]
    rw [← hF, hc, hc, Function.update_self]; simp only [hy]; push_cast; ring
  rw [hy'] at h2
  have hH := (Es_im y (j+1) Finset.univ (fun i _ => hyim i) (by simpa using hk)).1
  have hr : ((1:ℝ):ℂ) * (M'.map (fun l : ℝ => z + (l:ℂ))).prod / (M.map (fun l : ℝ => z + (l:ℂ))).prod = 1 + s * (Es j F y / Es (j+1) Finset.univ y) := by
    have g1 : (M'.map (fun l : ℝ => z + (l:ℂ))).prod = (Es (j+1) Finset.univ y + s * Es j F y) / (Es (j+1) Finset.univ a : ℝ) := by
      rw [h2]; field_simp
    have g2 : (M.map (fun l : ℝ => z + (l:ℂ))).prod = Es (j+1) Finset.univ y / (Es (j+1) Finset.univ a : ℝ) := by
      rw [h1]; field_simp
    rw [g1, g2]; push_cast; field_simp
  rw [hr]
  have hq : 0 < (Es (j+1) Finset.univ y / Es j F y).im := by
    rw [Es_erase j _ i (Finset.mem_univ i) y, ← hF, add_div, mul_div_assoc, div_self hLn, mul_one, Complex.add_im]
    refine add_pos_of_nonneg_of_pos ?_ (hyim i)
    rcases Nat.lt_or_ge F.card (j+1) with h | h
    · have : Finset.powersetCard (j+1) F = ∅ := Finset.powersetCard_eq_empty.2 h
      simp [Es, this]
    · exact ((Es_im y (j+1) F (fun i _ => hyim i) h).2 j rfl).le
  rw [← inv_div, Complex.add_im, Complex.im_ofReal_mul, Complex.inv_im]
  have hne : Es (j+1) Finset.univ y / Es j F y ≠ 0 := div_ne_zero hH hLn
  have := mul_pos hs (div_pos hq (Complex.normSq_pos.2 hne))
  rw [neg_div, Complex.one_im]; linarith

lemma isRt_mono {n : ℕ} (k : ℕ) (hk : k ≤ n) (hk0 : 1 ≤ k) (a b b' : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hbb : ∀ i, b i ≤ b' i)
    (M M' : Multiset ℝ) (h : IsRt k a b M) (h' : IsRt k a b' M') (T ε : ℝ) (hε : 0 < ε) :
    (M.map (fun l => Real.arctan ((T + l)/ε))).sum ≤ (M'.map (fun l => Real.arctan ((T + l)/ε))).sum := by
  have key : ∀ s : Finset (Fin n), ∀ M', IsRt k a (fun i => if i ∈ s then b' i else b i) M' →
      (M.map (fun l => Real.arctan ((T + l)/ε))).sum ≤ (M'.map (fun l => Real.arctan ((T + l)/ε))).sum := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro M' h'; rw [isRt_unique k hk a b ha M M' h (by simpa using h')]
    | insert i s hi ih =>
      intro M' h'
      set b1 : Fin n → ℝ := fun i => if i ∈ s then b' i else b i with hb1
      have hb1p : ∀ i, 0 < b1 i := fun i => by
        simp only [hb1]; split_ifs
        · exact (hb i).trans_le (hbb i)
        · exact hb i
      obtain ⟨M1, hM1⟩ := isRt_exists k hk a b1 ha hb1p
      have h2 := ih M1 hM1
      have e : (fun j => if j ∈ insert i s then b' j else b j) = Function.update b1 i (b1 i + (b' i - b i)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hb1, hi]
        · simp [hb1, hj]
      rw [e] at h'
      rcases (hbb i).eq_or_lt with h3 | h3
      · rw [h3, sub_self, add_zero, Function.update_eq_self] at h'
        rw [isRt_unique k hk a b1 ha M' M1 h' hM1]; exact h2
      · exact h2.trans (isRt_step k hk hk0 a b1 ha i _ (sub_pos.2 h3) M1 M' hM1 h' T ε hε)
  exact key Finset.univ M' (by simpa using h')

lemma isRt_scale {n : ℕ} (k : ℕ) (a b : Fin n → ℝ) (u : ℝ) (hu : 0 < u) (M : Multiset ℝ) (h : IsRt k a b M) :
    IsRt k a (fun i => u * b i) (M.map (fun l => u * l)) := by
  refine ⟨by rw [Multiset.card_map]; exact h.1, ?_, ?_⟩
  · intro l hl
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hl
    exact mul_pos hu (h.2.1 r hr)
  · intro z
    have huc : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have h1 := h.2.2 (z/u)
    have e : (fun i => (((fun i => u * b i) i : ℝ) : ℂ) + a i * z) = fun i => (u:ℂ) * ((b i : ℂ) + a i * (z/u)) := by
      funext i; push_cast; field_simp
    have e2 : ∀ M : Multiset ℝ, ((M.map (fun l => u * l)).map (fun l : ℝ => z + (l:ℂ))).prod = (u:ℂ)^(Multiset.card M) * (M.map (fun l : ℝ => z/u + (l:ℂ))).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons c M ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        rw [ih, pow_succ]; push_cast; field_simp
    rw [e, Es_smul, h1, e2, h.1]; ring

lemma isRt_real {n : ℕ} (k : ℕ) (a b : Fin n → ℝ) (M : Multiset ℝ) (h : IsRt k a b M) (t : ℝ) :
    Es k Finset.univ (fun i => b i + a i * t) = Es k Finset.univ a * (M.map (fun l => t + l)).prod := by
  have h1 := h.2.2 t
  have h2 := Es_map Complex.ofRealHom k Finset.univ (fun i => b i + a i * t)
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul] at h2
  rw [← h2] at h1
  have h3 : (M.map (fun l : ℝ => (t:ℂ) + (l:ℂ))).prod = (((M.map (fun l => t + l)).prod : ℝ) : ℂ) := by
    have := map_multiset_prod Complex.ofRealHom (M.map (fun l => t + l))
    simp only [Complex.ofRealHom_eq_coe, Multiset.map_map, Function.comp_def, Complex.ofReal_add] at this
    exact this.symm
  rw [h3] at h1
  exact_mod_cast h1

lemma Es_pred {r : ℕ} (z : Fin (r+1) → ℝ) (hz : ∀ i, 0 < z i) : Es r Finset.univ z = (∏ i, z i) * ∑ i, 1 / z i := by
  unfold Es
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ => Finset.univ.erase i) ?_ ?_ ?_ ?_
  · intro i _; rw [Finset.mem_powersetCard]; simp
  · intro i _ j _ h
    by_contra hij
    have : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
    rw [← h] at this; exact Finset.notMem_erase i _ this
  · intro S hS
    have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, (Finset.mem_powersetCard.1 hS).2]; simp
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    refine ⟨a, Finset.mem_univ _, ?_⟩
    rw [← compl_compl S, ha]; ext j; simp
  · intro i _
    rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)]
    have := (hz i).ne'
    field_simp

/-- capacity cost (6),(9) -/
lemma cap_cost {n k : ℕ} (hk : k < n) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ doublyStochastic ℝ (Fin n))
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (hAz : ∀ i, 0 < ∑ j, A i j * z j) (i j : Fin n) (E : ℝ) (hE : 1 ≤ E) (h : z j = z i * E^2) :
    (n.choose k : ℝ) * (n:ℝ)^(n-k) * (1 + 2/n*((E + 1/E)/2 - 1))^2 * ∏ l, z l ≤
      Es k Finset.univ (fun i => ∑ j, A i j * z j) * (∑ l, z l)^(n-k) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r + 1 := ⟨n-k-1, by omega⟩
  have hn' : (0:ℝ) < ((k+r+1:ℕ):ℝ) := by positivity
  have h1 := Es_chain (by omega) z hz k r (by omega)
  have h2 := Es_schur A hA z hz hAz k (by omega)
  have h3 := swap_cs z hz i j hn E hE h
  rw [Es_pred z hz] at h1
  have h4 : ((k+r+1).choose (k+r) : ℝ) = ((k+r+1:ℕ):ℝ) := by rw [Nat.choose_succ_self_right]
  rw [h4] at h1
  rw [show k + r + 1 - k = r+1 by omega]
  have hC : (0:ℝ) < ((k+r+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hP : 0 < ∏ l, z l := Finset.prod_pos fun l _ => hz l
  have hS : 0 < ∑ l, z l := Finset.sum_pos (fun l _ => hz l) ⟨i, Finset.mem_univ _⟩
  generalize ((k+r+1).choose k : ℝ) = C0 at *
  generalize ((k+r+1:ℕ):ℝ) = N at *
  generalize (1 + 2/N*((E + 1/E)/2 - 1)) = y at *
  generalize ∑ l, z l = S at *
  generalize ∑ l, 1 / z l = Q at *
  generalize ∏ l, z l = P at *
  generalize Es k Finset.univ z = e at *
  generalize Es k Finset.univ (fun i => ∑ j, A i j * z j) = e' at *
  apply le_of_mul_le_mul_right _ hn'
  have hSr : S^r = N^r * (S/N)^r := by rw [← mul_pow]; congr 1; field_simp
  calc C0 * N^(r+1) * y^2 * P * N = (C0 * N^r * P) * (N*y)^2 := by ring
    _ ≤ (C0 * N^r * P) * (S * Q) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (N^r * S) * (P * Q * C0) := by ring
    _ ≤ (N^r * S) * (e * N * (S/N)^r) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = e * (S^(r+1) * N) := by rw [pow_succ S r, hSr]; ring
    _ ≤ e' * (S^(r+1) * N) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- sorted comparison of full root lists -/
lemma full_pair {n k r : ℕ} (hk : k ≤ n) (hk0 : 1 ≤ k) (hr : k + r = n) (a b b' : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hbb : ∀ i, b i ≤ b' i)
    (S S' : ℝ) (hS : S ≤ S') (M M' : Multiset ℝ) (h : IsRt k a b M) (h' : IsRt k a b' M') (l l' : Fin n → ℝ) (hl : Monotone l) (hl' : Monotone l')
    (hM : M + Multiset.replicate r S = Finset.univ.val.map l) (hM' : M' + Multiset.replicate r S' = Finset.univ.val.map l') (i : Fin n) : l i ≤ l' i := by
  refine sorted_of_arctan l l' hl hl' (fun T ε hε => ?_) i
  have e : ∀ l : Fin n → ℝ, ∑ i, Real.arctan ((T + l i)/ε) = ((Finset.univ.val.map l).map (fun l => Real.arctan ((T + l)/ε))).sum := by
    intro l; rw [Multiset.map_map]; rfl
  rw [e, e, ← hM, ← hM', Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
  refine add_le_add (isRt_mono k hk hk0 a b b' ha hb hbb M M' h h' T ε hε) ?_
  rw [Multiset.map_replicate, Multiset.map_replicate, Multiset.sum_replicate, Multiset.sum_replicate]
  refine nsmul_le_nsmul_right (Real.arctan_strictMono.monotone ?_) _
  exact div_le_div_of_nonneg_right (by linarith) hε.le

/-- slice estimate for proper degrees: written proof (13)+(19). -/
theorem mid_slice (m k : ℕ) (hm : 4 ≤ m) (hk3 : 3 ≤ k) (hk : k < m+1) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hpos : ∀ i j, 0 < A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) (x : Fin m → ℝ) (hx : ∀ j, 0 < x j) :
    ((m:ℝ) / (m+1)) ^ m * (Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2)) *
      (((m+1).choose k : ℝ) * ((m:ℝ)+1)^(m+1-k))) * ∏ j, x j ≤ MvPolynomial.eval x (slice (Pk A k)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨r, hr⟩ : ∃ r, k + r = m + 1 := ⟨m+1-k, by omega⟩
  have hrs : m + 1 - k = r := by omega
  have hNc : ((m+1:ℕ):ℝ) = (m:ℝ) + 1 := by push_cast; ring
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hneu : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set a : Fin (m+1) → ℝ := fun i => A i 0 with had
  set b : Fin (m+1) → ℝ := fun i => ∑ j : Fin m, A i j.succ * x j with hbd
  have hb0 : ∀ i, ∑ j : Fin m, A i j.succ = 1 - a i := fun i => by
    have := hrow i; rw [Fin.sum_univ_succ] at this; simp only [had]; linarith
  have ha : ∀ i, 0 < a i := fun i => hpos i 0
  have hb0p : ∀ i, 0 < 1 - a i := fun i => by rw [← hb0]; exact Finset.sum_pos (fun j _ => hpos i _) hneu
  have hbp : ∀ i, 0 < b i := fun i => Finset.sum_pos (fun j _ => mul_pos (hpos i _) (hx j)) hneu
  obtain ⟨jm, hjm⟩ := Finite.exists_min x
  obtain ⟨jM, hjM⟩ := Finite.exists_max x
  set u := x jm with hu
  set v := x jM with hv
  have hu0 : 0 < u := hx jm
  have hv0 : 0 < v := hx jM
  set S := ∑ j, x j with hS
  have hSu : u * m ≤ S := by
    have := Finset.card_nsmul_le_sum Finset.univ x u (fun j _ => hjm j)
    simp at this; linarith
  have hSv : S ≤ v * m := by
    have := Finset.sum_le_card_nsmul Finset.univ x v (fun j _ => hjM j)
    simp at this; linarith
  have hS0 : 0 < S := Finset.sum_pos (fun j _ => hx j) hneu
  have hub : ∀ i, u * (1 - a i) ≤ b i := fun i => by
    rw [← hb0, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hjm j) (hpos i _).le
  have hvb : ∀ i, b i ≤ v * (1 - a i) := fun i => by
    rw [← hb0, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [mul_comm v]; exact mul_le_mul_of_nonneg_left (hjM j) (hpos i _).le
  obtain ⟨M, hM⟩ := isRt_exists k hk.le a b ha hbp
  obtain ⟨M0, hM0⟩ := isRt_exists k hk.le a (fun i => 1 - a i) ha hb0p
  obtain ⟨lam, hlm, hlM⟩ := sorted_exists (M + Multiset.replicate r S) (m+1) (by simp [hM.1, hr])
  obtain ⟨lam0, hlm0, hlM0⟩ := sorted_exists (M0 + Multiset.replicate r (m:ℝ)) (m+1) (by simp [hM0.1, hr])
  have hl : ∀ i, 0 < lam i := fun i => by
    have : lam i ∈ M + Multiset.replicate r S := by rw [hlM]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_add.1 this with h | h
    · exact hM.2.1 _ h
    · rw [Multiset.eq_of_mem_replicate h]; exact hS0
  have hl0 : ∀ i, 0 < lam0 i := fun i => by
    have : lam0 i ∈ M0 + Multiset.replicate r (m:ℝ) := by rw [hlM0]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_add.1 this with h | h
    · exact hM0.2.1 _ h
    · rw [Multiset.eq_of_mem_replicate h]; exact hm0
  have hscM : ∀ w : ℝ, M0.map (fun l => w * l) + Multiset.replicate r (w * m) = Finset.univ.val.map (fun i => w * lam0 i) := by
    intro w
    have := congrArg (Multiset.map (fun l => w * l)) hlM0
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_map] at this
    exact this
  have h1 : ∀ i, u * lam0 i ≤ lam i :=
    full_pair hk.le (by omega) hr a _ b ha (fun i => mul_pos hu0 (hb0p i)) hub _ _ hSu _ M (isRt_scale k a _ u hu0 M0 hM0) hM _ _
      (fun i j hij => mul_le_mul_of_nonneg_left (hlm0 hij) hu0.le) hlm (hscM u) hlM
  have h2 : ∀ i, lam i ≤ v * lam0 i :=
    full_pair hk.le (by omega) hr a b _ ha hbp hvb _ _ hSv M _ hM (isRt_scale k a _ v hv0 M0 hM0) _ _
      hlm (fun i j hij => mul_le_mul_of_nonneg_left (hlm0 hij) hv0.le) hlM (hscM v)
  have hfac : ∀ (b : Fin (m+1) → ℝ) (M : Multiset ℝ) (S : ℝ) (l : Fin (m+1) → ℝ), IsRt k a b M → M + Multiset.replicate r S = Finset.univ.val.map l →
      ∀ t : ℝ, Es k Finset.univ (fun i => b i + a i * t) * (t + S)^r = Es k Finset.univ a * ∏ i, (t + l i) := by
    intro b M S l hM hl t
    rw [isRt_real k a b M hM t, mul_assoc]
    congr 1
    have := congrArg (fun N : Multiset ℝ => (N.map (fun l => t + l)).prod) hl
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_map] at this
    rw [this]; rfl
  have hmom := moments (m+1) k (by omega) hk.le a lam0 (Es k Finset.univ a) (hcol 0) hl0 (by
    intro t
    have := hfac _ M0 m lam0 hM0 hlM0 t
    rw [hrs, hNc, show (m:ℝ) + 1 - 1 = m by ring]; exact this)
  obtain ⟨mo1, mo2⟩ := hmom
  set H0 := Es k Finset.univ a * ∏ i, lam i with hH0
  have hP : ∀ t : ℝ, MvPolynomial.eval (Fin.cons t x : Fin (m+1) → ℝ) (Pk A k) = H0 * ∏ i, (1 + 1 / lam i * t) := by
    intro t
    rw [Pk_eval, hrs]
    have e1 : (∑ j, (Fin.cons t x : Fin (m+1) → ℝ) j) = t + S := by rw [Fin.sum_univ_succ]; simp [hS]
    have e2 : (fun i => ∑ j, A i j * (Fin.cons t x : Fin (m+1) → ℝ) j) = fun i => b i + a i * t := by
      funext i; rw [Fin.sum_univ_succ]; simp [hbd, had]; ring
    have e3 := hfac b M S lam hM hlM t
    rw [← e2] at e3
    rw [e1]
    refine Eq.trans e3 ?_
    rw [hH0, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have := (hl i).ne'
    field_simp; ring
  have hslice : MvPolynomial.eval x (slice (Pk A k)) = H0 * ∑ i, 1 / lam i := by
    have hpol : (MvPolynomial.finSuccEquiv ℝ m (Pk A k)).map (MvPolynomial.eval x) = Polynomial.C H0 * ∏ i, (1 + Polynomial.C (1 / lam i) * Polynomial.X) := by
      apply Polynomial.funext
      intro t
      rw [← aeval_cons_real, hP, Polynomial.eval_mul, Polynomial.eval_prod]
      simp
    have := congrArg (fun p : Polynomial ℝ => p.coeff 1) hpol
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
    rw [(prod_jet Finset.univ (fun i => 1 / lam i)).2.1] at this
    exact this
  set E := √(v/u) with hE
  have hE2 : v = u * E^2 := by rw [hE, Real.sq_sqrt (by positivity)]; field_simp
  have hE1 : 1 ≤ E := by
    rw [hE, Real.one_le_sqrt, le_div_iff₀ hu0, one_mul]; exact hjm jM
  have hAd : A ∈ doublyStochastic ℝ (Fin (m+1)) := mem_doublyStochastic_iff_sum.2 ⟨fun i j => (hpos i j).le, hrow, hcol⟩
  set K : ℝ := ((m+1).choose k : ℝ) * ((m+1:ℕ):ℝ)^(m+1-k) * ∏ j, x j with hK
  have hK0 : 0 < K := by
    have : (0:ℝ) < ((m+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
    have : 0 < ∏ j, x j := Finset.prod_pos fun j _ => hx j
    positivity
  have hcap : ∀ t : ℝ, 0 < t → K * t * (1 + 2/((m+1:ℕ):ℝ)*((E + 1/E)/2 - 1))^2 ≤ H0 * ∏ i, (1 + t / lam i) := by
    intro t ht
    have hz : ∀ i, 0 < (Fin.cons t x : Fin (m+1) → ℝ) i := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht
      · simpa using hx j
    have h3 := cap_cost hk (by omega) A hAd _ hz (fun i => Finset.sum_pos (fun j _ => mul_pos (hpos i j) (hz j)) Finset.univ_nonempty) jm.succ jM.succ E hE1 (by simpa using hE2)
    have h4 := hP t
    rw [Pk_eval] at h4
    have h5 := h3.trans (le_of_eq h4)
    rw [Fin.prod_univ_succ] at h5
    simp only [Fin.cons_zero, Fin.cons_succ] at h5
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · rw [hK]; ring
    · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      ring
  have hfin := slice_core (m+1) (by omega) H0 K u v E lam lam0 hK0 hu0 hE1 hE2 hl hl0 h1 h2 mo1 hcap
  rw [hslice]
  refine le_trans (le_of_eq ?_) hfin
  rw [mo2, hK, hNc]
  have hexp : Real.exp (((m:ℝ) + 1 - 1) * Real.log (1 - 1/((m:ℝ)+1))) = ((m:ℝ)/(m+1))^m := by
    rw [show (1 - 1/((m:ℝ)+1)) = (m:ℝ)/(m+1) by field_simp; ring, show (m:ℝ) + 1 - 1 = m by ring, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hexp, show (m:ℝ) + 1 - 1 = m by ring]
  simp only [had]
  ring

theorem mid_lower_pos (m k : ℕ) (hm : 4 ≤ m) (hk3 : 3 ≤ k) (hk : k < m+1) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hpos : ∀ i j, 0 < A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) :
    Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2)) *
      (((m+1).descFactorial k : ℝ)^2 / ((m:ℝ)+1)^k) ≤ (k.factorial : ℝ) * subpermanents A k := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc := Pk_nonneg A (fun i j => (hpos i j).le) k
  have hcap := mid_slice m k hm hk3 hk A hpos hrow hcol
  have hEp : 0 < Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2)) := Real.exp_pos _
  generalize Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i 0 - 1 / ((m:ℝ)+1))^2)) = E at hcap hEp ⊢
  have hCp : (0:ℝ) < ((m+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hKp : 0 < ((m:ℝ) / (m+1)) ^ m * (E * (((m+1).choose k : ℝ) * ((m:ℝ)+1)^(m+1-k))) := by positivity
  have hnz : slice (Pk A k) ≠ 0 := by
    intro h
    have := hcap (fun _ => 1) (fun _ => one_pos)
    rw [h] at this
    simp only [Finset.prod_const_one, mul_one, map_zero] at this
    linarith
  have h1 := gurvits m (slice (Pk A k)) ((Pk_hom A k).finSuccEquiv_coeff_isHomogeneous 1 m (by omega))
    (hs_slice _ _ (Pk_hom A k) (Pk_hs (by omega) A hpos k hk.le) hc hnz) (slice_coeff_nonneg _ hc 1) _ hKp.le hcap
  have hcoef : (slice (Pk A k)).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) = (Pk A k).coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) := by
    rw [slice, MvPolynomial.finSuccEquiv_coeff_coeff]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hcoef] at h1
  have h2 := h1.trans (Pk_coeff A (fun i j => (hpos i j).le))
  have hq : (0:ℝ) < ((m+1-k).factorial : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hq
  have hkf : (0:ℝ) < (k.factorial : ℝ) := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h2 hkf.le).trans (le_of_eq (by ring)))
  have d1 : ((m+1-k).factorial : ℝ) * ((m+1).descFactorial k : ℝ) = ((m:ℝ)+1) * (m.factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial hk.le
    rw [Nat.factorial_succ] at this
    exact_mod_cast this
  have d2 : ((m+1).descFactorial k : ℝ) = (k.factorial : ℝ) * ((m+1).choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m+1) k
  have d3 : ((m:ℝ)+1)^m * ((m:ℝ)+1) = ((m:ℝ)+1)^(m+1-k) * ((m:ℝ)+1)^k := by rw [← pow_succ, ← pow_add]; congr 1; omega
  have hp : (0:ℝ) < (m:ℝ)+1 := by linarith
  calc _ = E * (((m+1-k).factorial : ℝ) * ((m+1).descFactorial k : ℝ)) * ((m+1).descFactorial k : ℝ) / ((m:ℝ)+1)^k := by ring
    _ = E * (((m:ℝ)+1) * (m.factorial : ℝ)) * ((k.factorial : ℝ) * ((m+1).choose k : ℝ)) / ((m:ℝ)+1)^k := by rw [d1, d2]
    _ = _ := by
      rw [div_pow]
      have h5 : ((m:ℝ)+1)^m ≠ 0 := by positivity
      have h6 : ((m:ℝ)+1)^k ≠ 0 := by positivity
      field_simp
      first
        | linear_combination (E * (m.factorial:ℝ) * (k.factorial : ℝ) * ((m+1).choose k : ℝ)) * d3
        | linear_combination d3
        | linear_combination (E * (m.factorial:ℝ)) * d3
        | (rw [← pow_add]; congr 1; omega)

lemma sub_perm_col {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) :
    Form (fun _ : Fin k => (fun i l => A i (π l) : Matrix (Fin n) (Fin n) ℝ)) = Form (fun _ : Fin k => A) := by
  unfold Form
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) π) _ _ fun h => ?_
  have e : (Equiv.arrowCongr (Equiv.refl (Fin k)) π) h = fun a => π (h a) := rfl
  rw [e, gi_perm]
  rfl

theorem mid_lower_col (m k : ℕ) (hm : 4 ≤ m) (hk3 : 3 ≤ k) (hk : k < m+1) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hA : DoublyStochastic A) (j : Fin (m+1)) :
    Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i j - 1 / ((m:ℝ)+1))^2)) *
      (((m+1).descFactorial k : ℝ)^2 / ((m:ℝ)+1)^k) ≤ (k.factorial : ℝ) * subpermanents A k := by
  set σ := Equiv.swap 0 j with hσ
  let B : ℝ → Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun ε i l => (1 - ε) * A i (σ l) + ε * (1 / ((m:ℝ)+1))
  have hmp : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have h1 : ∀ ε : ℝ, ε ∈ Set.Ioo (0:ℝ) 1 → Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (B ε i 0 - 1 / ((m:ℝ)+1))^2)) *
      (((m+1).descFactorial k : ℝ)^2 / ((m:ℝ)+1)^k) ≤ Form (fun _ : Fin k => B ε) := by
    intro ε hε
    rw [form_eq_sub]
    apply mid_lower_pos m k hm hk3 hk
    · intro i l
      have h2 := mul_nonneg (by linarith [hε.2] : 0 ≤ 1 - ε) (hA.1 i (σ l))
      have h3 : 0 < ε * (1 / ((m:ℝ)+1)) := mul_pos hε.1 (by positivity)
      simp only [B]; linarith
    · intro i
      simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Equiv.sum_comp σ (fun l => A i l), hA.2.1]
      simp; field_simp; ring
    · intro l
      simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hA.2.2]
      simp; field_simp; ring
  have c1 : Continuous (fun ε : ℝ => Real.exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (B ε i 0 - 1 / ((m:ℝ)+1))^2)) *
      (((m+1).descFactorial k : ℝ)^2 / ((m:ℝ)+1)^k)) := by
    simp only [B]; fun_prop
  have c2 : Continuous (fun ε : ℝ => Form (fun _ : Fin k => B ε)) := by
    simp only [B]; unfold Form Kr; fun_prop
  have h2 := le_of_tendsto_of_tendsto ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((c2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)) h1)
  have e : B 0 = (fun i l => A i (σ l)) := by funext i l; simp [B]
  have e2 : Form (fun _ : Fin k => B 0) = (k.factorial : ℝ) * subpermanents A k := by
    rw [e, ← form_eq_sub]; exact sub_perm_col A σ
  rw [e2] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 4
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [B, hσ]

/-- lower bound for proper degrees (written proof (2), linearized) -/
theorem mid_lower {n : ℕ} (hn : 5 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ)
    (hk3 : 3 ≤ k) (hk : k < n) :
    (1 + 5/(4*(n:ℝ)^2) * ((k:ℝ)*(k-1)/(n*(n-1))) * fro (A - Jm n)) * ((n.descFactorial k : ℝ)^2 / (n:ℝ)^k) ≤
      (k.factorial : ℝ) * subpermanents A k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hmp : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  push_cast
  set D := ((m+1).descFactorial k : ℝ)^2 / ((m:ℝ)+1)^k with hD
  have hDp : 0 ≤ D := by positivity
  have h1 : ∀ j ∈ Finset.univ, (1 + 5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i j - 1 / ((m:ℝ)+1))^2)) * D ≤ (k.factorial : ℝ) * subpermanents A k := by
    intro j _
    refine le_trans ?_ (mid_lower_col m k (by omega) hk3 hk A hA j)
    apply mul_le_mul_of_nonneg_right _ hDp
    linarith [Real.add_one_le_exp (5/(4*((m:ℝ)+1)) * ((k:ℝ)*(k-1)/(((m:ℝ)+1)*m) * ∑ i, (A i j - 1 / ((m:ℝ)+1))^2))]
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have e : ∑ j, ∑ i, (A i j - 1 / ((m:ℝ)+1))^2 = fro (A - Jm (m+1)) := by
    unfold fro; rw [Finset.sum_comm]; simp [Jm]
  rw [e] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  apply le_of_mul_le_mul_left _ hmp
  refine le_trans (le_of_eq ?_) h2
  have : (m:ℝ) + 1 - 1 = m := by ring
  rw [this]
  field_simp

theorem mid_case {n : ℕ} (hn : 5 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A) (k : ℕ)
    (hk3 : 3 ≤ k) (hk : k < n) :
    subpermanents (negativeTransform A) k ≤ subpermanents A k := by
  have hf : (0:ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ hf
  refine (transform_upper (by omega) A hA k).trans (le_trans ?_ (mid_lower hn A hA k hk3 hk))
  have h1 := scal_mid hn k hk3 hk
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hr : 0 ≤ fro (A - Jm n) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 ((n.descFactorial k : ℝ)^2 / (n:ℝ)^k)) (div_nonneg hr hn1.le)
  refine (add_le_add_right h2 _).trans (le_of_eq ?_)
  generalize 5/(4*(n:ℝ)^2) * ((k:ℝ)*(k-1)/(n*(n-1))) = g
  generalize (n.descFactorial k : ℝ)^2 / (n:ℝ)^k = D
  field_simp
  ring

end Prove2MeMalek.Proof_negative_transform

open Prove2MeMalek.Proof_negative_transform

theorem Prove2MeMalek.negative_transform {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ n) :
    subpermanents (negativeTransform A) k ≤ subpermanents A k := by
  by_cases h2 : k ≤ 2
  · exact small_k hn A hA k h2
  by_cases h5 : 5 ≤ n
  · rcases Nat.lt_or_ge k n with h | h
    · exact mid_case h5 A hA k (by omega) h
    · have : k = n := by omega
      subst this
      exact full5 h5 A hA
  · have hc : (n = 3 ∧ k = 3) ∨ (n = 4 ∧ k = 3) ∨ (n = 4 ∧ k = 4) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact case33 A hA
    · exact case43 A hA
    · exact case44 A hA
