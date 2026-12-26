-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSteinerbergerHyperbolicGeodesics.Proof_nonattaining_base_function.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSteinerbergerHyperbolicGeodesics

open Prove2MeSteinerbergerHyperbolicGeodesics

open scoped BigOperators

namespace Prove2MeSteinerbergerHyperbolicGeodesics.Proof_nonattaining_base_function

noncomputable def toH : Half ≃ₜ UpperHalfPlane where
  toFun p := ⟨⟨p.val.1, p.val.2⟩, p.property⟩
  invFun z := ⟨((z : ℂ).re, (z : ℂ).im), z.coe_im_pos⟩
  left_inv p := by rfl
  right_inv z := by rfl
  continuous_toFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have : (UpperHalfPlane.coe ∘ fun p : Half => (⟨⟨p.val.1, p.val.2⟩, p.property⟩ : UpperHalfPlane))
      = fun p : Half => Complex.equivRealProdCLM.symm p.val := by
      funext p; apply Complex.ext <;> simp
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_re.comp UpperHalfPlane.isEmbedding_coe.continuous).prodMk
      (Complex.continuous_im.comp UpperHalfPlane.isEmbedding_coe.continuous)

lemma distance_eq (p q : Half) : distance p q = dist (toH p) (toH q) := by
  have h := UpperHalfPlane.cosh_dist (toH p) (toH q)
  rw [← Real.arcosh_cosh (dist_nonneg (x := toH p) (y := toH q)), h]
  have h2 : dist (toH p : ℂ) (toH q : ℂ) ^ 2 = (p.val.1-q.val.1)^2+(p.val.2-q.val.2)^2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp [toH]; ring
  rw [h2]
  rfl

lemma den_ne {a b c d x y : ℝ} (h : a*d-b*c=1) (hy : 0 < y) :
    (c * x + d) ^ 2 + (c * y) ^ 2 ≠ 0 := by
  intro h0
  have e1 : c * y = 0 := by nlinarith [sq_nonneg (c * x + d), sq_nonneg (c * y)]
  have e2 : c * x + d = 0 := by nlinarith [sq_nonneg (c * x + d), sq_nonneg (c * y)]
  have e3 : c = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · exact absurd h hy.ne'
  subst e3
  have : d = 0 := by linarith
  subst this
  norm_num at h

lemma toH_smul {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (hg : Mobius g) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ p : Half, toH (g • p) = A • toH p := by
  obtain ⟨a, b, c, d, h, H⟩ := hg
  have hA : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, A 0 0 = a ∧ A 0 1 = b ∧ A 1 0 = c ∧ A 1 1 = d :=
    ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨A, A1, A2, A3, A4⟩ := hA
  refine ⟨A, fun p => ?_⟩
  obtain ⟨h1, h2⟩ := H p
  have hy : 0 < p.val.2 := p.property
  have hden := den_ne (x := p.val.1) h hy
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have hden' : (c : ℂ) * (toH p : ℂ) + d ≠ 0 := by
    intro h0
    apply hden
    have r := congrArg Complex.re h0
    have i := congrArg Complex.im h0
    simp [toH] at r i
    rw [r]
    rcases i with i | i
    · rw [i]; ring
    · exact absurd i hy.ne'
  have hc : (toH (g • p) : ℂ) * ((c : ℂ) * (toH p : ℂ) + d) = a * (toH p : ℂ) + b := by
    have e1 : (toH (g • p) : ℂ) = ⟨(g • p).val.1, (g • p).val.2⟩ := rfl
    have e2 : (toH p : ℂ) = ⟨p.val.1, p.val.2⟩ := rfl
    rw [e1, e2, h1, h2]
    have hr : ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2)⁻¹ * ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2) = 1 :=
      inv_mul_cancel₀ hden
    rw [div_eq_mul_inv, div_eq_mul_inv]
    generalize ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2)⁻¹ = r at hr
    apply Complex.ext
    · simp
      linear_combination (a * p.val.1 + b) * hr + r * c * p.val.2 ^ 2 * h
    · simp
      linear_combination (a * p.val.2) * hr - p.val.2 * r * (c * p.val.1 + d) * h
  simp only [A1, A2, A3, A4, Algebra.algebraMap_self, RingHom.id_apply]
  rw [eq_div_iff hden']
  exact hc

lemma distance_smul {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (hg : Mobius g) (p q : Half) :
    distance (g • p) (g • q) = distance p q := by
  obtain ⟨A, hA⟩ := toH_smul g hg
  rw [distance_eq, distance_eq, hA, hA, dist_smul]

noncomputable def bil (X Y : ℝ × ℝ × ℝ) : ℝ := (X.1*Y.2.2+X.2.2*Y.1-2*X.2.1*Y.2.1)/2

lemma bil_comm (X Y : ℝ × ℝ × ℝ) : bil X Y = bil Y X := by unfold bil; ring

lemma bil_add_left (X Y Z : ℝ × ℝ × ℝ) : bil (X+Y) Z = bil X Z + bil Y Z := by
  simp only [bil, Prod.fst_add, Prod.snd_add]; ring

lemma bil_sub_left (X Y Z : ℝ × ℝ × ℝ) : bil (X-Y) Z = bil X Z - bil Y Z := by
  simp only [bil, Prod.fst_sub, Prod.snd_sub]; ring

lemma bil_smul_left (r : ℝ) (X Z : ℝ × ℝ × ℝ) : bil (r • X) Z = r * bil X Z := by
  simp only [bil, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma bil_add_right (X Y Z : ℝ × ℝ × ℝ) : bil Z (X+Y) = bil Z X + bil Z Y := by
  rw [bil_comm, bil_add_left, bil_comm X, bil_comm Y]

lemma bil_sub_right (X Y Z : ℝ × ℝ × ℝ) : bil Z (X-Y) = bil Z X - bil Z Y := by
  rw [bil_comm, bil_sub_left, bil_comm X, bil_comm Y]

lemma bil_smul_right (r : ℝ) (X Z : ℝ × ℝ × ℝ) : bil Z (r • X) = r * bil Z X := by
  rw [bil_comm, bil_smul_left, bil_comm X]

noncomputable def emb (p : Half) : ℝ × ℝ × ℝ :=
  (1/p.val.2, p.val.1/p.val.2, (p.val.1^2+p.val.2^2)/p.val.2)

lemma emb_pos (p : Half) : 0 < (emb p).1 := one_div_pos.2 p.property

lemma bil_emb (p q : Half) : bil (emb p) (emb q) = Real.cosh (distance p q) := by
  have hp : 0 < p.val.2 := p.property
  have hq : 0 < q.val.2 := q.property
  rw [distance_eq, UpperHalfPlane.cosh_dist']
  change _ = ((p.val.1 - q.val.1)^2 + p.val.2^2 + q.val.2^2)/(2*p.val.2*q.val.2)
  simp only [bil, emb]
  field_simp
  ring

lemma emb_inj {p q : Half} (h : emb p = emb q) : p = q := by
  have hp : 0 < p.val.2 := p.property
  have hq : 0 < q.val.2 := q.property
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => x.2.1) h
  simp only [emb] at h1 h2
  have h3 : p.val.2 = q.val.2 := by
    rw [one_div, one_div] at h1; exact inv_injective h1
  rw [h3, div_left_inj' hq.ne'] at h2
  exact Subtype.ext (Prod.ext h2 h3)

/-- a null vector orthogonal to a timelike vector vanishes -/
lemma null_zero {P W : ℝ × ℝ × ℝ} (hP : bil P P = 1) (h1 : bil W P = 0) (h2 : bil W W = 0) :
    W = 0 := by
  obtain ⟨a, b, c⟩ := P
  obtain ⟨u, v, w⟩ := W
  simp only [bil] at hP h1 h2
  have ha : a ≠ 0 := by rintro rfl; nlinarith [sq_nonneg b]
  have e : (a*v-b*u)^2+u^2 = 0 := by
    linear_combination (-u^2)*hP + (2*a*u)*h1 - a^2*h2
  have hu : u = 0 := by nlinarith [sq_nonneg (a*v-b*u), sq_nonneg u]
  subst hu
  have hv : v = 0 := by
    have : (a*v)^2 = 0 := by linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact (mul_eq_zero.1 this).resolve_left ha
  subst hv
  have hw : w = 0 := by
    have : a * w = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ha
  subst hw
  rfl

/-- exponential form of a unit speed geodesic -/
lemma geod_exp {c : ℝ → Half} (h : ∀ s t : ℝ, distance (c s) (c t) = |s-t|) :
    ∃ N N' : ℝ × ℝ × ℝ, bil N N = 0 ∧ bil N' N' = 0 ∧ bil N N' = 1/2 ∧
      ∀ t, emb (c t) = Real.exp t • N + Real.exp (-t) • N' := by
  have hB : ∀ s t, bil (emb (c s)) (emb (c t)) = Real.cosh (s-t) := fun s t => by
    rw [bil_emb, h, Real.cosh_abs]
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hsd : Real.sinh 1 = (Real.exp 1 - Real.exp (-1))/2 := Real.sinh_eq 1
  have h00 := hB 0 0
  have h01 := hB 0 1
  have h10 := hB 1 0
  have h11 := hB 1 1
  have hc1 : Real.cosh (0-1) = (Real.exp 1 + Real.exp (-1))/2 := by
    rw [zero_sub, Real.cosh_neg, Real.cosh_eq]
  have hc2 : Real.cosh (1-0) = (Real.exp 1 + Real.exp (-1))/2 := by rw [sub_zero, Real.cosh_eq]
  rw [hc1] at h01
  rw [hc2] at h10
  rw [sub_self, Real.cosh_zero] at h00 h11
  set P := emb (c 0)
  set Q := emb (c 1)
  set x := Real.exp 1
  set y := Real.exp (-1)
  have hxy : x - y ≠ 0 := by intro h; rw [h] at hsd; simp at hsd
  obtain ⟨N, hNd⟩ : ∃ N, N = (1/(x-y)) • (Q - y • P) := ⟨_, rfl⟩
  obtain ⟨N', hNd'⟩ : ∃ N', N' = (1/(x-y)) • (x • P - Q) := ⟨_, rfl⟩
  have f1 : bil N N = 0 := by
    rw [hNd]
    simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, h00, h01, h10, h11]
    field_simp
    linear_combination (-2)*he
  have f2 : bil N' N' = 0 := by
    rw [hNd']
    simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, h00, h01, h10, h11]
    field_simp
    linear_combination (-2)*he
  have f3 : bil N N' = 1/2 := by
    rw [hNd, hNd']
    simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, h00, h01, h10, h11]
    field_simp
    linear_combination 2*he
  have f3' : bil N' N = 1/2 := by rw [bil_comm, f3]
  have hPN : P = N + N' := by
    rw [hNd, hNd', ← smul_add]
    have : Q - y • P + (x • P - Q) = (x-y) • P := by rw [sub_smul]; abel
    rw [this, smul_smul, one_div, inv_mul_cancel₀ hxy, one_smul]
  refine ⟨N, N', f1, f2, f3, ?_⟩
  intro t
  have k0 := hB t 0
  have k1 := hB t 1
  have ktt := hB t t
  have hz : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have d0 : Real.cosh (t-0) = (Real.exp t + Real.exp (-t))/2 := by rw [sub_zero, Real.cosh_eq]
  have d1 : Real.cosh (t-1) = (Real.exp t * y + x * Real.exp (-t))/2 := by
    rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, neg_add, neg_neg, Real.exp_add]; ring
  rw [d0] at k0
  rw [d1] at k1
  rw [sub_self, Real.cosh_zero] at ktt
  change bil (emb (c t)) P = _ at k0
  change bil (emb (c t)) Q = _ at k1
  generalize emb (c t) = X at *
  generalize Real.exp t = z at *
  generalize Real.exp (-t) = z' at *
  have g1 : bil X N = z'/2 := by
    rw [hNd]
    simp only [bil_smul_right, bil_sub_right, k0, k1]
    field_simp
    ring
  have g2 : bil X N' = z/2 := by
    rw [hNd']
    simp only [bil_smul_right, bil_sub_right, k0, k1]
    field_simp
    ring
  have g1' : bil N X = z'/2 := by rw [bil_comm, g1]
  have g2' : bil N' X = z/2 := by rw [bil_comm, g2]
  rw [← sub_eq_zero]
  refine null_zero (P := P) h00 ?_ ?_
  · rw [hPN]
    simp only [bil_smul_left, bil_sub_left, bil_add_left, bil_add_right, f1, f2, f3, f3', g1, g2]
    ring
  · simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, bil_add_left, bil_add_right,
      f1, f2, f3, f3', g1, g2, g1', g2', ktt]
    linear_combination -hz

lemma axis_unique {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (hg : Mobius g)
    {c c' : ℝ → Half} {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (h : ∀ s t : ℝ, distance (c s) (c t) = |s-t|) (h' : ∀ s t : ℝ, distance (c' s) (c' t) = |s-t|)
    (hc : ∀ t, g • c t = c (t+T)) (hc' : ∀ t, g • c' t = c' (t+T')) :
    ∃ s0, ∀ t, c' t = c (t+s0) := by
  obtain ⟨N, N', n1, n2, n3, hN⟩ := geod_exp h
  obtain ⟨M, M', m1, m2, m3, hM⟩ := geod_exp h'
  have hF : ∀ s t, Real.cosh (distance (c s) (c' t)) = Real.exp s * Real.exp t * bil N M
      + Real.exp s * Real.exp (-t) * bil N M' + Real.exp (-s) * Real.exp t * bil N' M
      + Real.exp (-s) * Real.exp (-t) * bil N' M' := by
    intro s t
    rw [← bil_emb, hN, hM]
    simp only [bil_smul_left, bil_smul_right, bil_add_left, bil_add_right]
    ring
  have hper : ∀ n : ℕ, ∀ s t, distance (c (s + n*T)) (c' (t+n*T')) = distance (c s) (c' t) := by
    intro n
    induction n with
    | zero => intro s t; simp
    | succ n ih =>
      intro s t
      rw [← ih s t, ← distance_smul g hg (c (s+n*T)), hc, hc']
      push_cast
      ring_nf
  -- vanishing of the dominant coefficients
  have lim0 : ∀ r : ℝ, 0 < r → Filter.Tendsto (fun n : ℕ => Real.exp (-(n*r))) Filter.atTop (nhds 0) := by
    intro r hr
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  have hu : bil N M = 0 := by
    have e : ∀ n : ℕ, bil N M = Real.exp (-(n*(T+T'))) * Real.cosh (distance (c 0) (c' 0))
        - Real.exp (-(n*(2*T'))) * bil N M' - Real.exp (-(n*(2*T))) * bil N' M
        - Real.exp (-(n*(T+T'))) * Real.exp (-(n*(T+T'))) * bil N' M' := by
      intro n
      rw [← hper n 0 0, hF]
      have a1 : Real.exp (-(n*(T+T'))) = Real.exp (-(n*T)) * Real.exp (-(n*T')) := by
        rw [← Real.exp_add]; ring_nf
      have a2 : Real.exp (-(n*(2*T'))) = Real.exp (-(n*T')) * Real.exp (-(n*T')) := by
        rw [← Real.exp_add]; ring_nf
      have a3 : Real.exp (-(n*(2*T))) = Real.exp (-(n*T)) * Real.exp (-(n*T)) := by
        rw [← Real.exp_add]; ring_nf
      have b1 : Real.exp (n*T) * Real.exp (-(n*T)) = 1 := by rw [← Real.exp_add]; simp
      have b2 : Real.exp (n*T') * Real.exp (-(n*T')) = 1 := by rw [← Real.exp_add]; simp
      rw [a1, a2, a3, zero_add, zero_add]
      generalize Real.exp (n*T) = p at *
      generalize Real.exp (n*T') = q at *
      generalize Real.exp (-(n*T)) = p' at *
      generalize Real.exp (-(n*T')) = q' at *
      linear_combination (-(bil N M)*q*q' - q'^2*bil N M')*b1 - (bil N M + p'^2*bil N' M)*b2
    have l1 := lim0 (T+T') (by positivity)
    have l2 := lim0 (2*T') (by positivity)
    have l3 := lim0 (2*T) (by positivity)
    have := (((l1.mul_const (Real.cosh (distance (c 0) (c' 0)))).sub (l2.mul_const (bil N M'))).sub
      (l3.mul_const (bil N' M))).sub ((l1.mul l1).mul_const (bil N' M'))
    simp only [← e] at this
    simpa using tendsto_nhds_unique tendsto_const_nhds this
  have hz : bil N' M' = 0 := by
    have e : ∀ n : ℕ, bil N' M' = Real.exp (-(n*(T+T'))) * Real.cosh (distance (c 0) (c' 0))
        - Real.exp (-(n*(2*T'))) * bil N' M - Real.exp (-(n*(2*T))) * bil N M'
        - Real.exp (-(n*(T+T'))) * Real.exp (-(n*(T+T'))) * bil N M := by
      intro n
      have hp := hper n (-(n*T)) (-(n*T'))
      rw [neg_add_cancel, neg_add_cancel] at hp
      rw [hp, hF]
      have a1 : Real.exp (-(n*(T+T'))) = Real.exp (-(n*T)) * Real.exp (-(n*T')) := by
        rw [← Real.exp_add]; ring_nf
      have a2 : Real.exp (-(n*(2*T'))) = Real.exp (-(n*T')) * Real.exp (-(n*T')) := by
        rw [← Real.exp_add]; ring_nf
      have a3 : Real.exp (-(n*(2*T))) = Real.exp (-(n*T)) * Real.exp (-(n*T)) := by
        rw [← Real.exp_add]; ring_nf
      have b1 : Real.exp (n*T) * Real.exp (-(n*T)) = 1 := by rw [← Real.exp_add]; simp
      have b2 : Real.exp (n*T') * Real.exp (-(n*T')) = 1 := by rw [← Real.exp_add]; simp
      rw [a1, a2, a3, neg_neg, neg_neg]
      generalize Real.exp (n*T) = p at *
      generalize Real.exp (n*T') = q at *
      generalize Real.exp (-(n*T)) = p' at *
      generalize Real.exp (-(n*T')) = q' at *
      linear_combination (-(bil N' M')*q*q' - q'^2*bil N' M)*b1 - (bil N' M' + p'^2*bil N M')*b2
    have l1 := lim0 (T+T') (by positivity)
    have l2 := lim0 (2*T') (by positivity)
    have l3 := lim0 (2*T) (by positivity)
    have := (((l1.mul_const (Real.cosh (distance (c 0) (c' 0)))).sub (l2.mul_const (bil N' M))).sub
      (l3.mul_const (bil N M'))).sub ((l1.mul l1).mul_const (bil N M))
    simp only [← e] at this
    simpa using tendsto_nhds_unique tendsto_const_nhds this
  have n3' : bil N' N = 1/2 := by rw [bil_comm, n3]
  have hP : bil (N+N') (N+N') = 1 := by
    simp only [bil_add_left, bil_add_right, n1, n2, n3, n3']; norm_num
  have hM1 : M = (2 * bil N' M) • N := by
    rw [← sub_eq_zero]
    refine null_zero hP ?_ ?_
    · simp only [bil_sub_left, bil_smul_left, bil_add_right, n1, n3, bil_comm M, hu]; ring
    · simp only [bil_sub_left, bil_smul_left, bil_sub_right, bil_smul_right, n1, m1, bil_comm M N, hu]; ring
  have hM2 : M' = (2 * bil N M') • N' := by
    rw [← sub_eq_zero]
    refine null_zero hP ?_ ?_
    · simp only [bil_sub_left, bil_smul_left, bil_add_right, n2, n3', bil_comm M', hz]; ring
    · simp only [bil_sub_left, bil_smul_left, bil_sub_right, bil_smul_right, n2, m2, bil_comm M' N', hz]; ring
  set v := bil N M'
  set w := bil N' M
  have hvw : (2*w)*(2*v) = 1 := by
    rw [hM1, hM2, bil_smul_left, bil_smul_right, n3] at m3
    linarith
  have hsum : 1 ≤ v + w := by
    have := hF 0 0
    simp only [Real.exp_zero, neg_zero, hu, hz] at this
    have h1 := Real.one_le_cosh (distance (c 0) (c' 0))
    linarith
  have hw : 0 < 2*w := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨Real.log (2*w), fun t => emb_inj ?_⟩
  rw [hM, hN, hM1, hM2, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hw,
    smul_smul, smul_smul]
  have : (2*w)⁻¹ = 2*v := by
    rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_left hvw
  rw [this]

lemma continuous_act {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (hg : Mobius g) :
    Continuous (fun p : Half => g • p) := by
  obtain ⟨A, hA⟩ := toH_smul g hg
  have : (fun p : Half => g • p) = fun p => toH.symm (A • toH p) := by
    funext p; rw [← hA]; simp
  rw [this]
  exact toH.symm.continuous.comp ((continuous_const_smul A).comp toH.continuous)

lemma geod_continuous {c : ℝ → Half} (h : ∀ s t : ℝ, distance (c s) (c t) = |s-t|) :
    Continuous c := by
  have : Isometry (fun t => toH (c t)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [← distance_eq, h, Real.dist_eq]
  have h2 : c = fun t => toH.symm (toH (c t)) := by funext t; simp
  rw [h2]
  exact toH.symm.continuous.comp this.continuous

noncomputable def extAct {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (p : Plane) : Plane :=
  if h : 0 < p.2 then (g • (⟨p, h⟩ : Half)).val else p

lemma extAct_val {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (p : Half) :
    extAct g p.val = (g • p).val := by
  have : 0 < p.val.2 := p.property
  simp [extAct, this]

lemma isOpen_Upper : IsOpen Upper := isOpen_lt continuous_const continuous_snd

lemma extAct_smooth {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (hg : Mobius g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extAct g) Upper := by
  obtain ⟨a, b, c, d, h, H⟩ := hg
  have : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Plane =>
      ((((a*p.1+b)*(c*p.1+d)+a*c*p.2^2)/((c*p.1+d)^2+(c*p.2)^2) : ℝ),
        (p.2/((c*p.1+d)^2+(c*p.2)^2) : ℝ))) Upper := by
    apply ContDiffOn.prodMk
    · apply ContDiffOn.div
      · fun_prop
      · fun_prop
      · intro p hp; exact den_ne h hp
    · apply ContDiffOn.div
      · fun_prop
      · fun_prop
      · intro p hp; exact den_ne h hp
  refine this.congr ?_
  intro p hp
  have e := H ⟨p, hp⟩
  have e2 := extAct_val g ⟨p, hp⟩
  simp only at e2
  rw [e2]
  exact Prod.ext e.1 e.2

lemma compact_pre {N : Set Plane} (hN : IsCompact N) (h : N ⊆ Upper) :
    IsCompact (Subtype.val ⁻¹' N : Set Half) := by
  rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
  have : (Half ∩ N : Set Plane) = N := Set.inter_eq_right.2 h
  rwa [this]

lemma exists_inv {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ)
    (Λ : Set Half) (hc : IsClosed Λ) (hinv : ∀ g : Γ, ∀ p, p ∈ Λ → g • p ∈ Λ) :
    ∃ h : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h Upper ∧ (∀ g : Γ, ∀ p : Half, h (g • p).val = h p.val) ∧
      (∀ p : Half, p ∈ Λ → h p.val = 0) ∧ (∀ p : Half, p ∉ Λ → 0 < h p.val) := by
  obtain ⟨hM, -, hP, K, hK, hKc⟩ := hΓ
  have hK' : IsCompact (Subtype.val '' K : Set Plane) := hK.image continuous_subtype_val
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK' isOpen_Upper
    (by rintro _ ⟨p, -, rfl⟩; exact p.property)
  have ho : IsOpen (Subtype.val '' Λᶜ : Set Plane) :=
    (isOpen_Upper.isOpenMap_subtype_val : IsOpenMap (Subtype.val : Half → Plane)) _ hc.isOpen_compl
  obtain ⟨w, hw1, hw2, hw3⟩ := (isOpen_interior.inter ho : IsOpen (interior L ∩ _)).exists_contDiff_support_eq
    (n := ⊤)
  have hw0 : ∀ p, 0 ≤ w p := fun p => (hw3 ⟨p, rfl⟩).1
  have hloc : ∀ N : Set Plane, IsCompact N → N ⊆ Upper →
      ∃ F : Finset Γ, ∀ p : Half, p.val ∈ N → Function.support (fun g : Γ => w (extAct g p.val)) ⊆ F := by
    intro N hN hNU
    have hf := hP _ (compact_pre (hN.union hL) (Set.union_subset hNU hLU))
    refine ⟨hf.toFinset, fun p hp g hg => ?_⟩
    have h1 : extAct g p.val ∈ Function.support w := hg
    rw [hw1, extAct_val] at h1
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    exact ⟨p, Or.inl hp, Or.inr (interior_subset h1.1)⟩
  refine ⟨fun p => ∑ᶠ g : Γ, w (extAct g p), ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨N, hN, hpN, hNU⟩ := exists_compact_between (isCompact_singleton (x := p)) isOpen_Upper
      (by simpa using hp)
    obtain ⟨F, hF⟩ := hloc N hN hNU
    apply ContDiffAt.contDiffWithinAt
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => ∑ g ∈ F, w (extAct g p)) p := by
      apply ContDiffAt.sum
      intro g _
      exact hw2.contDiffAt.comp p ((extAct_smooth g (hM g)).contDiffAt (isOpen_Upper.mem_nhds hp))
    refine hs.congr_of_eventuallyEq ?_
    have : interior N ∈ nhds p := isOpen_interior.mem_nhds (hpN rfl)
    filter_upwards [this] with q hq
    exact finsum_eq_sum_of_support_subset _ (hF ⟨q, hNU (interior_subset hq)⟩ (interior_subset hq))
  · intro g p
    have : (fun k : Γ => w (extAct k (g • p).val)) = fun k => w (extAct (Equiv.mulRight g k) p.val) := by
      funext k
      rw [extAct_val, extAct_val, Equiv.coe_mulRight, mul_smul]
    simp only [this]
    exact finsum_comp_equiv (Equiv.mulRight g) (f := fun k => w (extAct k p.val))
  · intro p hp
    have : ∀ k : Γ, w (extAct k p.val) = 0 := by
      intro k
      rw [extAct_val]
      by_contra h0
      have h1 : (k • p).val ∈ Function.support w := h0
      rw [hw1] at h1
      obtain ⟨q, hq, hqe⟩ := h1.2
      exact hq (Subtype.val_injective hqe ▸ hinv k p hp)
    simp [this]
  · intro p hp
    obtain ⟨g, hg⟩ := hKc p
    obtain ⟨F, hF⟩ := hloc {p.val} isCompact_singleton
      (Set.singleton_subset_iff.2 p.property)
    refine finsum_pos' (fun k => hw0 _) ⟨g, ?_⟩ (F.finite_toSet.subset (hF p rfl))
    refine lt_of_le_of_ne (hw0 _) (Ne.symm ?_)
    have : (g • p).val ∈ Function.support w := by
      rw [hw1]
      refine ⟨hKL ⟨_, hg, rfl⟩, ⟨g • p, fun h => hp ?_, rfl⟩⟩
      have := hinv g⁻¹ _ h
      rwa [inv_smul_smul] at this
    rw [extAct_val]; exact this

lemma gap {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ)
    (f : Plane → ℝ) (hf : ContinuousOn f Upper) (hinv : ∀ g : Γ, ∀ p : Half, f (g • p).val = f p.val)
    (M : ℝ) (hM : ∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → |mean f c T| < M) (L : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ → Half, ∀ T : ℝ,
        Closed Γ c T → T ≤ L → |mean f c T| ≤ M-η := by
  obtain ⟨hMo, hfree, hP, K, hK, hKc⟩ := hΓ
  by_contra hcon
  push Not at hcon
  have hfc : Continuous (fun p : Half => f p.val) :=
    hf.comp_continuous continuous_subtype_val (fun p => p.property)
  have key : ∀ n : ℕ, ∃ c : ℝ → Half, ∃ T : ℝ, ∃ g : Γ, c 0 ∈ K ∧
      (∀ s t : ℝ, dist (toH (c s)) (toH (c t)) = |s-t|) ∧ (∀ t, g • c t = c (t+T)) ∧ 0 < T ∧ T ≤ L ∧
      M - 1/((n:ℝ)+1) < |∫ s in (0:ℝ)..1, f (c (T*s)).val| := by
    intro n
    obtain ⟨c, T, ⟨hT, hiso, g, hg⟩, hTL, hm⟩ := hcon (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨k, hk⟩ := hKc (c 0)
    refine ⟨fun t => k • c t, T, k * g * k⁻¹, hk, ?_, ?_, hT, hTL, ?_⟩
    · intro s t
      rw [← distance_eq, distance_smul k (hMo k), hiso]
    · intro t
      simp only [mul_smul, inv_smul_smul, hg]
    · refine lt_of_lt_of_eq hm ?_
      simp only [hinv, mean]
      rw [intervalIntegral.integral_comp_mul_left (fun t => f (c t).val) hT.ne']
      simp [div_eq_inv_mul]
  choose c T g h0 hiso hg hT hTL hm using key
  have hb : Bornology.IsBounded (toH '' K) := (hK.image toH.continuous).isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall UpperHalfPlane.I
  let B : ℝ → Set Half := fun r => toH ⁻¹' (Metric.closedBall UpperHalfPlane.I (R + r))
  have hB : ∀ r, IsCompact (B r) := fun r => by
    have := (isCompact_closedBall UpperHalfPlane.I (R + r)).image toH.symm.continuous
    rwa [toH.symm.image_eq_preimage_symm] at this
  have hcB : ∀ n t r, |t| ≤ r → c n t ∈ B r := by
    intro n t r htr
    have h1 : dist (toH (c n 0)) UpperHalfPlane.I ≤ R := hR ⟨_, h0 n, rfl⟩
    have h2 := hiso n t 0
    have h3 := dist_triangle (toH (c n t)) (toH (c n 0)) UpperHalfPlane.I
    rw [sub_zero] at h2
    change dist (toH (c n t)) UpperHalfPlane.I ≤ R + r
    linarith
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  have hlim : ∀ t, ∃ x : Half, Filter.Tendsto (fun n => c n t) U (nhds x) := by
    intro t
    obtain ⟨x, -, hx⟩ := (hB |t|).ultrafilter_le_nhds (U.map (fun n => c n t))
      (by
        rw [Filter.le_principal_iff]
        change _ ∈ Filter.map (fun n => c n t) (U : Filter ℕ)
        exact Filter.mem_map.2 (Filter.univ_mem' (fun n : ℕ => hcB n t _ le_rfl)))
    exact ⟨x, hx⟩
  choose c' hc' using hlim
  obtain ⟨T', hT'm, hT'⟩ : ∃ x ∈ Set.Icc 0 L, Filter.Tendsto T U (nhds x) := by
    obtain ⟨x, h, hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).ultrafilter_le_nhds (U.map T)
      (by
        rw [Filter.le_principal_iff]
        change _ ∈ Filter.map T (U : Filter ℕ)
        exact Filter.mem_map.2 (Filter.univ_mem' (fun n : ℕ => ⟨(hT n).le, hTL n⟩)))
    exact ⟨x, h, hx⟩
  have hF := hP _ (hB L)
  obtain ⟨g', hg'⟩ : ∃ g', ∀ᶠ n in (U : Filter ℕ), g n = g' := by
    have : ∀ᶠ n in (U : Filter ℕ), ∃ k ∈ {g : Γ | ∃ p ∈ B L, g • p ∈ B L}, g n = k := by
      refine Filter.Eventually.of_forall (fun n => ⟨g n, ?_, rfl⟩)
      refine ⟨c n 0, hcB n 0 L (by simpa using (hT n).le.trans (hTL n)), ?_⟩
      rw [hg]
      apply hcB
      rw [zero_add, abs_of_pos (hT n)]; exact hTL n
    rw [Ultrafilter.eventually_exists_mem_iff hF] at this
    obtain ⟨k, -, hk⟩ := this
    exact ⟨k, hk⟩
  have hisoL : ∀ s t : ℝ, dist (toH (c' s)) (toH (c' t)) = |s-t| := by
    intro s t
    have h1 := ((toH.continuous.tendsto _).comp (hc' s)).dist ((toH.continuous.tendsto _).comp (hc' t))
    refine tendsto_nhds_unique h1 ?_
    simp only [Function.comp, hiso]
    exact tendsto_const_nhds
  -- joint convergence
  have hjoint : ∀ {ι : Type} (l : Filter ι) (N : ι → ℕ) (τ : ι → ℝ) (t : ℝ),
      Filter.Tendsto N l U → Filter.Tendsto τ l (nhds t) →
      Filter.Tendsto (fun i => c (N i) (τ i)) l (nhds (c' t)) := by
    intro ι l N τ t hN hτ
    have : Filter.Tendsto (fun i => toH (c (N i) (τ i))) l (nhds (toH (c' t))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have a1 : Filter.Tendsto (fun i => |τ i - t|) l (nhds 0) := by
        have := (hτ.sub_const t).abs
        simpa using this
      have a2 : Filter.Tendsto (fun i => dist (toH (c (N i) t)) (toH (c' t))) l (nhds 0) :=
        (tendsto_iff_dist_tendsto_zero.1 ((toH.continuous.tendsto _).comp (hc' t))).comp hN
      refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using a1.add a2)
      rw [← hiso (N i)]
      exact dist_triangle _ _ _
    have h2 := (toH.symm.continuous.tendsto _).comp this
    simpa [Function.comp_def] using h2
  have hgL : ∀ t, g' • c' t = c' (t + T') := by
    intro t
    have h1 := ((continuous_act g' (hMo g')).tendsto _).comp (hc' t)
    have h2 := hjoint U id (fun n => t + T n) (t + T') Filter.tendsto_id (hT'.const_add t)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hg'] with n hn
    simp only [Function.comp, id]
    rw [← hn, hg]
  have hT'0 : 0 < T' := by
    refine lt_of_le_of_ne hT'm.1 (fun h => ?_)
    have h1 := hgL 0
    rw [← h, add_zero] at h1
    have h2 := hfree _ _ h1
    obtain ⟨n, hn⟩ := hg'.exists
    have h3 := hg n 0
    rw [hn, h2, one_smul, zero_add] at h3
    have h4 := hiso n 0 (T n)
    rw [← h3, dist_self, zero_sub, abs_neg, abs_of_pos (hT n)] at h4
    exact (hT n).ne h4
  have hcl : Closed Γ c' T' := ⟨hT'0, fun s t => by rw [distance_eq, hisoL], g', hgL⟩
  have hcont : ∀ n, Continuous (fun s => f (c n (T n * s)).val) := fun n =>
    hfc.comp ((geod_continuous (fun s t => by rw [distance_eq, hiso])).comp (continuous_const_mul (T n)))
  have hcont' : Continuous (fun s => f (c' (T' * s)).val) :=
    hfc.comp ((geod_continuous hcl.2.1).comp (continuous_const_mul T'))
  have hunif : TendstoUniformlyOn (fun n s => f (c n (T n * s)).val) (fun s => f (c' (T' * s)).val) U
      (Set.Icc 0 1) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x _
    have b0 : Filter.Tendsto (fun y : ℕ × ℝ => y.2) ((U : Filter ℕ) ×ˢ nhdsWithin x (Set.Icc 0 1)) (nhds x) :=
      Filter.tendsto_snd.mono_right nhdsWithin_le_nhds
    have b1 := (hcont'.tendsto x).comp b0
    have b2 := (hfc.tendsto _).comp (hjoint _ (fun y : ℕ × ℝ => y.1) (fun y => T y.1 * y.2) (T' * x)
      (Filter.tendsto_fst (f := (U : Filter ℕ)) (g := nhdsWithin x (Set.Icc 0 1)))
      ((hT'.comp Filter.tendsto_fst).mul b0))
    exact (b1.prodMk_nhds b2).mono_right (nhds_le_uniformity _)
  have hint : Filter.Tendsto (fun n => ∫ s in (0:ℝ)..1, f (c n (T n * s)).val) U
      (nhds (∫ s in (0:ℝ)..1, f (c' (T' * s)).val)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have := Metric.tendstoUniformlyOn_iff.1 hunif (ε/2) (by positivity)
    filter_upwards [this] with n hn
    rw [Real.dist_eq, ← intervalIntegral.integral_sub ((hcont n).intervalIntegrable _ _)
      (hcont'.intervalIntegrable _ _)]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := ε/2)
      (f := fun s => f (c n (T n * s)).val - f (c' (T' * s)).val) (by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have := hn s ⟨hs.1.le, hs.2⟩
        rw [dist_comm, Real.dist_eq] at this
        exact this.le)
    rw [Real.norm_eq_abs] at h3
    norm_num at h3
    linarith
  have hfin : M ≤ |∫ s in (0:ℝ)..1, f (c' (T' * s)).val| := by
    have e1 : Filter.Tendsto (fun n : ℕ => M - 1/((n:ℝ)+1)) U (nhds (M - 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU).const_sub M
    rw [sub_zero] at e1
    exact le_of_tendsto_of_tendsto' e1 hint.abs (fun n => (hm n).le)
  have := hM c' T' hcl
  rw [intervalIntegral.integral_comp_mul_left (fun t => f (c' t).val) hT'0.ne'] at hfin
  simp only [mean, div_eq_inv_mul] at this
  simp at hfin
  simp at this
  linarith

def AxisOf {Γ : Type*} [Group Γ] [MulAction Γ Half] (w : Γ) (c : ℝ → Half) (T : ℝ) : Prop :=
  0 < T ∧ (∀ s t : ℝ, distance (c s) (c t) = |s-t|) ∧ ∀ t : ℝ, w • c t = c (t+T)

/-- axes of `A`, `B` are simple closed geodesics meeting exactly once modulo `Γ` -/
def Good {Γ : Type*} [Group Γ] [MulAction Γ Half] (A B : Γ) : Prop :=
  ∃ c : ℝ → Half, ∃ T : ℝ, ∃ d : ℝ → Half, ∃ S : ℝ, AxisOf A c T ∧ AxisOf B d S ∧
    SimpleClosed Γ c T ∧ SimpleClosed Γ d S ∧ c 0 = d 0 ∧
    ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 S, Orbit (Γ := Γ) (c s) (d t) → s = 0 ∧ t = 0

lemma orbit_symm {Γ : Type*} [Group Γ] [MulAction Γ Half] {p q : Half}
    (h : Orbit (Γ := Γ) p q) : Orbit (Γ := Γ) q p := by
  obtain ⟨g, rfl⟩ := h; exact ⟨g⁻¹, inv_smul_smul g p⟩

lemma orbit_trans {Γ : Type*} [Group Γ] [MulAction Γ Half] {p q r : Half}
    (h : Orbit (Γ := Γ) p q) (h' : Orbit (Γ := Γ) q r) : Orbit (Γ := Γ) p r := by
  obtain ⟨g, rfl⟩ := h; obtain ⟨k, rfl⟩ := h'; exact ⟨k * g, mul_smul k g p⟩

lemma axis_zpow {Γ : Type*} [Group Γ] [MulAction Γ Half] {w : Γ} {c : ℝ → Half} {T : ℝ}
    (h : AxisOf w c T) (n : ℤ) : ∀ t, w ^ n • c t = c (t + n * T) := by
  induction n using Int.induction_on with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [zpow_add_one, mul_smul, h.2.2, ih]; push_cast; ring_nf
  | pred n ih =>
    intro t
    have h1 : w⁻¹ • c t = c (t - T) := by
      rw [inv_smul_eq_iff, h.2.2]; ring_nf
    rw [zpow_sub_one, mul_smul, h1, ih]; push_cast; ring_nf

lemma axis_reduce {Γ : Type*} [Group Γ] [MulAction Γ Half] {w : Γ} {c : ℝ → Half} {T : ℝ}
    (h : AxisOf w c T) (t : ℝ) : ∃ u ∈ Set.Ico 0 T, Orbit (Γ := Γ) (c t) (c u) := by
  refine ⟨toIcoMod h.1 0 t, by simpa using toIcoMod_mem_Ico h.1 0 t, w ^ (-toIcoDiv h.1 0 t), ?_⟩
  rw [axis_zpow h]
  congr 1
  have := toIcoMod_add_toIcoDiv_zsmul h.1 0 t
  rw [zsmul_eq_mul] at this
  push_cast
  linarith

lemma countable_group {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) :
    Countable Γ := by
  obtain ⟨-, -, hP, -⟩ := hΓ
  let B : ℕ → Set Half := fun r => toH ⁻¹' (Metric.closedBall UpperHalfPlane.I (r:ℝ))
  have hB : ∀ r, IsCompact (B r) := fun r => by
    have := (isCompact_closedBall UpperHalfPlane.I (r:ℝ)).image toH.symm.continuous
    rwa [toH.symm.image_eq_preimage_symm] at this
  have : (⋃ r, {g : Γ | ∃ p ∈ B r, g • p ∈ B r}).Countable :=
    Set.countable_iUnion (fun r => (hP _ (hB r)).countable)
  rw [← Set.countable_univ_iff]
  refine this.mono (fun g _ => ?_)
  obtain ⟨r, hr⟩ := exists_nat_ge (dist (toH (g • toH.symm UpperHalfPlane.I)) UpperHalfPlane.I)
  refine Set.mem_iUnion.2 ⟨r, toH.symm UpperHalfPlane.I, ?_, hr⟩
  simp [B]

lemma no_common {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (hAB : Good A B) {c : ℝ → Half} {T : ℝ} (hc : Closed Γ c T)
    (h1 : ∀ t, ∃ a S, AxisOf A a S ∧ ∃ s, Orbit (Γ := Γ) (c t) (a s))
    (h2 : ∀ t, ∃ a S, AxisOf B a S ∧ ∃ s, Orbit (Γ := Γ) (c t) (a s)) : False := by
  obtain ⟨a, Ta, b, Tb, ha, hb, -, -, -, hx⟩ := hAB
  have key : ∀ t, Orbit (Γ := Γ) (c t) (a 0) := by
    intro t
    obtain ⟨a', S, ha', s, hs⟩ := h1 t
    obtain ⟨b', S', hb', s', hs'⟩ := h2 t
    obtain ⟨u, hu⟩ := axis_unique A (hΓ.1 A) ha.1 ha'.1 ha.2.1 ha'.2.1 ha.2.2 ha'.2.2
    obtain ⟨v, hv⟩ := axis_unique B (hΓ.1 B) hb.1 hb'.1 hb.2.1 hb'.2.1 hb.2.2 hb'.2.2
    rw [hu] at hs
    rw [hv] at hs'
    obtain ⟨x, hxI, hxo⟩ := axis_reduce ha (s+u)
    obtain ⟨y, hyI, hyo⟩ := axis_reduce hb (s'+v)
    have e1 := orbit_trans hs hxo
    have e2 := orbit_trans hs' hyo
    have := (hx x hxI y hyI (orbit_trans (orbit_symm e1) e2)).1
    rwa [this] at e1
  haveI := countable_group hΓ
  have key2 : ∀ t, ∃ g : Γ, g • a 0 = c t := fun t => orbit_symm (key t)
  choose g hg using key2
  have hinj : Function.Injective g := by
    intro s t hst
    have : c s = c t := by rw [← hg, ← hg, hst]
    have h3 := hc.2.1 s t
    rw [this, distance_eq, dist_self] at h3
    exact sub_eq_zero.1 (abs_eq_zero.1 h3.symm)
  exact not_countable (α := ℝ) hinj.countable

lemma thicken {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ)
    (D : Set Plane) (hDm : MeasurableSet D) (hDU : D ⊆ Upper)
    (Z : Set Half) (hc : IsClosed Z) (hinv : ∀ g : Γ, ∀ p, p ∈ Z → g • p ∈ Z)
    (hvol : MeasureTheory.volume ((Subtype.val '' Z : Set Plane) ∩ D) = 0) (n : ℕ)
    (P : ℕ → Half) :
    ∃ W W' : Set Half, IsOpen W ∧ Z ⊆ W ∧ W ⊆ W' ∧ IsClosed W' ∧ (∀ g : Γ, ∀ p, p ∈ W → g • p ∈ W) ∧
      (∀ g : Γ, ∀ p, p ∈ W' → g • p ∈ W') ∧ (∀ i ≤ n, P i ∉ Z → P i ∉ W') ∧
      MeasureTheory.volume ((Subtype.val '' W' : Set Plane) ∩ (D ∩ Metric.closedBall 0 n))
        ≤ ENNReal.ofReal (1/((n:ℝ)+1)) := by
  obtain ⟨h, hs, hi, hz, hp⟩ := exists_inv hΓ Z hc hinv
  have hcont : Continuous (fun p : Half => h p.val) :=
    hs.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property)
  let δ : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hδ : ∀ j, 0 < δ j := fun j => by positivity
  have hδl : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W' : ℕ → Set Half := fun j => {p | h p.val ≤ δ j}
  have hW'c : ∀ j, IsClosed (W' j) := fun j => isClosed_le hcont continuous_const
  let E : ℕ → Set Plane := fun j => (Subtype.val '' W' j : Set Plane) ∩ (D ∩ Metric.closedBall 0 n)
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    ((MeasurableEmbedding.subtype_coe isOpen_Upper.measurableSet).measurableSet_image.2
      (hW'c j).measurableSet).inter (hDm.inter Metric.isClosed_closedBall.measurableSet)
  have hanti : Antitone E := by
    intro i j hij
    refine Set.inter_subset_inter_left _ (Set.image_mono ?_)
    intro p hp
    change h p.val ≤ δ j at hp
    change h p.val ≤ δ i
    exact hp.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := MeasureTheory.volume)
    (fun j => (hEm j).nullMeasurableSet) hanti
    ⟨0, ((MeasureTheory.measure_mono (fun p hp => hp.2.2)).trans_lt
      (Metric.isBounded_closedBall (x := (0:Plane)) (r := n)).measure_lt_top).ne⟩
  have hzero : MeasureTheory.volume (⋂ j, E j) = 0 := by
    refine MeasureTheory.measure_mono_null (fun p hp' => ?_) hvol
    rw [Set.mem_iInter] at hp'
    have hpD := (hp' 0).2.1
    refine ⟨⟨⟨p, hDU hpD⟩, ?_, rfl⟩, hpD⟩
    by_contra hpZ
    have h1 := hp _ hpZ
    obtain ⟨j, hj⟩ := (hδl.eventually (gt_mem_nhds h1)).exists
    obtain ⟨q, hq, hqe⟩ := (hp' j).1
    have hq' : h q.val ≤ δ j := hq
    rw [hqe] at hq'
    exact absurd hq' (not_le.2 hj)
  rw [hzero] at hlim
  have ev1 : ∀ᶠ j in Filter.atTop, MeasureTheory.volume (E j) ≤ ENNReal.ofReal (1/((n:ℝ)+1)) :=
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))).mono fun j hj => hj.le
  have ev2 : ∀ᶠ j in Filter.atTop, ∀ i ∈ Finset.range (n+1), P i ∉ Z → P i ∉ W' j := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hP : P i ∈ Z
    · exact Filter.Eventually.of_forall fun j h => absurd hP h
    · exact (hδl.eventually (gt_mem_nhds (hp _ hP))).mono fun j hj _ => not_le.2 hj
  obtain ⟨j, hj1, hj2⟩ := (ev1.and ev2).exists
  refine ⟨{p | h p.val < δ j}, W' j, isOpen_lt hcont continuous_const, ?_, ?_, hW'c j, ?_, ?_, ?_, hj1⟩
  · intro p hpZ
    change h p.val < δ j
    rw [hz p hpZ]; exact hδ j
  · intro p hp; change h p.val < δ j at hp; exact hp.le
  · intro g p hp; change h p.val < δ j at hp; change h (g • p).val < δ j; rwa [hi]
  · intro g p hp; change h p.val ≤ δ j at hp; change h (g • p).val ≤ δ j; rwa [hi]
  · intro i hin; exact hj2 i (Finset.mem_range.2 (Nat.lt_succ_of_le hin))

lemma good_symm {Γ : Type*} [Group Γ] [MulAction Γ Half] {A B : Γ} (h : Good A B) : Good B A := by
  obtain ⟨c, T, d, S, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨d, S, c, T, h2, h1, h4, h3, h5.symm, fun s hs t ht ho =>
    (h6 t ht s hs (orbit_symm ho)).symm⟩

def Geo (c : ℝ → Half) : Prop := ∀ s t : ℝ, distance (c s) (c t) = |s-t|

lemma geod_null {c : ℝ → Half} (h : Geo c) :
    MeasureTheory.volume (Set.range (fun t => (c t).val) : Set Plane) = 0 := by
  obtain ⟨N, N', -, -, -, hN⟩ := geod_exp h
  let u : ℝ → ℝ := fun t => Real.exp t * N.1 + Real.exp (-t) * N'.1
  let v : ℝ → ℝ := fun t => Real.exp t * N.2.1 + Real.exp (-t) * N'.2.1
  have hu : ∀ t, u t = 1/(c t).val.2 := by
    intro t
    have := congrArg Prod.fst (hN t)
    simp only [emb, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
    exact this.symm
  have hv : ∀ t, v t = (c t).val.1/(c t).val.2 := by
    intro t
    have := congrArg (fun x => x.2.1) (hN t)
    simp only [emb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
    exact this.symm
  have hu0 : ∀ t, u t ≠ 0 := fun t => by rw [hu]; exact (one_div_pos.2 (c t).property).ne'
  have hud : Differentiable ℝ u := by fun_prop
  have hvd : Differentiable ℝ v := by fun_prop
  let F : ℝ → Plane := fun t => (v t / u t, 1 / u t)
  have hF : ∀ t, F t = (c t).val := by
    intro t
    have hy : (c t).val.2 ≠ 0 := (show 0 < (c t).val.2 from (c t).property).ne'
    apply Prod.ext
    · simp only [F, hu, hv]; field_simp
    · simp only [F, hu]; field_simp
  have hFd : Differentiable ℝ F := (hvd.div hud hu0).prodMk ((differentiable_const _).div hud hu0)
  have hr : (Set.range (fun t => (c t).val) : Set Plane) =
      (fun q : Plane => F q.1) '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
    ext p
    constructor
    · rintro ⟨t, ht⟩; exact ⟨(t, 0), ⟨trivial, rfl⟩, (hF t).trans ht⟩
    · rintro ⟨q, -, hq⟩; exact ⟨q.1, (hF q.1).symm.trans hq⟩
  rw [hr]
  refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume (hFd.comp differentiable_fst).differentiableOn ?_
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  simp

/-- two geodesics with two common points have the same image -/
lemma two_points {c d : ℝ → Half} (hc : Geo c) (hd : Geo d) {s t s' t' : ℝ} (hst : s ≠ t)
    (h1 : c s = d s') (h2 : c t = d t') :
    ∃ δ s0 : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ r, c r = d (δ * r + s0) := by
  have hdist : |s - t| = |s' - t'| := by rw [← hc, ← hd, h1, h2]
  -- a geodesic is determined by its values at two points
  have key : ∀ e : ℝ → Half, Geo e → e s = c s → e t = c t → ∀ r, c r = e r := by
    intro e he e1 e2 r
    obtain ⟨N, N', -, -, -, hN⟩ := geod_exp hc
    obtain ⟨M, M', -, -, -, hM⟩ := geod_exp he
    have g1 : Real.exp s • M + Real.exp (-s) • M' = Real.exp s • N + Real.exp (-s) • N' := by
      rw [← hN, ← hM, e1]
    have g2 : Real.exp t • M + Real.exp (-t) • M' = Real.exp t • N + Real.exp (-t) • N' := by
      rw [← hN, ← hM, e2]
    have hs : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have ht : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hne : Real.exp s * Real.exp (-t) - Real.exp t * Real.exp (-s) ≠ 0 := by
      rw [← Real.exp_add, ← Real.exp_add]
      intro h
      have := Real.exp_injective (sub_eq_zero.1 h)
      exact hst (by linarith)
    have solve : ∀ m m' n n' : ℝ, Real.exp s * m + Real.exp (-s) * m' = Real.exp s * n + Real.exp (-s) * n' →
        Real.exp t * m + Real.exp (-t) * m' = Real.exp t * n + Real.exp (-t) * n' → m = n ∧ m' = n' := by
      intro m m' n n' q1 q2
      constructor
      · apply mul_left_cancel₀ hne
        linear_combination Real.exp (-t) * q1 - Real.exp (-s) * q2
      · apply mul_left_cancel₀ hne
        linear_combination Real.exp s * q2 - Real.exp t * q1
    have a1 := solve _ _ _ _ (congrArg Prod.fst g1) (congrArg Prod.fst g2)
    have a2 := solve _ _ _ _ (congrArg (fun x => x.2.1) g1) (congrArg (fun x => x.2.1) g2)
    have a3 := solve _ _ _ _ (congrArg (fun x => x.2.2) g1) (congrArg (fun x => x.2.2) g2)
    have b1 : M = N := Prod.ext a1.1 (Prod.ext a2.1 a3.1)
    have b2 : M' = N' := Prod.ext a1.2 (Prod.ext a2.2 a3.2)
    apply emb_inj
    rw [hN, hM, b1, b2]
  rcases abs_eq_abs.1 hdist with h | h
  · refine ⟨1, s' - s, Or.inl rfl, key (fun r => d (1 * r + (s'-s))) ?_ ?_ ?_⟩
    · intro x y; simp only []; rw [hd]; congr 1; ring
    · simp only [h1]; congr 1; ring
    · simp only [h2]; congr 1; linarith
  · refine ⟨-1, s' + s, Or.inr rfl, key (fun r => d (-1 * r + (s'+s))) ?_ ?_ ?_⟩
    · intro x y; simp only []; rw [hd, ← abs_neg]; congr 1; ring
    · simp only [h1]; congr 1; ring
    · simp only [h2]; congr 1; linarith

lemma orbit_closed {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ)
    {C : Set Half} (hC : IsCompact C) : IsClosed {p : Half | ∃ g : Γ, g • p ∈ C} := by
  haveI : LocallyCompactSpace Half := isOpen_Upper.locallyCompactSpace
  rw [← closure_subset_iff_isClosed]
  intro p hp
  obtain ⟨N, hN, hpN⟩ := exists_compact_mem_nhds p
  have hf := hΓ.2.2.1 (N ∪ C) (hN.union hC)
  have hcl : IsClosed (⋃ g ∈ {g : Γ | ∃ p ∈ N ∪ C, g • p ∈ N ∪ C}, (fun q : Half => g • q) ⁻¹' C) :=
    hf.isClosed_biUnion fun g _ => hC.isClosed.preimage (continuous_act g (hΓ.1 g))
  have : p ∈ closure (⋃ g ∈ {g : Γ | ∃ p ∈ N ∪ C, g • p ∈ N ∪ C}, (fun q : Half => g • q) ⁻¹' C) := by
    rw [mem_closure_iff_nhds] at hp ⊢
    intro V hV
    obtain ⟨q, ⟨hqV, hqN⟩, g, hg⟩ := hp (V ∩ N) (Filter.inter_mem hV hpN)
    exact ⟨q, hqV, Set.mem_biUnion (x := g) ⟨q, Or.inl hqN, Or.inr hg⟩ hg⟩
  rw [hcl.closure_eq] at this
  obtain ⟨g, -, hg⟩ := Set.mem_iUnion₂.1 this
  exact ⟨g, hg⟩

abbrev V3 := ℝ × ℝ × ℝ

/-- action of a 2x2 matrix on symmetric tensors -/
noncomputable def actM (a b c d : ℝ) : V3 →ₗ[ℝ] V3 where
  toFun X := (d^2*X.1+2*c*d*X.2.1+c^2*X.2.2, b*d*X.1+(a*d+b*c)*X.2.1+a*c*X.2.2,
    b^2*X.1+2*a*b*X.2.1+a^2*X.2.2)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma actM_apply (a b c d : ℝ) (X : V3) : actM a b c d X =
  (d^2*X.1+2*c*d*X.2.1+c^2*X.2.2, b*d*X.1+(a*d+b*c)*X.2.1+a*c*X.2.2,
    b^2*X.1+2*a*b*X.2.1+a^2*X.2.2) := rfl

noncomputable def flipL : V3 →ₗ[ℝ] V3 where
  toFun X := (X.1, -X.2.1, X.2.2)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma flipL_apply (X : V3) : flipL X = (X.1, -X.2.1, X.2.2) := rfl

/-- null vector attached to a vector of the plane -/
def vv (x y : ℝ) : V3 := (y^2, x*y, x^2)

lemma actM_vv (a b c d x y : ℝ) : actM a b c d (vv x y) = vv (a*x+b*y) (c*x+d*y) := by
  rw [actM_apply]; simp only [vv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [] <;> ring

lemma actM_comp (a b c d a' b' c' d' : ℝ) (X : V3) : actM a b c d (actM a' b' c' d' X) =
    actM (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') X := by
  simp only [actM_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [] <;> ring

lemma actM_congr {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d')
    (X : V3) : actM a b c d X = actM a' b' c' d' X := by rw [h1, h2, h3, h4]

lemma actM_bil {a b c d : ℝ} (h : a*d-b*c=1) (X Y : V3) :
    bil (actM a b c d X) (actM a b c d Y) = bil X Y := by
  have : bil (actM a b c d X) (actM a b c d Y) = (a*d-b*c)^2 * bil X Y := by
    simp only [actM_apply, bil]; ring
  rw [this, h]; ring

lemma mob_emb {Γ : Type*} [Group Γ] [MulAction Γ Half] (g : Γ) (hg : Mobius g) :
    ∃ a b c d : ℝ, a*d-b*c=1 ∧ ∀ p : Half, emb (g • p) = actM a b c d (emb p) := by
  obtain ⟨a, b, c, d, h, H⟩ := hg
  refine ⟨a, b, c, d, h, fun p => ?_⟩
  obtain ⟨h1, h2⟩ := H p
  have hy : 0 < p.val.2 := p.property
  have hden := den_ne (x := p.val.1) h hy
  have hy' : (g • p).val.2 ≠ 0 := (show 0 < (g • p).val.2 from (g • p).property).ne'
  have hr : ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2)⁻¹ * ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2) = 1 :=
    inv_mul_cancel₀ hden
  have hri : ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2)⁻¹⁻¹ = (c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2 := inv_inv _
  have hi : p.val.2 * (p.val.2)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  have key : ((a * p.val.1 + b) * (c * p.val.1 + d) + a * c * p.val.2 ^ 2)^2 + p.val.2^2 =
      ((a*p.val.1+b)^2 + (a*p.val.2)^2) * ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2) := by
    linear_combination (-(a*d-b*c+1) * p.val.2^2) * h
  rw [actM_apply]
  simp only [emb]
  rw [h1, h2]
  simp only [div_eq_mul_inv, mul_inv, hri, one_mul]
  generalize ((c * p.val.1 + d) ^ 2 + (c * p.val.2) ^ 2)⁻¹ = r at *
  generalize (p.val.2)⁻¹ = i at *
  generalize p.val.1 = x at *
  generalize p.val.2 = y at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only []; ring
  · simp only []
    linear_combination (((a * x + b) * (c * x + d) + a * c * y ^ 2) * i) * hr
  · simp only []
    linear_combination (r^2*i*((c * x + d) ^ 2 + (c * y) ^ 2)) * key +
      (((a*x+b)^2 + (a*y)^2)*i*(r*((c * x + d) ^ 2 + (c * y) ^ 2)+1)) * hr

lemma pos_coef {n m : ℝ} (h : ∀ t : ℝ, 0 < Real.exp t * n + Real.exp (-t) * m) : 0 ≤ n := by
  by_contra hn
  push Not at hn
  have hl : Filter.Tendsto (fun t : ℝ => n + Real.exp (-t) * Real.exp (-t) * m) Filter.atTop (nhds (n + 0*0*m)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero).mul_const m).const_add n
  rw [zero_mul, zero_mul, add_zero] at hl
  obtain ⟨t, ht⟩ := (hl.eventually (gt_mem_nhds hn)).exists
  have h1 := h t
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_neg_of_pos_of_neg (Real.exp_pos t) ht
  have h4 : Real.exp t * (n + Real.exp (-t) * Real.exp (-t) * m) = Real.exp t * n + Real.exp (-t) * m := by
    linear_combination (Real.exp (-t) * m) * h2
  linarith

lemma null_vec {N : V3} (h : bil N N = 0) (h1 : 0 ≤ N.1) (h3 : 0 ≤ N.2.2) :
    ∃ x y : ℝ, N = vv x y := by
  obtain ⟨n1, n2, n3⟩ := N
  simp only [bil] at h h1 h3
  have e1 := Real.sq_sqrt h1
  have e3 := Real.sq_sqrt h3
  have e : (Real.sqrt n3 * Real.sqrt n1)^2 = n2^2 := by rw [mul_pow, e1, e3]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
  · exact ⟨Real.sqrt n3, Real.sqrt n1, by simp only [vv, e, e1, e3]⟩
  · refine ⟨-Real.sqrt n3, Real.sqrt n1, ?_⟩
    simp only [vv, neg_mul, e, e1, neg_sq, e3, neg_neg]

lemma exp_coef {N N' M M' : V3} (h : ∀ t : ℝ, Real.exp t • N + Real.exp (-t) • N' =
    Real.exp t • M + Real.exp (-t) • M') : N = M ∧ N' = M' := by
  have key : ∀ n n' m m' : ℝ, (∀ t : ℝ, Real.exp t * n + Real.exp (-t) * n' = Real.exp t * m + Real.exp (-t) * m') →
      n = m ∧ n' = m' := by
    intro n n' m m' h
    have h0 := h 0
    have h1 := h 1
    have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp 1 - Real.exp (-1) ≠ 0 := by
      have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
      linarith [this] |> fun (h : 0 < Real.exp 1 - Real.exp (-1)) => h.ne'
    simp only [neg_zero, Real.exp_zero] at h0
    constructor
    · apply mul_left_cancel₀ h3; linear_combination h1 - Real.exp (-1) * h0
    · apply mul_left_cancel₀ h3; linear_combination Real.exp 1 * h0 - h1
  have a1 := key _ _ _ _ (fun t => congrArg Prod.fst (h t))
  have a2 := key _ _ _ _ (fun t => congrArg (fun x => x.2.1) (h t))
  have a3 := key _ _ _ _ (fun t => congrArg (fun x => x.2.2) (h t))
  exact ⟨Prod.ext a1.1 (Prod.ext a2.1 a3.1), Prod.ext a1.2 (Prod.ext a2.2 a3.2)⟩

lemma geod_vec {c : ℝ → Half} (h : Geo c) : ∃ v1 v2 u1 u2 : ℝ, v1*u2-v2*u1=1 ∧
    ∀ t, emb (c t) = Real.exp t • vv v1 v2 + Real.exp (-t) • vv u1 u2 := by
  obtain ⟨N, N', n1, n2, n3, hN⟩ := geod_exp h
  have p1 : ∀ t, 0 < Real.exp t * N.1 + Real.exp (-t) * N'.1 := by
    intro t; have := emb_pos (c t); rw [hN] at this; exact this
  have p3 : ∀ t, 0 < Real.exp t * N.2.2 + Real.exp (-t) * N'.2.2 := by
    intro t
    have hy : 0 < (c t).val.2 := (c t).property
    have : 0 < (emb (c t)).2.2 := by simp only [emb]; positivity
    rw [hN] at this; exact this
  obtain ⟨v1, v2, hv⟩ := null_vec n1 (pos_coef p1) (pos_coef p3)
  obtain ⟨u1, u2, hu⟩ := null_vec n2
    (pos_coef (n := N'.1) (m := N.1) (fun t => by have := p1 (-t); rw [neg_neg] at this; linarith))
    (pos_coef (n := N'.2.2) (m := N.2.2) (fun t => by have := p3 (-t); rw [neg_neg] at this; linarith))
  have hd : (v1*u2-v2*u1)^2 = 1 := by
    rw [hv, hu] at n3; simp only [bil, vv] at n3; linear_combination 2*n3
  have hd2 : (v1*u2-v2*u1-1)*(v1*u2-v2*u1+1) = 0 := by linear_combination hd
  rcases mul_eq_zero.1 hd2 with h | h
  · exact ⟨v1, v2, u1, u2, by linarith, fun t => by rw [hN, hv, hu]⟩
  · refine ⟨v1, v2, -u1, -u2, by linarith, fun t => ?_⟩
    have : vv (-u1) (-u2) = vv u1 u2 := by simp [vv]
    rw [hN, hv, hu, this]

lemma axis_mat {Γ : Type*} [Group Γ] [MulAction Γ Half] {g : Γ} (hg : Mobius g) {c : ℝ → Half} {T : ℝ}
    (hc : AxisOf g c T) : ∃ v1 v2 u1 u2 κ : ℝ, v1*u2-v2*u1=1 ∧ 1 < κ ∧
      (∀ t, emb (c t) = Real.exp t • vv v1 v2 + Real.exp (-t) • vv u1 u2) ∧
      ∀ p, emb (g • p) = actM (κ*v1*u2-κ⁻¹*u1*v2) ((κ⁻¹-κ)*v1*u1) ((κ-κ⁻¹)*v2*u2) (κ⁻¹*u2*v1-κ*v2*u1) (emb p) := by
  obtain ⟨v1, v2, u1, u2, hd, hv⟩ := geod_vec hc.2.1
  obtain ⟨a, b, c', d, hdet, hM⟩ := mob_emb g hg
  have hL := exp_coef (N := actM a b c' d (vv v1 v2)) (N' := actM a b c' d (vv u1 u2))
    (M := Real.exp T • vv v1 v2) (M' := Real.exp (-T) • vv u1 u2) (fun t => by
      rw [← map_smul, ← map_smul, ← map_add, ← hv, ← hM, hc.2.2, hv, smul_smul, smul_smul, Real.exp_add, neg_add,
        Real.exp_add])
  have eig : ∀ x1 x2 y1 y2 E : ℝ, x1*y2-x2*y1=1 → actM a b c' d (vv x1 x2) = E • vv x1 x2 →
      ∃ κ, κ^2 = E ∧ a*x1+b*x2 = κ*x1 ∧ c'*x1+d*x2 = κ*x2 := by
    intro x1 x2 y1 y2 E hxy h
    rw [actM_vv] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.2.2) h
    simp only [vv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3
    generalize a*x1+b*x2 = w1 at *
    generalize c'*x1+d*x2 = w2 at *
    have h4 : w1*x2-w2*x1 = 0 := by
      have : (w1*x2-w2*x1)^2 = 0 := by linear_combination x2^2*h3 - 2*x1*x2*h2 + x1^2*h1
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have k1 : w1 = (w1*y2-w2*y1)*x1 := by linear_combination -w1*hxy - y1*h4
    have k2 : w2 = (w1*y2-w2*y1)*x2 := by linear_combination -w2*hxy - y2*h4
    refine ⟨w1*y2-w2*y1, ?_, k1, k2⟩
    have : (w1*y2-w2*y1)^2 = E * (x1*y2-x2*y1)^2 := by
      linear_combination y2^2*h3 - 2*y1*y2*h2 + y1^2*h1
    rw [this, hxy]; ring
  obtain ⟨κ, k0, k1, k2⟩ := eig v1 v2 u1 u2 _ hd hL.1
  obtain ⟨κ', k0', k1', k2'⟩ := eig u1 u2 (-v1) (-v2) _ (by linarith) hL.2
  have hkk : κ*κ' = 1 := by
    have : (a*d-b*c')*(v1*u2-v2*u1) = (κ*κ')*(v1*u2-v2*u1) := by
      have : (a*d-b*c')*(v1*u2-v2*u1) = (a*v1+b*v2)*(c'*u1+d*u2)-(c'*v1+d*v2)*(a*u1+b*u2) := by ring
      rw [this, k1, k2, k1', k2']; ring
    rw [hdet, hd] at this; linarith
  have ea : a = κ*v1*u2-κ'*u1*v2 := by linear_combination -a*hd + u2*k1 - v2*k1'
  have eb : b = (κ'-κ)*v1*u1 := by linear_combination -b*hd - u1*k1 + v1*k1'
  have ec : c' = (κ-κ')*v2*u2 := by linear_combination -c'*hd + u2*k2 - v2*k2'
  have ed : d = κ'*u2*v1-κ*v2*u1 := by linear_combination -d*hd - u1*k2 + v1*k2'
  have hk1 : 1 < κ^2 := by rw [k0]; exact Real.one_lt_exp_iff.2 hc.1
  have hκ' : κ' = κ⁻¹ := eq_inv_of_mul_eq_one_right hkk
  rcases lt_or_ge 0 κ with hpos | hneg
  · refine ⟨v1, v2, u1, u2, κ, hd, by nlinarith, hv, fun p => ?_⟩
    rw [hM, ← hκ', ← ea, ← eb, ← ec, ← ed]
  · refine ⟨v1, v2, u1, u2, -κ, hd, by nlinarith, hv, fun p => ?_⟩
    rw [hM, inv_neg, ← hκ', actM_apply, actM_apply]
    have ea' : -κ*v1*u2-(-κ')*u1*v2 = -a := by rw [ea]; ring
    have eb' : (-κ'-(-κ))*v1*u1 = -b := by rw [eb]; ring
    have ec' : (-κ-(-κ'))*v2*u2 = -c' := by rw [ec]; ring
    have ed' : -κ'*u2*v1-(-κ)*v2*u1 = -d := by rw [ed]; ring
    rw [ea', eb', ec', ed']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [] <;> ring

/-- coordinates in which `A` is diagonal and `B` is a positive matrix -/
def Setup {Γ : Type*} [Group Γ] [MulAction Γ Half] (A B : Γ) (L : V3 →ₗ[ℝ] V3) (κ a b c d : ℝ) : Prop :=
  1 < κ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a*d-b*c=1 ∧ (∀ X Y, bil (L X) (L Y) = bil X Y) ∧
  (∀ x y, ∃ x' y', L (vv x y) = vv x' y') ∧ Function.Surjective L ∧
  (∀ p : Half, L (emb (A • p)) = actM κ 0 0 κ⁻¹ (L (emb p))) ∧
  (∀ p : Half, L (emb (B • p)) = actM a b c d (L (emb p))) ∧ (∀ p : Half, 0 < (L (emb p)).1)

lemma setup_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) : ∃ (L : V3 →ₗ[ℝ] V3) (κ a b c d : ℝ), Setup A B L κ a b c d := by
  obtain ⟨α, T, β, S, hα, hβ, -, -, h0, hx⟩ := h
  obtain ⟨v1, v2, u1, u2, κ, hd, hκ, hv, hA⟩ := axis_mat (hΓ.1 A) hα
  obtain ⟨p1, p2, q1, q2, ν, hd', hν, hp, hB⟩ := axis_mat (hΓ.1 B) hβ
  have hT := hα.1
  have hS := hβ.1
  -- coordinates of the axis of B
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = u2*p1-u1*p2 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2, P2 = -v2*p1+v1*p2 := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = u2*q1-u1*q2 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q2 = -v2*q1+v1*q2 := ⟨_, rfl⟩
  have hPQ : P1*Q2-P2*Q1 = 1 := by
    rw [hP1, hP2, hQ1, hQ2]
    linear_combination (p1*q2-p2*q1)*hd + hd'
  have e0 : vv v1 v2 + vv u1 u2 = vv p1 p2 + vv q1 q2 := by
    have := hv 0
    rw [h0, hp] at this
    simpa using this.symm
  have e1 := congrArg Prod.fst e0
  have e2 := congrArg (fun x => x.2.1) e0
  have e3 := congrArg (fun x => x.2.2) e0
  simp only [vv, Prod.fst_add, Prod.snd_add] at e1 e2 e3
  have f1 : P2^2+Q2^2 = 1 := by
    rw [hP2, hQ2]
    linear_combination (-v1^2)*e1 + 2*v1*v2*e2 - v2^2*e3 + (v1*u2-v2*u1+1)*hd
  have f3 : P1^2+Q1^2 = 1 := by
    rw [hP1, hQ1]
    linear_combination (-u1^2)*e1 + 2*u1*u2*e2 - u2^2*e3 + (v1*u2-v2*u1+1)*hd
  have hz : (Q2-P1)^2 + (Q1+P2)^2 = 0 := by linear_combination f1 + f3 - 2*hPQ
  have g2 : Q2 = P1 := by nlinarith [sq_nonneg (Q2-P1), sq_nonneg (Q1+P2)]
  have g1 : Q1 = -P2 := by nlinarith [sq_nonneg (Q2-P1), sq_nonneg (Q1+P2)]
  have i1 : p1 = v1*P1+u1*P2 := by rw [hP1, hP2]; linear_combination -p1*hd
  have i2 : p2 = v2*P1+u2*P2 := by rw [hP1, hP2]; linear_combination -p2*hd
  have j1 : q1 = v1*Q1+u1*Q2 := by rw [hQ1, hQ2]; linear_combination -q1*hd
  have j2 : q2 = v2*Q1+u2*Q2 := by rw [hQ1, hQ2]; linear_combination -q2*hd
  have hP20 : P2 ≠ 0 := by
    intro h2
    rw [h2, neg_zero] at g1
    have hsq : P1^2 = 1 := by rw [g1] at f3; linarith
    have m1 : vv p1 p2 = vv v1 v2 := by
      rw [i1, i2, h2]; simp only [vv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only []
      · linear_combination v2^2*hsq
      · linear_combination v1*v2*hsq
      · linear_combination v1^2*hsq
    have m2 : vv q1 q2 = vv u1 u2 := by
      rw [j1, j2, g1, g2]; simp only [vv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only []
      · linear_combination u2^2*hsq
      · linear_combination u1*u2*hsq
      · linear_combination u1^2*hsq
    have : α (min T S/2) = β (min T S/2) := emb_inj (by rw [hv, hp, m1, m2])
    have hm : 0 < min T S := lt_min hT hS
    have := (hx (min T S/2) ⟨by linarith, by linarith [min_le_left T S]⟩ (min T S/2)
      ⟨by linarith, by linarith [min_le_right T S]⟩ ⟨1, by rw [one_smul, this]⟩).1
    linarith
  have hP10 : P1 ≠ 0 := by
    intro h2
    have hsq : P2^2 = 1 := by rw [g2, h2] at f1; linarith
    have m1 : vv p1 p2 = vv u1 u2 := by
      rw [i1, i2, h2]; simp only [vv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only []
      · linear_combination u2^2*hsq
      · linear_combination u1*u2*hsq
      · linear_combination u1^2*hsq
    have m2 : vv q1 q2 = vv v1 v2 := by
      rw [j1, j2, g1, g2, h2]; simp only [vv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only []
      · linear_combination v2^2*hsq
      · linear_combination v1*v2*hsq
      · linear_combination v1^2*hsq
    have : α (-(min T S/2)) = β (min T S/2) := emb_inj (by rw [hv, hp, m1, m2, neg_neg, add_comm])
    have hm : 0 < min T S := lt_min hT hS
    have := (hx (-(min T S/2)+T) ⟨by linarith [min_le_left T S], by linarith⟩ (min T S/2)
      ⟨by linarith, by linarith [min_le_right T S]⟩ ⟨A⁻¹, by rw [← hα.2.2, inv_smul_smul, this]⟩).2
    linarith
  have hκ0 : κ ≠ 0 := by positivity
  have hν0 : 0 < ν := by linarith
  have hνi : 0 < ν⁻¹ := inv_pos.2 hν0
  have hν1 : 0 < ν - ν⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hν]
  have hνν : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν0.ne'
  let L0 : V3 →ₗ[ℝ] V3 := actM u2 (-u1) (-v2) v1
  have hdet0 : u2*v1-(-u1)*(-v2) = 1 := by linarith
  have hL0A : ∀ p : Half, L0 (emb (A • p)) = actM κ 0 0 κ⁻¹ (L0 (emb p)) := by
    intro p
    rw [hA]
    simp only [L0, actM_comp]
    apply actM_congr
    · linear_combination κ*u2*hd
    · linear_combination -κ*u1*hd
    · linear_combination -κ⁻¹*v2*hd
    · linear_combination κ⁻¹*v1*hd
  have hL0B : ∀ p : Half, L0 (emb (B • p)) = actM (ν*P1^2+ν⁻¹*P2^2) ((ν-ν⁻¹)*(P1*P2)) ((ν-ν⁻¹)*(P1*P2))
      (ν⁻¹*P1^2+ν*P2^2) (L0 (emb p)) := by
    intro p
    rw [hB]
    simp only [L0, actM_comp]
    have r1 : P1^2+P2^2 = 1 := by rw [g2] at f1; linarith
    rw [g1, g2] at j1 j2
    rw [i1, i2, j1, j2]
    apply actM_congr
    · linear_combination (P1^2*ν*u2 + P1*P2*ν⁻¹*v2 - P1*P2*ν*v2 + P2^2*ν⁻¹*u2)*hd
    · linear_combination (-(P1^2*ν*u1 + P1*P2*ν⁻¹*v1 - P1*P2*ν*v1 + P2^2*ν⁻¹*u1))*hd
    · linear_combination (-(P1^2*ν⁻¹*v2 + P1*P2*ν⁻¹*u2 - P1*P2*ν*u2 + P2^2*ν*v2))*hd
    · linear_combination (P1^2*ν⁻¹*v1 + P1*P2*ν⁻¹*u1 - P1*P2*ν*u1 + P2^2*ν*v1)*hd
  have hsurj : Function.Surjective L0 := by
    intro X
    refine ⟨actM v1 u1 v2 u2 X, ?_⟩
    simp only [L0]
    rw [actM_comp, actM_congr (a' := 1) (b' := 0) (c' := 0) (d' := 1) (by linarith) (by ring) (by ring) (by linarith)]
    simp [actM_apply]
  have hdB : ∀ x : ℝ, x^2 = (P1*P2)^2 → (ν*P1^2+ν⁻¹*P2^2)*(ν⁻¹*P1^2+ν*P2^2)-((ν-ν⁻¹)*x)*((ν-ν⁻¹)*x) = 1 := by
    intro x hx'
    have r1 : P1^2+P2^2 = 1 := by rw [g2] at f1; linarith
    linear_combination (-(ν-ν⁻¹)^2)*hx' + (P1^4+P2^4+2*P1^2*P2^2)*hνν + (P1^2+P2^2+1)*r1
  have pa : 0 < ν*P1^2+ν⁻¹*P2^2 := by positivity
  have pd : 0 < ν⁻¹*P1^2+ν*P2^2 := by positivity
  have hpos : ∀ p : Half, 0 < (L0 (emb p)).1 := by
    intro p
    have hy : 0 < p.val.2 := p.property
    have hdn := den_ne (a := u2) (b := -u1) (c := -v2) (d := v1) (x := p.val.1) hdet0 hy
    have : (L0 (emb p)).1 = ((-v2 * p.val.1 + v1) ^ 2 + (-v2 * p.val.2) ^ 2)/p.val.2 := by
      simp only [L0, actM_apply, emb]; field_simp; ring
    rw [this]
    exact div_pos (lt_of_le_of_ne (by positivity) hdn.symm) hy
  rcases lt_or_gt_of_ne (mul_ne_zero hP10 hP20) with hs | hs
  · refine ⟨flipL.comp L0, κ, ν*P1^2+ν⁻¹*P2^2, (ν-ν⁻¹)*(-(P1*P2)), (ν-ν⁻¹)*(-(P1*P2)), ν⁻¹*P1^2+ν*P2^2,
      hκ, pa, mul_pos hν1 (by linarith), mul_pos hν1 (by linarith), pd, hdB _ (by ring), ?_, ?_, ?_, ?_, ?_, hpos⟩
    · intro X Y
      rw [← actM_bil hdet0 X Y]
      simp only [LinearMap.comp_apply, flipL_apply, bil, L0]; ring
    · intro x y
      refine ⟨-(u2*x+(-u1)*y), -v2*x+v1*y, ?_⟩
      rw [LinearMap.comp_apply, actM_vv, flipL_apply]
      simp only [vv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [] <;> ring
    · intro X
      obtain ⟨Y, hY⟩ := hsurj (flipL X)
      refine ⟨Y, ?_⟩
      rw [LinearMap.comp_apply, hY]; simp [flipL_apply]
    · intro p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hL0A]
      simp only [actM_apply, flipL_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [] <;> ring
    · intro p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hL0B]
      simp only [actM_apply, flipL_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [] <;> ring
  · exact ⟨L0, κ, ν*P1^2+ν⁻¹*P2^2, (ν-ν⁻¹)*(P1*P2), (ν-ν⁻¹)*(P1*P2), ν⁻¹*P1^2+ν*P2^2,
      hκ, pa, mul_pos hν1 hs, mul_pos hν1 hs, pd, hdB _ rfl, actM_bil hdet0,
      fun x y => ⟨_, _, actM_vv _ _ _ _ x y⟩, hsurj, hL0A, hL0B, hpos⟩

def InC (r : ℝ) (N : V3) : Prop :=
  0 ≤ N.1 ∧ 0 ≤ N.2.1 ∧ 0 ≤ N.2.2 ∧ r^2*N.1 ≤ N.2.2 ∧ N.2.1^2 = N.1*N.2.2

def JnC (R : ℝ) (N : V3) : Prop :=
  0 ≤ N.1 ∧ N.2.1 ≤ 0 ∧ 0 ≤ N.2.2 ∧ N.2.2 ≤ R^2*N.1 ∧ N.2.1^2 = N.1*N.2.2

lemma word_cone {Γ : Type*} [Group Γ] [MulAction Γ Half] {A B : Γ} {L : V3 →ₗ[ℝ] V3} {κ a b c d r R : ℝ}
    (hS : Setup A B L κ a b c d) (r1 : r*c ≤ a) (r2 : r*d ≤ b) (hr : 0 < r)
    (R1 : d ≤ R*c) (R2 : b ≤ R*a) (hR : 0 < R) {w : Γ} (hw : w ∈ Submonoid.closure {A, B}) :
    ∃ p q s t : ℝ, p*t-q*s=1 ∧ (∀ P : Half, L (emb (w • P)) = actM p q s t (L (emb P))) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → r*y ≤ x → 0 ≤ p*x+q*y ∧ 0 ≤ s*x+t*y ∧ r*(s*x+t*y) ≤ p*x+q*y) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → x ≤ R*y → 0 ≤ t*x+q*y ∧ 0 ≤ s*x+p*y ∧ t*x+q*y ≤ R*(s*x+p*y)) := by
  obtain ⟨hκ, ha, hb, hc, hd, hdet, -, -, -, hA, hB, -⟩ := hS
  have hκ0 : 0 < κ := by linarith
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ0
  have hκ1 : κ⁻¹ ≤ κ := by linarith [inv_lt_one_of_one_lt₀ hκ]
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · rw [hx]
      refine ⟨κ, 0, 0, κ⁻¹, by rw [mul_inv_cancel₀ hκ0.ne']; ring, hA, ?_, ?_⟩
      · intro x y hx hy hxy
        refine ⟨by positivity, by positivity, ?_⟩
        have := mul_le_mul_of_nonneg_left hxy hκi.le
        have := mul_le_mul_of_nonneg_right hκ1 hx
        nlinarith
      · intro x y hx hy hxy
        refine ⟨by positivity, by positivity, ?_⟩
        have := mul_le_mul_of_nonneg_left hxy hκi.le
        have := mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hR.le hy)
        nlinarith
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨a, b, c, d, hdet, hB, ?_, ?_⟩
      · intro x y hx hy hxy
        refine ⟨by positivity, by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right r1 hx, mul_le_mul_of_nonneg_right r2 hy]
      · intro x y hx hy hxy
        refine ⟨by positivity, by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right R1 hx, mul_le_mul_of_nonneg_right R2 hy]
  | one =>
    refine ⟨1, 0, 0, 1, by ring, fun P => by rw [one_smul]; simp [actM_apply], ?_, ?_⟩
    · intro x y hx hy hxy; refine ⟨by linarith, by linarith, by linarith⟩
    · intro x y hx hy hxy; refine ⟨by linarith, by linarith, by linarith⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, q, s, t, h1, h2, h3, h4⟩ := hx
    obtain ⟨p', q', s', t', h1', h2', h3', h4'⟩ := hy
    refine ⟨p*p'+q*s', p*q'+q*t', s*p'+t*s', s*q'+t*t', ?_, ?_, ?_, ?_⟩
    · linear_combination (p'*t'-q'*s')*h1 + h1'
    · intro P; rw [mul_smul, h2, h2', actM_comp]
    · intro x y hx hy hxy
      obtain ⟨g1, g2, g3⟩ := h3' x y hx hy hxy
      obtain ⟨k1, k2, k3⟩ := h3 _ _ g1 g2 g3
      refine ⟨by linarith, by linarith, by linarith⟩
    · intro x y hx hy hxy
      obtain ⟨g1, g2, g3⟩ := h4 x y hx hy hxy
      obtain ⟨k1, k2, k3⟩ := h4' _ _ g1 g2 g3
      refine ⟨by linarith, by linarith, by linarith⟩

lemma L_geod {L : V3 →ₗ[ℝ] V3} (hbil : ∀ X Y, bil (L X) (L Y) = bil X Y)
    (hvv : ∀ x y, ∃ x' y', L (vv x y) = vv x' y') {c : ℝ → Half} (h : Geo c) :
    ∃ v1 v2 u1 u2 : ℝ, v1*u2-v2*u1=1 ∧
      ∀ t, L (emb (c t)) = Real.exp t • vv v1 v2 + Real.exp (-t) • vv u1 u2 := by
  obtain ⟨v1, v2, u1, u2, hd, hv⟩ := geod_vec h
  obtain ⟨x1, x2, hx⟩ := hvv v1 v2
  obtain ⟨y1, y2, hy⟩ := hvv u1 u2
  have hb := hbil (vv v1 v2) (vv u1 u2)
  rw [hx, hy] at hb
  simp only [bil, vv] at hb
  have e : (x1*y2-x2*y1-1)*(x1*y2-x2*y1+1) = 0 := by
    linear_combination 2*hb + (v1*u2-v2*u1+1)*hd
  have hf : ∀ t, L (emb (c t)) = Real.exp t • vv x1 x2 + Real.exp (-t) • vv y1 y2 := fun t => by
    rw [hv, map_add, map_smul, map_smul, hx, hy]
  rcases mul_eq_zero.1 e with h | h
  · exact ⟨x1, x2, y1, y2, by linarith, hf⟩
  · refine ⟨x1, x2, -y1, -y2, by linarith, fun t => ?_⟩
    have : vv (-y1) (-y2) = vv y1 y2 := by simp [vv]
    rw [hf, this]

lemma eig_vec {a b c d x1 x2 y1 y2 E : ℝ} (hxy : x1*y2-x2*y1=1) (h : actM a b c d (vv x1 x2) = E • vv x1 x2) :
    ∃ κ, κ^2 = E ∧ a*x1+b*x2 = κ*x1 ∧ c*x1+d*x2 = κ*x2 := by
  rw [actM_vv] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => x.2.1) h
  have h3 := congrArg (fun x => x.2.2) h
  simp only [vv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3
  generalize a*x1+b*x2 = w1 at *
  generalize c*x1+d*x2 = w2 at *
  have h4 : w1*x2-w2*x1 = 0 := by
    have : (w1*x2-w2*x1)^2 = 0 := by linear_combination x2^2*h3 - 2*x1*x2*h2 + x1^2*h1
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  refine ⟨w1*y2-w2*y1, ?_, by linear_combination -w1*hxy - y1*h4, by linear_combination -w2*hxy - y2*h4⟩
  have : (w1*y2-w2*y1)^2 = E * (x1*y2-x2*y1)^2 := by
    linear_combination y2^2*h3 - 2*y1*y2*h2 + y1^2*h1
  rw [this, hxy]; ring

/-- the dominant eigenvector of a matrix preserving a closed cone lies in the cone (up to scale) -/
lemma dom_eig {p q s t ω : ℝ} {v1 v2 u1 u2 : ℝ} (hd : v1*u2-v2*u1=1) (hω : 1 < ω^2) (hdet : p*t-q*s=1)
    (e1 : p*v1+q*v2 = ω*v1) (e2 : s*v1+t*v2 = ω*v2) (e3 : p*u1+q*u2 = ω⁻¹*u1) (e4 : s*u1+t*u2 = ω⁻¹*u2)
    (K : Set (ℝ × ℝ)) (hK : IsClosed K) (hKs : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ K, r • x ∈ K)
    (hinv : ∀ x ∈ K, ((p*x.1+q*x.2, s*x.1+t*x.2) : ℝ×ℝ) ∈ K) (x : ℝ × ℝ) (hx : x ∈ K)
    : ((x.1*u2-x.2*u1)*v1, (x.1*u2-x.2*u1)*v2) ∈ K := by
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  set α := x.1*u2-x.2*u1
  set β := v1*x.2-v2*x.1
  have hit : ∀ n : ℕ, (((ω^2)^n*α*v1+((ω^2)⁻¹)^n*β*u1, (ω^2)^n*α*v2+((ω^2)⁻¹)^n*β*u2) : ℝ×ℝ) ∈ K := by
    intro n
    induction n with
    | zero =>
      have : ((α*v1+β*u1, α*v2+β*u2) : ℝ×ℝ) = x := by
        refine Prod.ext ?_ ?_ <;> simp only [α, β]
        · linear_combination x.1*hd
        · linear_combination x.2*hd
      simpa [this] using hx
    | succ n ih =>
      have := hinv _ (hinv _ ih)
      simp only [] at this
      have hii : ω⁻¹*ω⁻¹ = (ω^2)⁻¹ := by rw [← mul_inv]; ring_nf
      have e5 : ((ω^2)^(n+1) : ℝ) = (ω^2)^n*(ω*ω) := by rw [pow_succ]; ring
      have e6 : (((ω^2)⁻¹)^(n+1) : ℝ) = ((ω^2)⁻¹)^n*(ω⁻¹*ω⁻¹) := by rw [pow_succ, hii]
      rw [e5, e6]
      generalize (ω^2)^n = X at *
      generalize ((ω^2)⁻¹)^n = Z at *
      convert this using 2
      ·
        linear_combination (-(X*α*ω))*e1 - (Z*β*ω⁻¹)*e3 - p*(X*α*e1 + Z*β*e3) - q*(X*α*e2 + Z*β*e4)
      ·
        linear_combination (-(X*α*ω))*e2 - (Z*β*ω⁻¹)*e4 - s*(X*α*e1 + Z*β*e3) - t*(X*α*e2 + Z*β*e4)
  have hs : ∀ n : ℕ, ((α*v1+((ω^2)⁻¹)^n*((ω^2)⁻¹)^n*β*u1, α*v2+((ω^2)⁻¹)^n*((ω^2)⁻¹)^n*β*u2) : ℝ×ℝ) ∈ K := by
    intro n
    have := hKs (((ω^2)⁻¹)^n) (by positivity) _ (hit n)
    have hc : ((ω^2)⁻¹)^n*(ω^2)^n = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    convert this using 2
    · simp only [Prod.smul_mk, smul_eq_mul]
      linear_combination (-α*v1)*hc
    · simp only [Prod.smul_mk, smul_eq_mul]
      linear_combination (-α*v2)*hc
  have hl : Filter.Tendsto (fun n : ℕ => ((ω^2)⁻¹)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hω)
  have h1 := (((hl.mul hl).mul_const β).mul_const u1).const_add (α*v1)
  have h2 := (((hl.mul hl).mul_const β).mul_const u2).const_add (α*v2)
  have := hK.mem_of_tendsto (h1.prodMk_nhds h2) (Filter.Eventually.of_forall hs)
  simpa using this

lemma axis_cone {Γ : Type*} [Group Γ] [MulAction Γ Half] {A B : Γ} {L : V3 →ₗ[ℝ] V3} {κ a b c d r R : ℝ}
    (hS : Setup A B L κ a b c d) (r1 : r*c ≤ a) (r2 : r*d ≤ b) (hr : 0 < r)
    (R1 : d ≤ R*c) (R2 : b ≤ R*a) (hR : 0 < R) {w : Γ} (hw : w ∈ Submonoid.closure {A, B})
    {e : ℝ → Half} {T : ℝ} (he : AxisOf w e T) :
    ∃ N N' : V3, InC r N ∧ JnC R N' ∧ bil N N' = 1/2 ∧
      ∀ t, L (emb (e t)) = Real.exp t • N + Real.exp (-t) • N' := by
  obtain ⟨p, q, s, t, hdet, hW, hI, hJ⟩ := word_cone hS r1 r2 hr R1 R2 hR hw
  obtain ⟨v1, v2, u1, u2, hd, hv⟩ := L_geod hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 he.2.1
  have hL := exp_coef (N := actM p q s t (vv v1 v2)) (N' := actM p q s t (vv u1 u2))
    (M := Real.exp T • vv v1 v2) (M' := Real.exp (-T) • vv u1 u2) (fun t => by
      rw [← map_smul, ← map_smul, ← map_add, ← hv, ← hW, he.2.2, hv, smul_smul, smul_smul, Real.exp_add, neg_add,
        Real.exp_add])
  obtain ⟨ω, k0, k1, k2⟩ := eig_vec (y1 := u1) (y2 := u2) hd hL.1
  obtain ⟨ω', k0', k1', k2'⟩ := eig_vec (y1 := -v1) (y2 := -v2) (by linarith) hL.2
  have hkk : ω*ω' = 1 := by
    have : (p*t-q*s)*(v1*u2-v2*u1) = (ω*ω')*(v1*u2-v2*u1) := by
      have : (p*t-q*s)*(v1*u2-v2*u1) = (p*v1+q*v2)*(s*u1+t*u2)-(s*v1+t*v2)*(p*u1+q*u2) := by ring
      rw [this, k1, k2, k1', k2']; ring
    rw [hdet, hd] at this; linarith
  have hω1 : 1 < ω^2 := by rw [k0]; exact Real.one_lt_exp_iff.2 he.1
  have hω' : ω' = ω⁻¹ := eq_inv_of_mul_eq_one_right hkk
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω1
  rw [hω'] at k1' k2'
  refine ⟨vv v1 v2, vv u1 u2, ?_, ?_, ?_, hv⟩
  · -- attracting direction
    let K : Set (ℝ×ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ r*x.2 ≤ x.1}
    have hK : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_const.mul continuous_snd) continuous_fst))
    have hdom := dom_eig hd hω1 hdet k1 k2 k1' k2' K hK
      (fun ρ hρ x hx => ⟨mul_nonneg hρ hx.1, mul_nonneg hρ hx.2.1, by
        have := mul_le_mul_of_nonneg_left hx.2.2 hρ
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith⟩)
      (fun x hx => hI x.1 x.2 hx.1 hx.2.1 hx.2.2)
    have fin : ∀ α : ℝ, α ≠ 0 → ((α*v1, α*v2) : ℝ×ℝ) ∈ K → InC r (vv v1 v2) := by
      intro α hα ⟨h1, h2, h3⟩
      simp only [] at h1 h2 h3
      have hα2 : 0 < α^2 := by positivity
      refine ⟨sq_nonneg _, ?_, sq_nonneg _, ?_, by simp only [vv]; ring⟩
      · simp only [vv]
        have : 0 ≤ α^2*(v1*v2) := by nlinarith [mul_nonneg h1 h2]
        exact nonneg_of_mul_nonneg_right this hα2
      · simp only [vv]
        have : (r*(α*v2))^2 ≤ (α*v1)^2 := pow_le_pow_left₀ (by positivity) h3 2
        have : α^2*(r^2*v2^2) ≤ α^2*v1^2 := by nlinarith
        exact le_of_mul_le_mul_left this hα2
    by_cases h2 : u2 = 0
    · have h1 : u1 ≠ 0 := by rintro rfl; rw [h2] at hd; norm_num at hd
      refine fin _ ?_ (hdom (r, 1) ⟨hr.le, zero_le_one, by simp⟩)
      simp only [h2]; simpa using h1
    · refine fin _ ?_ (hdom (1, 0) ⟨zero_le_one, le_rfl, by simp⟩)
      simpa using h2
  · let K : Set (ℝ×ℝ) := {x | x.1 ≤ 0 ∧ 0 ≤ x.2 ∧ -x.1 ≤ R*x.2}
    have hK : IsClosed K := (isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_fst.neg (continuous_const.mul continuous_snd)))
    have g1 : t*u1+(-q)*u2 = ω*u1 := by
      have a1 : ω*(p*u1+q*u2) = u1 := by rw [k1']; field_simp
      have a2 : ω*(s*u1+t*u2) = u2 := by rw [k2']; field_simp
      linear_combination (-t)*a1 + q*a2 + (ω*u1)*hdet
    have g2 : (-s)*u1+p*u2 = ω*u2 := by
      have a1 : ω*(p*u1+q*u2) = u1 := by rw [k1']; field_simp
      have a2 : ω*(s*u1+t*u2) = u2 := by rw [k2']; field_simp
      linear_combination s*a1 - p*a2 + (ω*u2)*hdet
    have g3 : t*(-v1)+(-q)*(-v2) = ω⁻¹*(-v1) := by
      have : ω⁻¹*(p*v1+q*v2) = v1 := by rw [k1]; field_simp
      have b2 : ω⁻¹*(s*v1+t*v2) = v2 := by rw [k2]; field_simp
      linear_combination t*this - q*b2 - (ω⁻¹*v1)*hdet
    have g4 : (-s)*(-v1)+p*(-v2) = ω⁻¹*(-v2) := by
      have : ω⁻¹*(p*v1+q*v2) = v1 := by rw [k1]; field_simp
      have b2 : ω⁻¹*(s*v1+t*v2) = v2 := by rw [k2]; field_simp
      linear_combination (-s)*this + p*b2 - (ω⁻¹*v2)*hdet
    have hdom := dom_eig (p := t) (q := -q) (s := -s) (t := p) (v1 := u1) (v2 := u2) (u1 := -v1) (u2 := -v2)
      (by linarith) hω1 (by linarith) g1 g2 g3 g4 K hK
      (fun ρ hρ x hx => ⟨mul_nonpos_of_nonneg_of_nonpos hρ hx.1, mul_nonneg hρ hx.2.1, by
        have := mul_le_mul_of_nonneg_left hx.2.2 hρ
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith⟩)
      (fun x hx => by
        obtain ⟨m1, m2, m3⟩ := hJ (-x.1) x.2 (by linarith [hx.1]) hx.2.1 hx.2.2
        exact ⟨by simp only []; linarith, by simp only []; linarith, by simp only []; linarith⟩)
    have fin : ∀ α : ℝ, α ≠ 0 → ((α*u1, α*u2) : ℝ×ℝ) ∈ K → JnC R (vv u1 u2) := by
      intro α hα ⟨h1, h2, h3⟩
      simp only [] at h1 h2 h3
      have hα2 : 0 < α^2 := by positivity
      refine ⟨sq_nonneg _, ?_, sq_nonneg _, ?_, by simp only [vv]; ring⟩
      · simp only [vv]
        have : 0 ≤ α^2*(-(u1*u2)) := by nlinarith [mul_nonneg (neg_nonneg.2 h1) h2]
        linarith [nonneg_of_mul_nonneg_right this hα2]
      · simp only [vv]
        have : (-(α*u1))^2 ≤ (R*(α*u2))^2 := pow_le_pow_left₀ (by linarith) h3 2
        have : α^2*u1^2 ≤ α^2*(R^2*u2^2) := by nlinarith
        exact le_of_mul_le_mul_left this hα2
    by_cases h2 : v1 = 0
    · have h1 : v2 ≠ 0 := by rintro rfl; rw [h2] at hd; norm_num at hd
      refine fin _ ?_ (hdom (-R, 1) ⟨by simp only []; linarith, zero_le_one, by simp⟩)
      simp only [h2]; simp [h1, hR.ne']
    · refine fin _ ?_ (hdom (0, 1) ⟨le_rfl, zero_le_one, by simp [hR.le]⟩)
      simpa using h2
  · simp only [bil, vv]; linear_combination (1/2)*(v1*u2-v2*u1+1)*hd

def prW {Γ : Type*} [Group Γ] (A B : Γ) (m : ℕ → Bool) : ℕ → Γ
  | 0 => 1
  | n+1 => prW A B m n * (if m n then B else A)

lemma prW_congr {Γ : Type*} [Group Γ] (A B : Γ) {m m' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, m i = m' i) :
    prW A B m n = prW A B m' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prW]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

lemma prW_add {Γ : Type*} [Group Γ] (A B : Γ) (m : ℕ → Bool) (n j : ℕ) :
    prW A B m (n+j) = prW A B m n * prW A B (fun i => m (n+i)) j := by
  induction j with
  | zero => simp [prW]
  | succ j ih => rw [← add_assoc]; simp only [prW]; rw [ih, mul_assoc]

lemma prW_mem {Γ : Type*} [Group Γ] (A B : Γ) (m : ℕ → Bool) (n : ℕ) :
    prW A B m n ∈ Submonoid.closure {A, B} := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    refine mul_mem ih (Submonoid.subset_closure ?_)
    split_ifs <;> simp

lemma word_list {Γ : Type*} [Group Γ] {A B : Γ} {k : ℕ} {w : Γ} (hw : w ∈ Submonoid.closure {A^k*B, A}) :
    ∃ (n : ℕ) (m : ℕ → Bool), w = prW A B m n ∧
      ∀ i < n, m i = true → k ≤ i ∧ ∀ j, i ≤ j + k → j < i → m j = false := by
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · refine ⟨k+1, fun i => decide (i = k), ?_, ?_⟩
      · have : ∀ j ≤ k, prW A B (fun i => decide (i = k)) j = A^j := by
          intro j
          induction j with
          | zero => intro _; simp [prW]
          | succ j ih =>
            intro hj
            simp only [prW]
            rw [ih (by omega), if_neg (by simp; omega), pow_succ]
        simp only [prW]
        rw [this k le_rfl, hx]; simp
      · intro i hi hm
        have : i = k := by simpa using hm
        refine ⟨this.ge, fun j _ hj => by simp; omega⟩
    · refine ⟨1, fun _ => false, by rw [Set.mem_singleton_iff.1 hx]; simp [prW], fun i _ h => by simp at h⟩
  | one => exact ⟨0, fun _ => false, rfl, fun i hi => by omega⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, m, h1, h2⟩ := hx
    obtain ⟨n', m', h1', h2'⟩ := hy
    refine ⟨n+n', fun i => if i < n then m i else m' (i-n), ?_, ?_⟩
    · rw [prW_add, h1, h1']
      congr 1
      · exact prW_congr A B (fun i hi => by simp [hi])
      · exact prW_congr A B (fun i hi => by simp)
    · intro i hi hm
      by_cases hin : i < n
      · simp only [hin, if_true] at hm
        obtain ⟨g1, g2⟩ := h2 i hin hm
        refine ⟨g1, fun j hj1 hj2 => ?_⟩
        simp only [show j < n by omega, if_true]; exact g2 j hj1 hj2
      · simp only [hin, if_false] at hm
        obtain ⟨g1, g2⟩ := h2' (i-n) (by omega) hm
        refine ⟨by omega, fun j hj1 hj2 => ?_⟩
        simp only [show ¬ j < n by omega, if_false]; exact g2 (j-n) (by omega) (by omega)

/-- bi-infinite itinerary of the axis of a positive word -/
lemma itinerary {Γ : Type*} [Group Γ] [MulAction Γ Half] {A B : Γ} {k : ℕ} {w : Γ}
    (hw : w ∈ Submonoid.closure {A^k*B, A}) {e : ℝ → Half} {T : ℝ} (he : AxisOf w e T)
    (hiso : ∀ g : Γ, ∀ p q : Half, distance (g • p) (g • q) = distance p q) :
    ∃ (G : ℤ → Γ) (Y : ℤ → Bool), (∀ i, G (i+1) = G i * (if Y i then B else A)) ∧
      (∀ i, Y i = true → ∀ j, i ≤ j + k → j < i → Y j = false) ∧
      (∀ i, ∃ w' ∈ Submonoid.closure {A, B}, AxisOf w' (fun t => (G i)⁻¹ • e t) T) ∧
      (∃ n : ℕ, 0 < n ∧ ∀ q : ℤ, G (n*q) = w^q) := by
  obtain ⟨n, m, hwm, hm⟩ := word_list hw
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have h1 : w = 1 := hwm
      have h2 := he.2.2 0
      rw [h1, one_smul, zero_add] at h2
      have h3 := he.2.1 0 T
      rw [← h2, distance_eq, dist_self, zero_sub, abs_neg, abs_of_pos he.1] at h3
      exact absurd h3 he.1.ne
    · exact h
  have hnz : (0:ℤ) < n := by exact_mod_cast hn
  -- division facts
  have hdiv : ∀ (q : ℤ) (r : ℕ), r < n → ((n:ℤ)*q+r)/n = q ∧ (((n:ℤ)*q+r)%n).toNat = r := by
    intro q r hr
    have h1 : ((n:ℤ)*q+r)/n = q := by
      rw [Int.add_comm, Int.add_mul_ediv_left _ _ hnz.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]; ring
    have h2 : ((n:ℤ)*q+r)%n = r := by
      rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨h1, by rw [h2]; simp⟩
  have hrep : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), r < n ∧ i = (n:ℤ)*q+r := by
    intro i
    have h1 := Int.emod_nonneg i hnz.ne'
    have h2 := Int.emod_lt_of_pos i hnz
    refine ⟨i/n, (i%n).toNat, by omega, ?_⟩
    have := Int.mul_ediv_add_emod i n
    rw [Int.toNat_of_nonneg h1]; exact this.symm
  let G : ℤ → Γ := fun i => w^(i/n) * prW A B m (i%n).toNat
  let Y : ℤ → Bool := fun i => m (i%n).toNat
  have hG : ∀ (q : ℤ) (r : ℕ), r < n → G ((n:ℤ)*q+r) = w^q * prW A B m r := by
    intro q r hr
    simp only [G]; rw [(hdiv q r hr).1, (hdiv q r hr).2]
  have hY : ∀ (q : ℤ) (r : ℕ), r < n → Y ((n:ℤ)*q+r) = m r := by
    intro q r hr
    simp only [Y]; rw [(hdiv q r hr).2]
  refine ⟨G, Y, ?_, ?_, ?_, n, hn, ?_⟩
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hG q r hr, hY q r hr]
    by_cases h : r+1 < n
    · have := hG q (r+1) h
      push_cast at this
      rw [add_assoc, this]; simp only [prW]; rw [mul_assoc]
    · have hrn : r + 1 = n := by omega
      have := hG (q+1) 0 hn
      have e1 : (n:ℤ)*q+r+1 = n*(q+1)+(0:ℕ) := by push_cast [← hrn]; ring
      rw [e1, this, mul_assoc]
      have : prW A B m r * (if m r then B else A) = w := by rw [hwm, ← hrn]; rfl
      rw [this, zpow_add_one]; simp [prW]
  · intro i hi j hj1 hj2
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hY q r hr] at hi
    obtain ⟨g1, g2⟩ := hm r hr hi
    obtain ⟨s, hs⟩ : ∃ s : ℕ, j = (n:ℤ)*q+s := ⟨(j-(n:ℤ)*q).toNat, by omega⟩
    rw [hs, hY q s (by omega)]
    exact g2 s (by omega) (by omega)
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hG q r hr]
    set P := prW A B m r
    refine ⟨P⁻¹ * w * P, ?_, he.1, ?_, ?_⟩
    · have : w = P * prW A B (fun i => m (r+i)) (n-r) := by
        rw [hwm, ← prW_add]; congr 1; omega
      rw [this, inv_mul_cancel_left]
      exact mul_mem (prW_mem _ _ _ _) (prW_mem _ _ _ _)
    · intro s t; rw [hiso, he.2.1]
    · intro t
      have : P⁻¹ * w * P * (w^q*P)⁻¹ = (w^q*P)⁻¹ * w := by group
      rw [← mul_smul, this, mul_smul, he.2.2]
  · intro q
    have := hG q 0 hn
    simpa [prW] using this

lemma sqle {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y := by
  by_contra hn
  push Not at hn
  nlinarith

lemma sqb {c1 c3 K x y : ℝ} (h1 : 0 < c1) (h3 : 0 < c3) (hx : 0 < x) (hK : 0 ≤ K)
    (k1 : c1*x ≤ K*y) (k3 : c3*(x*y) ≤ 1) : x ≤ K/(c1*c3)+1 := by
  have e : x^2 ≤ K/(c1*c3) := by
    rw [le_div_iff₀ (by positivity)]
    calc x^2*(c1*c3) = c1*x*(c3*x) := by ring
      _ ≤ K*y*(c3*x) := mul_le_mul_of_nonneg_right k1 (by positivity)
      _ = K*(c3*(x*y)) := by ring
      _ ≤ K*1 := mul_le_mul_of_nonneg_left k3 hK
      _ = K := by ring
  nlinarith [sq_nonneg (x-1)]

set_option maxHeartbeats 1600000 in
lemma zero_bound {r R : ℝ} (hr : 0 < r) (hR : 0 < R) : ∃ C : ℝ, 0 < C ∧ ∀ N N' : V3, InC r N → JnC R N' →
    bil N N' = 1/2 → ∃ gN gN' : ℝ, 0 < gN ∧ gN' < 0 ∧
      gN = N.2.2+(R+r+1-r/2)*N.2.1-(R+r+1)*(r/2)*N.1 ∧ gN' = N'.2.2+(R+r+1-r/2)*N'.2.1-(R+r+1)*(r/2)*N'.1 ∧
      ∀ τ, Real.exp τ * gN + Real.exp (-τ) * gN' = 0 →
        Real.exp τ * (N.1+N.2.2) + Real.exp (-τ) * (N'.1+N'.2.2) ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M, M = R+r+1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = min (1/2) (M*r/2) := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; exact lt_min (by norm_num) (by positivity)
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = M*(r/2)/(1+R^2) := ⟨_, rfl⟩
  have hc20 : 0 < c2 := by rw [hc2]; positivity
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = r^2/(1+r^2)*(1/(1+R^2)) := ⟨_, rfl⟩
  have hc30 : 0 < c3 := by rw [hc3]; positivity
  have hC1 : 0 < 1+M := by linarith
  have hC2 : 0 < M+M*r := by positivity
  refine ⟨(M+M*r)/(c1*c3)+1 + ((1+M)/(c2*c3)+1), by positivity, ?_⟩
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨n1, n2, n3, n4, n5⟩ ⟨m1, m2, m3, m4, m5⟩ hb
  simp only [bil] at n1 n2 n3 n4 n5 m1 m2 m3 m4 m5 hb
  rw [← hM]
  simp only []
  have b1 : r*a ≤ b := by
    refine sqle ?_ n2
    rw [mul_pow, n5]; nlinarith
  have b2 : b ≤ a+c := by
    refine sqle ?_ (by linarith)
    nlinarith
  have b3 : c' ≤ R*(-b') := by
    refine sqle ?_ (by nlinarith)
    have : (R*(-b'))^2 = R^2*a'*c' := by linear_combination R^2*m5
    rw [this]; nlinarith
  have b4 : -b' ≤ a'+c' := by
    refine sqle ?_ (by linarith)
    nlinarith
  have g1 : c1*(a+c) ≤ c+(M-r/2)*b-M*(r/2)*a := by
    have e1 : c1 ≤ 1/2 := by rw [hc1]; exact min_le_left _ _
    have e2 : c1 ≤ M*r/2 := by rw [hc1]; exact min_le_right _ _
    have e3 : (M-r/2)*(r*a) ≤ (M-r/2)*b := mul_le_mul_of_nonneg_left b1 (by rw [hM]; linarith)
    nlinarith [mul_le_mul_of_nonneg_right e1 n3, mul_le_mul_of_nonneg_right e2 n1]
  have g2 : c2*(a'+c') ≤ -(c'+(M-r/2)*b'-M*(r/2)*a') := by
    have e1 : c2*(1+R^2) = M*(r/2) := by rw [hc2]; field_simp
    have e2 : c2*(a'+c') ≤ c2*((1+R^2)*a') := mul_le_mul_of_nonneg_left (by linarith) hc20.le
    have e3 : c2*((1+R^2)*a') = M*(r/2)*a' := by rw [← mul_assoc, e1]
    have e4 : R*(-b') ≤ (M-r/2)*(-b') := mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (by linarith)
    linarith
  have g3 : c+(M-r/2)*b-M*(r/2)*a ≤ (1+M)*(a+c) := by
    have e1 : (M-r/2)*b ≤ M*b := mul_le_mul_of_nonneg_right (by linarith) n2
    have e2 : M*b ≤ M*(a+c) := mul_le_mul_of_nonneg_left b2 hM0.le
    have e3 : 0 ≤ M*(r/2)*a := by positivity
    linarith
  have g4 : -(c'+(M-r/2)*b'-M*(r/2)*a') ≤ (M+M*r)*(a'+c') := by
    have e1 : (M-r/2)*(-b') ≤ M*(-b') := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e2 : M*(-b') ≤ M*(a'+c') := mul_le_mul_of_nonneg_left b4 hM0.le
    have e3 : 0 ≤ M*r*c' := by positivity
    have e4 : 0 ≤ M*r*a' := by positivity
    linarith
  have g5 : c3*((a+c)*(a'+c')) ≤ 1 := by
    have e1 : r^2/(1+r^2)*(a+c) ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have e2 : 1/(1+R^2)*(a'+c') ≤ a' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have e3 : (r^2/(1+r^2)*(a+c))*(1/(1+R^2)*(a'+c')) ≤ c*a' :=
      mul_le_mul e1 e2 (by positivity) n3
    have e4 : 0 ≤ a*c' := mul_nonneg n1 m3
    have e5 : 0 ≤ b*(-b') := mul_nonneg n2 (by linarith)
    rw [hc3]; linarith
  have hx0 : 0 < a+c := by
    rcases (add_nonneg n1 n3).lt_or_eq with h | h
    · exact h
    · have h1 : a = 0 := by linarith
      have h2 : c = 0 := by linarith
      have h3 : b = 0 := by rw [h1, h2] at n5; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      rw [h1, h2, h3] at hb; norm_num at hb
  have hy0 : 0 < a'+c' := by
    rcases (add_nonneg m1 m3).lt_or_eq with h | h
    · exact h
    · have h1 : a' = 0 := by linarith
      have h2 : c' = 0 := by linarith
      have h3 : b' = 0 := by rw [h1, h2] at m5; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      rw [h1, h2, h3] at hb; norm_num at hb
  refine ⟨_, _, lt_of_lt_of_le (mul_pos hc10 hx0) g1, by linarith [mul_pos hc20 hy0], rfl, rfl, ?_⟩
  intro τ hτ
  have hee : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos τ
  have hE' := Real.exp_pos (-τ)
  generalize Real.exp τ = E at *
  generalize Real.exp (-τ) = E' at *
  generalize c+(M-r/2)*b-M*(r/2)*a = gN at *
  generalize c'+(M-r/2)*b'-M*(r/2)*a' = gN' at *
  obtain ⟨x, hx⟩ : ∃ x, x = E*(a+c) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = E'*(a'+c') := ⟨_, rfl⟩
  have hxp : 0 < x := by rw [hx]; positivity
  have hyp : 0 < y := by rw [hy]; positivity
  have k1 : c1*x ≤ (M+M*r)*y := by
    have := mul_le_mul_of_nonneg_left g1 hE.le
    have := mul_le_mul_of_nonneg_left g4 hE'.le
    rw [hx, hy]; linarith
  have k2 : c2*y ≤ (1+M)*x := by
    have := mul_le_mul_of_nonneg_left g2 hE'.le
    have := mul_le_mul_of_nonneg_left g3 hE.le
    rw [hx, hy]; linarith
  have k3 : c3*(x*y) ≤ 1 := by
    have : c3*(x*y) = c3*((a+c)*(a'+c')) := by rw [hx, hy]; linear_combination c3*(a+c)*(a'+c')*hee
    rw [this]; exact g5
  rw [← hx, ← hy]
  have k3' : c3*(y*x) ≤ 1 := by rw [mul_comm y x]; exact k3
  have l1 := sqb hc10 hc30 hxp hC2.le k1 k3
  have l2 := sqb hc20 hc30 hyp hC1.le k2 k3'
  linarith

lemma emb_surj {X : V3} (h : bil X X = 1) (h1 : 0 < X.1) : ∃ p : Half, emb p = X := by
  obtain ⟨a, b, c⟩ := X
  simp only [bil] at h h1
  refine ⟨⟨(b/a, 1/a), (one_div_pos.2 h1 : (0:ℝ) < 1/a)⟩, ?_⟩
  have ha := h1.ne'
  simp only [emb]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only []
  · field_simp
  · field_simp
  · field_simp
    linear_combination -h

/-- convergence of points can be tested in the vector model -/
lemma emb_tendsto {ι : Type} {l : Filter ι} {f : ι → Half} {p : Half}
    (h : Filter.Tendsto (fun i => emb (f i)) l (nhds (emb p))) : Filter.Tendsto f l (nhds p) := by
  have h1 : Filter.Tendsto (fun i => (emb (f i)).1) l (nhds (emb p).1) := (continuous_fst.tendsto _).comp h
  have h2 : Filter.Tendsto (fun i => (emb (f i)).2.1) l (nhds (emb p).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp h
  have hne := (emb_pos p).ne'
  rw [tendsto_subtype_rng]
  have hrec : ∀ q : Half, q.val = ((emb q).2.1/(emb q).1, 1/(emb q).1) := by
    intro q
    have hy : q.val.2 ≠ 0 := (show 0 < q.val.2 from q.property).ne'
    refine Prod.ext ?_ ?_ <;> simp only [emb] <;> field_simp
  rw [hrec p]
  simp only [hrec (f _)]
  exact (h2.div h1 hne).prodMk_nhds (tendsto_const_nhds.div h1 hne)

structure LData (L : V3 →ₗ[ℝ] V3) (Li : V3 →ₗ[ℝ] V3) : Prop where
  bilL : ∀ X Y, bil (L X) (L Y) = bil X Y
  left : ∀ X, Li (L X) = X
  right : ∀ X, L (Li X) = X
  pos : ∀ p : Half, 0 < (L (emb p)).1

lemma LData.surj {L Li : V3 →ₗ[ℝ] V3} (h : LData L Li) {X : V3} (h1 : bil X X = 1) (h2 : 0 < X.1) :
    ∃ p : Half, L (emb p) = X := by
  have hb : bil (Li X) (Li X) = 1 := by rw [← h.bilL, h.right, h1]
  have hne : (Li X).1 ≠ 0 := by
    intro h0
    have := hb
    simp only [bil, h0] at this
    nlinarith [sq_nonneg (Li X).2.1]
  rcases lt_or_gt_of_ne hne with hn | hp
  · obtain ⟨p, hp⟩ := emb_surj (X := -(Li X)) (by simp only [bil, Prod.fst_neg, Prod.snd_neg] at hb ⊢; linarith)
      (by simpa using hn)
    have := h.pos p
    rw [hp, map_neg, h.right] at this
    simp at this; linarith
  · obtain ⟨p, hp⟩ := emb_surj hb hp
    exact ⟨p, by rw [hp, h.right]⟩

lemma LData.exists {L : V3 →ₗ[ℝ] V3} (hb : ∀ X Y, bil (L X) (L Y) = bil X Y) (hs : Function.Surjective L)
    (hp : ∀ p : Half, 0 < (L (emb p)).1) : ∃ Li, LData L Li := by
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h1 : ∀ Y, bil X Y = 0 := fun Y => by rw [← hb, hX]; simp [bil]
    have a1 := h1 (0,0,1)
    have a2 := h1 (0,1,0)
    have a3 := h1 (1,0,0)
    simp only [bil] at a1 a2 a3
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith
  let E := LinearEquiv.ofBijective L ⟨hinj, hs⟩
  exact ⟨E.symm.toLinearMap, hb, fun X => E.symm_apply_apply X, fun X => E.apply_symm_apply X, hp⟩

/-- a limit in the vector model landing in an open set -/
lemma limit_in {L Li : V3 →ₗ[ℝ] V3} (hL : LData L Li) {l : Filter ℕ} [l.NeBot] {f : ℕ → Half} {W : Set Half}
    (hW : IsOpen W) (hf : ∀ n, f n ∉ W) {p : Half} (hp : p ∈ W)
    (h : Filter.Tendsto (fun n => L (emb (f n))) l (nhds (L (emb p)))) : False := by
  have h1 := (Li.continuous_of_finiteDimensional.tendsto _).comp h
  simp only [Function.comp_def, hL.left] at h1
  obtain ⟨n, hn⟩ := ((emb_tendsto h1).eventually (hW.mem_nhds hp)).exists
  exact hf n hn

lemma cosh_small {p q : Half} {ε : ℝ} (hε : 0 < ε) (h : Real.cosh (distance p q) < Real.cosh ε) :
    distance p q < ε := by
  rw [distance_eq] at h ⊢
  rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h
  exact h

lemma act_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] {L Li : V3 →ₗ[ℝ] V3} (hL : LData L Li) (g : Γ)
    (hg : Mobius g) : ∃ Q : V3 →ₗ[ℝ] V3, ∀ p : Half, L (emb (g • p)) = Q (L (emb p)) := by
  obtain ⟨a, b, c, d, -, h⟩ := mob_emb g hg
  exact ⟨L.comp ((actM a b c d).comp Li), fun p => by simp [hL.left, h]⟩

/-- iterating `A⁻¹` inside the cone forces the attracting direction to be that of `A` -/
lemma side_fwd {κ r : ℝ} (hκ : 1 < κ) (hr : 0 < r) {l : Filter ℕ} [l.NeBot] {N : ℕ → V3} {N0 : V3}
    (hN : Filter.Tendsto N l (nhds N0)) (h0 : ∀ n, InC r (N n))
    (h : ∀ m : ℕ, ∀ᶠ n in l, r^2*((κ^2)^m*(N n).1) ≤ (N n).2.2) : N0.1 = 0 ∧ N0.2.1 = 0 := by
  have t1 : Filter.Tendsto (fun n => (N n).1) l (nhds N0.1) := (continuous_fst.tendsto _).comp hN
  have t2 : Filter.Tendsto (fun n => (N n).2.1) l (nhds N0.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hN
  have t3 : Filter.Tendsto (fun n => (N n).2.2) l (nhds N0.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hN
  have p1 : 0 ≤ N0.1 := ge_of_tendsto' t1 fun n => (h0 n).1
  have p2 : ∀ m : ℕ, r^2*((κ^2)^m*N0.1) ≤ N0.2.2 := fun m =>
    le_of_tendsto_of_tendsto ((t1.const_mul _).const_mul _) t3 (h m)
  have z1 : N0.1 = 0 := by
    by_contra hne
    have hpos : 0 < N0.1 := lt_of_le_of_ne p1 (Ne.symm hne)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (N0.2.2/(r^2*N0.1)) (show 1 < κ^2 by nlinarith)
    rw [div_lt_iff₀ (by positivity)] at hm
    have := p2 m
    nlinarith
  refine ⟨z1, ?_⟩
  have e : N0.2.1^2 = N0.1*N0.2.2 := by
    refine tendsto_nhds_unique (t2.pow 2) ?_
    simp only [(h0 _).2.2.2.2]
    exact t1.mul t3
  rw [z1, zero_mul] at e
  exact pow_eq_zero_iff two_ne_zero |>.1 e

lemma side_bwd {κ R : ℝ} (hκ : 1 < κ) {l : Filter ℕ} [l.NeBot] {N : ℕ → V3} {N0 : V3}
    (hN : Filter.Tendsto N l (nhds N0)) (h0 : ∀ n, JnC R (N n))
    (h : ∀ m : ℕ, ∀ᶠ n in l, (κ^2)^m*(N n).2.2 ≤ R^2*(N n).1) : N0.2.2 = 0 ∧ N0.2.1 = 0 := by
  have t1 : Filter.Tendsto (fun n => (N n).1) l (nhds N0.1) := (continuous_fst.tendsto _).comp hN
  have t2 : Filter.Tendsto (fun n => (N n).2.1) l (nhds N0.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hN
  have t3 : Filter.Tendsto (fun n => (N n).2.2) l (nhds N0.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hN
  have p1 : 0 ≤ N0.2.2 := ge_of_tendsto' t3 fun n => (h0 n).2.2.1
  have p2 : ∀ m : ℕ, (κ^2)^m*N0.2.2 ≤ R^2*N0.1 := fun m =>
    le_of_tendsto_of_tendsto (t3.const_mul _) (t1.const_mul _) (h m)
  have z1 : N0.2.2 = 0 := by
    by_contra hne
    have hpos : 0 < N0.2.2 := lt_of_le_of_ne p1 (Ne.symm hne)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R^2*N0.1/N0.2.2) (show 1 < κ^2 by nlinarith)
    rw [div_lt_iff₀ hpos] at hm
    linarith [p2 m]
  refine ⟨z1, ?_⟩
  have e : N0.2.1^2 = N0.1*N0.2.2 := by
    refine tendsto_nhds_unique (t2.pow 2) ?_
    simp only [(h0 _).2.2.2.2]
    exact t1.mul t3
  rw [z1, mul_zero] at e
  exact pow_eq_zero_iff two_ne_zero |>.1 e

set_option maxHeartbeats 1600000 in
/-- the axis of `A` and the geodesic `σ` in coordinates -/
lemma sigma_data {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {L Li : V3 →ₗ[ℝ] V3} {κ a b c d : ℝ} (hS : Setup A B L κ a b c d) (hL : LData L Li)
    {α : ℝ → Half} {T : ℝ} (hα : AxisOf A α T) :
    (∀ p : Half, (∃ x z : ℝ, L (emb p) = (x, 0, z)) → ∃ t, p = α t) ∧
    ∃ σ : ℝ → Half, Geo σ ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t, R ≤ |t| → ∃ g : Γ, ∃ s, distance (σ t) (g • α s) < ε) ∧
      (∀ p : Half, (∃ x z : ℝ, L (emb p) = (0, 0, z) + x • vv (-b) a) → ∃ t, p = σ t) := by
  obtain ⟨hκ, ha, hb, hc, hd, hdet, hbil, hvv, -, hA, hB, hpos⟩ := hS
  have hinjE : ∀ p q : Half, L (emb p) = L (emb q) → p = q := fun p q h => by
    apply emb_inj; rw [← hL.left (emb p), h, hL.left]
  have hκ0 : κ ≠ 0 := by positivity
  obtain ⟨v1, v2, u1, u2, hdv, hv⟩ := L_geod hbil hvv hα.2.1
  have hE := exp_coef (N := actM κ 0 0 κ⁻¹ (vv v1 v2)) (N' := actM κ 0 0 κ⁻¹ (vv u1 u2))
    (M := Real.exp T • vv v1 v2) (M' := Real.exp (-T) • vv u1 u2) (fun t => by
      rw [← map_smul, ← map_smul, ← map_add, ← hv, ← hA, hα.2.2, hv, smul_smul, smul_smul, Real.exp_add, neg_add,
        Real.exp_add])
  have hT1 : 1 < Real.exp T := Real.one_lt_exp_iff.2 hα.1
  have hT2 : Real.exp (-T) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hα.1]
  have hκi1 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
  have hκi0 : 0 < κ⁻¹ := by positivity
  have q1 := congrArg Prod.fst hE.1
  have q2 := congrArg (fun x => x.2.2) hE.2
  simp only [actM_apply, vv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at q1 q2
  have v20 : v2 = 0 := by
    have : (Real.exp T - κ⁻¹^2)*v2^2 = 0 := by linear_combination -q1
    have h1 : Real.exp T - κ⁻¹^2 ≠ 0 := by nlinarith [this] |> fun (h : 0 < Real.exp T - κ⁻¹^2) => h.ne'
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left h1)
  have u10 : u1 = 0 := by
    have : (κ^2 - Real.exp (-T))*u1^2 = 0 := by linear_combination q2
    have h1 : κ^2 - Real.exp (-T) ≠ 0 := by nlinarith [this] |> fun (h : 0 < κ^2 - Real.exp (-T)) => h.ne'
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left h1)
  rw [v20, u10] at hdv hv
  have hzx : v1^2*u2^2 = 1 := by linear_combination (v1*u2+1)*hdv
  have hv10 : 0 < v1^2 := by
    refine lt_of_le_of_ne (sq_nonneg _) (fun h => ?_); rw [← h] at hzx; norm_num at hzx
  have hα' : ∀ t, L (emb (α t)) = (Real.exp (-t)*u2^2, 0, Real.exp t*v1^2) := by
    intro t; rw [hv]; simp [vv]
  have hbn : ∀ p, bil (L (emb p)) (L (emb p)) = 1 := fun p => by
    rw [hbil, bil_emb, distance_eq, dist_self, Real.cosh_zero]
  have hee : ∀ t : ℝ, Real.exp t * Real.exp (-t) = 1 := fun t => by rw [← Real.exp_add]; simp
  refine ⟨?_, ?_⟩
  · rintro p ⟨x, z, hp⟩
    have h1 := hbn p
    have h2 := hpos p
    rw [hp] at h1 h2
    simp only [bil] at h1 h2
    have hz : 0 < z := by nlinarith
    refine ⟨Real.log (z/v1^2), hinjE _ _ ?_⟩
    rw [hp, hα', Real.exp_neg, Real.exp_log (by positivity)]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only []
    · field_simp
      linear_combination h1 - hzx
    · rw [div_mul_cancel₀ _ hv10.ne']
  · let X : ℝ → V3 := fun t => (Real.exp (-t)*a^2, Real.exp (-t)*(-b*a), Real.exp t*(a^2)⁻¹+Real.exp (-t)*b^2)
    have hXX : ∀ s t, bil (X s) (X t) = Real.cosh (s-t) := by
      intro s t
      have ha2 : a^2*(a^2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [Real.cosh_eq, neg_sub, sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add]
      simp only [bil, X]
      linear_combination (1/2)*(Real.exp (-s)*Real.exp t + Real.exp s*Real.exp (-t))*ha2
    have hex : ∀ t, ∃ p : Half, L (emb p) = X t := fun t =>
      hL.surj (by rw [hXX, sub_self, Real.cosh_zero]) (by simp only [X]; positivity)
    choose σ hσ using hex
    have hgeo : Geo σ := by
      intro s t
      have h1 : Real.cosh (distance (σ s) (σ t)) = Real.cosh (s-t) := by
        rw [← bil_emb, ← hbil, hσ, hσ, hXX]
      have h2 : |distance (σ s) (σ t)| = |s-t| :=
        le_antisymm (Real.cosh_le_cosh.1 h1.le) (Real.cosh_le_cosh.1 h1.ge)
      rwa [distance_eq, abs_of_nonneg dist_nonneg, ← distance_eq] at h2
    refine ⟨σ, hgeo, ?_, ?_⟩
    · intro ε hε
      have hcε : 1 < Real.cosh ε := Real.one_lt_cosh.2 hε.ne'
      have hlim : ∀ C : ℝ, ∃ R : ℝ, ∀ t ≥ R, C*(Real.exp (-t)*Real.exp (-t)) < Real.cosh ε - 1 := by
        intro C
        have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
        rw [mul_zero, mul_zero] at h1
        exact Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds (by linarith)))
      obtain ⟨s0, hs0⟩ : ∃ s0, Real.exp s0 = (a^2)⁻¹*(v1^2)⁻¹ := ⟨_, Real.exp_log (by positivity)⟩
      obtain ⟨s1, hs1⟩ : ∃ s1, Real.exp s1 = (v1^2)⁻¹ := ⟨_, Real.exp_log (by positivity)⟩
      obtain ⟨R1, hR1⟩ := hlim (Real.exp (-s0)*b^2*u2^2/2)
      obtain ⟨R2, hR2⟩ := hlim (Real.exp s1*v1^2*c^2*(a^2)⁻¹/2)
      have hu2 : u2^2 = (v1^2)⁻¹ := eq_inv_of_mul_eq_one_right hzx
      have hP : a^2*(a^2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have hV : v1^2*(v1^2)⁻¹ = 1 := mul_inv_cancel₀ hv10.ne'
      refine ⟨max R1 R2, fun t ht => ?_⟩
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht
        refine ⟨1, t+s0, ?_⟩
        rw [one_smul]
        apply cosh_small hε
        have h1 := hR1 t ((le_max_left _ _).trans ht)
        have h2 : Real.cosh (distance (σ t) (α (t+s0))) =
            1 + Real.exp (-s0)*b^2*u2^2/2*(Real.exp (-t)*Real.exp (-t)) := by
          rw [← bil_emb, ← hbil, hσ, hα']
          have e3 : Real.exp (-s0) = v1^2*a^2 := by rw [Real.exp_neg, hs0, mul_inv, inv_inv, inv_inv, mul_comm]
          have e4 := hee t
          simp only [bil, X, neg_add, Real.exp_add]
          rw [e3, hs0, hu2]
          linear_combination (a^2*(a^2)⁻¹*(v1^2*(v1^2)⁻¹))*e4 + (v1^2*(v1^2)⁻¹)*hP + hV
        rw [h2]; linarith
      · rw [abs_of_nonpos h0] at ht
        refine ⟨B⁻¹, t+s1, ?_⟩
        rw [← distance_smul B (hΓ.1 B), smul_inv_smul]
        apply cosh_small hε
        have h1 := hR2 (-t) ((le_max_right _ _).trans ht)
        rw [neg_neg] at h1
        have h2 : Real.cosh (distance (B • σ t) (α (t+s1))) =
            1 + Real.exp s1*v1^2*c^2*(a^2)⁻¹/2*(Real.exp t*Real.exp t) := by
          rw [← bil_emb, ← hbil, hB, hσ, hα']
          have e3 : Real.exp (-s1) = v1^2 := by rw [Real.exp_neg, hs1, inv_inv]
          have e4 := hee t
          have e5 : actM a b c d (X t) = (Real.exp t*(a^2)⁻¹*c^2 + Real.exp (-t), Real.exp t*(a^2)⁻¹*(a*c),
              Real.exp t*(a^2)⁻¹*a^2) := by
            rw [actM_apply]; simp only [X]
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only []
            · linear_combination Real.exp (-t)*(a*d-b*c+1)*hdet
            · ring
            · ring
          rw [e5]
          simp only [bil, neg_add, Real.exp_add]
          rw [e3, hs1, hu2]
          linear_combination (v1^2*(v1^2)⁻¹*(1+a^2*(a^2)⁻¹)/2)*e4 + ((1+a^2*(a^2)⁻¹)/2)*hV + (1/2)*hP
        rw [h2]; linarith
    · rintro p ⟨x, z, hp⟩
      have h1 := hbn p
      have h2 := hpos p
      rw [hp] at h1 h2
      simp only [bil, vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_add] at h1 h2
      have hx : 0 < x := by
        by_contra hx; push Not at hx; nlinarith [mul_nonneg (neg_nonneg.2 hx) (sq_nonneg a)]
      have h3 : x*a^2*z = 1 := by linear_combination h1
      have hz : 0 < z := by
        by_contra hz; push Not at hz
        nlinarith [mul_nonneg (mul_pos hx (pow_pos ha 2)).le (neg_nonneg.2 hz)]
      refine ⟨Real.log (z*a^2), hinjE _ _ ?_⟩
      rw [hp, hσ]
      have e1 : Real.exp (-Real.log (z*a^2)) = x := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        exact (eq_inv_of_mul_eq_one_left (by linear_combination h3)).symm
      simp only [X, e1]
      rw [Real.exp_log (by positivity)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_add]
      field_simp

set_option maxHeartbeats 3200000 in
/-- every axis of a positive word can be moved by `Γ` (staying an itinerary) to a bounded part of the plane -/
lemma bounded_shift {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {L : V3 →ₗ[ℝ] V3} {κ a b c d r R : ℝ}
    (hS : Setup A B L κ a b c d) (r1 : r*c ≤ a) (r2 : r*d ≤ b) (hr : 0 < r)
    (R1 : d ≤ R*c) (R2 : b ≤ R*a) (hR : 0 < R) :
    ∃ C : ℝ, ∀ (k : ℕ) (w : Γ) (e : ℝ → Half) (T : ℝ), w ∈ Submonoid.closure {A^k*B, A} → AxisOf w e T →
      ∃ (g : Γ) (G : ℤ → Γ) (Y : ℤ → Bool), G 0 = 1 ∧ (∀ i, G (i+1) = G i * (if Y i then B else A)) ∧
      (∀ i, Y i = true → ∀ j, i ≤ j + k → j < i → Y j = false) ∧
      (∀ i, ∃ w' ∈ Submonoid.closure {A, B}, AxisOf w' (fun t => (G i)⁻¹ • g • e t) T) ∧
      (L (emb (g • e 0))).1 ≤ C ∧ (L (emb (g • e 0))).2.2 ≤ C := by
  obtain ⟨C0, hC0, hz⟩ := zero_bound hr hR
  have hS' := hS
  obtain ⟨hκ, ha, hb, hc, hd, hdet, hbil, hvv, hsurj, hA, hB, hpos⟩ := hS'
  have hκ0 : 0 < κ := by linarith
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ0
  refine ⟨C0 + C0*(κ^2+κ⁻¹^2+(c+d)^2+(a+b)^2), ?_⟩
  intro k w e T hw he
  obtain ⟨G, Y, h1, h2, h3, n, hn, h4⟩ := itinerary hw he (fun g p q => distance_smul g (hΓ.1 g) p q)
  have hcone : ∀ i, ∃ N N' : V3, InC r N ∧ JnC R N' ∧ bil N N' = 1/2 ∧
      ∀ t, L (emb ((G i)⁻¹ • e t)) = Real.exp t • N + Real.exp (-t) • N' := by
    intro i
    obtain ⟨w', hw', hax⟩ := h3 i
    exact axis_cone hS r1 r2 hr R1 R2 hR hw' hax
  choose N N' hN hN' hNb hNf using hcone
  have hz' := fun i => hz (N i) (N' i) (hN i) (hN' i) (hNb i)
  choose gN gN' g1 g2 g3 g4 g5 using hz'
  let gl : V3 → ℝ := fun X => X.2.2+(R+r+1-r/2)*X.2.1-(R+r+1)*(r/2)*X.1
  have hgl : ∀ i t, gl (L (emb ((G i)⁻¹ • e t))) = Real.exp t * gN i + Real.exp (-t) * gN' i := by
    intro i t
    rw [hNf, g3, g4]
    simp only [gl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  let v : ℤ → ℝ := fun i => gN i + gN' i
  have hv : ∀ i, v i = gl (L (emb ((G i)⁻¹ • e 0))) := fun i => by rw [hgl]; simp [v]
  have hG0 : G 0 = 1 := by have := h4 0; simpa using this
  have hvq : ∀ q : ℤ, v (n*q) = Real.exp (-(q*T)) * gN 0 + Real.exp (q*T) * gN' 0 := by
    intro q
    rw [hv, h4, ← zpow_neg, axis_zpow he]
    have := hgl 0 (0 + ((-q : ℤ):ℝ)*T)
    rw [hG0, inv_one, one_smul] at this
    rw [this]; push_cast; ring_nf
  have hT := he.1
  have hlim : ∀ x y : ℝ, 0 < x → ∃ m : ℕ, Real.exp (-(m*T)) * y < x * Real.exp (m*T) := by
    intro x y hx
    have t1 : Filter.Tendsto (fun m : ℕ => Real.exp (-((m:ℝ)*T))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
    have t2 := t1.mul_const y
    rw [zero_mul] at t2
    obtain ⟨m, hm⟩ := (t2.eventually (gt_mem_nhds hx)).exists
    refine ⟨m, hm.trans_le (le_mul_of_one_le_right hx.le (Real.one_le_exp (by positivity)))⟩
  obtain ⟨m1, hm1⟩ := hlim (-gN' 0) (gN 0) (by linarith [g2 0])
  obtain ⟨m2, hm2⟩ := hlim (gN 0) (-gN' 0) (g1 0)
  have hneg : v (n*(m1:ℤ)) < 0 := by rw [hvq]; push_cast; linarith
  have hposv : 0 ≤ v (n*(-(m2:ℤ))) := by
    rw [hvq]; push_cast
    rw [show -(-(m2:ℝ)*T) = m2*T by ring, show -(m2:ℝ)*T = -(m2*T) by ring]
    linarith
  -- discrete intermediate value
  obtain ⟨i, hi1, hi2⟩ : ∃ i, 0 ≤ v i ∧ v (i+1) < 0 := by
    by_contra hcon
    push Not at hcon
    have : ∀ m : ℕ, 0 ≤ v (n*(-(m2:ℤ)) + m) := by
      intro m
      induction m with
      | zero => simpa using hposv
      | succ m ih => have := hcon _ ih; push_cast; rwa [← add_assoc]
    have h5 := this (n*(m1+m2))
    rw [show (n:ℤ)*(-(m2:ℤ)) + ((n*(m1+m2) : ℕ):ℤ) = n*(m1:ℤ) by push_cast; ring] at h5
    linarith
  have hroot : ∀ j, ∃ τ, Real.exp τ * gN j + Real.exp (-τ) * gN' j = 0 := by
    intro j
    have hq : 0 < -gN' j / gN j := div_pos (by linarith [g2 j]) (g1 j)
    refine ⟨Real.log (-gN' j / gN j)/2, ?_⟩
    set τ := Real.log (-gN' j / gN j)/2
    have e1 : Real.exp τ * Real.exp τ = -gN' j / gN j := by
      rw [← Real.exp_add, show τ + τ = Real.log (-gN' j / gN j) by simp only [τ]; ring, Real.exp_log hq]
    have e2 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
    have e3 : Real.exp τ * Real.exp τ * gN j = -gN' j := by rw [e1, div_mul_cancel₀ _ (g1 j).ne']
    linear_combination Real.exp (-τ) * e3 - (Real.exp τ * gN j) * e2
  obtain ⟨τ, hτ⟩ := hroot i
  obtain ⟨τ', hτ'⟩ := hroot (i+1)
  have hτ0 : τ ≤ 0 := by
    by_contra h
    push Not at h
    have a1 := mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.2 h) (g1 i)
    have a2 := mul_lt_mul_of_neg_right (Real.exp_lt_one_iff.2 (neg_neg_of_pos h)) (g2 i)
    simp only [v] at hi1
    linarith
  have hτ0' : 0 ≤ τ' := by
    by_contra h
    push Not at h
    have a1 := mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.2 h) (g1 (i+1))
    have a2 := mul_lt_mul_of_neg_right (Real.one_lt_exp_iff.2 (neg_pos.2 h)) (g2 (i+1))
    simp only [v] at hi2
    linarith
  have b1 := g5 i τ hτ
  have b2 := g5 (i+1) τ' hτ'
  -- position of the next crossing seen from chart i
  have hnext : (L (emb ((G i)⁻¹ • e τ'))).1 ≤ C0*(κ^2+κ⁻¹^2+(c+d)^2+(a+b)^2) ∧
      (L (emb ((G i)⁻¹ • e τ'))).2.2 ≤ C0*(κ^2+κ⁻¹^2+(c+d)^2+(a+b)^2) := by
    have hXf := hNf (i+1) τ'
    have hX1 : bil (L (emb ((G (i+1))⁻¹ • e τ'))) (L (emb ((G (i+1))⁻¹ • e τ'))) = 1 := by
      rw [hbil, bil_emb, distance_eq, dist_self, Real.cosh_zero]
    obtain ⟨n1, n2, n3, n4, n5⟩ := hN (i+1)
    obtain ⟨n1', n2', n3', n4', n5'⟩ := hN' (i+1)
    have p1 := Real.exp_pos τ'
    have p2 := Real.exp_pos (-τ')
    have hsum : (L (emb ((G (i+1))⁻¹ • e τ'))).1 + (L (emb ((G (i+1))⁻¹ • e τ'))).2.2 ≤ C0 := by
      rw [hXf]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
    have hx1 : 0 ≤ (L (emb ((G (i+1))⁻¹ • e τ'))).1 := (hpos _).le
    have hx3 : 0 ≤ (L (emb ((G (i+1))⁻¹ • e τ'))).2.2 := by
      rw [hXf]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
    have hstep : L (emb ((G i)⁻¹ • e τ')) = actM κ 0 0 κ⁻¹ (L (emb ((G (i+1))⁻¹ • e τ'))) ∨
        L (emb ((G i)⁻¹ • e τ')) = actM a b c d (L (emb ((G (i+1))⁻¹ • e τ'))) := by
      rw [← hA, ← hB, h1]
      cases Y i
      · left; simp [mul_smul]
      · right; simp [mul_smul]
    generalize L (emb ((G (i+1))⁻¹ • e τ')) = X at *
    generalize L (emb ((G i)⁻¹ • e τ')) = Z at *
    obtain ⟨x, y, z⟩ := X
    simp only [bil] at hX1 hsum hx1 hx3
    have hy : 2*y ≤ 2*C0 := by
      have : y ≤ C0 := by
        refine sqle ?_ hC0.le
        nlinarith
      linarith
    have hxC : x ≤ C0 := by linarith
    have hzC : z ≤ C0 := by linarith
    have s1 := sq_nonneg κ
    have s2 := sq_nonneg κ⁻¹
    have s3 := sq_nonneg (c+d)
    have s4 := sq_nonneg (a+b)
    rcases hstep with h | h
    · rw [h, actM_apply]
      simp only []
      constructor
      · linarith [mul_le_mul_of_nonneg_left hxC s2, mul_nonneg hC0.le s1, mul_nonneg hC0.le s3, mul_nonneg hC0.le s4]
      · linarith [mul_le_mul_of_nonneg_left hzC s1, mul_nonneg hC0.le s2, mul_nonneg hC0.le s3, mul_nonneg hC0.le s4]
    · rw [h, actM_apply]
      simp only []
      constructor
      · linarith [mul_le_mul_of_nonneg_left hxC (sq_nonneg d), mul_le_mul_of_nonneg_left hzC (sq_nonneg c),
          mul_le_mul_of_nonneg_left hy (mul_pos hc hd).le, mul_nonneg hC0.le s1, mul_nonneg hC0.le s2, mul_nonneg hC0.le s4]
      · linarith [mul_le_mul_of_nonneg_left hxC (sq_nonneg b), mul_le_mul_of_nonneg_left hzC (sq_nonneg a),
          mul_le_mul_of_nonneg_left hy (mul_pos ha hb).le, mul_nonneg hC0.le s1, mul_nonneg hC0.le s2, mul_nonneg hC0.le s3]
  rw [hNf] at hnext
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hnext
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN i
  obtain ⟨n1', n2', n3', n4', n5'⟩ := hN' i
  have p1 := Real.exp_pos τ
  have p2 := Real.exp_pos (-τ)
  have p3 := Real.exp_pos (-τ')
  have q1 : 1 ≤ Real.exp τ' := Real.one_le_exp hτ0'
  have q2 : 1 ≤ Real.exp (-τ) := Real.one_le_exp (by linarith)
  have hE0 : L (emb ((G i)⁻¹ • e 0)) = N i + N' i := by rw [hNf]; simp
  refine ⟨(G i)⁻¹, fun j => (G i)⁻¹ * G (i+j), fun j => Y (i+j), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change (G i)⁻¹ * G (i+(j+1)) = (G i)⁻¹ * G (i+j) * (if Y (i+j) then B else A)
    rw [← add_assoc, h1, mul_assoc]
  · intro j hj l hl1 hl2; exact h2 (i+j) hj (i+l) (by omega) (by omega)
  · intro j
    obtain ⟨w', hw', hax⟩ := h3 (i+j)
    refine ⟨w', hw', ?_⟩
    have : (fun t => ((G i)⁻¹ * G (i+j))⁻¹ • (G i)⁻¹ • e t) = fun t => (G (i+j))⁻¹ • e t := by
      funext t; rw [← mul_smul]; congr 1; group
    rw [this]; exact hax
  · rw [hE0]; simp only [Prod.fst_add]
    have u1 := mul_le_mul_of_nonneg_right q1 n1
    have u2 := mul_le_mul_of_nonneg_right q2 n1'
    have u3 := mul_nonneg p3.le n1'
    have u4 := mul_nonneg p1.le n1
    have u5 := mul_nonneg p1.le n3
    have u6 := mul_nonneg p2.le n3'
    linarith [hnext.1]
  · rw [hE0]; simp only [Prod.snd_add]
    have u1 := mul_le_mul_of_nonneg_right q1 n3
    have u2 := mul_le_mul_of_nonneg_right q2 n3'
    have u3 := mul_nonneg p3.le n3'
    have u4 := mul_nonneg p1.le n1
    have u5 := mul_nonneg p1.le n3
    have u6 := mul_nonneg p2.le n1'
    linarith [hnext.2]


set_option maxHeartbeats 3200000 in
/-- S4 core: the geodesic `σ` from `B⁻¹ A⁻` to `A⁺` is asymptotic to the orbit of the axis of `A`, and
axes of positive words in `A^k B, A` are close to the orbits of `axis A` and `σ`. -/
lemma sigma_near {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) :
    ∃ a : ℝ → Half, ∃ T : ℝ, ∃ σ : ℝ → Half, AxisOf A a T ∧ Geo σ ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t, R ≤ |t| → ∃ g : Γ, ∃ s, distance (σ t) (g • a s) < ε) ∧
      ∀ W : Set Half, IsOpen W → (∀ g : Γ, ∀ p, p ∈ W → g • p ∈ W) → (∀ t, a t ∈ W) → (∀ t, σ t ∈ W) →
        ∃ k : ℕ, 1 ≤ k ∧ ∀ w ∈ Submonoid.closure {A^k*B, A}, ∀ c T, AxisOf w c T → ∀ t, c t ∈ W := by
  obtain ⟨L, κ, a, b, c, d, hS⟩ := setup_exists hΓ h
  obtain ⟨α, T, _, _, hα, -⟩ := h
  have hS' := hS
  obtain ⟨hκ, ha, hb, hc, hd, hdet, hbil, hvv, hsurj, hA, hB, hpos⟩ := hS'
  obtain ⟨Li, hL⟩ := LData.exists hbil hsurj hpos
  obtain ⟨hαp, σ, hgeo, has, hσp⟩ := sigma_data hΓ hS hL hα
  obtain ⟨r, hr⟩ : ∃ r, r = min (a/c) (b/d) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = max (d/c) (b/a) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by positivity) (by positivity)
  have hR0 : 0 < R := by rw [hR]; exact lt_max_of_lt_left (by positivity)
  have r1 : r*c ≤ a := by rw [← le_div_iff₀ hc, hr]; exact min_le_left _ _
  have r2 : r*d ≤ b := by rw [← le_div_iff₀ hd, hr]; exact min_le_right _ _
  have R1 : d ≤ R*c := by rw [← div_le_iff₀ hc, hR]; exact le_max_left _ _
  have R2 : b ≤ R*a := by rw [← div_le_iff₀ ha, hR]; exact le_max_right _ _
  obtain ⟨C, hC⟩ := bounded_shift hΓ hS r1 r2 hr0 R1 R2 hR0
  refine ⟨α, T, σ, hα, hgeo, has, ?_⟩
  intro W hWo hWi hαW hσW
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ (f : ℝ → Half) (G : ℤ → Γ) (Y : ℤ → Bool), f 0 ∉ W ∧ G 0 = 1 ∧
      (∀ i, G (i+1) = G i * (if Y i then B else A)) ∧
      (∀ i, Y i = true → ∀ j, i ≤ j + ((n+1:ℕ):ℤ) → j < i → Y j = false) ∧
      (∀ i, ∃ N N' : V3, InC r N ∧ JnC R N' ∧ bil N N' = 1/2 ∧
        ∀ t, L (emb ((G i)⁻¹ • f t)) = Real.exp t • N + Real.exp (-t) • N') ∧
      (L (emb (f 0))).1 ≤ C ∧ (L (emb (f 0))).2.2 ≤ C := by
    intro n
    obtain ⟨w, hw, e, T', he, t, ht⟩ := hcon (n+1) (by omega)
    have he' : AxisOf w (fun s => e (s+t)) T' := ⟨he.1, fun s u => by rw [he.2.1]; congr 1; ring,
      fun s => by rw [he.2.2]; congr 1; ring⟩
    obtain ⟨g, G, Y, g1, g2, g3, g4, g5, g6⟩ := hC (n+1) w _ T' hw he'
    refine ⟨fun s => g • e (s+t), G, Y, ?_, g1, g2, g3, fun i => ?_, g5, g6⟩
    · intro hin
      have := hWi g⁻¹ _ hin
      rw [inv_smul_smul, zero_add] at this
      exact ht this
    · obtain ⟨w', hw', hax⟩ := g4 i
      exact axis_cone hS r1 r2 hr0 R1 R2 hR0 hw' hax
  choose f G Y hf0 hG0 hGs hYs hcone hC1 hC3 using key
  choose N N' hN hN' hNb hNf using hcone
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  -- one step of the itinerary
  have stepA : ∀ n i, Y n i = false → N n i = actM κ 0 0 κ⁻¹ (N n (i+1)) ∧ N' n i = actM κ 0 0 κ⁻¹ (N' n (i+1)) := by
    intro n i hY
    refine exp_coef fun t => ?_
    rw [← hNf, ← map_smul, ← map_smul, ← map_add, ← hNf, ← hA, hGs, hY]
    simp [mul_smul]
  have stepB : ∀ n i, Y n i = true → N n i = actM a b c d (N n (i+1)) ∧ N' n i = actM a b c d (N' n (i+1)) := by
    intro n i hY
    refine exp_coef fun t => ?_
    rw [← hNf, ← map_smul, ← map_smul, ← map_add, ← hNf, ← hB, hGs, hY]
    simp [mul_smul]
  have hf00 : ∀ n, L (emb (f n 0)) = N n 0 + N' n 0 := by
    intro n
    have := hNf n 0 0
    rw [hG0, inv_one, one_smul] at this
    simpa using this
  -- limits at time 0
  have box : ∀ M : ℕ → V3, (∀ n, 0 ≤ (M n).1 ∧ (M n).1 ≤ C ∧ 0 ≤ (M n).2.2 ∧ (M n).2.2 ≤ C ∧
      (M n).2.1^2 = (M n).1*(M n).2.2) → ∃ M0, Filter.Tendsto M U (nhds M0) := by
    intro M hM
    have hC0 : 0 ≤ C := (hM 0).1.trans (hM 0).2.1
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0:V3) C).ultrafilter_le_nhds (U.map M) (by
      rw [Filter.le_principal_iff]
      change _ ∈ Filter.map M (U : Filter ℕ)
      refine Filter.mem_map.2 (Filter.univ_mem' fun n => ?_)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hM n
      have h6 : |(M n).2.1| ≤ C := abs_le_of_sq_le_sq (by rw [h5]; nlinarith) hC0
      change M n ∈ Metric.closedBall (0:V3) C
      rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff]
      refine ⟨?_, h6, ?_⟩
      · rw [Real.norm_of_nonneg h1]; exact h2
      · rw [Real.norm_of_nonneg h3]; exact h4)
    exact ⟨x, hx⟩
  obtain ⟨N0, hN0⟩ := box (fun n => N n 0) (fun n => by
    have h1 := hC1 n
    have h2 := hC3 n
    rw [hf00] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hN n 0
    obtain ⟨b1, b2, b3, b4, b5⟩ := hN' n 0
    exact ⟨a1, by linarith, a3, by linarith, a5⟩)
  obtain ⟨N0', hN0'⟩ := box (fun n => N' n 0) (fun n => by
    have h1 := hC1 n
    have h2 := hC3 n
    rw [hf00] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hN n 0
    obtain ⟨b1, b2, b3, b4, b5⟩ := hN' n 0
    exact ⟨b1, by linarith, b3, by linarith, b5⟩)
  -- limits at all times
  have hYc : ∀ i, (∀ᶠ n in (U : Filter ℕ), Y n i = true) ∨ (∀ᶠ n in (U : Filter ℕ), Y n i = false) := by
    intro i
    rw [← Ultrafilter.eventually_or]
    exact Filter.Eventually.of_forall fun n => by cases Y n i <;> simp
  have hGc : ∀ i, ∃ g, ∀ᶠ n in (U : Filter ℕ), G n i = g := by
    intro i
    induction i using Int.induction_on with
    | zero => exact ⟨1, Filter.Eventually.of_forall hG0⟩
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      rcases hYc i with h | h
      · exact ⟨g*B, by filter_upwards [hg, h] with n h1 h2; rw [hGs, h1, h2]; simp⟩
      · exact ⟨g*A, by filter_upwards [hg, h] with n h1 h2; rw [hGs, h1, h2]; simp⟩
    | pred i ih =>
      obtain ⟨g, hg⟩ := ih
      have hs : ∀ n, G n (-(i:ℤ)) = G n (-(i:ℤ)-1) * (if Y n (-(i:ℤ)-1) then B else A) := fun n => by
        have := hGs n (-(i:ℤ)-1); rwa [sub_add_cancel] at this
      rcases hYc (-(i:ℤ)-1) with h | h
      · exact ⟨g*B⁻¹, by filter_upwards [hg, h] with n h1 h2; rw [← h1, hs, h2]; simp⟩
      · exact ⟨g*A⁻¹, by filter_upwards [hg, h] with n h1 h2; rw [← h1, hs, h2]; simp⟩
  have hlim : ∀ i, ∃ M M', Filter.Tendsto (fun n => N n i) U (nhds M) ∧ Filter.Tendsto (fun n => N' n i) U (nhds M') := by
    intro i
    obtain ⟨g, hg⟩ := hGc i
    obtain ⟨Q, hQ⟩ := act_exists hL g⁻¹ (hΓ.1 _)
    have e : ∀ᶠ n in (U : Filter ℕ), Q (N n 0) = N n i ∧ Q (N' n 0) = N' n i := by
      filter_upwards [hg] with n hn
      refine exp_coef fun t => ?_
      rw [← hNf, ← map_smul, ← map_smul, ← map_add, ← hNf, hn, hQ, hG0, inv_one, one_smul]
    refine ⟨Q N0, Q N0', ?_, ?_⟩
    · exact ((Q.continuous_of_finiteDimensional.tendsto _).comp hN0).congr' (e.mono fun n h => h.1)
    · exact ((Q.continuous_of_finiteDimensional.tendsto _).comp hN0').congr' (e.mono fun n h => h.2)
  have hκi : 0 < κ⁻¹ := by positivity
  have hκi1 : κ⁻¹^2 ≤ 1 := pow_le_one₀ hκi.le (inv_lt_one_of_one_lt₀ hκ).le
  have hκκ : κ*κ⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have fwd : ∀ i M, Filter.Tendsto (fun n => N n i) U (nhds M) →
      (∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), Y n (i+m) = false) → M.1 = 0 ∧ M.2.1 = 0 := by
    intro i M hM hY
    refine side_fwd hκ hr0 hM (fun n => hN n i) ?_
    have main : ∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), (N n (i+m)).1 = (κ^2)^m*(N n i).1 ∧ (N n (i+m)).2.2 ≤ (N n i).2.2 := by
      intro m
      induction m with
      | zero => exact Filter.Eventually.of_forall fun n => by simp
      | succ m ih =>
        filter_upwards [ih, hY m] with n h1 h2
        have h3 := (stepA n _ h2).1
        rw [show i+(m:ℤ)+1 = i+((m+1:ℕ):ℤ) by push_cast; ring] at h3
        have h4 := congrArg Prod.fst h3
        have h5 := congrArg (fun x => x.2.2) h3
        simp only [actM_apply] at h4 h5
        have h6 := (hN n (i+((m+1:ℕ):ℤ))).2.2.1
        constructor
        · rw [pow_succ]
          linear_combination (κ^2)*h1.1 - κ^2*h4 - (N n (i+((m+1:ℕ):ℤ))).1*(κ*κ⁻¹+1)*hκκ
        · refine le_trans ?_ h1.2
          have h7 : 1 ≤ κ^2 := by nlinarith
          have h8 := mul_le_mul_of_nonneg_right h7 h6
          rw [h5]; linarith
    intro m
    filter_upwards [main m] with n h1
    have := (hN n (i+m)).2.2.2.1
    rw [h1.1] at this
    exact this.trans h1.2
  have bwd : ∀ i M, Filter.Tendsto (fun n => N' n i) U (nhds M) →
      (∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), Y n (i-m-1) = false) → M.2.2 = 0 ∧ M.2.1 = 0 := by
    intro i M hM hY
    refine side_bwd (R := R) hκ hM (fun n => hN' n i) ?_
    have main : ∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), (N' n (i-m)).2.2 = (κ^2)^m*(N' n i).2.2 ∧ (N' n (i-m)).1 ≤ (N' n i).1 := by
      intro m
      induction m with
      | zero => exact Filter.Eventually.of_forall fun n => by simp
      | succ m ih =>
        filter_upwards [ih, hY m] with n h1 h2
        have h3 := (stepA n _ h2).2
        rw [sub_add_cancel, show i-(m:ℤ)-1 = i-((m+1:ℕ):ℤ) by push_cast; ring] at h3
        have h4 := congrArg Prod.fst h3
        have h5 := congrArg (fun x => x.2.2) h3
        simp only [actM_apply] at h4 h5
        have h6 := (hN' n (i-m)).1
        constructor
        · rw [h5, pow_succ]
          linear_combination (κ^2)*h1.1
        · refine le_trans ?_ h1.2
          rw [h4]; nlinarith
    intro m
    filter_upwards [main m] with n h1
    have := (hN' n (i-m)).2.2.2.1
    rw [h1.1] at this
    exact this.trans (mul_le_mul_of_nonneg_left h1.2 (sq_nonneg R))
  -- a limit point lies in W
  have finish : ∀ i M M', Filter.Tendsto (fun n => N n i) U (nhds M) → Filter.Tendsto (fun n => N' n i) U (nhds M') →
      (∀ p : Half, L (emb p) = M + M' → p ∈ W) → False := by
    intro i M M' hM hM' hp
    have ht : Filter.Tendsto (fun n => L (emb ((G n i)⁻¹ • f n 0))) U (nhds (M+M')) := by
      have : ∀ n, L (emb ((G n i)⁻¹ • f n 0)) = N n i + N' n i := fun n => by rw [hNf]; simp
      simp only [this]; exact hM.add hM'
    have hbc : Continuous (fun X : V3 => bil X X) := by unfold bil; fun_prop
    have h1 : bil (M+M') (M+M') = 1 := by
      refine tendsto_nhds_unique ((hbc.tendsto _).comp ht) ?_
      have : ∀ n, ((fun X : V3 => bil X X) ∘ fun n => L (emb ((G n i)⁻¹ • f n 0))) n = 1 := fun n => by
        simp only [Function.comp]
        rw [hbil, bil_emb, distance_eq, dist_self, Real.cosh_zero]
      exact (tendsto_const_nhds (x := (1:ℝ))).congr fun n => (this n).symm
    have h2 : 0 ≤ (M+M').1 := ge_of_tendsto' ((continuous_fst.tendsto _).comp ht) fun n => (hpos _).le
    have h3 : 0 < (M+M').1 := by
      refine lt_of_le_of_ne h2 fun h0 => ?_
      simp only [bil, ← h0] at h1
      nlinarith [sq_nonneg (M+M').2.1]
    obtain ⟨p, hpe⟩ := hL.surj h1 h3
    rw [← hpe] at ht
    refine limit_in hL hWo (fun n hin => hf0 n ?_) (hp p hpe) ht
    have := hWi (G n i) _ hin
    rwa [smul_inv_smul] at this
  by_cases hcase : ∃ j, ∀ᶠ n in (U : Filter ℕ), Y n j = true
  · obtain ⟨j, hj⟩ := hcase
    have hother : ∀ i, i ≠ j → ∀ᶠ n in (U : Filter ℕ), Y n i = false := by
      intro i hij
      filter_upwards [hj, hU (Filter.eventually_ge_atTop (i-j).natAbs)] with n h1 h2
      rcases lt_or_gt_of_ne hij with h | h
      · exact hYs n j h1 i (by push_cast; omega) h
      · by_contra h3
        have := hYs n i (by simpa using h3) j (by push_cast; omega) h
        rw [h1] at this; exact absurd this (by simp)
    obtain ⟨M, M', hM, hM'⟩ := hlim (j+1)
    obtain ⟨K, K', hK, hK'⟩ := hlim j
    obtain ⟨m1, m2⟩ := fwd (j+1) M hM (fun m => hother _ (by omega))
    obtain ⟨k1, k2⟩ := bwd j K' hK' (fun m => hother _ (by omega))
    have hKM : K' = actM a b c d M' := by
      refine tendsto_nhds_unique hK' ?_
      refine (((actM a b c d).continuous_of_finiteDimensional.tendsto _).comp hM').congr' ?_
      filter_upwards [hj] with n hn
      exact (stepB n j hn).2.symm
    have hM'e : M' = K'.1 • vv (-b) a := by
      have h1 : actM d (-b) (-c) a K' = M' := by
        rw [hKM, actM_comp, actM_congr (a' := 1) (b' := 0) (c' := 0) (d' := 1) (by linarith) (by ring) (by ring) (by linarith)]
        simp [actM_apply]
      rw [← h1, actM_apply, k1, k2]
      simp only [vv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    refine finish (j+1) M M' hM hM' fun p hp => ?_
    obtain ⟨t, ht⟩ := hσp p ⟨K'.1, M.2.2, by
      rw [hp, ← hM'e]; congr 1; exact Prod.ext m1 (Prod.ext m2 rfl)⟩
    rw [ht]; exact hσW t
  · push Not at hcase
    have hall : ∀ i, ∀ᶠ n in (U : Filter ℕ), Y n i = false := fun i =>
      (hcase i).mono fun n h => by simpa using h
    obtain ⟨m1, m2⟩ := fwd 0 N0 hN0 (fun m => hall _)
    obtain ⟨k1, k2⟩ := bwd 0 N0' hN0' (fun m => hall _)
    refine finish 0 N0 N0' hN0 hN0' fun p hp => ?_
    obtain ⟨t, ht⟩ := hαp p ⟨N0'.1, N0.2.2, by
      rw [hp]; exact Prod.ext (by simp [m1]) (Prod.ext (by simp [m2, k2]) (by simp [k1]))⟩
    rw [ht]; exact hαW t

/-- S4: axes of positive words in `A^k B, A` accumulate only on a null set `Z`. -/
lemma good_near {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) :
    ∃ Z : Set Half, IsClosed Z ∧ (∀ g : Γ, ∀ p, p ∈ Z → g • p ∈ Z) ∧
      MeasureTheory.volume (Subtype.val '' Z : Set Plane) = 0 ∧
      (∀ c T, Closed Γ c T → (∀ t, c t ∈ Z) →
        ∀ t, ∃ a S, AxisOf A a S ∧ ∃ s, Orbit (Γ := Γ) (c t) (a s)) ∧
      ∀ W : Set Half, IsOpen W → (∀ g : Γ, ∀ p, p ∈ W → g • p ∈ W) → Z ⊆ W →
        ∃ k : ℕ, 1 ≤ k ∧ ∀ w ∈ Submonoid.closure {A^k*B, A}, ∀ c T, AxisOf w c T → ∀ t, c t ∈ W := by
  haveI := countable_group hΓ
  obtain ⟨a, T, σ, ha, hσ, has, hW⟩ := sigma_near hΓ h
  let Y : Set Half := {p | ∃ g : Γ, ∃ t, g • p = a t}
  let X : Set Half := {p | ∃ g : Γ, ∃ t, g • p = σ t}
  have hac : Continuous a := geod_continuous ha.2.1
  have hσc : Continuous σ := geod_continuous hσ
  have hYeq : Y = {p : Half | ∃ g : Γ, g • p ∈ a '' Set.Icc 0 T} := by
    ext p
    constructor
    · rintro ⟨g, t, ht⟩
      obtain ⟨u, hu, k, hk⟩ := axis_reduce ha t
      exact ⟨k * g, u, ⟨hu.1, hu.2.le⟩, by rw [mul_smul, ht, hk]⟩
    · rintro ⟨g, t, -, ht⟩; exact ⟨g, t, ht.symm⟩
  have hYc : IsClosed Y := by rw [hYeq]; exact orbit_closed hΓ (isCompact_Icc.image hac)
  have hYi : ∀ g : Γ, ∀ p, p ∈ Y → g • p ∈ Y := by
    rintro g p ⟨k, t, ht⟩; exact ⟨k * g⁻¹, t, by rw [mul_smul, inv_smul_smul, ht]⟩
  have hXi : ∀ g : Γ, ∀ p, p ∈ X → g • p ∈ X := by
    rintro g p ⟨k, t, ht⟩; exact ⟨k * g⁻¹, t, by rw [mul_smul, inv_smul_smul, ht]⟩
  -- points off Y have a neighbourhood radius
  have hrad : ∀ p, p ∉ Y → ∃ δ > 0, ∀ q ∈ Y, δ ≤ distance p q := by
    intro p hp
    have ho : IsOpen (toH.symm ⁻¹' Yᶜ) := hYc.isOpen_compl.preimage toH.symm.continuous
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho (toH p) (by simpa using hp)
    refine ⟨δ, hδ, fun q hq => ?_⟩
    by_contra hlt
    push Not at hlt
    rw [distance_eq, dist_comm] at hlt
    have := hb (show toH q ∈ Metric.ball (toH p) δ from hlt)
    simp at this
    exact this hq
  have hZc : IsClosed (Y ∪ X) := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    by_contra hpn
    have hpY : p ∉ Y := fun h => hpn (Or.inl h)
    have hpX : p ∉ X := fun h => hpn (Or.inr h)
    obtain ⟨δ, hδ, hδY⟩ := hrad p hpY
    obtain ⟨R, hR⟩ := has (δ/2) (by positivity)
    have hE : IsClosed {q : Half | ∃ g : Γ, g • q ∈ σ '' Set.Icc (-R) R} :=
      orbit_closed hΓ (isCompact_Icc.image hσc)
    have hpE : p ∉ {q : Half | ∃ g : Γ, g • q ∈ σ '' Set.Icc (-R) R} := by
      rintro ⟨g, t, -, ht⟩; exact hpX ⟨g, t, ht.symm⟩
    have n1 : {q : Half | distance p q < δ/2} ∈ nhds p := by
      have : IsOpen {q : Half | distance p q < δ/2} := by
        simp only [distance_eq]
        exact isOpen_lt (continuous_const.dist toH.continuous) continuous_const
      exact this.mem_nhds (by simp only [Set.mem_setOf_eq, distance_eq, dist_self]; positivity)
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := mem_closure_iff_nhds.1 hp _ (Filter.inter_mem n1 (hE.isOpen_compl.mem_nhds hpE))
    have hq1' : distance p q < δ/2 := hq1
    rcases hq3 with hq3 | ⟨g, t, ht⟩
    · linarith [hδY q hq3]
    · by_cases htR : R ≤ |t|
      · obtain ⟨k, s, hks⟩ := hR t htR
        rw [← ht, ← distance_smul g⁻¹ (hΓ.1 _), inv_smul_smul] at hks
        have h5 := hδY (g⁻¹ • k • a s) (hYi _ _ (hYi _ _ ⟨1, s, one_smul _ _⟩))
        have h6 := dist_triangle (toH p) (toH q) (toH (g⁻¹ • k • a s))
        rw [← distance_eq, ← distance_eq, ← distance_eq] at h6
        linarith
      · push Not at htR
        exact hq2 ⟨g, t, ⟨(abs_lt.1 htR).1.le, (abs_lt.1 htR).2.le⟩, ht.symm⟩
  refine ⟨Y ∪ X, hZc, ?_, ?_, ?_, ?_⟩
  · rintro g p (hp | hp)
    · exact Or.inl (hYi g p hp)
    · exact Or.inr (hXi g p hp)
  · have hsub : (Subtype.val '' (Y ∪ X) : Set Plane) ⊆
        (⋃ g : Γ, Set.range (fun t => (g • a t).val)) ∪ (⋃ g : Γ, Set.range (fun t => (g • σ t).val)) := by
      rintro _ ⟨p, (⟨g, t, ht⟩ | ⟨g, t, ht⟩), rfl⟩
      · exact Or.inl (Set.mem_iUnion.2 ⟨g⁻¹, t, by simp only [← ht, inv_smul_smul]⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨g⁻¹, t, by simp only [← ht, inv_smul_smul]⟩)
    refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null ?_ ?_)
    · exact MeasureTheory.measure_iUnion_null fun g =>
        geod_null (c := fun t => g • a t) (fun s t => by rw [distance_smul g (hΓ.1 g), ha.2.1])
    · exact MeasureTheory.measure_iUnion_null fun g =>
        geod_null (c := fun t => g • σ t) (fun s t => by rw [distance_smul g (hΓ.1 g), hσ])
  · intro c T' hc hcZ
    suffices hY : ∀ t, c t ∈ Y by
      intro t
      obtain ⟨g, s, hs⟩ := hY t
      exact ⟨a, T, ha, s, g, hs⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ht0⟩ := hcon
    have hcc : Continuous c := geod_continuous hc.2.1
    have hopen : IsOpen {t | c t ∉ Y} := hYc.isOpen_compl.preimage hcc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen t0 ht0
    have hx : ∀ t : Metric.ball t0 r, ∃ g : Γ, ∃ s, g • c t = σ s := fun t =>
      (hcZ t).resolve_left (hball t.2)
    choose g s hgs using hx
    have hnc : ¬ (Metric.ball t0 r).Countable := by
      rw [Real.ball_eq_Ioo]
      intro hcount
      have := (Cardinal.mk_Ioo_real (show t0 - r < t0 + r by linarith))
      exact (Cardinal.aleph0_lt_continuum.not_ge) (this ▸ (Cardinal.mk_le_aleph0_iff.2 hcount.to_subtype))
    have hninj : ¬ Function.Injective g := fun hinj => hnc (Set.countable_coe_iff.1 hinj.countable)
    obtain ⟨x, y, hxy, hne⟩ : ∃ x y, g x = g y ∧ x ≠ y := by
      simp only [Function.Injective] at hninj; push Not at hninj; exact hninj
    obtain ⟨δ, s0, hδ, hall⟩ := two_points (c := fun t => g x • c t) (d := σ)
      (fun s t => by rw [distance_smul _ (hΓ.1 _), hc.2.1]) hσ (s := x) (t := y)
      (fun h => hne (Subtype.ext h)) (hgs x) (by simp only [hxy]; exact hgs y)
    obtain ⟨ρ, hρ, hρY⟩ := hrad (c t0) ht0
    obtain ⟨R, hR⟩ := has ρ hρ
    obtain ⟨w, hw⟩ := hc.2.2
    have hax : AxisOf w c T' := ⟨hc.1, hc.2.1, hw⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ((|R| + |t0| + |s0|)/T')
    have hn' : |R| + |t0| + |s0| ≤ n * T' := (div_le_iff₀ hc.1).1 hn
    have hlarge : R ≤ |δ * (t0 + (n:ℤ)*T') + s0| := by
      have b1 := le_abs_self R
      have b2 := neg_abs_le t0
      have b3 := neg_abs_le s0
      have b4 := le_abs_self s0
      push_cast
      rcases hδ with rfl | rfl
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    obtain ⟨k, u, hku⟩ := hR _ hlarge
    rw [← hall, ← axis_zpow hax, ← distance_smul (g x)⁻¹ (hΓ.1 _), inv_smul_smul,
      ← distance_smul (w^(n:ℤ))⁻¹ (hΓ.1 _), inv_smul_smul] at hku
    have := hρY _ (hYi (w^(n:ℤ))⁻¹ _ (hYi (g x)⁻¹ _ (hYi k _ ⟨1, u, one_smul _ _⟩)))
    linarith
  · intro W h1 h2 h3
    exact hW W h1 h2 (fun t => h3 (Or.inl ⟨1, t, one_smul _ _⟩)) (fun t => h3 (Or.inr ⟨1, t, one_smul _ _⟩))

lemma geo_of_vec {L Li : V3 →ₗ[ℝ] V3} (hL : LData L Li) {v1 v2 u1 u2 : ℝ} (hd : (v1*u2-v2*u1)^2 = 1)
    (hv2 : v2 ≠ 0) : ∃ e : ℝ → Half, Geo e ∧
      ∀ t, L (emb (e t)) = Real.exp t • vv v1 v2 + Real.exp (-t) • vv u1 u2 := by
  let X : ℝ → V3 := fun t => Real.exp t • vv v1 v2 + Real.exp (-t) • vv u1 u2
  have hXX : ∀ s t, bil (X s) (X t) = Real.cosh (s-t) := by
    intro s t
    rw [Real.cosh_eq, neg_sub, sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add]
    simp only [X, bil, vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (1/2)*(Real.exp (-s)*Real.exp t + Real.exp s*Real.exp (-t))*hd
  have hex : ∀ t, ∃ p : Half, L (emb p) = X t := fun t =>
    hL.surj (by rw [hXX, sub_self, Real.cosh_zero]) (by
      simp only [X, vv, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity)
  choose e he using hex
  refine ⟨e, fun s t => ?_, he⟩
  have h1 : Real.cosh (distance (e s) (e t)) = Real.cosh (s-t) := by
    rw [← bil_emb, ← hL.bilL, he, he, hXX]
  have h2 : |distance (e s) (e t)| = |s-t| :=
    le_antisymm (Real.cosh_le_cosh.1 h1.le) (Real.cosh_le_cosh.1 h1.ge)
  rwa [distance_eq, abs_of_nonneg dist_nonneg, ← distance_eq] at h2

/-- first part of `good_step`: `A*B` is hyperbolic and its axis crosses the axis of `A`. -/
lemma product_axis {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) {α : ℝ → Half} {T : ℝ} (hα : AxisOf A α T) :
    ∃ (e : ℝ → Half) (S : ℝ), AxisOf (A*B) e S ∧ ∃ t t', e t = α t' := by
  obtain ⟨L, κ, a, b, c, d, hS⟩ := setup_exists hΓ h
  have hS' := hS
  obtain ⟨hκ, ha, hb, hc, hd, hdet, hbil, hvv, hsurj, hA, hB, hpos⟩ := hS'
  obtain ⟨Li, hL⟩ := LData.exists hbil hsurj hpos
  obtain ⟨hαp, -⟩ := sigma_data hΓ hS hL hα
  have hκ0 : 0 < κ := by linarith
  have hκκ : κ*κ⁻¹ = 1 := mul_inv_cancel₀ hκ0.ne'
  obtain ⟨p, hp⟩ : ∃ p, p = κ*a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = κ*b := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = κ⁻¹*c := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = κ⁻¹*d := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have hW : p*t-q*s = 1 := by rw [hp, hq, hs, ht]; linear_combination (a*d-b*c)*hκκ + hdet
  have hact : ∀ P : Half, L (emb ((A*B) • P)) = actM p q s t (L (emb P)) := by
    intro P
    rw [mul_smul, hA, hB, actM_comp]
    exact actM_congr (by rw [hp]; ring) (by rw [hq]; ring) (by rw [hs]; ring) (by rw [ht]; ring) _
  have hqs := mul_pos hq0 hs0
  have hdisc : 0 < (p+t)^2-4 := by nlinarith [sq_nonneg (p-t)]
  have hsq := Real.sq_sqrt hdisc.le
  have hsq0 := Real.sqrt_pos.2 hdisc
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (p+t+Real.sqrt ((p+t)^2-4))/2 := ⟨_, rfl⟩
  have hchar : ω*(p+t-ω) = 1 := by rw [hω]; linear_combination (-1/4)*hsq
  have hgap : 0 < ω-(p+t-ω) := by rw [hω]; linarith
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hω1 : 1 < ω^2 := by nlinarith
  have hprod : (ω-p)*(ω-t) = q*s := by linear_combination hW - hchar
  have hωp : 0 < ω-p := by
    by_contra hn
    push Not at hn
    have : 0 < ω-t := by linarith
    nlinarith
  have hωt : 0 < ω-t := by
    by_contra hn
    push Not at hn
    nlinarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = q*(ω-(p+t-ω)) := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  have hΔi : Δ*Δ⁻¹ = 1 := mul_inv_cancel₀ hΔ0.ne'
  obtain ⟨e, hgeo, he⟩ := geo_of_vec hL (v1 := q) (v2 := ω-p) (u1 := q*Δ⁻¹) (u2 := (t-ω)*Δ⁻¹) (by
    have : q*((t-ω)*Δ⁻¹)-(ω-p)*(q*Δ⁻¹) = -1 := by
      rw [← hΔi]; nth_rw 3 [hΔ]; ring
    rw [this]; norm_num) hωp.ne'
  have hωi : ω⁻¹ = p+t-ω := inv_eq_of_mul_eq_one_right hchar
  have hS0 : Real.exp (Real.log (ω^2)) = ω^2 := Real.exp_log (by positivity)
  have hS1 : Real.exp (-Real.log (ω^2)) = (p+t-ω)^2 := by rw [Real.exp_neg, hS0, ← inv_pow, hωi]
  refine ⟨e, Real.log (ω^2), ⟨Real.log_pos hω1, hgeo, fun x => ?_⟩, ?_⟩
  · apply emb_inj
    rw [← hL.left (emb ((A*B) • e x)), ← hL.left (emb (e (x+Real.log (ω^2)))), hact, he, he, map_add, map_smul, map_smul,
      actM_vv, actM_vv, neg_add, Real.exp_add, Real.exp_add, hS0, hS1]
    have e1 : p*q+q*(ω-p) = ω*q := by ring
    have e2 : s*q+t*(ω-p) = ω*(ω-p) := by linear_combination hchar - hW
    have e3 : p*(q*Δ⁻¹)+q*((t-ω)*Δ⁻¹) = (p+t-ω)*(q*Δ⁻¹) := by ring
    have e4 : s*(q*Δ⁻¹)+t*((t-ω)*Δ⁻¹) = (p+t-ω)*((t-ω)*Δ⁻¹) := by
      linear_combination (Δ⁻¹)*(hchar - hW)
    rw [e1, e2, e3, e4]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · have hr : 0 < (ω-t)*(Δ⁻¹)^2/(ω-p) := by positivity
    obtain ⟨x, hx⟩ : ∃ x, Real.exp x * Real.exp x = (ω-t)*(Δ⁻¹)^2/(ω-p) :=
      ⟨Real.log ((ω-t)*(Δ⁻¹)^2/(ω-p))/2, by rw [← Real.exp_add, add_halves, Real.exp_log hr]⟩
    rw [eq_div_iff hωp.ne'] at hx
    have hee : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hbz : (L (emb (e x))).2.1 = 0 := by
      rw [he]
      simp only [vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (Real.exp (-x)*q)*hx - (Real.exp x*q*(ω-p))*hee
    obtain ⟨t', ht'⟩ := hαp (e x) ⟨(L (emb (e x))).1, (L (emb (e x))).2.2, Prod.ext rfl (Prod.ext hbz rfl)⟩
    exact ⟨x, t', ht'⟩


/-- explicit side function of a line -/
lemma side_vec {l : ℝ → Half} {v1 v2 u1 u2 : ℝ} (hd : v1*u2-v2*u1=1)
    (hl : ∀ t, emb (l t) = Real.exp t • vv v1 v2 + Real.exp (-t) • vv u1 u2) :
    ∀ x : Half, bil (2*(v2*u2), v1*u2+v2*u1, 2*(v1*u1)) (emb x) = 0 ↔ ∃ t, x = l t := by
  have hb : ∀ X : V3, bil (2*(v2*u2), v1*u2+v2*u1, 2*(v1*u1)) X =
      v2*u2*X.2.2 - (v1*u2+v2*u1)*X.2.1 + v1*u1*X.1 := by
    intro X; unfold bil; ring
  refine fun x => ⟨fun h0 => ?_, ?_⟩
  · rw [hb] at h0
    have h1 : bil (emb x) (emb x) = 1 := by rw [bil_emb, distance_eq, dist_self, Real.cosh_zero]
    have hp := emb_pos x
    obtain ⟨X, hX⟩ : ∃ X, X = emb x := ⟨_, rfl⟩
    rw [← hX] at h0 h1 hp
    unfold bil at h1
    obtain ⟨y, hy⟩ : ∃ y, y = X.1*u1^2+X.2.2*u2^2-2*X.2.1*u1*u2 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = X.1*v1^2+X.2.2*v2^2-2*X.2.1*v1*v2 := ⟨_, rfl⟩
    have e1 : X.1 = y*v2^2+z*u2^2 := by
      rw [hy, hz]; linear_combination (-X.1*(v1*u2-v2*u1+1))*hd - 2*v2*u2*h0
    have e2 : X.2.1 = y*(v1*v2)+z*(u1*u2) := by
      rw [hy, hz]; linear_combination (-X.2.1*(v1*u2-v2*u1+1))*hd - (v1*u2+v2*u1)*h0
    have e3 : X.2.2 = y*v1^2+z*u1^2 := by
      rw [hy, hz]; linear_combination (-X.2.2*(v1*u2-v2*u1+1))*hd - 2*v1*u1*h0
    have hy0 : 0 ≤ y := by
      have : 0 ≤ X.1*y := by
        have : X.1*y = (X.1*u1-X.2.1*u2)^2+u2^2 := by rw [hy]; linear_combination u2^2*h1
        rw [this]; positivity
      exact nonneg_of_mul_nonneg_right this hp
    have hyz : y*z = 1 := by
      have : X.1*X.2.2 - X.2.1^2 = y*z*(v1*u2-v2*u1)^2 := by rw [e1, e2, e3]; ring
      rw [hd] at this; linarith
    have hy1 : 0 < y := lt_of_le_of_ne hy0 (fun h => by rw [← h] at hyz; simp at hyz)
    refine ⟨Real.log y, emb_inj ?_⟩
    have hz' : z = y⁻¹ := eq_inv_of_mul_eq_one_right hyz
    rw [hl, Real.exp_log hy1, Real.exp_neg, Real.exp_log hy1, ← hz', ← hX]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · exact e1
    · exact e2
    · exact e3
  · rintro ⟨t, rfl⟩
    rw [hb, hl]
    simp only [vv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- side function of a line -/
lemma side_fn {l : ℝ → Half} (h : Geo l) :
    ∃ n : V3, ∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = l t := by
  obtain ⟨v1, v2, u1, u2, hd, hl⟩ := geod_vec h
  exact ⟨_, side_vec hd hl⟩

lemma seg_fn {e : ℝ → Half} (h : Geo e) (n : V3) :
    ∃ u v : ℝ, ∀ s, bil n (emb (e s)) = Real.exp s * u + Real.exp (-s) * v := by
  obtain ⟨N, N', -, -, -, hN⟩ := geod_exp h
  exact ⟨bil n N, bil n N', fun s => by rw [hN, bil_add_right, bil_smul_right, bil_smul_right]⟩

lemma seg_sign {e : ℝ → Half} (h : Geo e) (n : V3) {t0 t1 t : ℝ} (ht : t ∈ Set.uIcc t0 t1)
    (h0 : bil n (emb (e t)) = 0) : bil n (emb (e t0)) * bil n (emb (e t1)) ≤ 0 := by
  obtain ⟨u, v, F⟩ := seg_fn h n
  have hx : ∀ s, bil n (emb (e s)) = Real.exp (-t) * v * (Real.exp (t-s) - Real.exp (s-t)) := by
    intro s
    have h1 := F t
    rw [h0] at h1
    have e1 : Real.exp s = Real.exp (s-t) * Real.exp t := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-s) = Real.exp (t-s) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
    rw [F, e1, e2]
    linear_combination (-Real.exp (s-t)) * h1
  rw [hx t0, hx t1]
  have key : (Real.exp (t-t0) - Real.exp (t0-t)) * (Real.exp (t-t1) - Real.exp (t1-t)) ≤ 0 := by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
        (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith)))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith)))
        (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  have : ∀ a x y : ℝ, x*y ≤ 0 → (a*x)*(a*y) ≤ 0 := fun a x y h => by nlinarith [mul_nonneg (sq_nonneg a) (neg_nonneg.2 h)]
  exact this _ _ _ key

lemma seg_ivt {e : ℝ → Half} (h : Geo e) (n : V3) {t0 t1 : ℝ}
    (h0 : bil n (emb (e t0)) * bil n (emb (e t1)) ≤ 0) : ∃ t ∈ Set.uIcc t0 t1, bil n (emb (e t)) = 0 := by
  obtain ⟨u, v, F⟩ := seg_fn h n
  have hc : Continuous (fun s => bil n (emb (e s))) := by
    simp only [F]; fun_prop
  have := intermediate_value_uIcc (a := t0) (b := t1) hc.continuousOn
  have h2 : (0:ℝ) ∈ Set.uIcc (bil n (emb (e t0))) (bil n (emb (e t1))) := by
    rw [Set.mem_uIcc]
    by_contra hcon
    push Not at hcon
    rcases le_or_gt (bil n (emb (e t0))) 0 with h3 | h3
    · have := hcon.1 h3
      rcases eq_or_lt_of_le h3 with h4 | h4
      · have := hcon.2 this.le; linarith
      · nlinarith
    · rcases le_or_gt (bil n (emb (e t1))) 0 with h4 | h4
      · have := hcon.2 h4; linarith
      · nlinarith
  obtain ⟨t, ht, h3⟩ := this h2
  exact ⟨t, ht, h3⟩

lemma pasch {l e a b : ℝ → Half} (hl : Geo l) (he : Geo e) (ha : Geo a) (hb : Geo b)
    {t0 t1 r0 r1 s0 s1 t u : ℝ} (h1 : e t0 = a r0) (h2 : a r1 = b s0) (h3 : b s1 = e t1)
    (ht : t ∈ Set.uIcc t0 t1) (h : e t = l u) :
    (∃ r ∈ Set.uIcc r0 r1, ∃ u, a r = l u) ∨ (∃ s ∈ Set.uIcc s0 s1, ∃ u, b s = l u) := by
  obtain ⟨n, hn⟩ := side_fn hl
  have h4 := seg_sign he n ht ((hn _).2 ⟨u, h⟩)
  rw [h1, ← h3] at h4
  by_cases h5 : bil n (emb (a r0)) * bil n (emb (a r1)) ≤ 0
  · obtain ⟨r, hr, h6⟩ := seg_ivt ha n h5
    exact Or.inl ⟨r, hr, (hn _).1 h6⟩
  · right
    have h7 : bil n (emb (b s0)) * bil n (emb (b s1)) ≤ 0 := by
      rw [← h2]
      by_contra h8
      push Not at h5 h8
      have := mul_pos h5 h8
      nlinarith [mul_nonneg (sq_nonneg (bil n (emb (a r1)))) (neg_nonneg.2 h4)]
    obtain ⟨r, hr, h6⟩ := seg_ivt hb n h7
    exact ⟨r, hr, (hn _).1 h6⟩

/-- the fixed line of a matrix -/
lemma axis_form {Γ : Type*} [Group Γ] [MulAction Γ Half] {w : Γ} {e : ℝ → Half} {T a b c d : ℝ}
    {L : V3 →ₗ[ℝ] V3} (he : AxisOf w e T) (hd : a*d-b*c=1)
    (hw : ∀ P : Half, L (emb (w • P)) = actM a b c d (L (emb P))) (t : ℝ) :
    c*(L (emb (e t))).2.2 + (d-a)*(L (emb (e t))).2.1 - b*(L (emb (e t))).1 = 0 := by
  obtain ⟨N, N', -, -, -, hN⟩ := geod_exp he.2.1
  have hper : ∀ t, c*(L (emb (e (t+T)))).2.2 + (d-a)*(L (emb (e (t+T)))).2.1 - b*(L (emb (e (t+T)))).1 =
      c*(L (emb (e t))).2.2 + (d-a)*(L (emb (e t))).2.1 - b*(L (emb (e t))).1 := by
    intro t
    rw [← he.2.2, hw, actM_apply]
    simp only []
    linear_combination (c*(L (emb (e t))).2.2 + (d-a)*(L (emb (e t))).2.1 - b*(L (emb (e t))).1)*hd
  obtain ⟨u, hu⟩ : ∃ u, u = c*(L N).2.2 + (d-a)*(L N).2.1 - b*(L N).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = c*(L N').2.2 + (d-a)*(L N').2.1 - b*(L N').1 := ⟨_, rfl⟩
  have F : ∀ t, c*(L (emb (e t))).2.2 + (d-a)*(L (emb (e t))).2.1 - b*(L (emb (e t))).1 =
      Real.exp t * u + Real.exp (-t) * v := by
    intro t
    rw [hN, map_add, map_smul, map_smul, hu, hv]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have E1 : 1 < Real.exp T := Real.one_lt_exp_iff.2 he.1
  have E2 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  have p0 := hper 0
  have p1 := hper T
  simp only [F, neg_add, Real.exp_add, neg_zero, Real.exp_zero, one_mul] at p0 p1
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp T := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E, E = Real.exp (-T) := ⟨_, rfl⟩
  rw [← hE, ← hE'] at p0 p1 E2
  rw [← hE] at E1
  have hE0 : E' < 1 := by nlinarith
  have q0 : (E-1)*u = (1-E')*v := by linear_combination p0
  have q1 : E*((E-1)*u) = E'*((1-E')*v) := by linear_combination p1
  rw [q0] at q1
  have q2 : (E-E')*((1-E')*v) = 0 := by linear_combination q1
  have v0 : v = 0 := by
    rcases mul_eq_zero.1 q2 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact h
  have u0 : u = 0 := by
    rw [v0, mul_zero] at q0
    rcases mul_eq_zero.1 q0 with h | h
    · linarith
    · exact h
  rw [F, u0, v0]; ring

lemma mid_axis {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) {α β e : ℝ → Half} {T S S' : ℝ} (hα : AxisOf A α T) (hβ : AxisOf B β S) (h0 : α 0 = β 0)
    (he : AxisOf (A*B) e S') {t0 τ : ℝ} (ht : e t0 = α τ) :
    e t0 = α (T/2) := by
  obtain ⟨L, κ, a, b, c, d, hS⟩ := setup_exists hΓ h
  obtain ⟨hκ, ha, hb, hc, hd, hdet, hbil, hvv, hsurj, hA, hB, hpos⟩ := hS
  have hκ0 : 0 < κ := by linarith
  have hκκ : κ*κ⁻¹ = 1 := mul_inv_cancel₀ hκ0.ne'
  obtain ⟨ν, hν⟩ : ∃ ν, ν = κ⁻¹ := ⟨_, rfl⟩
  rw [← hν] at hκκ hA
  have hν1 : ν < 1 := by nlinarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hA0 : ∀ t, (L (emb (α t))).2.1 = 0 := by
    intro t
    have := axis_form hα (by linear_combination hκκ) hA t
    simp only [zero_mul, zero_add, sub_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hAB : ∀ P : Half, L (emb ((A*B) • P)) = actM (κ*a) (κ*b) (ν*c) (ν*d) (L (emb P)) := by
    intro P
    rw [mul_smul, hA, hB, actM_comp]
    exact actM_congr (by ring) (by ring) (by ring) (by ring) _
  have f1 := axis_form hβ hdet hB 0
  rw [← h0, hA0] at f1
  have f2 := axis_form he (by linear_combination (a*d-b*c)*hκκ + hdet) hAB t0
  rw [ht, hA0] at f2
  have one : ∀ x : Half, bil (L (emb x)) (L (emb x)) = 1 := by
    intro x; rw [hbil, bil_emb, distance_eq, dist_self, Real.cosh_zero]
  have g1 := one (α 0)
  have g2 := one (α τ)
  have k1 := bil_emb (α 0) (α τ)
  have k2 := bil_emb (α τ) (α T)
  have k3 : α T = A • α 0 := by rw [hα.2.2, zero_add]
  rw [hα.2.1, ← hbil] at k1 k2
  rw [k3, hA, actM_apply] at k2
  unfold bil at g1 g2 k1 k2
  have p1 := hpos (α 0)
  have p2 := hpos (α τ)
  simp only [hA0] at g1 g2 k1 k2 f1 f2
  obtain ⟨x, hx⟩ : ∃ x, x = (L (emb (α 0))).1 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x, x = (L (emb (α 0))).2.2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = (L (emb (α τ))).1 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ x, x = (L (emb (α τ))).2.2 := ⟨_, rfl⟩
  rw [← hx, ← hx'] at g1 k1 k2 f1
  rw [← hy, ← hy'] at g2 k1 k2 f2
  rw [← hx] at p1
  rw [← hy] at p2
  have x1 : x*x' = 1 := by linarith
  have y1 : y*y' = 1 := by linarith
  have hyx : (κ*y)^2 = x^2 := by
    have f1' : c = b*x^2 := by linear_combination x*f1 - c*x1
    have f2' : ν*c = κ*b*y^2 := by linear_combination y*f2 - ν*c*y1
    apply mul_left_cancel₀ hb.ne'
    linear_combination -κ*f2' + c*hκκ + f1'
  have hyx' : κ*y = x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyx with h | h
    · exact h
    · have := mul_pos hκ0 p2; linarith
  have hyx2 : y' = κ*x' := by
    apply mul_left_cancel₀ p2.ne'
    linear_combination y1 - x1 - x'*hyx'
  have hy3 : y = ν*x := by linear_combination ν*hyx' - y*hκκ
  have hcosh : Real.cosh |0-τ| = Real.cosh |τ-T| := by
    rw [← k1, ← k2, hy3, hyx2]; linear_combination (-(x*x')*(κ+ν)/2)*hκκ
  rw [Real.cosh_abs, Real.cosh_abs] at hcosh
  have := abs_eq_abs.1 (le_antisymm (Real.cosh_le_cosh.1 hcosh.le) (Real.cosh_le_cosh.1 hcosh.ge))
  have hT := hα.1
  rw [ht]
  congr 1
  rcases this with h | h <;> linarith

lemma period_red {T : ℝ} (hT : 0 < T) (t0 t : ℝ) : ∃ n : ℤ, ∃ u ∈ Set.Ico t0 (t0+T), t = u + n*T := by
  refine ⟨toIcoDiv hT t0 t, toIcoMod hT t0 t, toIcoMod_mem_Ico hT t0 t, ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul hT t0 t
  rw [zsmul_eq_mul] at this
  exact this.symm

lemma free_eq {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {g h : Γ} {p : Half}
    (e : g • p = h • p) : g = h := by
  have : (h⁻¹*g) • p = p := by rw [mul_smul, e, inv_smul_smul]
  exact (inv_mul_eq_one.1 (hΓ.2.1 _ _ this)).symm

lemma line_simple {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A : Γ}
    {α : ℝ → Half} {T : ℝ} (hα : AxisOf A α T) (hs : SimpleClosed Γ α T) {h : Γ} {u r : ℝ}
    (e : h • α u = α r) : ∃ n : ℤ, h = A^n ∧ r = u + n*T := by
  obtain ⟨n, u0, hu, hu'⟩ := period_red hα.1 0 u
  obtain ⟨m, r0, hr, hr'⟩ := period_red hα.1 0 r
  rw [zero_add] at hu hr
  have h1 : α u = A^n • α u0 := by rw [axis_zpow hα, hu']
  have h2 : α r = A^m • α r0 := by rw [axis_zpow hα, hr']
  have h3 : u0 = r0 := hs.2 u0 hu r0 hr ⟨(A^m)⁻¹*h*A^n, by
    rw [mul_smul, mul_smul, ← h1, e, h2, inv_smul_smul]⟩
  have h4 : r = u + ((m-n:ℤ):ℝ)*T := by push_cast; rw [hu', hr', h3]; ring
  refine ⟨m-n, ?_, h4⟩
  apply free_eq hΓ (p := α u)
  rw [e, axis_zpow hα, ← h4]

lemma half_ne {S : ℝ} (hS : 0 < S) (m : ℤ) : S/2 ≠ m*S := by
  intro h
  have h1 : ((2*m-1:ℤ):ℝ)*S = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have : (2*m-1:ℤ) = 0 := by exact_mod_cast h2
    omega
  · linarith

lemma int_mul_small {S : ℝ} (hS : 0 < S) {m : ℤ} (h1 : -S < m*S) (h2 : m*S < S) : m = 0 := by
  have a : (-1:ℝ) < m := by by_contra h; push Not at h; nlinarith
  have b : (m:ℝ) < 1 := by by_contra h; push Not at h; nlinarith
  have a' : (-1:ℤ) < m := by exact_mod_cast a
  have b' : m < (1:ℤ) := by exact_mod_cast b
  omega

def Cfg {Γ : Type*} [Group Γ] [MulAction Γ Half] (A B : Γ) (α β e : ℝ → Half) (T S S' t0 tm : ℝ) : Prop :=
  AxisOf A α T ∧ AxisOf B β S ∧ AxisOf (A*B) e S' ∧ SimpleClosed Γ α T ∧ SimpleClosed Γ β S ∧ α 0 = β 0 ∧
  (∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 S, Orbit (Γ := Γ) (α s) (β t) → s = 0 ∧ t = 0) ∧
  e t0 = α (T/2) ∧ e tm = A • β (S/2)

lemma cross_orbit {Γ : Type*} [Group Γ] [MulAction Γ Half] {A B : Γ} {α β : ℝ → Half} {T S : ℝ}
    (hα : AxisOf A α T) (hβ : AxisOf B β S)
    (hx : ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 S, Orbit (Γ := Γ) (α s) (β t) → s = 0 ∧ t = 0)
    {h : Γ} {u s : ℝ} (e : h • α u = β s) : ∃ n m : ℤ, u = n*T ∧ s = m*S := by
  obtain ⟨n, u0, hu, hu'⟩ := period_red hα.1 0 u
  obtain ⟨m, s0, hr, hr'⟩ := period_red hβ.1 0 s
  rw [zero_add] at hu hr
  have h1 : α u = A^n • α u0 := by rw [axis_zpow hα, hu']
  have h2 : β s = B^m • β s0 := by rw [axis_zpow hβ, hr']
  obtain ⟨a, b⟩ := hx u0 hu s0 hr ⟨(B^m)⁻¹*h*A^n, by
    rw [mul_smul, mul_smul, ← h1, e, h2, inv_smul_smul]⟩
  exact ⟨n, m, by rw [hu', a, zero_add], by rw [hr', b, zero_add]⟩

lemma geo_smul {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (g : Γ) {c : ℝ → Half}
    (h : Geo c) : Geo (fun t => g • c t) := fun s t => by
  (try simp only []); rw [distance_smul g (hΓ.1 g)]; exact h s t

/-- the broken line q, Ap, m, ABp, ABq is crossed by any line crossing one period of `e` -/
lemma cfg_pasch {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {α β e : ℝ → Half} {T S S' t0 tm : ℝ} (C : Cfg A B α β e T S S' t0 tm) {l : ℝ → Half} (hl : Geo l)
    {t u : ℝ} (ht : t ∈ Set.Icc t0 (t0+S')) (h : e t = l u) :
    (∃ r ∈ Set.Icc (T/2) T, ∃ u, α r = l u) ∨ (∃ s ∈ Set.Icc 0 S, ∃ u, A • β s = l u) ∨
    (∃ r ∈ Set.Icc 0 (T/2), ∃ u, (A*B) • α r = l u) := by
  obtain ⟨hα, hβ, he, -, -, h0, -, hq, hm⟩ := C
  have hT := hα.1
  have hS := hβ.1
  rcases le_total t tm with h1 | h1
  · rcases pasch hl he.2.1 hα.2.1 (geo_smul hΓ A hβ.2.1) (r0 := T/2) (r1 := T) (s0 := 0) (s1 := S/2) hq
      (by (try simp only []); rw [← h0, hα.2.2, zero_add]) hm.symm (Set.mem_uIcc.2 (Or.inl ⟨ht.1, h1⟩)) h with h2 | h2
    · rw [Set.uIcc_of_le (by linarith)] at h2; exact Or.inl h2
    · rw [Set.uIcc_of_le (by linarith)] at h2
      obtain ⟨s, hs, h2⟩ := h2
      exact Or.inr (Or.inl ⟨s, ⟨hs.1, by linarith [hs.2]⟩, h2⟩)
  · rcases pasch hl he.2.1 (geo_smul hΓ A hβ.2.1) (geo_smul hΓ (A*B) hα.2.1) (r0 := S/2) (r1 := S) (s0 := 0)
      (s1 := T/2) (t1 := t0+S') hm (by
        (try simp only []); rw [mul_smul, h0, hβ.2.2, zero_add]) (by (try simp only []); rw [← hq, he.2.2])
      (Set.mem_uIcc.2 (Or.inl ⟨h1, ht.2⟩)) h with h2 | h2
    · rw [Set.uIcc_of_le (by linarith)] at h2
      obtain ⟨s, hs, h2⟩ := h2
      exact Or.inr (Or.inl ⟨s, ⟨by linarith [hs.1], hs.2⟩, h2⟩)
    · rw [Set.uIcc_of_le (by linarith)] at h2; exact Or.inr (Or.inr h2)

lemma cfg_alpha {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {α β e : ℝ → Half} {T S S' t0 tm : ℝ} (C : Cfg A B α β e T S S' t0 tm) {h : Γ} {t u : ℝ}
    (hh : h • α u = e t) : ∃ n : ℤ, t = t0 + n*S' := by
  have C' := C
  obtain ⟨hα, hβ, he, sα, sβ, h0, hx, hq, hm⟩ := C'
  have hT := hα.1
  have hS := hβ.1
  have aux : ∀ t u, e t = α u → t = t0 := by
    intro t u h1
    by_contra hne
    obtain ⟨δ, s0, -, h2⟩ := two_points he.2.1 hα.2.1 hne h1 hq
    have h3 := h2 tm
    rw [hm] at h3
    obtain ⟨n, m, -, h4⟩ := cross_orbit hα hβ hx (h := A⁻¹) (by rw [← h3, inv_smul_smul])
    exact half_ne hS m h4
  obtain ⟨n, t', ht', htt⟩ := period_red he.1 t0 t
  have h1 : e t' = ((A*B)^n)⁻¹ • h • α u := by
    rw [hh, htt, ← axis_zpow he, inv_smul_smul]
  rw [← mul_smul] at h1
  obtain ⟨k, hk⟩ : ∃ k, k = ((A*B)^n)⁻¹*h := ⟨_, rfl⟩
  rw [← hk] at h1
  have c1 : (∃ r u, α r = k • α u) → ∃ n : ℤ, t = t0 + n*S' := by
    rintro ⟨r, v, h2⟩
    obtain ⟨m, h3, -⟩ := line_simple hΓ hα sα h2.symm
    rw [h3, axis_zpow hα] at h1
    exact ⟨n, by rw [htt, aux _ _ h1]⟩
  have c2 : (∃ r u, (A*B) • α r = k • α u) → ∃ n : ℤ, t = t0 + n*S' := by
    rintro ⟨r, v, h2⟩
    obtain ⟨m, h3, -⟩ := line_simple hΓ hα sα (h := (A*B)⁻¹*k) (u := v) (r := r)
      (by rw [mul_smul, ← h2, inv_smul_smul])
    have h4 : k = (A*B)*A^m := by rw [← h3]; group
    rw [h4, mul_smul, axis_zpow hα] at h1
    have h5 : e (t'-S') = α (u+m*T) := by
      apply (MulAction.injective (A*B));
      simp only []
      rw [he.2.2, ← h1]; congr 1; ring
    exact ⟨n+1, by rw [htt]; push_cast; linarith [aux _ _ h5]⟩
  rcases cfg_pasch hΓ C (geo_smul hΓ k hα.2.1) ⟨ht'.1, ht'.2.le⟩ h1 with ⟨r, -, v, h2⟩ | ⟨s, hs, v, h2⟩ | ⟨r, -, v, h2⟩
  · exact c1 ⟨r, v, h2⟩
  · try simp only [] at h2
    obtain ⟨n', m, h3, h4⟩ := cross_orbit hα hβ hx (h := A⁻¹*k) (u := v) (s := s) (by rw [mul_smul, ← h2, inv_smul_smul])
    rcases eq_or_lt_of_le hs.2 with h5 | h5
    · apply c2
      refine ⟨0, v, ?_⟩
      rw [← h2, h5, mul_smul, h0, hβ.2.2, zero_add]
    · have : m = 0 := int_mul_small hS (by rw [← h4]; linarith [hs.1]) (by rw [← h4]; exact h5)
      apply c1
      refine ⟨T, v, ?_⟩
      rw [← h2, h4, this, Int.cast_zero, zero_mul, ← h0, hα.2.2, zero_add]
  · exact c2 ⟨r, v, h2⟩

lemma cfg_swap {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {α β e : ℝ → Half} {T S S' t0 tm : ℝ} (C : Cfg A B α β e T S S' t0 tm) :
    Cfg B A β α (fun t => A⁻¹ • e t) S T S' tm (t0+S') := by
  obtain ⟨hα, hβ, he, sα, sβ, h0, hx, hq, hm⟩ := C
  refine ⟨hβ, hα, ⟨he.1, geo_smul hΓ _ he.2.1, fun t => ?_⟩, sβ, sα, h0.symm, fun s hs t ht ho =>
    (hx t ht s hs (orbit_symm ho)).symm, ?_, ?_⟩
  · (try simp only []); rw [← he.2.2, ← mul_smul, ← mul_smul]; congr 1; group
  · (try simp only []); rw [hm, inv_smul_smul]
  · (try simp only []); rw [← he.2.2, hq, mul_smul, inv_smul_smul]

lemma cfg_beta {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {α β e : ℝ → Half} {T S S' t0 tm : ℝ} (C : Cfg A B α β e T S S' t0 tm) {h : Γ} {t u : ℝ}
    (hh : h • β u = e t) : ∃ n : ℤ, t = tm + n*S' :=
  cfg_alpha hΓ (cfg_swap hΓ C) (h := A⁻¹*h) (u := u) (by rw [mul_smul, hh])

lemma cfg_self {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {α β e : ℝ → Half} {T S S' t0 tm : ℝ} (C : Cfg A B α β e T S S' t0 tm) {h : Γ} {t u : ℝ}
    (hh : h • e u = e t) : ∃ n : ℤ, t = u + n*S' := by
  have C' := C
  obtain ⟨hα, hβ, he, sα, sβ, h0, hx, hq, hm⟩ := C'
  have hT := hα.1
  have hS := hβ.1
  suffices H : ∃ m : ℤ, h = (A*B)^m by
    obtain ⟨m, hm'⟩ := H
    rw [hm', axis_zpow he] at hh
    have := he.2.1 (u+m*S') t
    rw [hh, distance_eq, dist_self] at this
    exact ⟨m, by linarith [abs_eq_zero.1 this.symm]⟩
  obtain ⟨n, t', ht', htt⟩ := period_red he.1 t0 t
  have h1 : e t' = ((A*B)^n)⁻¹ • h • e u := by
    rw [hh, htt, ← axis_zpow he, inv_smul_smul]
  rw [← mul_smul] at h1
  obtain ⟨k, hk⟩ : ∃ k, k = ((A*B)^n)⁻¹*h := ⟨_, rfl⟩
  rw [← hk] at h1
  suffices H : ∃ m : ℤ, k = (A*B)^m by
    obtain ⟨m, hm'⟩ := H
    exact ⟨n+m, by rw [zpow_add, ← hm', hk, mul_inv_cancel_left]⟩
  have c1 : ∀ v r, r ∈ Set.Icc 0 T → 0 < r → α r = k • e v → ∃ m : ℤ, k = (A*B)^m := by
    intro v r hr _ h2
    obtain ⟨m, h3⟩ := cfg_alpha hΓ C (h := k⁻¹) (u := r) (t := v) (by rw [h2, inv_smul_smul])
    rw [h3, ← axis_zpow he, hq] at h2
    rw [← mul_smul] at h2
    obtain ⟨j, h4, h5⟩ := line_simple hΓ hα sα h2.symm
    have hj : j = 0 := int_mul_small hT (by linarith [hr.1]) (by linarith [hr.2])
    rw [hj, zpow_zero] at h4
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h4⟩
  rcases cfg_pasch hΓ C (geo_smul hΓ k he.2.1) ⟨ht'.1, ht'.2.le⟩ h1 with ⟨r, hr, v, h2⟩ | ⟨s, hs, v, h2⟩ | ⟨r, hr, v, h2⟩
  · exact c1 v r ⟨by linarith [hr.1], hr.2⟩ (by linarith [hr.1]) h2
  · try simp only [] at h2
    obtain ⟨m, h3⟩ := cfg_beta hΓ C (h := k⁻¹*A) (u := s) (t := v) (by rw [mul_smul, h2, inv_smul_smul])
    rw [h3, ← axis_zpow he, hm] at h2
    obtain ⟨j, h4, h5⟩ := line_simple hΓ hβ sβ (h := A⁻¹*(k*(A*B)^m*A)) (u := S/2) (r := s) (by
      rw [mul_smul, mul_smul, mul_smul, ← h2, inv_smul_smul])
    have hj : j = 0 := int_mul_small hS (by linarith [hs.1]) (by linarith [hs.2])
    rw [hj, zpow_zero, inv_mul_eq_one] at h4
    refine ⟨-m, ?_⟩
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left (mul_eq_right.1 h4.symm)
  · try simp only [] at h2
    obtain ⟨m, h3⟩ := cfg_alpha hΓ C (h := k⁻¹*(A*B)) (u := r) (t := v) (by rw [mul_smul, h2, inv_smul_smul])
    rw [h3, ← axis_zpow he, hq] at h2
    obtain ⟨j, h4, h5⟩ := line_simple hΓ hα sα (h := (A*B)⁻¹*(k*(A*B)^m)) (u := T/2) (r := r) (by
      rw [mul_smul, mul_smul, ← h2, inv_smul_smul])
    have hj : j = 0 := int_mul_small hT (by linarith [hr.1]) (by linarith [hr.2])
    rw [hj, zpow_zero, inv_mul_eq_one] at h4
    refine ⟨1-m, ?_⟩
    rw [zpow_sub, zpow_one]; exact eq_mul_inv_of_mul_eq h4.symm

lemma good_step {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) : Good A (A*B) := by
  have hg := h
  have hg' := good_symm h
  obtain ⟨α, T, β, S, hα, hβ, sα, sβ, h0, hx⟩ := h
  obtain ⟨e, S', he, t0, τ, ht⟩ := product_axis hΓ hg hα
  have hq := mid_axis hΓ hg hα hβ h0 he ht
  obtain ⟨e', S'', he', t1, τ', ht'⟩ := product_axis hΓ hg' hβ
  have hq' := mid_axis hΓ hg' hβ hα h0.symm he' ht'
  have he'' : AxisOf (A*B) (fun t => A • e' t) S'' := by
    refine ⟨he'.1, geo_smul hΓ _ he'.2.1, fun t => ?_⟩
    (try simp only []); rw [← he'.2.2, ← mul_smul, ← mul_smul]; congr 1; group
  obtain ⟨s1, hs1⟩ := axis_unique (A*B) (hΓ.1 _) he.1 he''.1 he.2.1 he''.2.1 he.2.2 he''.2.2
  have hm : e (t1+s1) = A • β (S/2) := by rw [← hs1]; (try simp only []); rw [hq']
  have C : Cfg A B α β e T S S' t0 (t1+s1) := ⟨hα, hβ, he, sα, sβ, h0, hx, hq, hm⟩
  have hT := hα.1
  have ax : ∀ {w : Γ} {c : ℝ → Half} {R : ℝ} (r : ℝ), AxisOf w c R → AxisOf w (fun t => c (t+r)) R := by
    intro w c R r hc
    refine ⟨hc.1, fun s t => ?_, fun t => ?_⟩
    · (try simp only []); rw [hc.2.1]; congr 1; ring
    · (try simp only []); rw [hc.2.2]; congr 1; ring
  have small : ∀ {R : ℝ} {n : ℤ} {s t : ℝ}, 0 < R → s ∈ Set.Ico 0 R → t ∈ Set.Ico 0 R → t = s + n*R → s = t := by
    intro R n s t hR hs ht hst
    have := int_mul_small (m := n) hR (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2])
    rw [this] at hst; simpa using hst.symm
  refine ⟨fun t => α (t+T/2), T, fun t => e (t+t0), S', ax _ hα, ax _ he,
    ⟨⟨hα.1, (ax _ hα).2.1, A, (ax _ hα).2.2⟩, ?_⟩, ⟨⟨he.1, (ax _ he).2.1, A*B, (ax _ he).2.2⟩, ?_⟩, ?_, ?_⟩
  · rintro s hs t ht ⟨g, hg⟩
    obtain ⟨n, -, h2⟩ := line_simple hΓ hα sα hg
    exact small (n := n) hT hs ht (by linarith)
  · rintro s hs t ht ⟨g, hg⟩
    obtain ⟨n, h2⟩ := cfg_self hΓ C hg
    exact small (n := n) he.1 hs ht (by linarith)
  · simp only [zero_add]; exact hq.symm
  · rintro s hs t ht ⟨g, hg⟩
    simp only [] at hg
    obtain ⟨n, h2⟩ := cfg_alpha hΓ C hg
    have h3 : (0:ℝ) = t := small (n := n) he.1 ⟨le_rfl, he.1⟩ ht (by linarith)
    subst h3
    rw [zero_add, hq] at hg
    obtain ⟨m, -, h4⟩ := line_simple hΓ hα sα hg
    exact ⟨(small (n := m) hT hs ⟨le_rfl, hT⟩ (by linarith)), rfl⟩

/-- S3: Dehn twisting preserves good pairs. -/
lemma good_twist {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    (h : Good A B) {k : ℕ} (hk : 1 ≤ k) : Good (A^k*B) A := by
  apply good_symm
  clear hk
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := good_step hΓ ih
    rwa [← mul_assoc, ← pow_succ'] at this


lemma dist_cosh {p q : Half} {r : ℝ} (h : bil (emb p) (emb q) = Real.cosh r) : distance p q = |r| := by
  rw [bil_emb] at h
  have h1 := le_antisymm (Real.cosh_le_cosh.1 h.le) (Real.cosh_le_cosh.1 h.ge)
  rwa [abs_of_nonneg (by rw [distance_eq]; exact dist_nonneg)] at h1

/-- a point is determined by its distances to two points of a line, when it could lie on the line -/
lemma on_line {e : ℝ → Half} (h : Geo e) {y : Half} {a a0 b : ℝ} (hne : a ≠ a0)
    (h1 : distance y (e a) = |b-a|) (h2 : distance y (e a0) = |b-a0|) : y = e b := by
  obtain ⟨u, v, F⟩ := seg_fn h (emb y)
  obtain ⟨u', v', F'⟩ := seg_fn h (emb (e b))
  have k1 : ∀ t, distance y (e t) = |b-t| → Real.exp t * (u-u') + Real.exp (-t) * (v-v') = 0 := by
    intro t ht
    have h3 := bil_emb y (e t)
    have h4 := bil_emb (e b) (e t)
    rw [ht, F] at h3
    rw [h b t, F'] at h4
    linear_combination h3 - h4
  have e1 := k1 a h1
  have e2 := k1 a0 h2
  have hs : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have ht : Real.exp a0 * Real.exp (-a0) = 1 := by rw [← Real.exp_add]; simp
  have hD : Real.exp a * Real.exp (-a0) - Real.exp a0 * Real.exp (-a) ≠ 0 := by
    rw [← Real.exp_add, ← Real.exp_add]
    intro h
    have := Real.exp_injective (sub_eq_zero.1 h)
    exact hne (by linarith)
  have u0 : u - u' = 0 := by
    apply mul_left_cancel₀ hD
    linear_combination Real.exp (-a0) * e1 - Real.exp (-a) * e2
  have v0 : v - v' = 0 := by
    apply mul_left_cancel₀ hD
    linear_combination Real.exp a * e2 - Real.exp a0 * e1
  have h5 : bil (emb y) (emb (e b)) = Real.cosh 0 := by
    have h6 := bil_emb (e b) (e b)
    rw [distance_eq, dist_self, F'] at h6
    rw [← h6, F]; linear_combination Real.exp b * u0 + Real.exp (-b) * v0
  have h7 := dist_cosh h5
  rw [abs_zero, distance_eq] at h7
  exact toH.injective (dist_eq_zero.1 h7)

lemma emb_surj1 {Z : V3} (h : bil Z Z = 1) (h1 : 0 < Z.1) : ∃ p : Half, emb p = Z := by
  refine ⟨⟨(Z.2.1/Z.1, 1/Z.1), one_div_pos.2 h1⟩, ?_⟩
  unfold bil at h
  have h2 : Z.1 ≠ 0 := h1.ne'
  unfold emb
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp only []; field_simp
  · simp only []; field_simp; linarith

lemma geod_through {x y : Half} (hxy : x ≠ y) : ∃ e : ℝ → Half, Geo e ∧ e 0 = x ∧ e (distance x y) = y := by
  obtain ⟨T, hT⟩ : ∃ T, T = distance x y := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT, distance_eq]; exact dist_pos.2 (fun h => hxy (toH.injective h))
  have hb := bil_emb x y
  rw [← hT, Real.cosh_eq] at hb
  have one : ∀ x : Half, bil (emb x) (emb x) = 1 := by
    intro x; rw [bil_emb, distance_eq, dist_self, Real.cosh_zero]
  have hx := one x
  have hy := one y
  have hE : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  have hE1 : Real.exp (-T) < Real.exp T := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨E, hE'⟩ : ∃ E, E = Real.exp T := ⟨_, rfl⟩
  obtain ⟨F, hF'⟩ : ∃ E, E = Real.exp (-T) := ⟨_, rfl⟩
  rw [← hE', ← hF'] at hb hE hE1
  obtain ⟨r, hr⟩ : ∃ r, r = (E-F)⁻¹ := ⟨_, rfl⟩
  have hrr : r*(E-F) = 1 := by rw [hr]; exact inv_mul_cancel₀ (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : V3, N = r • (emb y - F • emb x) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : V3, N' = r • (E • emb x - emb y) := ⟨_, rfl⟩
  have hb' : bil (emb y) (emb x) = (E+F)/2 := by rw [bil_comm]; exact hb
  have n1 : bil N N = 0 := by
    rw [hN]; simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, hx, hy, hb, hb']
    linear_combination -r^2*hE
  have n2 : bil N' N' = 0 := by
    rw [hN']; simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, hx, hy, hb, hb']
    linear_combination -r^2*hE
  have n3 : bil N N' = 1/2 := by
    rw [hN, hN']; simp only [bil_smul_left, bil_smul_right, bil_sub_left, bil_sub_right, hx, hy, hb, hb']
    linear_combination (1/2)*(r*(E-F)+1)*hrr + r^2*hE
  have n4 : bil N' N = 1/2 := by rw [bil_comm]; exact n3
  have hZ : ∀ s t, bil (Real.exp s • N + Real.exp (-s) • N') (Real.exp t • N + Real.exp (-t) • N') = Real.cosh (s-t) := by
    intro s t
    simp only [bil_smul_left, bil_smul_right, bil_add_left, bil_add_right, n1, n2, n3, n4]
    rw [Real.cosh_eq, neg_sub, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
  have z0 : N + N' = emb x := by
    rw [hN, hN', ← smul_add]
    have : emb y - F • emb x + (E • emb x - emb y) = (E-F) • emb x := by rw [sub_smul]; abel
    rw [this, smul_smul, hrr, one_smul]
  have zT : E • N + F • N' = emb y := by
    rw [hN, hN', smul_comm E, smul_comm F, ← smul_add]
    have : E • (emb y - F • emb x) + F • (E • emb x - emb y) = (E-F) • emb y := by
      rw [smul_sub, smul_sub, sub_smul, smul_smul, smul_smul, mul_comm F E]; abel
    rw [this, smul_smul, hrr, one_smul]
  have hpos : ∀ t, 0 < (Real.exp t • N + Real.exp (-t) • N').1 := by
    intro t
    by_contra hcon
    push Not at hcon
    have hc : Continuous (fun t : ℝ => (Real.exp t • N + Real.exp (-t) • N').1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; fun_prop
    have h0 : 0 ≤ (Real.exp (0:ℝ) • N + Real.exp (-(0:ℝ)) • N').1 := by
      rw [neg_zero, Real.exp_zero, one_smul, one_smul, z0]; exact (emb_pos x).le
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, hcon⟩ ⟨0, h0⟩
    have := hZ s s
    rw [sub_self, Real.cosh_zero] at this
    unfold bil at this
    simp only [] at hs
    rw [hs] at this
    nlinarith [sq_nonneg (Real.exp s • N + Real.exp (-s) • N').2.1]
  have hex : ∀ t, ∃ p : Half, emb p = Real.exp t • N + Real.exp (-t) • N' := fun t =>
    emb_surj1 (by rw [hZ, sub_self, Real.cosh_zero]) (hpos t)
  choose e he using hex
  refine ⟨e, fun s t => dist_cosh (by rw [he, he, hZ]), emb_inj ?_, emb_inj ?_⟩
  · rw [he, neg_zero, Real.exp_zero, one_smul, one_smul, z0]
  · rw [he, ← hT, ← hE', ← hF', zT]

lemma dist_tri (x y z : Half) : distance x z ≤ distance x y + distance y z := by
  simp only [distance_eq]; exact dist_triangle _ _ _

lemma dist_symm (x y : Half) : distance x y = distance y x := by
  simp only [distance_eq]; exact dist_comm _ _

/-- a point of least displacement lies on an axis -/
lemma min_axis {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {g : Γ} (hg : g ≠ 1)
    {x : Half} (hx : ∀ y, distance x (g • x) ≤ distance y (g • y)) :
    ∃ c, AxisOf g c (distance x (g • x)) ∧ c 0 = x := by
  have hne : x ≠ g • x := fun h => hg (hΓ.2.1 g x h.symm)
  obtain ⟨e, he, e0, e1⟩ := geod_through hne
  obtain ⟨T, hT⟩ : ∃ T, T = distance x (g • x) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT, distance_eq]; exact dist_pos.2 (fun h => hne (toH.injective h))
  rw [← hT] at e1 hx ⊢
  have h1 : distance (g • e (T/2)) (e T) = T/2 := by
    rw [← e1.symm, ← e0, distance_smul g (hΓ.1 g), he, sub_zero, abs_of_pos (by linarith)]
  have h2 : distance (g • e (T/2)) (e (T/2)) = T := by
    apply le_antisymm
    · refine (dist_tri _ (e T) _).trans ?_
      rw [h1, he, abs_of_pos (by linarith)]; linarith
    · rw [dist_symm]; exact hx _
  have h3 : g • e (T/2) = e (T+T/2) := on_line he (a := T) (a0 := T/2) (by linarith)
    (by rw [h1, abs_of_pos (by linarith)]; ring) (by rw [h2, abs_of_pos (by linarith)]; ring)
  have h4 : g • e 0 = e T := by rw [e0, e1]
  obtain ⟨δ, s0, hδ, h5⟩ := two_points (geo_smul hΓ g he) he (s := 0) (t := T/2) (by linarith) h4 h3
  have inj : ∀ a b, e a = e b → a = b := by
    intro a b h
    have := he a b
    rw [h, distance_eq, dist_self] at this
    linarith [abs_eq_zero.1 this.symm]
  have h6 := inj _ _ ((h5 0).symm.trans h4)
  have h7 := inj _ _ ((h5 (T/2)).symm.trans h3)
  refine ⟨e, ⟨hT0, he, fun t => ?_⟩, e0⟩
  have h8 := h5 t
  try simp only [] at h8
  rw [h8]; congr 1
  rcases hδ with h | h <;> subst h <;> linarith

lemma min_disp {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (C : Set Γ)
    (hne : C.Nonempty) (hconj : ∀ k g, g ∈ C → k*g*k⁻¹ ∈ C) :
    ∃ g ∈ C, ∃ x : Half, ∀ h ∈ C, ∀ y, distance x (g • x) ≤ distance y (h • y) := by
  obtain ⟨hM, -, hP, K, hK, hKc⟩ := hΓ
  have disp : ∀ (k g : Γ) (y : Half), distance (k • y) ((k*g*k⁻¹) • k • y) = distance y (g • y) := by
    intro k g y
    rw [mul_smul, inv_smul_smul, mul_smul, distance_smul k (hM k)]
  obtain ⟨g0, hg0⟩ := hne
  obtain ⟨k0, hk0⟩ := hKc ⟨(0,1), (one_pos : (0:ℝ) < 1)⟩
  obtain ⟨y0, hy0⟩ : ∃ y, y = k0 • (⟨(0,1), (one_pos : (0:ℝ) < 1)⟩ : Half) := ⟨_, rfl⟩
  rw [← hy0] at hk0
  obtain ⟨R, hR⟩ : ∃ R, R = distance y0 (g0 • y0) := ⟨_, rfl⟩
  have hKt : IsCompact (toH ⁻¹' (Metric.cthickening R (toH '' K))) := by
    rw [toH.isCompact_preimage]
    exact (hK.image toH.continuous).cthickening
  have hR0 : 0 ≤ R := by rw [hR, distance_eq]; exact dist_nonneg
  have hfin := hP _ hKt
  have hF : {g : Γ | g ∈ C ∧ ∃ y ∈ K, distance y (g • y) ≤ R}.Finite := by
    refine hfin.subset ?_
    rintro g ⟨-, y, hy, hd⟩
    refine ⟨y, ?_, ?_⟩
    · exact Metric.mem_cthickening_of_dist_le _ (toH y) _ _ ⟨y, hy, rfl⟩ (by rw [dist_self]; exact hR0)
    · exact Metric.mem_cthickening_of_dist_le _ (toH y) _ _ ⟨y, hy, rfl⟩ (by rw [dist_comm, ← distance_eq]; exact hd)
  have hmin : ∀ g : Γ, ∃ x ∈ K, ∀ y ∈ K, distance x (g • x) ≤ distance y (g • y) := by
    intro g
    have hc : Continuous (fun y : Half => distance y (g • y)) := by
      simp only [distance_eq]
      exact (toH.continuous).dist (toH.continuous.comp (continuous_act g (hM g)))
    obtain ⟨x, hx, h⟩ := hK.exists_isMinOn ⟨y0, hk0⟩ hc.continuousOn
    exact ⟨x, hx, fun y hy => h hy⟩
  choose X hX hXm using hmin
  obtain ⟨g, hg, hgm⟩ := Finset.exists_min_image hF.toFinset (fun g => distance (X g) (g • X g))
    ⟨g0, by simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact ⟨hg0, y0, hk0, hR.ge⟩⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hg hgm
  refine ⟨g, hg.1, X g, fun h hh y => ?_⟩
  obtain ⟨k, hk⟩ := hKc y
  rw [← disp k h y]
  by_cases hle : distance (k • y) ((k*h*k⁻¹) • k • y) ≤ R
  · exact (hgm _ ⟨hconj k h hh, _, hk, hle⟩).trans (hXm _ _ hk)
  · push Not at hle
    have := (hgm g0 ⟨hg0, y0, hk0, hR.ge⟩).trans (hXm _ _ hk0)
    linarith

/-- the shortest closed geodesic in a splitting-closed class is simple -/
lemma min_simple {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (C : Set Γ)
    (hne : C.Nonempty) (hconj : ∀ k g, g ∈ C → k*g*k⁻¹ ∈ C) (h1 : (1:Γ) ∉ C)
    (hsp : ∀ u v, u*v ∈ C → u ∈ C ∨ v ∈ C) :
    ∃ A ∈ C, ∃ α T, AxisOf A α T ∧ SimpleClosed Γ α T ∧ ∀ h ∈ C, ∀ y, T ≤ distance y (h • y) := by
  obtain ⟨g, hg, x, hx⟩ := min_disp hΓ C hne hconj
  obtain ⟨c, hc, -⟩ := min_axis hΓ (fun h => h1 (h ▸ hg)) (fun y => hx g hg y)
  obtain ⟨T, hT⟩ : ∃ T, T = distance x (g • x) := ⟨_, rfl⟩
  rw [← hT] at hc hx
  have key : ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 T, Orbit (Γ := Γ) (c t) (c s) → ¬ t < s := by
    rintro s hs t ht ⟨h, hh⟩ hlt
    have hgu : g = (g*h⁻¹)*h := by group
    rw [hgu] at hg
    rcases hsp _ _ hg with h2 | h2
    · have := hx _ h2 (h • c t)
      rw [mul_smul, inv_smul_smul, hc.2.2, hh, hc.2.1, abs_sub_comm, abs_of_pos (by linarith [hs.2, ht.1])] at this
      linarith
    · have := hx _ h2 (c t)
      rw [hh, hc.2.1, abs_sub_comm, abs_of_pos (by linarith)] at this
      linarith [ht.1, hs.2]
  refine ⟨g, hg, c, T, hc, ⟨⟨hc.1, hc.2.1, g, hc.2.2⟩, fun s hs t ht ho => ?_⟩, hx⟩
  rcases lt_trichotomy s t with h | h | h
  · exact absurd h (key t ht s hs ho)
  · exact h
  · exact absurd h (key s hs t ht (orbit_symm ho))

/-- the side function of an axis is invariant under its element -/
lemma side_inv {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half}
    {S : ℝ} (hd : AxisOf h d S) :
    ∃ n : V3, (∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) ∧ ∀ x : Half, bil n (emb (h • x)) = bil n (emb x) := by
  obtain ⟨v1, v2, u1, u2, κ, h1, h2, h3, h4⟩ := axis_mat (hΓ.1 h) hd
  refine ⟨_, side_vec h1 h3, fun x => ?_⟩
  have hk : κ*κ⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  rw [h4, actM_apply]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = κ⁻¹ := ⟨_, rfl⟩
  rw [← hν] at hk ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = emb x := ⟨_, rfl⟩
  rw [← hX]
  unfold bil
  simp only []
  have hD : (κ*v1*u2-ν*u1*v2)*(ν*u2*v1-κ*v2*u1)-((ν-κ)*v1*u1)*((κ-ν)*v2*u2) = 1 := by
    linear_combination (v1*u2-v2*u1)^2*hk + (v1*u2-v2*u1+1)*h1
  linear_combination (v2*u2*X.2.2 - (v1*u2+v2*u1)*X.2.1 + v1*u1*X.1)*hD

noncomputable def sd (n : V3) (x : Half) : ZMod 2 := by
  classical exact if 0 < bil n (emb x) then 1 else 0

lemma sd_ne {n : V3} {x y : Half} (h : sd n x ≠ sd n y) : bil n (emb x) * bil n (emb y) ≤ 0 := by
  unfold sd at h
  by_contra hcon
  push Not at hcon
  apply h
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hcon with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos a, if_pos b]
  · rw [if_neg (by linarith), if_neg (by linarith)]

noncomputable def sdq {Γ : Type*} [Group Γ] [MulAction Γ Half] (h : Γ) (n : V3)
    (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x)) (x : Half) (q : Γ ⧸ Subgroup.zpowers h) : ZMod 2 :=
  Quotient.liftOn' q (fun k => sd n (k⁻¹ • x)) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨m, hm⟩ := hab
    have hz : ∀ (m : ℤ) (x : Half), bil n (emb (h^m • x)) = bil n (emb x) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ m ih => intro x; rw [zpow_add_one, mul_smul, ih, hn]
      | pred m ih =>
        intro x
        rw [zpow_sub_one, mul_smul, ih]
        have := hn (h⁻¹ • x)
        rw [smul_inv_smul] at this; exact this.symm
    have hb : a⁻¹ • x = h^m • (b⁻¹ • x) := by
      have hm' : h^m = a⁻¹*b := hm
      rw [hm', mul_smul, smul_inv_smul]
    show sd n (a⁻¹ • x) = sd n (b⁻¹ • x)
    unfold sd
    rw [hb, hz])

lemma sdq_mk {Γ : Type*} [Group Γ] [MulAction Γ Half] (h : Γ) (n : V3)
    (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x)) (x : Half) (k : Γ) :
    sdq h n hn x (k : Γ ⧸ Subgroup.zpowers h) = sd n (k⁻¹ • x) := rfl

lemma seg_exists (x y : Half) : ∃ e : ℝ → Half, Geo e ∧ e 0 = x ∧ ∃ D, 0 ≤ D ∧ e D = y := by
  by_cases hxy : x = y
  · obtain ⟨z, hz⟩ : ∃ z : Half, x ≠ z := by
      by_contra hcon
      push Not at hcon
      have h1 := congrArg (fun p : Half => p.val.2) ((hcon ⟨(0,1), (one_pos : (0:ℝ) < 1)⟩).symm.trans
        (hcon ⟨(0,2), (two_pos : (0:ℝ) < 2)⟩))
      norm_num at h1
    obtain ⟨e, he, h0, -⟩ := geod_through hz
    exact ⟨e, he, h0, 0, le_rfl, by rw [h0, hxy]⟩
  · obtain ⟨e, he, h0, h1⟩ := geod_through hxy
    exact ⟨e, he, h0, _, by rw [distance_eq]; exact dist_nonneg, h1⟩

/-- crossing parity with the translates of a closed geodesic is a homomorphism -/
lemma line_hom' {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half}
    {S : ℝ} (hd : AxisOf h d S) (n : V3) (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x))
    (hz : ∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) :
    ∃ (φ : Γ → ZMod 2),
      (∀ x y, {q | sdq h n hn x q ≠ sdq h n hn y q}.Finite) ∧
      (∀ g g', φ (g*g') = φ g + φ g') ∧
      (∀ g x, φ g = ∑ᶠ q, (sdq h n hn x q - sdq h n hn (g • x) q)) ∧
      (∀ g c T, AxisOf g c T → (∀ s t, ¬ Orbit (Γ := Γ) (c s) (d t)) → φ g = 0) := by
  have cross : ∀ {e : ℝ → Half}, Geo e → ∀ {a b : ℝ} {k : Γ}, sd n (k⁻¹ • e a) ≠ sd n (k⁻¹ • e b) →
      ∃ t ∈ Set.uIcc a b, ∃ u, k⁻¹ • e t = d u := by
    intro e he a b k hne
    obtain ⟨t, ht, h1⟩ := seg_ivt (geo_smul hΓ k⁻¹ he) n (sd_ne hne)
    exact ⟨t, ht, (hz _).1 h1⟩
  have fin : ∀ x y, {q | sdq h n hn x q ≠ sdq h n hn y q}.Finite := by
    intro x y
    obtain ⟨e, he, e0, D, hD, e1⟩ := seg_exists x y
    have hK : IsCompact (e '' Set.Icc 0 D ∪ d '' Set.Icc 0 S) :=
      (isCompact_Icc.image (geod_continuous he)).union (isCompact_Icc.image (geod_continuous hd.2.1))
    refine ((hΓ.2.2.1 _ hK).image (fun k : Γ => (k : Γ ⧸ Subgroup.zpowers h))).subset ?_
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H k =>
      simp only [Set.mem_setOf_eq, sdq_mk] at hq
      rw [← e0, ← e1] at hq
      obtain ⟨t, ht, u, hu⟩ := cross he hq
      rw [Set.uIcc_of_le hD] at ht
      obtain ⟨m, u0, hu0, hu1⟩ := period_red hd.1 0 u
      rw [zero_add] at hu0
      refine ⟨k*h^m, ⟨d u0, Or.inr ⟨u0, ⟨hu0.1, hu0.2.le⟩, rfl⟩, Or.inl ⟨t, ht, ?_⟩⟩, ?_⟩
      · rw [mul_smul, axis_zpow hd, ← hu1, ← hu, smul_inv_smul]
      · rw [QuotientGroup.eq]
        exact ⟨-m, by simp⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Half → Half → ZMod 2, ∀ x y, Φ x y = ∑ᶠ q, (sdq h n hn x q - sdq h n hn y q) := ⟨_, fun _ _ => rfl⟩
  have fin' : ∀ x y, (Function.support fun q => sdq h n hn x q - sdq h n hn y q).Finite := fun x y =>
    (fin x y).subset fun q hq => by
      simp only [Function.mem_support] at hq
      exact fun h' => hq (sub_eq_zero.2 h')
  have tri : ∀ x y z, Φ x z = Φ x y + Φ y z := by
    intro x y z
    rw [hΦ, hΦ, hΦ, ← finsum_add_distrib (fin' x y) (fin' y z)]
    exact finsum_congr fun q => by ring
  have inv : ∀ (g : Γ) x y, Φ (g • x) (g • y) = Φ x y := by
    intro g x y
    rw [hΦ, hΦ, ← finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm (Γ ⧸ Subgroup.zpowers h))]
    refine finsum_congr fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H k =>
      have : (MulAction.toPerm g : Equiv.Perm (Γ ⧸ Subgroup.zpowers h)) (k : Γ ⧸ Subgroup.zpowers h) =
        ((g*k : Γ) : Γ ⧸ Subgroup.zpowers h) := rfl
      rw [this, sdq_mk, sdq_mk, sdq_mk, sdq_mk, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  have base : ∀ (g : Γ) x y, Φ x (g • x) = Φ y (g • y) := by
    intro g x y
    rw [tri x y (g • x), tri y (g • y) (g • x), inv]
    have h1 : Φ x x = 0 := by have := tri x x x; exact (left_eq_add.1 this)
    have := tri x y x
    rw [h1] at this
    linear_combination -this
  refine ⟨fun g => Φ (d 0) (g • d 0), fin, fun g g' => ?_, fun g x => ?_, fun g c T hc hno => ?_⟩
  · show Φ (d 0) ((g*g') • d 0) = Φ (d 0) (g • d 0) + Φ (d 0) (g' • d 0)
    rw [tri (d 0) (g • d 0), mul_smul, inv]
  · show Φ (d 0) (g • d 0) = _
    rw [base g (d 0) x, hΦ]
  · show Φ (d 0) (g • d 0) = 0
    rw [base g (d 0) (c 0), hΦ]
    apply finsum_eq_zero_of_forall_eq_zero
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      rw [sdq_mk, sdq_mk, sub_eq_zero]
      by_contra hne
      rw [hc.2.2] at hne
      obtain ⟨t, -, u, hu⟩ := cross hc.2.1 hne
      exact hno t u ⟨_, hu⟩

lemma line_hom {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half}
    {S : ℝ} (hd : AxisOf h d S) :
    ∃ (n : V3) (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x)) (φ : Γ → ZMod 2),
      (∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) ∧
      (∀ x y, {q | sdq h n hn x q ≠ sdq h n hn y q}.Finite) ∧
      (∀ g g', φ (g*g') = φ g + φ g') ∧
      (∀ g x, φ g = ∑ᶠ q, (sdq h n hn x q - sdq h n hn (g • x) q)) ∧
      (∀ g c T, AxisOf g c T → (∀ s t, ¬ Orbit (Γ := Γ) (c s) (d t)) → φ g = 0) := by
  obtain ⟨n, hz, hn⟩ := side_inv hΓ hd
  obtain ⟨φ, h1, h2, h3, h4⟩ := line_hom' hΓ hd n hn hz
  exact ⟨n, hn, φ, hz, h1, h2, h3, h4⟩


def LH {Γ : Type*} [Group Γ] [MulAction Γ Half] (φ : Γ → ZMod 2) (h : Γ) (d : ℝ → Half) (S : ℝ) : Prop :=
  AxisOf h d S ∧ (∀ g g', φ (g*g') = φ g + φ g') ∧
  (∀ g c T, AxisOf g c T → (∀ s t, ¬ Orbit (Γ := Γ) (c s) (d t)) → φ g = 0) ∧
  ∃ (n : V3) (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x)),
      (∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) ∧
      (∀ x y, {q | sdq h n hn x q ≠ sdq h n hn y q}.Finite) ∧
      (∀ g x, φ g = ∑ᶠ q, (sdq h n hn x q - sdq h n hn (g • x) q))

lemma LH_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half}
    {S : ℝ} (hd : AxisOf h d S) : ∃ φ : Γ → ZMod 2, LH φ h d S := by
  obtain ⟨n, hn, φ, h1, h2, h3, h4, h5⟩ := line_hom hΓ hd
  exact ⟨φ, hd, h3, h5, n, hn, h1, h2, h4⟩

lemma axis_shift {Γ : Type*} [Group Γ] [MulAction Γ Half] {w : Γ} {c : ℝ → Half} {R : ℝ} (r : ℝ)
    (hc : AxisOf w c R) : AxisOf w (fun t => c (t+r)) R := by
  refine ⟨hc.1, fun s t => ?_, fun t => ?_⟩
  · try simp only []
    rw [hc.2.1]; congr 1; ring
  · try simp only []
    rw [hc.2.2]; congr 1; ring

lemma LH_shift {Γ : Type*} [Group Γ] [MulAction Γ Half] {φ : Γ → ZMod 2} {h : Γ} {d : ℝ → Half} {S : ℝ}
    (H : LH φ h d S) (r : ℝ) : LH φ h (fun t => d (t+r)) S := by
  obtain ⟨h1, h2, h3, n, hn, h4, h5, h6⟩ := H
  refine ⟨axis_shift r h1, h2, fun g c T hc hno => h3 g c T hc fun s t ho => hno s (t-r) (by simpa using ho),
    n, hn, fun x => (h4 x).trans ⟨?_, ?_⟩, h5, h6⟩
  · rintro ⟨t, ht⟩; exact ⟨t-r, by simpa using ht⟩
  · rintro ⟨t, ht⟩; exact ⟨t+r, ht⟩

lemma zmod_sub {a b : ZMod 2} (h : a ≠ b) : a - b = 1 := by
  revert a b; decide

lemma parity_count {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {φ : Γ → ZMod 2}
    {g h : Γ} {c d : ℝ → Half} {T S : ℝ} (H : LH φ h d S) (hc : AxisOf g c T)
    (hnc : ∀ (k : Γ) s s' t t', s ≠ s' → k • d t = c s → k • d t' = c s' → False)
    (h0 : ∀ (k : Γ) t, k • d t ≠ c 0) :
    φ g = (({p : ℝ × ℝ | p.1 ∈ Set.Ico 0 T ∧ p.2 ∈ Set.Ico 0 S ∧ Orbit (Γ := Γ) (d p.2) (c p.1)}.ncard : ℕ) : ZMod 2) := by
  classical
  obtain ⟨hd, -, -, n, hn, hz, fin, hφ⟩ := H
  have hT := hc.1
  obtain ⟨P, hP⟩ : ∃ P, P = {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 T ∧ p.2 ∈ Set.Ico 0 S ∧ Orbit (Γ := Γ) (d p.2) (c p.1)} := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = {q | sdq h n hn (c 0) q ≠ sdq h n hn (g • c 0) q} := ⟨_, rfl⟩
  have hQf : Q.Finite := by rw [hQ]; exact fin _ _
  have hsum : φ g = ((Q.ncard : ℕ) : ZMod 2) := by
    rw [hφ g (c 0), finsum_eq_sum_of_support_subset (s := hQf.toFinset), Set.ncard_eq_toFinset_card Q hQf]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2))]
      · simp
      · intro q hq
        rw [Set.Finite.mem_toFinset, hQ] at hq
        exact zmod_sub hq
    · intro q hq
      rw [Set.Finite.coe_toFinset, hQ]
      exact fun h' => hq (sub_eq_zero.2 h')
  have hk : ∀ p : ℝ × ℝ, ∃ k : Γ, p ∈ P → k • d p.2 = c p.1 := by
    intro p
    by_cases hp : p ∈ P
    · have hp' := hp
      rw [hP] at hp'
      obtain ⟨-, -, k, hk⟩ := hp'
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose k hk using hk
  have himg : Q = (fun p => (k p : Γ ⧸ Subgroup.zpowers h)) '' P := by
    ext q
    constructor
    · intro hq
      induction q using QuotientGroup.induction_on with
      | H j =>
        rw [hQ, Set.mem_setOf_eq, sdq_mk, sdq_mk, hc.2.2] at hq
        obtain ⟨s, hs, h1⟩ := seg_ivt (geo_smul hΓ j⁻¹ hc.2.1) n (sd_ne hq)
        rw [zero_add, Set.uIcc_of_le hT.le] at hs
        obtain ⟨u, hu⟩ := (hz _).1 h1
        try simp only [] at hu
        obtain ⟨m, u0, hu0, hu1⟩ := period_red hd.1 0 u
        rw [zero_add] at hu0
        have h2 : (j*h^m) • d u0 = c s := by rw [mul_smul, axis_zpow hd, ← hu1, ← hu, smul_inv_smul]
        have hsT : s ≠ T := by
          intro hs'
          apply h0 (g⁻¹*(j*h^m)) u0
          rw [mul_smul, h2, hs', inv_smul_eq_iff, hc.2.2, zero_add]
        have hpP : (s, u0) ∈ P := by rw [hP]; exact ⟨⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩, hu0, _, h2⟩
        refine ⟨(s, u0), hpP, ?_⟩
        have h3 := hk _ hpP
        have h4 : k (s, u0) = j*h^m := free_eq hΓ (h3.trans h2.symm)
        show ((k (s,u0) : Γ) : Γ ⧸ Subgroup.zpowers h) = j
        rw [h4, QuotientGroup.eq]
        exact ⟨-m, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      have h1 := hk p hp
      rw [hP] at hp
      obtain ⟨hs, ht, -⟩ := hp
      rw [hQ, Set.mem_setOf_eq, sdq_mk, sdq_mk, hc.2.2, zero_add]
      have h2 : bil n (emb ((k p)⁻¹ • c p.1)) = 0 := (hz _).2 ⟨p.2, by rw [← h1, inv_smul_smul]⟩
      have h3 := seg_sign (geo_smul hΓ (k p)⁻¹ hc.2.1) n (t0 := 0) (t1 := T) (t := p.1)
        (by rw [Set.uIcc_of_le hT.le]; exact ⟨hs.1, hs.2.le⟩) h2
      have h4 : bil n (emb ((k p)⁻¹ • c 0)) ≠ 0 := by
        intro h5
        obtain ⟨u, hu⟩ := (hz _).1 h5
        exact h0 (k p) u (by rw [← hu, smul_inv_smul])
      have h5 : bil n (emb ((k p)⁻¹ • c T)) ≠ 0 := by
        intro h5
        obtain ⟨u, hu⟩ := (hz _).1 h5
        apply h0 (g⁻¹*k p) u
        rw [mul_smul, ← hu, smul_inv_smul, inv_smul_eq_iff, hc.2.2, zero_add]
      try simp only [] at h3
      unfold sd
      rcases lt_or_gt_of_ne h4 with h6 | h6
      · have h7 : 0 < bil n (emb ((k p)⁻¹ • c T)) := by
          rcases lt_or_gt_of_ne h5 with h7 | h7
          · nlinarith [mul_pos_of_neg_of_neg h6 h7]
          · exact h7
        rw [if_neg (by linarith), if_pos h7]; decide
      · have h7 : bil n (emb ((k p)⁻¹ • c T)) < 0 := by
          rcases lt_or_gt_of_ne h5 with h7 | h7
          · exact h7
          · nlinarith [mul_pos h6 h7]
        rw [if_pos h6, if_neg (by linarith)]; decide
  rw [hsum, himg, Set.ncard_image_of_injOn, hP]
  intro p hp p' hp' heq
  have h1 := hk p hp
  have h2 := hk p' hp'
  have heq' : ((k p : Γ) : Γ ⧸ Subgroup.zpowers h) = (k p' : Γ) := heq
  rw [QuotientGroup.eq] at heq'
  obtain ⟨m, hm⟩ := heq'
  have hm' : h^m = (k p)⁻¹ * k p' := hm
  have h3 : k p • d (p'.2 + m*S) = c p'.1 := by
    rw [← axis_zpow hd, hm', mul_smul, smul_inv_smul, h2]
  rw [hP] at hp hp'
  by_cases hs : p.1 = p'.1
  · rw [← hs, ← h1] at h3
    have h4 := MulAction.injective (k p) h3
    have h5 := hd.2.1 (p'.2+m*S) p.2
    rw [h4, distance_eq, dist_self] at h5
    have h6 := abs_eq_zero.1 h5.symm
    have := int_mul_small (m := m) hd.1 (by linarith [hp.2.1.1, hp'.2.1.2]) (by linarith [hp.2.1.2, hp'.2.1.1])
    rw [this] at h6
    refine Prod.ext hs ?_
    simp at h6; linarith
  · exact absurd (hnc (k p) _ _ _ _ hs h1 h3) id

/-- generic base point -/
lemma generic_base {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ)
    {c d : ℝ → Half} (hnc : ∀ (k : Γ) s s' t t', s ≠ s' → k • d t = c s → k • d t' = c s' → False) :
    ∃ r, ∀ (k : Γ) t, k • d t ≠ c r := by
  haveI := countable_group hΓ
  by_contra hcon
  push Not at hcon
  have : (Set.univ : Set ℝ) ⊆ ⋃ k : Γ, {r | ∃ t, k • d t = c r} := fun r _ => by
    obtain ⟨k, t, h⟩ := hcon r
    exact Set.mem_iUnion.2 ⟨k, t, h⟩
  have hct : (⋃ k : Γ, {r | ∃ t, k • d t = c r}).Countable := Set.countable_iUnion fun k => by
    apply Set.Subsingleton.countable
    rintro r ⟨t, ht⟩ r' ⟨t', ht'⟩
    by_contra hne
    exact hnc k _ _ _ _ hne ht ht'
  exact Set.not_countable_univ (hct.mono this)

lemma LH_symm {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {φ ψ : Γ → ZMod 2}
    {g h : Γ} {c d : ℝ → Half} {T S : ℝ} (H : LH φ h d S) (H' : LH ψ g c T)
    (hnc : ∀ (k : Γ) s s' t t', s ≠ s' → k • d t = c s → k • d t' = c s' → False) : φ g = ψ h := by
  have inj : ∀ {w : Γ} {e : ℝ → Half} {R : ℝ}, AxisOf w e R → ∀ a b, e a = e b → a = b := by
    intro w e R he a b h
    have := he.2.1 a b
    rw [h, distance_eq, dist_self] at this
    linarith [abs_eq_zero.1 this.symm]
  have hnc' : ∀ (k : Γ) s s' t t', s ≠ s' → k • c t = d s → k • c t' = d s' → False := by
    intro k s s' t t' hs h1 h2
    refine hnc k⁻¹ t t' s s' (fun h3 => hs (inj H.1 _ _ ?_)) (by rw [← h1, inv_smul_smul]) (by rw [← h2, inv_smul_smul])
    rw [← h1, ← h2, h3]
  obtain ⟨r, hr⟩ := generic_base hΓ hnc
  obtain ⟨r', hr'⟩ := generic_base hΓ hnc'
  have e1 := parity_count hΓ (LH_shift H r') (axis_shift r H'.1)
    (fun k s s' t t' hs h1 h2 => hnc k _ _ _ _ (fun h => hs (by linarith)) h1 h2)
    (fun k t => by try simp only [zero_add]
                   exact hr k _)
  have e2 := parity_count hΓ (LH_shift H' r) (axis_shift r' H.1)
    (fun k s s' t t' hs h1 h2 => hnc' k _ _ _ _ (fun h => hs (by linarith)) h1 h2)
    (fun k t => by try simp only [zero_add]
                   exact hr' k _)
  rw [e1, e2]
  congr 1
  rw [← Set.ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_image, Set.mem_setOf_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨h1, h2, h3⟩, rfl, rfl⟩
    exact ⟨h2, h1, orbit_symm h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b, a, ⟨h2, h1, orbit_symm h3⟩, rfl, rfl⟩

/-- a simple closed geodesic does not cross translates of its own line -/
lemma simple_zero {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {φ : Γ → ZMod 2}
    {A h : Γ} {α d : ℝ → Half} {T S : ℝ} (H : LH φ h d S) (hα : AxisOf A α T) (sα : SimpleClosed Γ α T)
    (hc : ∃ (k : Γ), ∀ t, ∃ t', d t = k • α t') : φ A = 0 := by
  obtain ⟨hd, -, -, n, hn, hz, fin, hφ⟩ := H
  obtain ⟨k0, hk0⟩ := hc
  rw [hφ A (α 0)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro q
  induction q using QuotientGroup.induction_on with
  | H k =>
    rw [sdq_mk, sdq_mk, sub_eq_zero]
    by_contra hne
    rw [hα.2.2] at hne
    obtain ⟨s, -, h1⟩ := seg_ivt (geo_smul hΓ k⁻¹ hα.2.1) n (sd_ne hne)
    obtain ⟨u, hu⟩ := (hz _).1 h1
    -- the line of `k⁻¹ α` is the line of `d`
    have hall : ∀ r, ∃ u, k⁻¹ • α r = d u := by
      obtain ⟨x, hx⟩ := hk0 u
      obtain ⟨m, hm, -⟩ := line_simple hΓ hα sα (h := k0⁻¹*k⁻¹) (u := s) (r := x) (by
        try simp only [] at hu
        rw [mul_smul, hu, hx, inv_smul_smul])
      have hkk : k⁻¹ = k0*A^m := by rw [← hm]; group
      obtain ⟨y0, hy0⟩ := hk0 0
      obtain ⟨y1, hy1⟩ := hk0 1
      obtain ⟨δ, c0, hδ, h5⟩ := two_points hd.2.1 (geo_smul hΓ k0 hα.2.1) (s := 0) (t := 1) (by norm_num) hy0 hy1
      intro r
      refine ⟨δ*(r+m*T-c0), ?_⟩
      rw [h5, hkk, mul_smul, axis_zpow hα]
      try simp only []
      congr 2
      rcases hδ with h | h <;> subst h <;> ring
    apply hne
    have z : ∀ r, bil n (emb (k⁻¹ • α r)) = 0 := fun r => (hz _).2 (hall r)
    unfold sd
    rw [z, z]

/-- Homotopy invariance: the crossing parity may be computed with ANY function `t` on `Γ/<h>` that differs from
the side function of the axis of `h` at finitely many cosets (e.g. the side function of a broken line). -/
lemma odd_of_side {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half}
    {S : ℝ} (hd : AxisOf h d S) (n : V3) (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x))
    (hz : ∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) (x0 : Half) (t : Γ ⧸ Subgroup.zpowers h → ZMod 2)
    (ht : {q | t q ≠ sdq h n hn x0 q}.Finite) :
    ∃ φ, LH φ h d S ∧ ∀ g, φ g = ∑ᶠ q, (t q - t (g⁻¹ • q)) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := line_hom' hΓ hd n hn hz
  refine ⟨φ, ⟨hd, h2, h4, n, hn, hz, h1, h3⟩, fun g => ?_⟩
  rw [h3 g x0]
  have hs : ∀ q, sdq h n hn (g • x0) q = sdq h n hn x0 (g⁻¹ • q) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      have : g⁻¹ • (k : Γ ⧸ Subgroup.zpowers h) = ((g⁻¹*k : Γ) : Γ ⧸ Subgroup.zpowers h) := rfl
      rw [this, sdq_mk, sdq_mk, mul_inv_rev, inv_inv, mul_smul]
  obtain ⟨e, he⟩ : ∃ e : Γ ⧸ Subgroup.zpowers h → ZMod 2, ∀ q, e q = t q - sdq h n hn x0 q := ⟨_, fun _ => rfl⟩
  have fe : (Function.support e).Finite := ht.subset fun q hq h' => hq (by rw [he, h', sub_self])
  have fe' : (Function.support fun q => e (g⁻¹ • q)).Finite := by
    refine (fe.image (fun q => g • q)).subset fun q hq => ⟨g⁻¹ • q, hq, smul_inv_smul g q⟩
  have f1 : (Function.support fun q => sdq h n hn x0 q - sdq h n hn (g • x0) q).Finite :=
    (h1 x0 (g • x0)).subset fun q hq h' => hq (by try simp only []
                                                  rw [h', sub_self])
  have e1 : ∑ᶠ q, e (g⁻¹ • q) = ∑ᶠ q, e q :=
    finsum_comp_equiv (MulAction.toPerm g⁻¹ : Equiv.Perm (Γ ⧸ Subgroup.zpowers h)) (f := e)
  have e2 : ∀ q, t q - t (g⁻¹ • q) = (sdq h n hn x0 q - sdq h n hn (g • x0) q) + (e q - e (g⁻¹ • q)) := by
    intro q; rw [he, he, hs]; ring
  rw [finsum_congr e2, finsum_add_distrib f1 ((fe.union fe').subset (Function.support_sub _ _)),
    finsum_sub_distrib fe fe', e1, sub_self, add_zero]

/-- every nontrivial element has an axis -/
lemma axis_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} (hh : h ≠ 1) :
    ∃ d S, AxisOf h d S := by
  obtain ⟨g, ⟨k, hk⟩, x, hx⟩ := min_disp hΓ {g | ∃ k, g = k*h*k⁻¹} ⟨h, 1, by simp⟩
    (fun j g ⟨k, hk⟩ => ⟨j*k, by rw [hk]; group⟩)
  have hg : g ≠ 1 := fun h1 => hh (by
    rw [h1] at hk
    have := congrArg (fun z => k⁻¹*z*k) hk
    simpa [mul_assoc] using this.symm)
  obtain ⟨c, hc, -⟩ := min_axis hΓ hg (fun y => hx g ⟨k, hk⟩ y)
  refine ⟨fun t => k⁻¹ • c t, _, hc.1, geo_smul hΓ _ hc.2.1, fun t => ?_⟩
  try simp only []
  rw [← hc.2.2, hk, ← mul_smul, ← mul_smul]; congr 1; group


/-- combinatorial core for `odd_exists`: a fixed-point-free involution of the sides `0,…,n-1` with no interlaced
pairs exchanges two adjacent sides -/
lemma innermost {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (h1 : ∀ i < n, f i < n) (h2 : ∀ i < n, f (f i) = i)
    (h3 : ∀ i < n, f i ≠ i) (h4 : ∀ i < n, ∀ j, i < j → j < f i → i < f j ∧ f j < f i) :
    ∃ i, i+1 < n ∧ f i = i+1 := by
  have hex : ∃ m, ∃ i < n, i < f i ∧ f i - i = m := by
    rcases lt_or_gt_of_ne (h3 0 hn) with h | h
    · omega
    · exact ⟨_, 0, hn, h, rfl⟩
  classical
  obtain ⟨i, hi, hlt, hm⟩ := Nat.find_spec hex
  have hmin := fun m (hm' : m < Nat.find hex) => Nat.find_min hex hm'
  have hfi := h1 i hi
  refine ⟨i, by omega, ?_⟩
  by_contra hne
  have a := h4 i hi (i+1) (by omega) (by omega)
  have hb := h3 (i+1) (by omega)
  exact hmin (f (i+1) - (i+1)) (by omega) ⟨i+1, by omega, by omega, rfl⟩

/-- Dirichlet cell -/
def Dir (Γ : Type*) [Group Γ] [MulAction Γ Half] (p : Half) : Set Half :=
  {x | ∀ g : Γ, distance x p ≤ distance x (g • p)}

lemma ball_compact (x : Half) (R : ℝ) : IsCompact {y : Half | distance y x ≤ R} := by
  have : {y : Half | distance y x ≤ R} = toH ⁻¹' (Metric.closedBall (toH x) R) := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_closedBall, distance_eq]
  rw [this, toH.isCompact_preimage]
  exact isCompact_closedBall _ _

lemma dir_cover {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (p x : Half) :
    ∃ g : Γ, g • x ∈ Dir Γ p := by
  have hfin : {g : Γ | distance (g • p) x ≤ distance p x}.Finite :=
    (hΓ.2.2.1 _ (ball_compact x (distance p x))).subset fun g hg => ⟨p, le_refl (distance p x), hg⟩
  obtain ⟨g, hg, hm⟩ := Finset.exists_min_image hfin.toFinset (fun g => distance (g • p) x)
    ⟨1, by simp⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hg hm
  have hall : ∀ k : Γ, distance (g • p) x ≤ distance (k • p) x := by
    intro k
    by_cases hk : distance (k • p) x ≤ distance p x
    · exact hm k hk
    · push Not at hk; linarith
  refine ⟨g⁻¹, fun k => ?_⟩
  have e1 := distance_smul g (hΓ.1 g) (g⁻¹ • x) p
  have e2 := distance_smul g (hΓ.1 g) (g⁻¹ • x) (k • p)
  rw [smul_inv_smul] at e1 e2
  rw [← e1, ← e2, dist_symm x, dist_symm x, ← mul_smul]
  exact hall _

/-- side pairing: the side of the cell facing `g p` is carried by `g⁻¹` to the side facing `g⁻¹ p` -/
lemma dir_pair {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {p x : Half} {g : Γ}
    (hx : x ∈ Dir Γ p) (hg : distance x p = distance x (g • p)) :
    g⁻¹ • x ∈ Dir Γ p ∧ distance (g⁻¹ • x) p = distance (g⁻¹ • x) (g⁻¹ • p) := by
  have e : ∀ y, distance (g⁻¹ • x) y = distance x (g • y) := fun y => by
    have := distance_smul g (hΓ.1 g) (g⁻¹ • x) y
    rw [smul_inv_smul] at this; exact this.symm
  refine ⟨fun k => ?_, ?_⟩
  · rw [e, e, ← hg, ← mul_smul]; exact hx _
  · rw [e, e, smul_inv_smul]; exact hg.symm

lemma dir_compact {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (p : Half) :
    IsCompact (Dir Γ p) := by
  have hc : ∀ q, Continuous fun x : Half => distance x q := fun q => by
    simp only [distance_eq]; exact toH.continuous.dist continuous_const
  have hcl : IsClosed (Dir Γ p) := by
    have : Dir Γ p = ⋂ g : Γ, {x | distance x p ≤ distance x (g • p)} := by ext x; simp [Dir]
    rw [this]
    exact isClosed_iInter fun g => isClosed_le (hc _) (hc _)
  obtain ⟨K, hK, hKc⟩ := hΓ.2.2.2
  obtain ⟨R, hR⟩ := (hK.image (hc p)).bddAbove
  refine (ball_compact p R).of_isClosed_subset hcl fun x hx => ?_
  obtain ⟨k, hk⟩ := hKc x
  have h1 := hR ⟨_, hk, rfl⟩
  have h2 := hx k⁻¹
  have h3 := distance_smul k (hΓ.1 k) x (k⁻¹ • p)
  rw [smul_inv_smul] at h3
  try simp only [] at h1
  show distance x p ≤ R
  linarith

/-- the cell has finitely many sides -/
lemma dir_finite {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (p : Half) :
    {g : Γ | ∃ x ∈ Dir Γ p, distance x p = distance x (g • p)}.Finite := by
  refine ((hΓ.2.2.1 _ (dir_compact hΓ p)).image fun g => g⁻¹).subset ?_
  rintro g ⟨x, hx, hg⟩
  exact ⟨g⁻¹, ⟨x, hx, (dir_pair hΓ hx hg).1⟩, inv_inv g⟩

lemma tri_bool : ∀ p1 p2 p3 q1 q2 q3 r1 r2 r3 : Bool,
    ¬(p1 = r1 ∧ p2 = r2 ∧ p3 = r3) → ¬(p1 = !r1 ∧ p2 = !r2 ∧ p3 = !r3) →
    ¬(q1 = r1 ∧ q2 = r2 ∧ q3 = r3) → ¬(q1 = !r1 ∧ q2 = !r2 ∧ q3 = !r3) →
    (p1 || p2 || p3) = true → (q1 || q2 || q3) = true →
    xor (p1 && p2 && p3) (q1 && q2 && q3) =
      xor (xor (xor p1 q1 && xor r2 r3) (xor p2 q2 && xor r3 r1)) (xor p3 q3 && xor r1 r2) := by
  intro p1 p2 p3 q1 q2 q3 r1 r2 r3
  cases p1 <;> cases p2 <;> cases p3 <;> cases r1 <;> cases r2 <;> cases r3 <;> revert q1 q2 q3 <;> decide

lemma sign_orth {a1 a2 a3 c1 c2 c3 : ℝ} (h : a1*c1+a2*c2+a3*c3 = 0) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    ¬(decide (0 < a1) = decide (0 < c1) ∧ decide (0 < a2) = decide (0 < c2) ∧ decide (0 < a3) = decide (0 < c3)) ∧
    ¬(decide (0 < a1) = !decide (0 < c1) ∧ decide (0 < a2) = !decide (0 < c2) ∧ decide (0 < a3) = !decide (0 < c3)) := by
  have pos : ∀ {a c : ℝ}, a ≠ 0 → c ≠ 0 → decide (0 < a) = decide (0 < c) → 0 < a*c := by
    intro a c ha hc h
    rw [decide_eq_decide] at h
    rcases lt_or_gt_of_ne ha with h1 | h1
    · rcases lt_or_gt_of_ne hc with h2 | h2
      · exact mul_pos_of_neg_of_neg h1 h2
      · linarith [h.2 h2]
    · exact mul_pos h1 (h.1 h1)
  have neg : ∀ {a c : ℝ}, a ≠ 0 → c ≠ 0 → decide (0 < a) = !decide (0 < c) → a*c < 0 := by
    intro a c ha hc h
    rw [← decide_not, decide_eq_decide] at h
    rcases lt_or_gt_of_ne ha with h1 | h1
    · rcases lt_or_gt_of_ne hc with h2 | h2
      · linarith [h.2 (by linarith)]
      · exact mul_neg_of_neg_of_pos h1 h2
    · rcases lt_or_gt_of_ne hc with h2 | h2
      · exact mul_neg_of_pos_of_neg h1 h2
      · exact absurd h2 (h.1 h1)
  constructor
  · rintro ⟨e1, e2, e3⟩
    linarith [pos ha1 hc1 e1, pos ha2 hc2 e2, pos ha3 hc3 e3]
  · rintro ⟨e1, e2, e3⟩
    linarith [neg ha1 hc1 e1, neg ha2 hc2 e2, neg ha3 hc3 e3]

/-- a generic segment crosses the boundary of a triangle an even number of times iff its ends are on the same side.
`a`, `b` are the barycentric coordinates of the ends of the segment. -/
lemma tri_parity {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ} (h1 : c1 = a2*b3-a3*b2) (h2 : c2 = a3*b1-a1*b3) (h3 : c3 = a1*b2-a2*b1)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) (ha : 0 < a1 ∨ 0 < a2 ∨ 0 < a3) (hb : 0 < b1 ∨ 0 < b2 ∨ 0 < b3) :
    xor (decide (0 < a1) && decide (0 < a2) && decide (0 < a3)) (decide (0 < b1) && decide (0 < b2) && decide (0 < b3)) =
      xor (xor (xor (decide (0 < a1)) (decide (0 < b1)) && xor (decide (0 < c2)) (decide (0 < c3)))
        (xor (decide (0 < a2)) (decide (0 < b2)) && xor (decide (0 < c3)) (decide (0 < c1))))
        (xor (decide (0 < a3)) (decide (0 < b3)) && xor (decide (0 < c1)) (decide (0 < c2))) := by
  obtain ⟨p, p'⟩ := sign_orth (a1 := a1) (a2 := a2) (a3 := a3) (by rw [h1, h2, h3]; ring) ha1 ha2 ha3 hc1 hc2 hc3
  obtain ⟨q, q'⟩ := sign_orth (a1 := b1) (a2 := b2) (a3 := b3) (by rw [h1, h2, h3]; ring) hb1 hb2 hb3 hc1 hc2 hc3
  exact tri_bool _ _ _ _ _ _ _ _ _ p p' q q' (by simpa [or_assoc] using ha) (by simpa [or_assoc] using hb)

/-- a side of the cell cannot be paired with an adjacent side through their common vertex -/
lemma vertex_free {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {p v : Half} {g : Γ}
    (hp : g • p ≠ p) : g • v ≠ v := fun h => hp (by rw [hΓ.2.1 g v h, one_smul])

open Real in
lemma planar_id (L1 L2 a b y : ℝ) : sin (b-y)*(L1*cos a+L2*sin a)+sin (y-a)*(L1*cos b+L2*sin b)
    = sin (b-a)*(L1*cos y+L2*sin y) := by
  simp only [sin_sub]; ring

open Real in
lemma planar_in {L1 L2 a b y : ℝ} (ha : 0 < L1*cos a+L2*sin a) (hb : L1*cos b+L2*sin b < 0) (h1 : a < y) (h2 : y < b)
    (h3 : b < a+2*π) :
    (0 ≤ L1*cos y+L2*sin y → 0 < sin (y-a)) ∧ (L1*cos y+L2*sin y < 0 → 0 < sin (b-y)) := by
  have hid := planar_id L1 L2 a b y
  constructor
  · intro hy
    by_contra hc
    have h4 : π ≤ y - a := by
      by_contra h; exact hc (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have h5 : 0 < sin (b-y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h6 : sin (b-a) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := b-a-π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    nlinarith [mul_pos h5 ha, mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (neg_nonneg.2 hb.le),
      mul_nonneg (neg_nonneg.2 h6.le) hy]
  · intro hy
    by_contra hc
    have h4 : π ≤ b - y := by
      by_contra h; exact hc (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have h5 : 0 < sin (y-a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h6 : sin (b-a) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := b-a-π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    nlinarith [mul_pos h5 (neg_pos.2 hb), mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) ha.le,
      mul_pos (neg_pos.2 h6) (neg_pos.2 hy)]

open Real in
lemma planar_out {L1 L2 a b y : ℝ} (ha : 0 < L1*cos a+L2*sin a) (hb : L1*cos b+L2*sin b < 0) (h1 : y < a) (h2 : a < b)
    (h3 : b < y+2*π) :
    (0 ≤ L1*cos y+L2*sin y → sin (y-a) < 0) ∧ (L1*cos y+L2*sin y < 0 → sin (b-y) < 0) := by
  have hid := planar_id L1 L2 a b y
  constructor
  · intro hy
    by_contra hc
    have h4 : π ≤ a - y := by
      by_contra h
      have := sin_pos_of_pos_of_lt_pi (x := a-y) (by linarith) (by linarith)
      rw [← neg_sub, sin_neg] at this; exact hc (by linarith)
    have h5 : 0 < sin (b-a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h6 : sin (b-y) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := b-y-π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    nlinarith [mul_pos (neg_pos.2 h6) ha, mul_nonneg (not_lt.1 hc) (neg_nonneg.2 hb.le),
      mul_nonneg h5.le hy]
  · intro hy
    by_contra hc
    have h4 : b - y ≤ π := by
      by_contra h
      have := sin_pos_of_pos_of_lt_pi (x := b-y-π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; exact hc (by linarith)
    have h5 : 0 < sin (b-a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h6 : sin (y-a) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := a-y) (by linarith) (by linarith)
      rw [← neg_sub, sin_neg] at this; linarith
    nlinarith [mul_pos (neg_pos.2 h6) (neg_pos.2 hb), mul_nonneg (not_lt.1 hc) ha.le,
      mul_pos h5 (neg_pos.2 hy)]

open Real in
/-- which side of a broken line a direction `y` lies on, in terms of the order of the angles -/
lemma planar {L1 L2 a b y : ℝ} (a1 : -π < a) (a2 : a ≤ π) (b1 : -π < b) (b2 : b ≤ π) (y1 : -π < y) (y2 : y ≤ π)
    (ha : 0 < L1*cos a+L2*sin a) (hb : L1*cos b+L2*sin b < 0) (hya : y ≠ a) (hyb : y ≠ b) :
    ((a < b ↔ (min a b < y ∧ y < max a b)) →
      (0 ≤ L1*cos y+L2*sin y → 0 < sin (y-a)) ∧ (L1*cos y+L2*sin y < 0 → 0 < sin (b-y))) ∧
    (¬ (a < b ↔ (min a b < y ∧ y < max a b)) →
      (0 ≤ L1*cos y+L2*sin y → sin (y-a) < 0) ∧ (L1*cos y+L2*sin y < 0 → sin (b-y) < 0)) := by
  have hb' : L1*cos (b+2*π)+L2*sin (b+2*π) < 0 := by rwa [cos_add_two_pi, sin_add_two_pi]
  rcases lt_trichotomy a b with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨h1, h2⟩ := H.1 h
      exact planar_in ha hb h1 h2 (by linarith)
    · rcases lt_or_gt_of_ne hya with h1 | h1
      · exact planar_out ha hb h1 h (by linarith)
      · have h2 : b < y := lt_of_le_of_ne (not_lt.1 fun h2 => H ⟨fun _ => ⟨h1, h2⟩, fun _ => h⟩) hyb.symm
        have := planar_out (y := y-2*π) ha hb (by linarith) h (by linarith)
        rw [cos_sub_two_pi, sin_sub_two_pi, show y-2*π-a = y-a-2*π by ring, sin_sub_two_pi,
          show b-(y-2*π) = b-y+2*π by ring, sin_add_two_pi] at this
        exact this
  · subst h; linarith
  · rw [min_eq_right h.le, max_eq_left h.le]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · have H' : ¬ (b < y ∧ y < a) := fun h' => absurd (H.2 h') (by linarith [h] : ¬ a < b)
      rcases lt_or_gt_of_ne hyb with h1 | h1
      · have := planar_in (y := y+2*π) ha hb' (by linarith) (by linarith) (by linarith)
        rw [cos_add_two_pi, sin_add_two_pi, show y+2*π-a = y-a+2*π by ring, sin_add_two_pi,
          show b+2*π-(y+2*π) = b-y by ring] at this
        exact this
      · have h2 : a < y := lt_of_le_of_ne (not_lt.1 fun h2 => H' ⟨h1, h2⟩) hya.symm
        have := planar_in (y := y) ha hb' h2 (by linarith) (by linarith)
        rw [show b+2*π-y = b-y+2*π by ring, sin_add_two_pi] at this
        exact this
    · have H' : (b < y ∧ y < a) := by
        by_contra h'; exact H ⟨fun h2 => by linarith, fun h2 => absurd h2 h'⟩
      have := planar_out (y := y) ha hb' H'.2 (by linarith) (by linarith [H'.1])
      rw [show b+2*π-y = b-y+2*π by ring, sin_add_two_pi] at this
      exact this

open Real in
/-- height above the broken line, in coordinates adapted to the axis -/
noncomputable def Ph (q c a b y : ℝ) : ℝ :=
  y - c/(q+1)*(√(a*b)*(q^(Int.fract (log (a/b)/(2*log q))) + q^(1-Int.fract (log (a/b)/(2*log q)))))

open Real in
lemma Ph_eq {q c a b y : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) :
    ∃ k : ℤ, q^(2*k)*b ≤ a ∧ a < q^(2*k+2)*b ∧ Ph q c a b y = y - c/(q+1)*(q^(-k)*a+q^(k+1)*b) := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < log q := log_pos hq
  obtain ⟨l, hl'⟩ : ∃ l, l = log (a/b)/(2*log q) := ⟨_, rfl⟩
  have hab : a = q^(2*l)*b := by
    rw [rpow_def_of_pos hq0, hl', show log q * (2*(log (a/b)/(2*log q))) = log (a/b) by field_simp, exp_log (by positivity)]
    field_simp
  refine ⟨⌊l⌋, ?_, ?_, ?_⟩
  · conv_rhs => rw [hab]
    rw [← rpow_intCast]
    gcongr
    · exact hq.le
    · push_cast; linarith [Int.floor_le l]
  · conv_lhs => rw [hab]
    rw [← rpow_intCast]
    refine mul_lt_mul_of_pos_right (rpow_lt_rpow_of_exponent_lt hq ?_) hb
    push_cast; linarith [Int.lt_floor_add_one l]
  · unfold Ph
    rw [← hl']
    have hs : √(a*b) = q^l*b := by
      rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      rw [hab, show q^(2*l) = q^l*q^l by rw [← rpow_add hq0]; ring_nf]; ring
    have e1 : √(a*b)*q^(Int.fract l) = q^(-⌊l⌋)*a := by
      rw [hs, hab, ← rpow_intCast, Int.fract, show q^l*b*q^(l-(⌊l⌋:ℝ)) = q^l*q^(l-(⌊l⌋:ℝ))*b by ring, ← rpow_add hq0,
        ← mul_assoc, ← rpow_add hq0]
      push_cast; ring_nf
    have e2 : √(a*b)*q^(1-Int.fract l) = q^(⌊l⌋+1)*b := by
      rw [hs, ← rpow_intCast, Int.fract, show q^l*b*q^(1-(l-(⌊l⌋:ℝ))) = q^l*q^(1-(l-(⌊l⌋:ℝ)))*b by ring, ← rpow_add hq0]
      push_cast; ring_nf
    rw [mul_add, e1, e2]

/-- height is bounded by that of the vertices -/
lemma strip_bound {q a b : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) {k : ℤ} (h1 : q^(2*k)*b ≤ a) (h2 : a < q^(2*k+2)*b) :
    0 < q^(-k)*a+q^(k+1)*b ∧ (q^(-k)*a+q^(k+1)*b)^2 ≤ (q+1)^2*(a*b) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = q^k := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have e1 : q^(2*k) = z^2 := by rw [hz, mul_comm, zpow_mul]; norm_cast
  have e2 : q^(2*k+2) = z^2*q^2 := by rw [zpow_add₀ hq0.ne', e1]; norm_cast
  rw [e1] at h1; rw [e2] at h2
  rw [zpow_neg, zpow_add_one₀ hq0.ne', ← hz]
  refine ⟨by positivity, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, a = z*A := ⟨a/z, by field_simp⟩
  obtain ⟨B, hB⟩ : ∃ B, B = z*b := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have k1 : B ≤ A := by
    apply le_of_mul_le_mul_left _ hz0; rw [← hA, hB]; linarith
  have k2 : A < q^2*B := by
    apply lt_of_mul_lt_mul_left _ hz0.le; rw [← hA, hB]; linarith
  rw [show z⁻¹*a+z*q*b = A+q*B by rw [hA, hB]; field_simp, show a*b = A*B by rw [hA, hB]; ring]
  nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2.le)]

open Real in
lemma Ph_cont {q c : ℝ} (hq : 1 < q) {a b y : ℝ → ℝ} {s : Set ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hy : ContinuousOn y s)
    (ha0 : ∀ t ∈ s, 0 < a t) (hb0 : ∀ t ∈ s, 0 < b t) : ContinuousOn (fun t => Ph q c (a t) (b t) (y t)) s := by
  have hq0 : 0 < q := by linarith
  have h1 : Continuous ((fun u : ℝ => q^u + q^(1-u)) ∘ Int.fract) := by
    apply ContinuousOn.comp_fract''
    · apply Continuous.continuousOn
      exact (continuous_const.rpow continuous_id (fun _ => Or.inl hq0.ne')).add
        (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ => Or.inl hq0.ne'))
    · simp [add_comm]
  have h2 : ContinuousOn (fun t => log (a t/b t)/(2*log q)) s :=
    ((ha.div hb fun t ht => (hb0 t ht).ne').log fun t ht => (div_pos (ha0 t ht) (hb0 t ht)).ne').div_const _
  have h3 := h1.comp_continuousOn h2
  unfold Ph
  exact hy.sub (continuousOn_const.mul ((ha.mul hb).sqrt.mul h3))

/-- uniqueness of the strip -/
lemma strip_unique {q a b : ℝ} (hq : 1 < q) (hb : 0 < b) {k j : ℤ} (h1 : q^(2*k)*b ≤ a) (h2 : a < q^(2*k+2)*b)
    (h3 : q^(2*j)*b ≤ a) (h4 : a < q^(2*j+2)*b) : k = j := by
  have e1 := lt_of_mul_lt_mul_right (h1.trans_lt h4) hb.le
  have e2 := lt_of_mul_lt_mul_right (h3.trans_lt h2) hb.le
  rw [zpow_lt_zpow_iff_right₀ hq] at e1 e2
  omega

lemma Ph_eq' {q c a b y : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) {k : ℤ} (h1 : q^(2*k)*b ≤ a) (h2 : a < q^(2*k+2)*b) :
    Ph q c a b y = y - c/(q+1)*(q^(-k)*a+q^(k+1)*b) := by
  obtain ⟨j, h3, h4, h5⟩ := Ph_eq (c := c) (y := y) hq ha hb
  rw [strip_unique hq hb h1 h2 h3 h4]; exact h5

/-- invariance under the translation -/
lemma Ph_inv {q c a b y : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) : Ph q c (q*a) (q⁻¹*b) y = Ph q c a b y := by
  have hq0 : 0 < q := by linarith
  obtain ⟨j, h3, h4, h5⟩ := Ph_eq (c := c) (y := y) hq ha hb
  rw [h5, Ph_eq' (k := j+1) hq (by positivity) (by positivity)]
  · rw [show -(j+1) = -j-1 by ring, zpow_sub_one₀ hq0.ne', zpow_add_one₀ hq0.ne' (j+1)]
    field_simp
  · rw [show 2*(j+1) = 2*j+1+1 by ring, zpow_add_one₀ hq0.ne', zpow_add_one₀ hq0.ne']
    calc _ = q*(q^(2*j)*b) := by field_simp
      _ ≤ _ := by gcongr
  · rw [show 2*(j+1)+2 = 2*j+2+1+1 by ring, zpow_add_one₀ hq0.ne', zpow_add_one₀ hq0.ne']
    calc _ < q*(q^(2*j+2)*b) := by gcongr
      _ = _ := by field_simp

/-- zero set of the height: the segments of the broken line -/
lemma Ph_zero {q c a b y : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) (h : Ph q c a b y = 0) :
    ∃ (k : ℤ) (σ τ : ℝ), 0 ≤ σ ∧ 0 ≤ τ ∧ a = σ*q^k+τ*q^(k+1) ∧ b = σ*q^(-k)+τ*q^(-(k+1)) ∧ y = σ*c+τ*c := by
  have hq0 : 0 < q := by linarith
  obtain ⟨k, h1, h2, h3⟩ := Ph_eq (c := c) (y := y) hq ha hb
  rw [h] at h3
  obtain ⟨z, hz⟩ : ∃ z, z = q^k := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have e1 : q^(2*k) = z^2 := by rw [hz, mul_comm, zpow_mul]; norm_cast
  have e2 : q^(2*k+2) = z^2*q^2 := by rw [zpow_add₀ hq0.ne', e1]; norm_cast
  rw [e1] at h1; rw [e2] at h2
  rw [zpow_neg, zpow_add_one₀ hq0.ne', ← hz] at h3
  have hD : 0 < q^2-1 := by nlinarith
  refine ⟨k, (b*z*q^2-a/z)/(q^2-1), (q*(a/z-b*z))/(q^2-1), ?_, ?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ hD.le
    rw [sub_nonneg, div_le_iff₀ hz0]; nlinarith
  · apply div_nonneg (mul_nonneg hq0.le _) hD.le
    rw [sub_nonneg, le_div_iff₀ hz0]; nlinarith
  · rw [zpow_add_one₀ hq0.ne', ← hz]; field_simp; ring
  · rw [neg_add, ← sub_eq_add_neg, zpow_sub_one₀ hq0.ne', zpow_neg, ← hz]; field_simp; ring
  · have h4 : y = c/(q+1)*(z⁻¹*a+z*q*b) := by linarith
    have hq1 : q^2-1 = (q-1)*(q+1) := by ring
    have hq2 : q-1 ≠ 0 := by linarith
    rw [h4, hq1]; field_simp; ring

/-- coordinates adapted to the axis of `h` and normalised at `p` -/
lemma frame {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half} {T : ℝ}
    (hd : AxisOf h d T) (p : Half) : ∃ (N N' n : V3) (q e : ℝ), 1 < q ∧ 0 < e ∧
      (∀ x, 0 < bil N (emb x)) ∧ (∀ x, 0 < bil N' (emb x)) ∧ bil N (emb p) = 1 ∧ bil N' (emb p) = 1 ∧
      (∀ x, bil N (emb (h • x)) = q * bil N (emb x)) ∧ (∀ x, bil N' (emb (h • x)) = q⁻¹ * bil N' (emb x)) ∧
      (∀ x, bil n (emb (h • x)) = bil n (emb x)) ∧ (∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) ∧
      (∀ X Y : V3, bil N X = bil N Y → bil N' X = bil N' Y → bil n X = bil n Y → X = Y) ∧
      (∀ X : V3, bil N X * bil N' X = e*(bil X X + (bil n X)^2)) ∧
      (∃ (m : Half) (r r' : ℝ), ∀ X, bil (emb m) X = r * bil N X + r' * bil N' X) ∧
      bil N n = 0 ∧ bil N' n = 0 ∧ bil n n = -1 := by
  obtain ⟨v1, v2, u1, u2, κ, h1, h2, h3, h4⟩ := axis_mat (hΓ.1 h) hd
  have hk : κ*κ⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = κ⁻¹ := ⟨_, rfl⟩
  have hκ : 0 < κ := by linarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hpos : ∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) → ∀ x, 0 < bil (vv a b) (emb x) := by
    intro a b hab x
    have hy : 0 < x.val.2 := x.property
    have : bil (vv a b) (emb x) = ((b*x.val.1-a)^2+(b*x.val.2)^2)/(2*x.val.2) := by
      unfold bil vv emb; field_simp; ring
    rw [this]
    apply div_pos _ (by positivity)
    by_cases hb : b = 0
    · have : a ≠ 0 := by tauto
      subst hb; simp; positivity
    · positivity
  have pv : ∀ x, 0 < bil (vv v1 v2) (emb x) := hpos _ _ (by
    by_contra hc; push Not at hc; rw [hc.1, hc.2] at h1; norm_num at h1)
  have pu : ∀ x, 0 < bil (vv u1 u2) (emb x) := hpos _ _ (by
    by_contra hc; push Not at hc; rw [hc.1, hc.2] at h1; norm_num at h1)
  have hD : (κ*v1*u2-ν*u1*v2)*(ν*u2*v1-κ*v2*u1)-((ν-κ)*v1*u1)*((κ-ν)*v2*u2) = 1 := by
    rw [← hν] at hk
    linear_combination (v1*u2-v2*u1)^2*hk + (v1*u2-v2*u1+1)*h1
  have key : ∀ a b x, bil (vv ((κ*v1*u2-ν*u1*v2)*a+((ν-κ)*v1*u1)*b) (((κ-ν)*v2*u2)*a+(ν*u2*v1-κ*v2*u1)*b)) (emb (h • x))
      = bil (vv a b) (emb x) := by
    intro a b x
    rw [h4, ← hν, ← actM_vv, actM_bil hD]
  have ev : ∀ x, bil (vv v1 v2) (emb (h • x)) = ν^2 * bil (vv v1 v2) (emb x) := by
    intro x
    rw [← key v1 v2 x, show (κ*v1*u2-ν*u1*v2)*v1+((ν-κ)*v1*u1)*v2 = κ*v1 by linear_combination κ*v1*h1,
      show ((κ-ν)*v2*u2)*v1+(ν*u2*v1-κ*v2*u1)*v2 = κ*v2 by linear_combination κ*v2*h1]
    rw [← hν] at hk
    have : bil (vv (κ*v1) (κ*v2)) (emb (h • x)) = κ^2 * bil (vv v1 v2) (emb (h • x)) := by unfold bil vv; ring
    rw [this]; linear_combination (-(κ*ν)-1)*bil (vv v1 v2) (emb (h • x))*hk
  have eu : ∀ x, bil (vv u1 u2) (emb (h • x)) = κ^2 * bil (vv u1 u2) (emb x) := by
    intro x
    rw [← key u1 u2 x, show (κ*v1*u2-ν*u1*v2)*u1+((ν-κ)*v1*u1)*u2 = ν*u1 by linear_combination ν*u1*h1,
      show ((κ-ν)*v2*u2)*u1+(ν*u2*v1-κ*v2*u1)*u2 = ν*u2 by linear_combination ν*u2*h1]
    rw [← hν] at hk
    have : bil (vv (ν*u1) (ν*u2)) (emb (h • x)) = ν^2 * bil (vv u1 u2) (emb (h • x)) := by unfold bil vv; ring
    rw [this]; linear_combination (-(κ*ν)-1)*bil (vv u1 u2) (emb (h • x))*hk
  obtain ⟨A, hA⟩ : ∃ A, A = bil (vv u1 u2) (emb p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = bil (vv v1 v2) (emb p) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact pu p
  have hB0 : 0 < B := by rw [hB]; exact pv p
  have hdet : (v1*u2-v2*u1)^2 = 1 := by rw [h1]; norm_num
  refine ⟨A⁻¹ • vv u1 u2, B⁻¹ • vv v1 v2, (2*(v2*u2), v1*u2+v2*u1, 2*(v1*u1)), κ^2, A⁻¹*B⁻¹/4, by nlinarith, by positivity,
    fun x => ?_, fun x => ?_, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, side_vec h1 h3, ?_, ?_, ⟨d 0, A, B, ?_⟩, ?_, ?_, ?_⟩
  · rw [bil_smul_left]; exact mul_pos (by positivity) (pu x)
  · rw [bil_smul_left]; exact mul_pos (by positivity) (pv x)
  · rw [bil_smul_left, ← hA]; field_simp
  · rw [bil_smul_left, ← hB]; field_simp
  · rw [bil_smul_left, bil_smul_left, eu]; ring
  · rw [bil_smul_left, bil_smul_left, ev, hν]; ring
  · rw [h4, ← hν, actM_apply]
    obtain ⟨X, hX⟩ : ∃ X, X = emb x := ⟨_, rfl⟩
    rw [← hX]
    unfold bil
    simp only []
    linear_combination (v2*u2*X.2.2 - (v1*u2+v2*u1)*X.2.1 + v1*u1*X.1)*hD
  · intro X Y e1 e2 e3
    rw [bil_smul_left, bil_smul_left] at e1 e2
    have e1 := mul_left_cancel₀ (by positivity) e1
    have e2 := mul_left_cancel₀ (by positivity) e2
    unfold bil vv at e1 e2
    unfold bil at e3
    simp only [] at e1 e2 e3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination 2*v2^2*e1 + 2*u2^2*e2 - 2*v2*u2*e3 - (X.1-Y.1)*hdet
    · linear_combination 2*v1*v2*e1 + 2*u1*u2*e2 - (v1*u2+v2*u1)*e3 - (X.2.1-Y.2.1)*hdet
    · linear_combination 2*v1^2*e1 + 2*u1^2*e2 - 2*v1*u1*e3 - (X.2.2-Y.2.2)*hdet
  · intro X
    rw [bil_smul_left, bil_smul_left]
    have : bil (vv u1 u2) X * bil (vv v1 v2) X = (bil X X * (v1*u2-v2*u1)^2 + (bil (2*(v2*u2), v1*u2+v2*u1, 2*(v1*u1)) X)^2)/4 := by
      unfold bil vv; simp only []; ring
    rw [hdet] at this
    linear_combination A⁻¹*B⁻¹*this
  · intro X
    rw [h3, bil_smul_left, bil_smul_left, bil_add_left, bil_smul_left, bil_smul_left]
    simp only [neg_zero, Real.exp_zero]
    field_simp
    ring
  · rw [bil_smul_left]; unfold bil vv; simp only []; ring
  · rw [bil_smul_left]; unfold bil vv; simp only []; ring
  · unfold bil; simp only []; linear_combination -hdet

structure AxFrame {Γ : Type*} [Group Γ] [MulAction Γ Half] (h : Γ) (p : Half) (d : ℝ → Half) (N N' n : V3) (q e : ℝ) : Prop where
  hq : 1 < q
  he : 0 < e
  pN : ∀ x, 0 < bil N (emb x)
  pN' : ∀ x, 0 < bil N' (emb x)
  N1 : bil N (emb p) = 1
  N1' : bil N' (emb p) = 1
  hN : ∀ x, bil N (emb (h • x)) = q * bil N (emb x)
  hN' : ∀ x, bil N' (emb (h • x)) = q⁻¹ * bil N' (emb x)
  hn : ∀ x, bil n (emb (h • x)) = bil n (emb x)
  hz : ∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t
  inj : ∀ X Y : V3, bil N X = bil N Y → bil N' X = bil N' Y → bil n X = bil n Y → X = Y
  prod : ∀ X : V3, bil N X * bil N' X = e*(bil X X + (bil n X)^2)
  ball : ∃ (m : Half) (r r' : ℝ), ∀ X, bil (emb m) X = r * bil N X + r' * bil N' X
  Nn : bil N n = 0
  Nn' : bil N' n = 0
  nn : bil n n = -1

lemma frm_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {d : ℝ → Half} {T : ℝ}
    (hd : AxisOf h d T) (p : Half) : ∃ (N N' n : V3) (q e : ℝ), AxFrame h p d N N' n q e := by
  obtain ⟨N, N', n, q, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := frame hΓ hd p
  exact ⟨N, N', n, q, e, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩⟩

/-- height of a vector over the broken line -/
noncomputable def HF (N N' n : V3) (q c : ℝ) (X : V3) : ℝ := Ph q c (bil N X) (bil N' X) (bil n X)

lemma frm_zpow {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half} {N N' n : V3} {q e : ℝ}
    (F : AxFrame h p d N N' n q e) (k : ℤ) : ∀ x : Half, bil N (emb (h^k • x)) = q^k * bil N (emb x) ∧
      bil N' (emb (h^k • x)) = q^(-k) * bil N' (emb x) ∧ bil n (emb (h^k • x)) = bil n (emb x) := by
  have hq0 : q ≠ 0 := by have := F.hq; linarith
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [zpow_add_one, mul_smul]
    obtain ⟨a, b, c⟩ := ih (h • x)
    rw [a, b, c, F.hN, F.hN', F.hn, neg_add, ← sub_eq_add_neg, zpow_add_one₀ hq0, zpow_sub_one₀ hq0]
    exact ⟨by ring, by ring, rfl⟩
  | pred m ih =>
    intro x
    rw [zpow_sub_one, mul_smul]
    obtain ⟨a, b, c⟩ := ih (h⁻¹ • x)
    have a' := F.hN (h⁻¹ • x)
    have b' := F.hN' (h⁻¹ • x)
    have c' := F.hn (h⁻¹ • x)
    rw [smul_inv_smul] at a' b' c'
    rw [a, b, c, a', b', c', neg_sub, sub_neg_eq_add, zpow_sub_one₀ hq0, neg_neg, add_comm (1:ℤ), zpow_add_one₀ hq0]
    refine ⟨by field_simp, by field_simp, rfl⟩

lemma HF_zpow {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half} {N N' n : V3} {q e : ℝ}
    (F : AxFrame h p d N N' n q e) (c : ℝ) (k : ℤ) : ∀ x : Half, HF N N' n q c (emb (h^k • x)) = HF N N' n q c (emb x) := by
  have h1 : ∀ x : Half, HF N N' n q c (emb (h • x)) = HF N N' n q c (emb x) := fun x => by
    unfold HF; rw [F.hN, F.hN', F.hn, Ph_inv F.hq (F.pN x) (F.pN' x)]
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ m ih => intro x; rw [zpow_add_one, mul_smul, ih, h1]
  | pred m ih =>
    intro x
    rw [zpow_sub_one, mul_smul, ih]
    have := h1 (h⁻¹ • x)
    rw [smul_inv_smul] at this; exact this.symm

lemma HF_zero {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half} {N N' n : V3} {q e : ℝ}
    (F : AxFrame h p d N N' n q e) {X : V3} (h1 : 0 < bil N X) (h2 : 0 < bil N' X) (h0 : HF N N' n q (bil n (emb p)) X = 0) :
    ∃ (k : ℤ) (σ τ : ℝ), 0 ≤ σ ∧ 0 ≤ τ ∧ X = σ • emb (h^k • p) + τ • emb (h^(k+1) • p) := by
  obtain ⟨k, σ, τ, hσ, hτ, a, b, c⟩ := Ph_zero F.hq h1 h2 h0
  refine ⟨k, σ, τ, hσ, hτ, F.inj _ _ ?_ ?_ ?_⟩
  · rw [bil_add_right, bil_smul_right, bil_smul_right, (frm_zpow F _ p).1, (frm_zpow F _ p).1, F.N1, a]; ring
  · rw [bil_add_right, bil_smul_right, bil_smul_right, (frm_zpow F _ p).2.1, (frm_zpow F _ p).2.1, F.N1', b]; ring
  · rw [bil_add_right, bil_smul_right, bil_smul_right, (frm_zpow F _ p).2.2, (frm_zpow F _ p).2.2, c]

/-- strict Gabriel neighbours of `p` in its orbit -/
def Gab {Γ : Type*} [Group Γ] [MulAction Γ Half] (p : Half) (g : Γ) : Prop :=
  g ≠ 1 ∧ ∀ k : Γ, k ≠ 1 → k ≠ g → 1 + bil (emb p) (emb (g • p)) < bil (emb (k • p)) (emb p + emb (g • p))

lemma bil_act {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (g : Γ) (x y : Half) :
    bil (emb (g • x)) (emb (g • y)) = bil (emb x) (emb y) := by
  rw [bil_emb, bil_emb, distance_smul g (hΓ.1 g)]

lemma bil_one (x : Half) : bil (emb x) (emb x) = 1 := by
  rw [bil_emb, distance_eq, dist_self, Real.cosh_zero]

lemma bil_ge (x y : Half) : 1 ≤ bil (emb x) (emb y) := by rw [bil_emb]; exact Real.one_le_cosh _

lemma bil_gt {x y : Half} (h : x ≠ y) : 1 < bil (emb x) (emb y) := by
  rw [bil_emb, Real.one_lt_cosh, distance_eq]
  exact dist_ne_zero.2 fun h' => h (toH.injective h')

lemma gab_edge {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {p : Half} {g : Γ} (hg : Gab p g)
    (j : Γ) : (∀ k : Γ, k ≠ j → k ≠ j*g → 1 + bil (emb (j • p)) (emb ((j*g) • p)) <
        bil (emb (k • p)) (emb (j • p) + emb ((j*g) • p))) ∧
      ∀ k : Γ, 1 + bil (emb (j • p)) (emb ((j*g) • p)) ≤ bil (emb (k • p)) (emb (j • p) + emb ((j*g) • p)) := by
  have key : ∀ k : Γ, k ≠ j → k ≠ j*g → 1 + bil (emb (j • p)) (emb ((j*g) • p)) <
        bil (emb (k • p)) (emb (j • p) + emb ((j*g) • p)) := by
    intro k h1 h2
    have := hg.2 (j⁻¹*k) (fun h => h1 (inv_mul_eq_one.1 h).symm) (fun h => h2 (by rw [← h]; group))
    rw [bil_add_right] at this ⊢
    have e1 := bil_act hΓ j ((j⁻¹*k) • p) p
    have e2 := bil_act hΓ j ((j⁻¹*k) • p) (g • p)
    have e3 := bil_act hΓ j p (g • p)
    rw [← mul_smul, mul_inv_cancel_left] at e1 e2
    rw [← mul_smul] at e2 e3
    rw [e1, e2, e3]; exact this
  refine ⟨key, fun k => ?_⟩
  by_cases h1 : k = j
  · subst h1; rw [bil_add_right, bil_one]
  by_cases h2 : k = j*g
  · subst h2; rw [bil_add_right, bil_one, bil_comm, add_comm]
  exact (key k h1 h2).le

lemma gab_inv {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {p : Half} {g : Γ} (hg : Gab p g) :
    Gab p g⁻¹ := by
  refine ⟨inv_ne_one.2 hg.1, fun k h1 h2 => ?_⟩
  have := (gab_edge hΓ hg g⁻¹).1 k h2 (by simpa using h1)
  rw [inv_mul_cancel, one_smul, add_comm (emb _), bil_comm (emb _) (emb p)] at this
  exact this

/-- edges of the Gabriel graph do not cross -/
lemma noncross {A B C D : V3} {σ τ u v : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hv : 0 < v)
    (hX : u • C + v • D = σ • A + τ • B) (hAA : bil A A = 1) (hBB : bil B B = 1) (hCC : bil C C = 1) (hDD : bil D D = 1)
    (hAB : 1 ≤ bil A B) (hCD : 1 ≤ bil C D)
    (h1 : 1 + bil A B ≤ bil C (A+B)) (h2 : 1 + bil A B < bil D (A+B))
    (h3 : 1 + bil C D ≤ bil A (C+D)) (h4 : 1 + bil C D ≤ bil B (C+D)) : False := by
  have e1 := congrArg (fun Z => bil Z (A+B)) hX
  have e2 := congrArg (fun Z => bil Z (C+D)) hX
  simp only [bil_add_left, bil_smul_left] at e1 e2
  have a1 : bil A (A+B) = 1 + bil A B := by rw [bil_add_right, hAA]
  have a2 : bil B (A+B) = 1 + bil A B := by rw [bil_add_right, hBB, bil_comm B A, add_comm]
  have a3 : bil C (C+D) = 1 + bil C D := by rw [bil_add_right, hCC]
  have a4 : bil D (C+D) = 1 + bil C D := by rw [bil_add_right, hDD, bil_comm D C, add_comm]
  rw [a1, a2] at e1
  rw [a3, a4] at e2
  have k1 : (u+v)*(1 + bil A B) < (σ+τ)*(1 + bil A B) := by nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_lt_mul_of_pos_left h2 hv]
  have k2 : (σ+τ)*(1 + bil C D) ≤ (u+v)*(1 + bil C D) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hσ, mul_le_mul_of_nonneg_left h4 hτ]
  have := lt_of_mul_lt_mul_right k1 (by linarith)
  have := le_of_mul_le_mul_right k2 (by linarith)
  linarith

/-- the height does not vanish on an edge, except possibly at an end on the broken line -/
lemma edge_ne {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (hh : Gab p h) {g : Γ} (hg : Gab p g) {j : Γ}
    (hj : ∀ k : ℤ, j*g ≠ h^k) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    HF N N' n q (bil n (emb p)) ((1-t) • emb (j • p) + t • emb ((j*g) • p)) ≠ 0 := by
  intro hz
  obtain ⟨k, σ, τ, hσ, hτ, hX⟩ := HF_zero F
    (by rw [bil_add_right, bil_smul_right, bil_smul_right]
        have := mul_nonneg (sub_nonneg.2 h1) (F.pN (j • p)).le
        have := mul_pos h0 (F.pN ((j*g) • p)); linarith)
    (by rw [bil_add_right, bil_smul_right, bil_smul_right]
        have := mul_nonneg (sub_nonneg.2 h1) (F.pN' (j • p)).le
        have := mul_pos h0 (F.pN' ((j*g) • p)); linarith) hz
  have E1 := gab_edge hΓ hh (h^k)
  have E2 := gab_edge hΓ hg j
  rw [← zpow_add_one] at E1
  exact noncross hσ hτ (sub_nonneg.2 h1) h0 hX (bil_one _) (bil_one _) (bil_one _) (bil_one _) (bil_ge _ _) (bil_ge _ _)
    (E1.2 _) (E1.1 _ (hj _) (hj _)) (E2.2 _) (E2.2 _)

lemma ivt_sign {f : ℝ → ℝ} {s : ℝ} (hs : s ≤ 1) (hf : ContinuousOn f (Set.Icc s 1)) (h0 : ∀ t ∈ Set.Icc s 1, f t ≠ 0) :
    0 < f s ↔ 0 < f 1 := by
  have m1 : s ∈ Set.Icc s 1 := ⟨le_rfl, hs⟩
  have m2 : (1:ℝ) ∈ Set.Icc s 1 := ⟨hs, le_rfl⟩
  constructor
  · intro h
    by_contra hc
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hs hf ⟨not_lt.1 hc, h.le⟩
    exact h0 t ht e
  · intro h
    by_contra hc
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hs hf ⟨not_lt.1 hc, h.le⟩
    exact h0 t ht e

lemma HF_cont {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (c : ℝ) (x y : Half) :
    ContinuousOn (fun t : ℝ => HF N N' n q c ((1-t) • emb x + t • emb y)) (Set.Icc 0 1) := by
  have hc : ∀ M : V3, Continuous fun t : ℝ => bil M ((1-t) • emb x + t • emb y) := fun M => by
    simp only [bil_add_right, bil_smul_right]; fun_prop
  have hp : ∀ M : V3, (∀ x, 0 < bil M (emb x)) → ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < bil M ((1-t) • emb x + t • emb y) := by
    intro M hM t ht
    rw [bil_add_right, bil_smul_right, bil_smul_right]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa using hM x
    · have := mul_nonneg (sub_nonneg.2 ht.2) (hM x).le
      have := mul_pos h (hM y); linarith
  unfold HF
  exact Ph_cont F.hq (hc N).continuousOn (hc N').continuousOn (hc n).continuousOn (hp N F.pN) (hp N' F.pN')

/-- both ends of an edge not touching the broken line are on the same side -/
lemma edge_same {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (hh : Gab p h) {g : Γ} (hg : Gab p g) {j : Γ}
    (hj : ∀ k : ℤ, j ≠ h^k) (hj' : ∀ k : ℤ, j*g ≠ h^k) :
    0 < HF N N' n q (bil n (emb p)) (emb (j • p)) ↔ 0 < HF N N' n q (bil n (emb p)) (emb ((j*g) • p)) := by
  have := ivt_sign zero_le_one (HF_cont F (bil n (emb p)) (j • p) ((j*g) • p)) (by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · have := edge_ne hΓ F hh (gab_inv hΓ hg) (j := j*g) (by rwa [mul_inv_cancel_right]) one_pos le_rfl
      rw [mul_inv_cancel_right] at this
      rw [← h]; simpa using this
    · exact edge_ne hΓ F hh hg hj' h ht.2)
  simpa using this

/-- side of a neighbour of `p`, read off at `p` -/
lemma edge_local {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (hh : Gab p h) {g : Γ} (hg : Gab p g)
    (hj' : ∀ k : ℤ, g ≠ h^k) {a b y c : ℝ} (ha : a = bil N (emb (g • p))) (hb : b = bil N' (emb (g • p)))
    (hy : y = bil n (emb (g • p))) (hc : c = bil n (emb p)) :
    (b ≤ a → y - c/(q+1)*(a+q*b) ≠ 0 ∧ (0 < HF N N' n q c (emb (g • p)) ↔ 0 < y - c/(q+1)*(a+q*b))) ∧
    (a < b → y - c/(q+1)*(q*a+b) ≠ 0 ∧ (0 < HF N N' n q c (emb (g • p)) ↔ 0 < y - c/(q+1)*(q*a+b))) := by
  have hq := F.hq
  have hq1 : 0 < q+1 := by linarith
  have ha0 : 0 < a := by rw [ha]; exact F.pN _
  have hb0 : 0 < b := by rw [hb]; exact F.pN' _
  have hQ : 0 < q^2-1 := by nlinarith
  have main : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ Λ : ℝ, HF N N' n q c ((1-s) • emb p + s • emb (g • p)) = s*Λ →
      Λ ≠ 0 ∧ (0 < HF N N' n q c (emb (g • p)) ↔ 0 < Λ) := by
    intro s hs0 hs1 Λ hΛ
    have hne : ∀ t ∈ Set.Icc s 1, HF N N' n q c ((1-t) • emb p + t • emb (g • p)) ≠ 0 := by
      intro t ht
      have := edge_ne hΓ F hh hg (j := 1) (by simpa using hj') (lt_of_lt_of_le hs0 ht.1) ht.2
      rw [one_mul, one_smul, ← hc] at this; exact this
    have h2 := ivt_sign hs1 ((HF_cont F c p (g • p)).mono (Set.Icc_subset_Icc_left hs0.le)) hne
    have h3 := hne s ⟨le_rfl, hs1⟩
    simp only [hΛ, sub_self, zero_smul, one_smul, zero_add] at h2 h3
    exact ⟨fun h => h3 (by rw [h, mul_zero]), h2.symm.trans (mul_pos_iff_of_pos_left hs0)⟩
  have hv : ∀ s : ℝ, HF N N' n q c ((1-s) • emb p + s • emb (g • p)) = Ph q c (1-s+s*a) (1-s+s*b) ((1-s)*c+s*y) := by
    intro s
    unfold HF
    rw [bil_add_right, bil_smul_right, bil_smul_right, bil_add_right, bil_smul_right, bil_smul_right, bil_add_right,
      bil_smul_right, bil_smul_right, F.N1, F.N1', ← ha, ← hb, ← hy, ← hc, mul_one]
  constructor
  · intro hab
    obtain ⟨s, hs⟩ : ∃ s, s = (q^2-1)/(q^2+a) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
    have hs2 : s*(q^2+a) = q^2-1 := by rw [hs]; field_simp
    refine main s hs0 hs1 _ ?_
    rw [hv, Ph_eq' (k := 0) hq (by nlinarith) (by nlinarith)]
    · simp only [neg_zero, zpow_zero, zero_add, zpow_one]; field_simp; ring
    · simp only [mul_zero, zpow_zero, one_mul]; nlinarith
    · simp only [mul_zero, zero_add]
      norm_cast
      nlinarith [mul_pos (mul_pos hs0 hb0) hQ, mul_pos hs0 hb0, mul_pos hs0 ha0]
  · intro hab
    obtain ⟨s, hs⟩ : ∃ s, s = (q^2-1)/(q^2+b) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
    have hs2 : s*(q^2+b) = q^2-1 := by rw [hs]; field_simp
    refine main s hs0 hs1 _ ?_
    rw [hv, Ph_eq' (k := -1) hq (by nlinarith) (by nlinarith)]
    · simp only [neg_neg, zpow_one, neg_add_cancel, zpow_zero]; field_simp; ring
    · have h5 : 1-s+s*b ≤ q^2*(1-s+s*a) := by
        nlinarith [mul_pos (mul_pos hs0 ha0) hQ, mul_pos hs0 ha0, mul_pos hs0 hb0]
      rw [show (2 * -1 : ℤ) = -(2:ℕ) by norm_num, zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity)]
      exact h5
    · norm_num; nlinarith

lemma ball_fin {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (x y : Half) (R : ℝ) :
    {g : Γ | bil (emb x) (emb (g • y)) ≤ R}.Finite := by
  refine (hΓ.2.2.1 _ ((ball_compact x (2*R)).union (isCompact_singleton (x := y)))).subset ?_
  intro g hg
  refine ⟨y, Or.inr rfl, Or.inl ?_⟩
  have hg : bil (emb x) (emb (g • y)) ≤ R := hg
  rw [bil_emb, dist_symm, Real.cosh_eq] at hg
  show distance (g • y) x ≤ 2*R
  have := Real.add_one_le_exp (distance (g • y) x)
  have := Real.exp_pos (-(distance (g • y) x))
  linarith

/-- the Gabriel neighbours generate -/
lemma gab_ind {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (p : Half) {Q : Γ → Prop}
    (h1 : Q 1) (hs : ∀ k g, Gab p g → Q k → Q (k*g)) : ∀ g, Q g := by
  have main : ∀ (m : ℕ) (g : Γ), (ball_fin hΓ p p (bil (emb p) (emb (g • p)))).toFinset.card ≤ m → ∀ k, Q k → Q (k*g) := by
    intro m
    induction m with
    | zero =>
      intro g hg
      have : g ∈ (ball_fin hΓ p p (bil (emb p) (emb (g • p)))).toFinset := by simp
      have := Finset.card_pos.2 ⟨g, this⟩
      omega
    | succ m ih =>
      intro g hg k hk
      by_cases h0 : g = 1
      · rw [h0, mul_one]; exact hk
      by_cases hG : Gab p g
      · exact hs k g hG hk
      have : ∃ j : Γ, j ≠ 1 ∧ j ≠ g ∧ bil (emb (j • p)) (emb p + emb (g • p)) ≤ 1 + bil (emb p) (emb (g • p)) := by
        by_contra hc
        push Not at hc
        exact hG ⟨h0, hc⟩
      obtain ⟨j, j1, j2, j3⟩ := this
      rw [bil_add_right, bil_comm (emb (j • p)) (emb p)] at j3
      have a1 : 1 < bil (emb p) (emb (j • p)) := bil_gt fun h => j1 (hΓ.2.1 j p h.symm)
      have a2 : 1 < bil (emb (j • p)) (emb (g • p)) := bil_gt fun h => j2 (by
        have : (g⁻¹*j) • p = p := by rw [mul_smul, h, inv_smul_smul]
        exact (inv_mul_eq_one.1 (hΓ.2.1 _ p this)).symm)
      have a3 : bil (emb p) (emb ((j⁻¹*g) • p)) = bil (emb (j • p)) (emb (g • p)) := by
        rw [← bil_act hΓ j, ← mul_smul, mul_inv_cancel_left]
      have less : ∀ l : Γ, bil (emb p) (emb (l • p)) < bil (emb p) (emb (g • p)) →
          (ball_fin hΓ p p (bil (emb p) (emb (l • p)))).toFinset.card ≤ m := by
        intro l hl
        have : (ball_fin hΓ p p (bil (emb p) (emb (l • p)))).toFinset ⊂ (ball_fin hΓ p p (bil (emb p) (emb (g • p)))).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨g, by simp, by simpa using hl⟩
          · intro z hz
            simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hz ⊢
            linarith
        have := Finset.card_lt_card this
        omega
      have b1 := ih j (less j (by linarith)) k hk
      have b2 := ih (j⁻¹*g) (less _ (by rw [a3]; linarith)) _ b1
      rwa [mul_assoc, mul_inv_cancel_left] at b2
  intro g
  have := main _ g le_rfl 1 h1
  rwa [one_mul] at this

lemma cocpt {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (p : Half) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Half, ∃ k : Γ, bil (emb x) (emb (k • p)) ≤ R := by
  obtain ⟨K, hK, hKc⟩ := hΓ.2.2.2
  have hc : Continuous fun x : Half => bil (emb x) (emb p) := by
    simp only [bil_emb, distance_eq]
    exact Real.continuous_cosh.comp (toH.continuous.dist continuous_const)
  obtain ⟨R, hR⟩ := (hK.image hc).bddAbove
  refine ⟨max R 1, by positivity, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hKc x
  refine ⟨g⁻¹, ?_⟩
  have := hR ⟨_, hg, rfl⟩
  rw [← bil_act hΓ g, smul_inv_smul]
  exact le_trans this (le_max_left _ _)

lemma emb_add_surj (x y : Half) : ∃ (m : Half) (r : ℝ), 0 < r ∧ r^2 = 2+2*bil (emb x) (emb y) ∧ emb x + emb y = r • emb m := by
  have h1 := bil_ge x y
  obtain ⟨r, hr⟩ : ∃ r, r = √(2+2*bil (emb x) (emb y)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r^2 = 2+2*bil (emb x) (emb y) := by rw [hr, Real.sq_sqrt (by positivity)]
  obtain ⟨m, hm⟩ := emb_surj (X := r⁻¹ • (emb x + emb y)) (by
    rw [bil_smul_left, bil_smul_right, bil_add_left, bil_add_right, bil_add_right, bil_one, bil_one, bil_comm (emb y) (emb x),
      show 1 + bil (emb x) (emb y) + (bil (emb x) (emb y) + 1) = r^2 by rw [hr2]; ring]
    field_simp) (by
    have := emb_pos x
    have := emb_pos y
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; positivity)
  exact ⟨m, r, hr0, hr2, by rw [hm, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]⟩

lemma gab_finite {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) (p : Half) :
    {g : Γ | Gab p g}.Finite := by
  obtain ⟨R, hR0, hR⟩ := cocpt hΓ p
  refine (ball_fin hΓ p p (2*R^2)).subset ?_
  intro g hg
  have hg : Gab p g := hg
  show bil (emb p) (emb (g • p)) ≤ 2*R^2
  obtain ⟨m, r, hr0, hr2, hm⟩ := emb_add_surj p (g • p)
  obtain ⟨k, hk⟩ := hR m
  have h1 := (gab_edge hΓ hg 1).2 k
  rw [one_smul, one_mul, hm, bil_smul_right, bil_comm (emb (k • p))] at h1
  have h2 : r * bil (emb m) (emb (k • p)) ≤ r*R := mul_le_mul_of_nonneg_left hk hr0.le
  have h3 : r ≤ 2*R := by
    apply le_of_mul_le_mul_left _ hr0
    nlinarith
  nlinarith

lemma frm_polar {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half} {N N' n : V3} {q e : ℝ}
    (F : AxFrame h p d N N' n q e) (X Y : V3) : bil N X * bil N' Y + bil N Y * bil N' X = 2*e*(bil X Y + bil n X * bil n Y) := by
  have h1 := F.prod (X+Y)
  have h2 := F.prod X
  have h3 := F.prod Y
  simp only [bil_add_right, bil_add_left] at h1
  rw [bil_comm Y X] at h1
  linear_combination h1-h2-h3

lemma frm_c {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half} {N N' n : V3} {q e : ℝ}
    (F : AxFrame h p d N N' n q e) : e*(1+(bil n (emb p))^2) = 1 := by
  have := F.prod (emb p)
  rw [F.N1, F.N1', bil_one] at this; linarith

/-- the only powers of `h` among the neighbours are `h` and its inverse -/
lemma gab_pow {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (k : ℤ) (hk : Gab p (h^k)) : h^k = h ∨ h^k = h⁻¹ := by
  have hq := F.hq
  have hq0 : 0 < q := by linarith
  have he := F.he
  have hinj : ∀ i j : ℤ, h^i = h^j → i = j := by
    intro i j hij
    have h1 := (frm_zpow F i p).1
    rw [hij, (frm_zpow F j p).1, F.N1, mul_one, mul_one] at h1
    exact (zpow_right_injective₀ hq0 hq.ne' h1).symm
  have main : ∀ k : ℤ, 2 ≤ k → ¬ Gab p (h^k) := by
    intro k hk hG
    have h1 := hG.2 (h^(1:ℤ)) (fun h' => by have := hinj 1 0 (by simpa using h'); omega) (fun h' => by have := hinj 1 k h'; omega)
    have pol : ∀ i j : ℤ, 2*e*(bil (emb (h^i • p)) (emb (h^j • p)) + (bil n (emb p))^2) = q^(i-j)+q^(j-i) := by
      intro i j
      have := frm_polar F (emb (h^i • p)) (emb (h^j • p))
      rw [(frm_zpow F i p).1, (frm_zpow F i p).2.1, (frm_zpow F i p).2.2, (frm_zpow F j p).1, (frm_zpow F j p).2.1,
        (frm_zpow F j p).2.2, F.N1, F.N1'] at this
      rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_add₀ hq0.ne']
      linear_combination -this
    have p1 := pol 0 k
    have p2 := pol 1 0
    have p3 := pol 1 k
    have p4 := pol 0 0
    rw [zpow_zero, one_smul] at p1 p2 p4
    rw [bil_one] at p4
    rw [bil_add_right] at h1
    have e1 := mul_lt_mul_of_pos_left h1 (show 0 < 2*e by linarith)
    rw [zpow_one] at e1
    simp only [zero_sub, sub_zero, zpow_zero, zpow_one, zpow_neg] at p1 p2 p3 p4
    have w1 : q^(1-k) = q*(q^k)⁻¹ := by rw [zpow_sub₀ hq0.ne', zpow_one]; rfl
    have w2 : q^(k-1) = q^k*q⁻¹ := zpow_sub_one₀ hq0.ne' k
    rw [w1, w2] at p3
    obtain ⟨z, hz⟩ : ∃ z, z = q^k := ⟨_, rfl⟩
    have hzq : q ≤ z := by
      rw [hz]; calc q = q^(1:ℤ) := (zpow_one q).symm
        _ ≤ _ := zpow_le_zpow_right₀ hq.le (by omega)
    rw [← hz] at p1 p3
    have hz0 : 0 < z := by linarith
    have c1 : 0 ≤ (z*q⁻¹-1)*(q-1) := by
      apply mul_nonneg _ (by linarith)
      rw [sub_nonneg, ← div_eq_mul_inv, le_div_iff₀ hq0]; linarith
    have c2 : 0 ≤ (1-q*z⁻¹)*(1-q⁻¹) := by
      apply mul_nonneg
      · rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hz0]; linarith
      · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hq.le
    have c3 : q*q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
    have c1' : (z*q⁻¹-1)*(q-1) = z - z*q⁻¹ - q + 1 := by linear_combination z*c3
    have c2' : (1-q*z⁻¹)*(1-q⁻¹) = 1 - q⁻¹ - q*z⁻¹ + z⁻¹ := by linear_combination z⁻¹*c3
    rw [c1'] at c1; rw [c2'] at c2
    linarith
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · right
    by_contra hc
    have hk1 : k ≠ -1 := fun h' => hc (by rw [h', zpow_neg_one])
    have := gab_inv hΓ hk
    rw [← zpow_neg] at this
    exact main (-k) (by omega) this
  · exact absurd (by rw [h0, zpow_zero]) hk.1
  · left
    by_contra hc
    have hk1 : k ≠ 1 := fun h' => hc (by rw [h', zpow_one])
    exact main k (by omega) hk

set_option maxHeartbeats 1000000 in
/-- the orbit goes far away on both sides of an axis -/
lemma far_side {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) {s : ℝ} (hs : s^2 = 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ k : Γ, C < s * bil n (emb (k • p)) := by
  obtain ⟨R, hR0, hR⟩ := cocpt hΓ p
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2*R*C+R+1 := ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hM : bil n (emb (d 0)) = 0 := (F.hz _).2 ⟨0, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1+Y^2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r^2 = 1+Y^2 := by rw [hr, Real.sq_sqrt (by positivity)]
  obtain ⟨X, hX⟩ : ∃ X, X = r • emb (d 0) + (-(s*Y)) • n := ⟨_, rfl⟩
  have X1 : bil X X = 1 := by
    rw [hX]
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
    rw [bil_comm (emb (d 0)) n, hM, bil_one, F.nn]
    linear_combination hr2 - Y^2*hs
  have X2 : bil n X = s*Y := by
    rw [hX, bil_add_right, bil_smul_right, bil_smul_right, hM, F.nn]; ring
  have X3 : 0 < bil N X := by
    rw [hX, bil_add_right, bil_smul_right, bil_smul_right, F.Nn]
    have := mul_pos hr0 (F.pN (d 0)); linarith
  have X4 : 0 < X.1 := by
    rcases lt_trichotomy X.1 0 with h0 | h0 | h0
    · obtain ⟨x, hx⟩ := emb_surj (X := (-1:ℝ) • X) (by rw [bil_smul_left, bil_smul_right, X1]; norm_num)
        (by simp only [Prod.smul_fst, smul_eq_mul]; linarith)
      have := F.pN x
      rw [hx, bil_smul_right] at this; linarith
    · unfold bil at X1; rw [h0] at X1; nlinarith [sq_nonneg X.2.1]
    · exact h0
  obtain ⟨x, hx⟩ := emb_surj X1 X4
  obtain ⟨k, hk⟩ := hR x
  refine ⟨k, ?_⟩
  by_contra hc
  push Not at hc
  have g1 := frm_polar F X (emb (k • p))
  have g2 := F.prod X
  have g3 := F.prod (emb (k • p))
  have g4 := bil_ge x (k • p)
  rw [hx] at hk g4
  rw [X1, X2] at g2
  rw [bil_one] at g3
  rw [X2] at g1
  obtain ⟨w, hw⟩ : ∃ w, w = bil n (emb (k • p)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = bil X (emb (k • p)) := ⟨_, rfl⟩
  rw [← hw] at g1 g3 hc
  rw [← hρ] at g1 hk g4
  have g5 : (e*(1+Y^2))*(e*(1+w^2)) ≤ (e*(ρ+s*Y*w))^2 := by
    have : e*(ρ+s*Y*w) = (bil N X * bil N' (emb (k • p)) + bil N (emb (k • p)) * bil N' X)/2 := by rw [g1]; ring
    rw [this, ← g3, show e*(1+Y^2) = e*(1+(s*Y)^2) by rw [mul_pow, hs]; ring, ← g2]
    linarith [sq_nonneg (bil N X * bil N' (emb (k • p)) - bil N (emb (k • p)) * bil N' X)]
  have he := F.he
  have g6 : (1+Y^2)*(1+w^2) ≤ (ρ+s*Y*w)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < e^2 by positivity)
    linarith
  have g7 : 1+Y^2+w^2 ≤ ρ^2+2*ρ*Y*(s*w) := by
    have : (s*Y*w)^2 = Y^2*w^2 := by rw [mul_pow, mul_pow, hs]; ring
    linarith
  have g8 : 2*ρ*Y*(s*w) ≤ 2*ρ*Y*C := mul_le_mul_of_nonneg_left hc (by positivity)
  have g9 : 2*ρ*Y*C ≤ 2*R*Y*C := by gcongr
  have g10 : ρ^2 ≤ R^2 := by gcongr
  have g11 : Y^2 = 2*R*Y*C + Y*(R+1) := by rw [sq]; nth_rw 2 [hY]; ring
  have g12 : R*R ≤ Y*(R+1) := by
    have : R ≤ Y := by rw [hY]; linarith [mul_nonneg hR0.le hC]
    exact mul_le_mul this (by linarith) hR0.le hY0.le
  linarith [sq_nonneg w]

/-- far from the axis the height has the sign of the axis side -/
lemma HF_big {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) {x : Half} (hx : (bil n (emb p))^2 < (bil n (emb x))^2) :
    0 < HF N N' n q (bil n (emb p)) (emb x) ↔ 0 < bil n (emb x) := by
  obtain ⟨c, hc⟩ : ∃ c, c = bil n (emb p) := ⟨_, rfl⟩
  have e1 := frm_c F
  have e2 := F.prod (emb x)
  rw [bil_one] at e2
  rw [← hc] at hx e1 ⊢
  unfold HF
  obtain ⟨k, k1, k2, k3⟩ := Ph_eq (c := c) (y := bil n (emb x)) F.hq (F.pN x) (F.pN' x)
  obtain ⟨-, k4⟩ := strip_bound F.hq (F.pN x) (F.pN' x) k1 k2
  rw [k3]
  obtain ⟨G, hG⟩ : ∃ G, G = q^(-k)*bil N (emb x)+q^(k+1)*bil N' (emb x) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = bil n (emb x) := ⟨_, rfl⟩
  rw [← hG, e2] at k4
  rw [← hG]
  rw [← hy] at k4 hx ⊢
  have hq := F.hq
  have he := F.he
  have hq1 : 0 < q+1 := by linarith
  have k5 : (c/(q+1)*G)^2 < y^2 := by
    have : (c/(q+1)*G)^2 ≤ c^2*(e*(1+y^2)) := by
      rw [show (c/(q+1)*G)^2 = c^2*(G^2/(q+1)^2) by field_simp]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : c^2*(e*(1+y^2)) = y^2 - e*(y^2-c^2) := by linear_combination y^2*e1
    have := mul_pos he (sub_pos.2 hx)
    linarith
  have k6 := sq_lt_sq.1 k5
  constructor
  · intro h0
    by_contra h1
    rw [abs_of_nonpos (not_lt.1 h1)] at k6
    have := (abs_lt.1 k6).1; linarith
  · intro h0
    rw [abs_of_pos h0] at k6
    have := (abs_lt.1 k6).2; linarith

/-- linear coordinates in the tangent plane at `p`, as a complex number -/
noncomputable def tan (p : Half) (X : V3) : ℂ :=
  ⟨X.2.1 - (emb p).2.1/(emb p).1*X.1, X.2.2 - (emb p).2.2/(emb p).1*X.1⟩

/-- the angle at which the edge from `p` to `x` leaves `p` -/
noncomputable def ang (p x : Half) : ℝ := (tan p (emb x)).arg

lemma tan_func {p : Half} {M : V3} (hM : bil M (emb p) = 0) (X : V3) :
    bil M X = (-M.2.1) * (tan p X).re + (M.1/2) * (tan p X).im := by
  have h1 := (emb_pos p).ne'
  unfold bil at hM ⊢
  unfold tan
  simp only []
  field_simp
  linear_combination 2*X.1*hM

lemma tan_ne {p x : Half} (h : x ≠ p) : tan p (emb x) ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp only [tan, Complex.zero_re, Complex.zero_im] at h1 h2
  have hp := emb_pos p
  have hx := emb_pos x
  obtain ⟨r, hr⟩ : ∃ r, r = (emb x).1/(emb p).1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have h3 : emb x = r • emb p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, smul_eq_mul]; rw [hr]; field_simp
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [hr]; field_simp at h1 ⊢; linarith
    · simp only [Prod.smul_snd, smul_eq_mul]; rw [hr]; field_simp at h2 ⊢; linarith
  have h4 := bil_one x
  rw [h3, bil_smul_left, bil_smul_right, bil_one] at h4
  have h5 : r = 1 := by nlinarith
  exact h (emb_inj (by rw [h3, h5, one_smul]))

lemma tan_polar (p x : Half) : (tan p (emb x)).re = ‖tan p (emb x)‖ * Real.cos (ang p x) ∧
    (tan p (emb x)).im = ‖tan p (emb x)‖ * Real.sin (ang p x) :=
  ⟨(Complex.norm_mul_cos_arg _).symm, (Complex.norm_mul_sin_arg _).symm⟩

lemma tan_lin {p : Half} {X Y : V3} {r : ℝ} (h : tan p X = r • tan p Y) : ∃ s : ℝ, X = r • Y + s • emb p := by
  have hp := (emb_pos p).ne'
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [tan, Complex.smul_re, Complex.smul_im, smul_eq_mul] at h1 h2
  refine ⟨(X.1-r*Y.1)/(emb p).1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp at h1 ⊢; linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp at h2 ⊢; linarith

/-- different neighbours are seen in different directions -/
lemma ang_inj {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {p : Half} {g k : Γ}
    (hg : Gab p g) (hk : Gab p k) (h : ang p (g • p) = ang p (k • p)) : g = k := by
  have hfix : ∀ g : Γ, Gab p g → g • p ≠ p := fun g hg h => hg.1 (hΓ.2.1 g p h)
  have n1 := tan_ne (hfix g hg)
  have n2 := tan_ne (hfix k hk)
  have key : ∀ g k : Γ, Gab p g → Gab p k → g ≠ k → ∀ r s : ℝ, 0 < r → 0 ≤ s → emb (g • p) = r • emb (k • p) + s • emb p → False := by
    intro g k hg hk hne r s hr hs hE
    have a1 := (hg.2 k hk.1 hne.symm)
    have a2 := (hk.2 g hg.1 hne)
    have e1 := congrArg (fun Z => bil Z (emb p + emb (k • p))) hE
    have e2 := congrArg (fun Z => bil Z (emb p + emb (g • p))) hE
    simp only [bil_add_left, bil_smul_left] at e1 e2
    simp only [bil_add_right] at e1 e2 a1 a2
    rw [bil_one, bil_one] at e1 e2
    rw [bil_comm (emb (k • p)) (emb p)] at e1
    rw [bil_comm (emb (g • p)) (emb p)] at e2
    have b1 := bil_ge p (g • p)
    have b2 := bil_ge p (k • p)
    have c1 : 1*(1 + bil (emb p) (emb (k • p))) < (r+s)*(1 + bil (emb p) (emb (k • p))) := by linarith
    have c1 := lt_of_mul_lt_mul_right c1 (by linarith)
    have a1' := mul_lt_mul_of_pos_left a1 hr
    have c2 : (r+s)*(1 + bil (emb p) (emb (g • p))) < 1*(1 + bil (emb p) (emb (g • p))) := by linarith
    have c2 := lt_of_mul_lt_mul_right c2 (by linarith)
    linarith
  by_contra hne
  obtain ⟨r, hr⟩ : ∃ r, r = ‖tan p (emb (g • p))‖/‖tan p (emb (k • p))‖ := ⟨_, rfl⟩
  have m1 := norm_pos_iff.2 n1
  have m2 := norm_pos_iff.2 n2
  have hr0 : 0 < r := by rw [hr]; positivity
  have : tan p (emb (g • p)) = r • tan p (emb (k • p)) := by
    obtain ⟨p1, p2⟩ := tan_polar p (g • p)
    obtain ⟨q1, q2⟩ := tan_polar p (k • p)
    apply Complex.ext
    · rw [Complex.smul_re, p1, q1, h, hr, smul_eq_mul]; field_simp
    · rw [Complex.smul_im, p2, q2, h, hr, smul_eq_mul]; field_simp
  obtain ⟨s, hs⟩ := tan_lin this
  rcases le_total 0 s with h0 | h0
  · exact key g k hg hk hne r s hr0 h0 hs
  · refine key k g hk hg (Ne.symm hne) r⁻¹ (-s*r⁻¹) (by positivity) (mul_nonneg (by linarith) (by positivity)) ?_
    rw [hs, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul, add_assoc, ← add_smul]
    rw [show r⁻¹*s + -s*r⁻¹ = 0 by ring, zero_smul, add_zero]

set_option maxHeartbeats 1000000 in
/-- the side of a neighbour of `p` is given by the cyclic order of the directions at `p` -/
lemma side_angle {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (hh : Gab p h) : ∃ J : ℝ, ∀ g : Γ, Gab p g →
    (∀ k : ℤ, g ≠ h^k) → (0 < HF N N' n q (bil n (emb p)) (emb (g • p)) ↔
      (0 < J ↔ (ang p (h • p) < ang p (h⁻¹ • p) ↔ (min (ang p (h • p)) (ang p (h⁻¹ • p)) < ang p (g • p) ∧
        ang p (g • p) < max (ang p (h • p)) (ang p (h⁻¹ • p)))))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = bil n (emb p) := ⟨_, rfl⟩
  have hq := F.hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q+1 := by linarith
  have hqi : q*q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have hqi1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hfix : ∀ g : Γ, Gab p g → g • p ≠ p := fun g hg h => hg.1 (hΓ.2.1 g p h)
  have mL : bil (N - N') (emb p) = 0 := by rw [bil_sub_left, F.N1, F.N1']; ring
  have mM : bil (n - (c/2) • (N + N')) (emb p) = 0 := by
    rw [bil_sub_left, bil_smul_left, bil_add_left, F.N1, F.N1', ← hc]; ring
  have fL := tan_func mL
  have fM := tan_func mM
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = -(N-N').2.1 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2, L2 = (N-N').1/2 := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = -(n - (c/2) • (N + N')).2.1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = (n - (c/2) • (N + N')).1/2 := ⟨_, rfl⟩
  rw [← hL1, ← hL2] at fL
  rw [← hM1, ← hM2] at fM
  simp only [bil_sub_left, bil_smul_left, bil_add_left] at fL fM
  have hinv := gab_inv hΓ hh
  have aH := frm_zpow F 1 p
  have aH' := frm_zpow F (-1) p
  rw [F.N1, F.N1', ← hc] at aH aH'
  simp only [zpow_one, zpow_neg, inv_inv, mul_one] at aH aH'
  have nH := norm_pos_iff.2 (tan_ne (hfix h hh))
  have nH' := norm_pos_iff.2 (tan_ne (hfix _ hinv))
  obtain ⟨pH1, pH2⟩ := tan_polar p (h • p)
  obtain ⟨pH1', pH2'⟩ := tan_polar p (h⁻¹ • p)
  have lH := fL (emb (h • p))
  have lH' := fL (emb (h⁻¹ • p))
  have wH := fM (emb (h • p))
  have wH' := fM (emb (h⁻¹ • p))
  rw [aH.1, aH.2.1, pH1, pH2] at lH
  rw [aH'.1, aH'.2.1, pH1', pH2'] at lH'
  rw [aH.1, aH.2.1, aH.2.2, pH1, pH2] at wH
  rw [aH'.1, aH'.2.1, aH'.2.2, pH1', pH2'] at wH'
  refine ⟨L1*M2-L2*M1, fun g hg hgk => ?_⟩
  have nY := norm_pos_iff.2 (tan_ne (hfix g hg))
  obtain ⟨pY1, pY2⟩ := tan_polar p (g • p)
  have lY := fL (emb (g • p))
  have wY := fM (emb (g • p))
  rw [pY1, pY2] at lY wY
  obtain ⟨loc1, loc2⟩ := edge_local hΓ F hh hg hgk rfl rfl rfl hc
  rw [← hc]
  have t1 : ang p (g • p) ≠ ang p (h • p) := fun h' => hgk 1 (by rw [zpow_one]; exact ang_inj hΓ hg hh h')
  have t2 : ang p (g • p) ≠ ang p (h⁻¹ • p) := fun h' => hgk (-1) (by rw [zpow_neg_one]; exact ang_inj hΓ hg hinv h')
  obtain ⟨a, ha⟩ : ∃ a, a = bil N (emb (g • p)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bil N' (emb (g • p)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = bil n (emb (g • p)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ang p (h • p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ang p (h⁻¹ • p) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ang p (g • p) := ⟨_, rfl⟩
  obtain ⟨ρH, hρH⟩ : ∃ r, r = ‖tan p (emb (h • p))‖ := ⟨_, rfl⟩
  obtain ⟨ρH', hρH'⟩ : ∃ r, r = ‖tan p (emb (h⁻¹ • p))‖ := ⟨_, rfl⟩
  obtain ⟨ρY, hρY⟩ : ∃ r, r = ‖tan p (emb (g • p))‖ := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hy] at loc1 loc2
  rw [← ha, ← hb, ← hρY, ← hY] at lY
  rw [← ha, ← hb, ← hy, ← hρY, ← hY] at wY
  rw [← hρH, ← hA] at lH wH
  rw [← hρH', ← hB] at lH' wH'
  rw [← hρH] at nH
  rw [← hρH'] at nH'
  rw [← hρY] at nY
  have pl := planar (L1 := L1) (L2 := L2) (a := A) (b := B) (y := Y) (by rw [hA]; exact Complex.neg_pi_lt_arg _)
    (by rw [hA]; exact Complex.arg_le_pi _) (by rw [hB]; exact Complex.neg_pi_lt_arg _)
    (by rw [hB]; exact Complex.arg_le_pi _) (by rw [hY]; exact Complex.neg_pi_lt_arg _)
    (by rw [hY]; exact Complex.arg_le_pi _)
    (by refine (mul_pos_iff_of_pos_left nH).1 ?_
        rw [show ρH*(L1*Real.cos A+L2*Real.sin A) = q - q⁻¹ by rw [lH]; ring]; linarith)
    (by apply neg_of_mul_neg_right _ nH'.le
        rw [show ρH'*(L1*Real.cos B+L2*Real.sin B) = q⁻¹ - q by rw [lH']; ring]; linarith)
    (by rw [hA, hY]; exact t1) (by rw [hB, hY]; exact t2)
  have hl : a - b = ρY*(L1*Real.cos Y+L2*Real.sin Y) := by rw [lY]; ring
  have hpos : 0 ≤ L1*Real.cos Y+L2*Real.sin Y ↔ b ≤ a := by
    rw [← sub_nonneg (a := a), hl]; exact (mul_nonneg_iff_of_pos_left nY).symm
  have hneg : L1*Real.cos Y+L2*Real.sin Y < 0 ↔ a < b := by rw [← not_le, hpos, not_le]
  rw [hpos, hneg] at pl
  rw [← hA, ← hB, ← hY]
  obtain ⟨J, hJ⟩ : ∃ J, J = L1*M2-L2*M1 := ⟨_, rfl⟩
  have c0 : c/(q+1)*(q+1) = c := by field_simp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c/(q+1) := ⟨_, rfl⟩
  rw [← hκ] at c0 loc1 loc2
  have v1 : (q-q⁻¹)*(y-κ*(a+q*b)) = (ρH*ρY)*(J*Real.sin (Y-A)) := by
    have : (q-q⁻¹)*(y-c/2*(a+b)) - (c-c/2*(q+q⁻¹))*(a-b) = (ρH*ρY)*(J*Real.sin (Y-A)) := by
      rw [lH, wY, wH, lY, hJ, Real.sin_sub]; ring
    rw [← this, ← c0]
    linear_combination (κ*(b-a))*hqi
  have v2 : (q-q⁻¹)*(y-κ*(q*a+b)) = (ρH'*ρY)*(J*Real.sin (B-Y)) := by
    have : (a-b)*(c-c/2*(q⁻¹+q)) - (q⁻¹-q)*(y-c/2*(a+b)) = (ρH'*ρY)*(J*Real.sin (B-Y)) := by
      rw [lH', wY, wH', lY, hJ, Real.sin_sub]; ring
    rw [← this, ← c0]
    linear_combination (κ*(a-b))*hqi
  rw [← hJ]
  have hqq : 0 < q - q⁻¹ := by linarith
  have fin : ∀ Λ S ρ : ℝ, 0 < ρ → (q-q⁻¹)*Λ = ρ*(J*S) → Λ ≠ 0 → ((0 < S → (0 < Λ ↔ 0 < J)) ∧ (S < 0 → (0 < Λ ↔ ¬ 0 < J))) := by
    intro Λ S ρ hρ hE hne
    have z1 : 0 < Λ ↔ 0 < J*S := by
      rw [← mul_pos_iff_of_pos_left hqq, hE, mul_pos_iff_of_pos_left hρ]
    have z2 : J ≠ 0 := by
      intro h'; rw [h', zero_mul, mul_zero] at hE
      exact (mul_ne_zero hqq.ne' hne) hE
    refine ⟨fun hS => by rw [z1, mul_pos_iff_of_pos_right hS], fun hS => ?_⟩
    rw [z1, not_lt]
    constructor
    · intro h'; by_contra h''; push Not at h''; nlinarith
    · intro h'; exact mul_pos_of_neg_of_neg (lt_of_le_of_ne h' z2) hS
  by_cases W : (A < B ↔ (min A B < Y ∧ Y < max A B))
  · obtain ⟨s1, s2⟩ := pl.1 W
    rw [iff_true_right W]
    rcases le_or_gt b a with hab | hab
    · rw [(loc1 hab).2]; exact (fin _ _ _ (mul_pos nH nY) v1 (loc1 hab).1).1 (s1 hab)
    · rw [(loc2 hab).2]; exact (fin _ _ _ (mul_pos nH' nY) v2 (loc2 hab).1).1 (s2 hab)
  · obtain ⟨s1, s2⟩ := pl.2 W
    rw [iff_false_right W]
    rcases le_or_gt b a with hab | hab
    · rw [(loc1 hab).2]; exact (fin _ _ _ (mul_pos nH nY) v1 (loc1 hab).1).2 (s1 hab)
    · rw [(loc2 hab).2]; exact (fin _ _ _ (mul_pos nH' nY) v2 (loc2 hab).1).2 (s2 hab)

/-- side function of the broken line on the cosets of `<h>` -/
noncomputable def tq {Γ : Type*} [Group Γ] [MulAction Γ Half] (h : Γ) (p : Half) (N N' n : V3) (q c : ℝ)
    (x : Γ ⧸ Subgroup.zpowers h) : ZMod 2 := by
  classical exact if 0 < HF N N' n q c (emb ((Quotient.out x)⁻¹ • p)) then 1 else 0

lemma tq_mk {Γ : Type*} [Group Γ] [MulAction Γ Half] {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) (c : ℝ) (k : Γ) :
    (0 < HF N N' n q c (emb (k⁻¹ • p)) → tq h p N N' n q c (k : Γ ⧸ Subgroup.zpowers h) = 1) ∧
    (¬ 0 < HF N N' n q c (emb (k⁻¹ • p)) → tq h p N N' n q c (k : Γ ⧸ Subgroup.zpowers h) = 0) := by
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers h) k
  have h1 : HF N N' n q c (emb ((Quotient.out (k : Γ ⧸ Subgroup.zpowers h))⁻¹ • p)) = HF N N' n q c (emb (k⁻¹ • p)) := by
    have : (Quotient.out (k : Γ ⧸ Subgroup.zpowers h))⁻¹ = h^(-m) * k⁻¹ := by
      rw [show Quotient.out (k : Γ ⧸ Subgroup.zpowers h) = k * h^m from hm, mul_inv_rev, zpow_neg]
    rw [this, mul_smul, HF_zpow F]
  unfold tq
  rw [h1]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

lemma tq_finite {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {h : Γ} {p : Half} {d : ℝ → Half}
    {N N' n : V3} {q e : ℝ} (F : AxFrame h p d N N' n q e) :
    {x | tq h p N N' n q (bil n (emb p)) x ≠ sdq h n F.hn p x}.Finite := by
  obtain ⟨m, r, r', hm⟩ := F.ball
  refine ((ball_fin hΓ m p (|r| * q^2+|r'|)).image (fun g : Γ => ((g⁻¹ : Γ) : Γ ⧸ Subgroup.zpowers h))).subset ?_
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H k =>
    have hq := F.hq
    have hq0 : 0 < q := by linarith
    have h1 : (bil n (emb (k⁻¹ • p)))^2 ≤ (bil n (emb p))^2 := by
      by_contra hc
      have h2 := HF_big F (not_le.1 hc)
      apply hx
      rw [sdq_mk]
      obtain ⟨t1, t2⟩ := tq_mk F (bil n (emb p)) k
      unfold sd
      by_cases h3 : 0 < bil n (emb (k⁻¹ • p))
      · rw [t1 (h2.2 h3), if_pos h3]
      · rw [t2 (fun h' => h3 (h2.1 h')), if_neg h3]
    obtain ⟨j, j1, j2, -⟩ := Ph_eq (c := 0) (y := 0) hq (F.pN (k⁻¹ • p)) (F.pN' (k⁻¹ • p))
    refine ⟨h^(-j)*k⁻¹, ?_, ?_⟩
    · show bil (emb m) (emb ((h^(-j)*k⁻¹) • p)) ≤ |r| * q^2+|r'|
      rw [hm]
      have pa := F.pN ((h^(-j)*k⁻¹) • p)
      have pb := F.pN' ((h^(-j)*k⁻¹) • p)
      have e1 := F.prod (emb ((h^(-j)*k⁻¹) • p))
      obtain ⟨z1, z2, z3⟩ := frm_zpow F (-j) (k⁻¹ • p)
      rw [← mul_smul] at z1 z2 z3
      rw [bil_one, z3] at e1
      have e2 := frm_c F
      have w1 : q^(2*j) = q^j*q^j := by rw [← zpow_add₀ hq0.ne']; congr 1; ring
      have w2 : q^(2*j+2) = q^j*q^j*q^2 := by rw [zpow_add₀ hq0.ne', w1]; norm_cast
      have w3 : q^(-j)*q^j = 1 := by rw [← zpow_add₀ hq0.ne']; simp
      have w4 : 0 < q^(-j) := by positivity
      rw [w1] at j1; rw [w2] at j2
      rw [neg_neg] at z2
      have k1 : bil N' (emb ((h^(-j)*k⁻¹) • p)) ≤ bil N (emb ((h^(-j)*k⁻¹) • p)) := by
        have := mul_le_mul_of_nonneg_left j1 w4.le
        rw [z1, z2]
        calc _ = (q^(-j)*q^j)*q^j*bil N' (emb (k⁻¹ • p)) := by rw [w3]; ring
          _ ≤ _ := by linarith
      have k2 : bil N (emb ((h^(-j)*k⁻¹) • p)) ≤ q^2 * bil N' (emb ((h^(-j)*k⁻¹) • p)) := by
        have := mul_le_mul_of_nonneg_left j2.le w4.le
        rw [z1, z2]
        calc _ ≤ _ := this
          _ = (q^(-j)*q^j)*q^2*(q^j*bil N' (emb (k⁻¹ • p))) := by ring
          _ = _ := by rw [w3]; ring
      have he := F.he
      obtain ⟨A, hA⟩ : ∃ A, A = bil N (emb ((h^(-j)*k⁻¹) • p)) := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, B = bil N' (emb ((h^(-j)*k⁻¹) • p)) := ⟨_, rfl⟩
      rw [← hA] at pa e1 k1 k2 ⊢
      rw [← hB] at pb e1 k1 k2 ⊢
      have k3 : A*B ≤ 1 := by
        rw [e1, ← e2]; exact mul_le_mul_of_nonneg_left (by linarith) he.le
      have k4 : B ≤ 1 := by
        by_contra hc; push Not at hc; nlinarith
      have k5 : A ≤ q^2 := by nlinarith [sq_nonneg q]
      have l1 : r*A ≤ |r| * q^2 := by
        calc r*A ≤ |r| * A := mul_le_mul_of_nonneg_right (le_abs_self r) pa.le
          _ ≤ _ := mul_le_mul_of_nonneg_left k5 (abs_nonneg r)
      have l2 : r'*B ≤ |r'| * 1 := by
        calc r'*B ≤ |r'| * B := mul_le_mul_of_nonneg_right (le_abs_self r') pb.le
          _ ≤ _ := mul_le_mul_of_nonneg_left k4 (abs_nonneg r')
      linarith
    · show (((h^(-j)*k⁻¹)⁻¹ : Γ) : Γ ⧸ Subgroup.zpowers h) = (k : Γ ⧸ Subgroup.zpowers h)
      rw [QuotientGroup.eq]
      exact ⟨-j, by simp⟩

lemma btw_lt {a b x y : ℝ} (h1 : min a b < x ∧ x < max a b) (h2 : min a b < y ∧ y < max a b) : |x-y| < |a-b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at h1 h2
    rw [abs_of_nonpos (by linarith : a-b ≤ 0), abs_lt]; constructor <;> linarith
  · rw [min_eq_right h, max_eq_left h] at h1 h2
    rw [abs_of_nonneg (by linarith : 0 ≤ a-b), abs_lt]; constructor <;> linarith

lemma gab_nonempty {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) :
    ∃ g : Γ, Gab (⟨(0,1), (one_pos : (0:ℝ) < 1)⟩ : Half) g := by
  by_contra hc
  push Not at hc
  have h1 : ∀ g : Γ, g = 1 := gab_ind hΓ _ rfl (fun k g hg => absurd hg (hc g))
  obtain ⟨R, hR0, hR⟩ := cocpt hΓ (⟨(0,1), (one_pos : (0:ℝ) < 1)⟩ : Half)
  have hY : 0 < 2*R := by linarith
  obtain ⟨k, hk⟩ := hR ⟨(0,2*R), hY⟩
  rw [h1 k, one_smul] at hk
  unfold bil emb at hk
  simp only [] at hk
  have h2 : 0 < R⁻¹ := by positivity
  have h3 : (2*R)^2/(2*R) = 2*R := by field_simp
  norm_num at hk
  rw [h3] at hk
  linarith

lemma side_logic {J S b1 b2 x y : Prop} (h1 : x ↔ (J ↔ (S ↔ b1))) (h2 : y ↔ (J ↔ (S ↔ b2))) (h : ¬ (b1 ↔ b2)) :
    ¬ (x ↔ y) := by
  rw [h1, h2]
  by_cases b1 <;> by_cases b2 <;> by_cases J <;> by_cases S <;> simp_all

set_option maxHeartbeats 1000000 in
/-- NONVANISHING, combinatorial form: for some `h ≠ 1` and `g` the side function of the broken line of `h` is finitely
different from the side function of the axis of `h`, and its jump along `g` is odd. -/
lemma broken_side {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) :
    ∃ (h g : Γ) (d : ℝ → Half) (S : ℝ) (n : V3) (hn : ∀ x : Half, bil n (emb (h • x)) = bil n (emb x)),
      AxisOf h d S ∧ (∀ x : Half, bil n (emb x) = 0 ↔ ∃ t, x = d t) ∧
      ∃ (x0 : Half) (t : Γ ⧸ Subgroup.zpowers h → ZMod 2), {q | t q ≠ sdq h n hn x0 q}.Finite ∧
        ∑ᶠ q, (t q - t (g⁻¹ • q)) ≠ 0 := by
  classical
  obtain ⟨g0, hg0⟩ := gab_nonempty hΓ
  obtain ⟨p, hp⟩ : ∃ p : Half, p = ⟨(0,1), (one_pos : (0:ℝ) < 1)⟩ := ⟨_, rfl⟩
  rw [← hp] at hg0
  obtain ⟨h, hh, hmin⟩ := Set.exists_min_image {g : Γ | Gab p g} (fun g => |ang p (g • p) - ang p (g⁻¹ • p)|)
    (gab_finite hΓ p) ⟨g0, hg0⟩
  have hh : Gab p h := hh
  obtain ⟨d, S, hd⟩ := axis_exists hΓ hh.1
  obtain ⟨N, N', n, q, e, F⟩ := frm_exists hΓ hd p
  obtain ⟨J, hJ⟩ := side_angle hΓ F hh
  obtain ⟨Btw, hBtw⟩ : ∃ Btw : Γ → Prop, ∀ g, Btw g ↔ (min (ang p (h • p)) (ang p (h⁻¹ • p)) < ang p (g • p) ∧
        ang p (g • p) < max (ang p (h • p)) (ang p (h⁻¹ • p))) := ⟨_, fun g => Iff.rfl⟩
  simp only [← hBtw] at hJ
  obtain ⟨HP, hHP⟩ : ∃ HP : Γ → Prop, ∀ k, HP k ↔ 0 < HF N N' n q (bil n (emb p)) (emb (k • p)) := ⟨_, fun k => Iff.rfl⟩
  have hinv : ∀ g : Γ, (∀ m : ℤ, g ≠ h^m) → ∀ m : ℤ, g⁻¹ ≠ h^m := fun g hg m h' => hg (-m) (by rw [zpow_neg, ← h', inv_inv])
  by_cases I : ∃ g, Gab p g ∧ (∀ m : ℤ, g ≠ h^m) ∧ ¬ (Btw g ↔ Btw g⁻¹)
  · obtain ⟨g, hg, hgk, hb⟩ := I
    refine ⟨h, g, d, S, n, F.hn, hd, F.hz, p, tq h p N N' n q (bil n (emb p)), tq_finite hΓ F, ?_⟩
    have T := tq_mk F (bil n (emb p))
    simp only [← hHP] at T
    have s1 := hJ g hg hgk
    have s2 := hJ g⁻¹ (gab_inv hΓ hg) (hinv g hgk)
    rw [← hHP] at s1 s2
    have hne : ((1:Γ) : Γ ⧸ Subgroup.zpowers h) ≠ (g : Γ ⧸ Subgroup.zpowers h) := by
      intro h'
      rw [QuotientGroup.eq, inv_one, one_mul] at h'
      obtain ⟨m, hm⟩ := h'
      exact hgk m hm.symm
    rw [finsum_eq_sum_of_support_subset (s := {((1:Γ) : Γ ⧸ Subgroup.zpowers h), (g : Γ ⧸ Subgroup.zpowers h)})]
    · rw [Finset.sum_pair hne]
      have a1 : g⁻¹ • ((1:Γ) : Γ ⧸ Subgroup.zpowers h) = ((g⁻¹ : Γ) : Γ ⧸ Subgroup.zpowers h) := by
        show ((g⁻¹*1 : Γ) : Γ ⧸ Subgroup.zpowers h) = _
        rw [mul_one]
      have a2 : g⁻¹ • (g : Γ ⧸ Subgroup.zpowers h) = ((1 : Γ) : Γ ⧸ Subgroup.zpowers h) := by
        show ((g⁻¹*g : Γ) : Γ ⧸ Subgroup.zpowers h) = _
        rw [inv_mul_cancel]
      rw [a1, a2]
      have T1 := T g
      have T2 := T g⁻¹
      rw [inv_inv] at T2
      have hxy : ¬ (HP g ↔ HP g⁻¹) :=
         side_logic s1 s2 hb
      by_cases b1 : HP g
      · have b2 : ¬ HP g⁻¹ := fun h' => hxy ⟨fun _ => h', fun _ => b1⟩
        rw [T1.2 b2, T2.1 b1]
        generalize tq h p N N' n q (bil n (emb p)) ((1:Γ) : Γ ⧸ Subgroup.zpowers h) = u
        revert u; decide
      · have b2 : HP g⁻¹ := by by_contra h'; exact hxy ⟨fun h'' => absurd h'' b1, fun h'' => absurd h'' h'⟩
        rw [T1.1 b2, T2.2 b1]
        generalize tq h p N N' n q (bil n (emb p)) ((1:Γ) : Γ ⧸ Subgroup.zpowers h) = u
        revert u; decide
    · intro x hx
      induction x using QuotientGroup.induction_on with
      | H k =>
        by_contra hc
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
        apply hx
        show tq h p N N' n q (bil n (emb p)) (k : Γ ⧸ Subgroup.zpowers h) -
          tq h p N N' n q (bil n (emb p)) ((g⁻¹*k : Γ) : Γ ⧸ Subgroup.zpowers h) = 0
        have es := edge_same hΓ F hh hg (j := k⁻¹) (fun m hm => hc.1 (by
            rw [eq_comm, QuotientGroup.eq]; exact ⟨-m, by simp [← hm]⟩)) (fun m hm => hc.2 (by
            rw [QuotientGroup.eq]; exact ⟨m, hm.symm⟩))
        rw [← hHP, ← hHP] at es
        have T1 := T k
        have T2 := T (g⁻¹*k)
        rw [mul_inv_rev, inv_inv] at T2
        by_cases b : HP k⁻¹
        · rw [T1.1 b, T2.1 (es.1 b), sub_self]
        · rw [T1.2 b, T2.2 (fun h' => b (es.2 h')), sub_self]
  · exfalso
    push Not at I
    have hB : ∀ g, Gab p g → (∀ m : ℤ, g ≠ h^m) → ¬ Btw g := by
      intro g hg hgk hb
      have hb' := (I g hg hgk).1 hb
      have := btw_lt ((hBtw g).1 hb) ((hBtw g⁻¹).1 hb')
      exact absurd (hmin g hg) (not_le.2 this)
    obtain ⟨τ, hτ⟩ : ∃ τ : Prop, τ ↔ (0 < J ↔ (ang p (h • p) < ang p (h⁻¹ • p) ↔ False)) := ⟨_, Iff.rfl⟩
    have hE : ∀ g, Gab p g → (∀ m : ℤ, g ≠ h^m) → (HP g ↔ τ) := by
      intro g hg hgk
      rw [hHP, hJ g hg hgk, hτ, iff_false_intro (hB g hg hgk)]
    have hall : ∀ k : Γ, (∃ m : ℤ, k = h^m) ∨ (HP k ↔ τ) := by
      refine gab_ind hΓ p (Or.inl ⟨0, by simp⟩) ?_
      intro k g hg hk
      by_cases hkg : ∃ m : ℤ, k*g = h^m
      · exact Or.inl hkg
      right
      by_cases hk' : ∃ m : ℤ, k = h^m
      · obtain ⟨m, hm⟩ := hk'
        rw [hHP, hm, mul_smul, HF_zpow F, ← hHP]
        exact hE g hg (fun m' h' => hkg ⟨m+m', by rw [hm, h', zpow_add]⟩)
      · push Not at hk' hkg
        have es := edge_same hΓ F hh hg hk' hkg
        rw [← hHP, ← hHP] at es
        rcases hk with ⟨m, hm⟩ | hk
        · exact absurd hm (hk' m)
        · exact es.symm.trans hk
    have hpow : ∀ m : ℤ, bil n (emb (h^m • p)) = bil n (emb p) := fun m => (frm_zpow F m p).2.2
    obtain ⟨k1, hk1⟩ := far_side hΓ F (s := 1) (by norm_num) (abs_nonneg (bil n (emb p)))
    obtain ⟨k2, hk2⟩ := far_side hΓ F (s := -1) (by norm_num) (abs_nonneg (bil n (emb p)))
    rw [one_mul] at hk1
    have ab1 := le_abs_self (bil n (emb p))
    have ab2 := neg_abs_le (bil n (emb p))
    have ab3 := abs_nonneg (bil n (emb p))
    have g1 := HF_big F (x := k1 • p) (sq_lt_sq.2 (lt_of_lt_of_le hk1 (le_abs_self _)))
    have g2 := HF_big F (x := k2 • p) (sq_lt_sq.2 (lt_of_lt_of_le hk2 (by rw [neg_one_mul]; exact neg_le_abs _)))
    rw [← hHP] at g1 g2
    have t1 : τ := by
      rcases hall k1 with ⟨m, hm⟩ | h'
      · rw [hm, hpow] at hk1; linarith
      · exact h'.1 (g1.2 (by linarith))
    have t2 : ¬ τ := by
      rcases hall k2 with ⟨m, hm⟩ | h'
      · rw [hm, hpow] at hk2; linarith
      · intro hτ'
        have := g2.1 (h'.2 hτ'); linarith
    exact t2 t1

/-- NONVANISHING: some closed geodesic is crossed an odd number of times by some group element.
Equivalently the first mod 2 homology of the closed surface is nonzero. -/
lemma odd_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) :
    ∃ (φ : Γ → ZMod 2) (h : Γ) (d : ℝ → Half) (S : ℝ) (g : Γ), LH φ h d S ∧ φ g ≠ 0 := by
  obtain ⟨h, g, d, S, n, hn, hd, hz, x0, t, ht, hne⟩ := broken_side hΓ
  obtain ⟨φ, hφ, hs⟩ := odd_of_side hΓ hd n hn hz x0 t ht
  exact ⟨φ, h, d, S, g, hφ, by rw [hs]; exact hne⟩

/-- a corner between two transverse closed geodesics is strictly longer than the straight path -/
lemma corner_lt {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) {A B : Γ}
    {α β : ℝ → Half} {T S : ℝ} (hα : AxisOf A α T) (hβ : AxisOf B β S) (sβ : SimpleClosed Γ β S)
    (hAB : ∀ (k : Γ) (n : ℤ), k*A*k⁻¹ ≠ B^n) {k : Γ} {s s' t t0 : ℝ} (h : k • α s = β t) (hs : s ≠ s') (ht : t ≠ t0) :
    distance (β t0) (k • α s') < |t0-t| + |s-s'| := by
  have hle : distance (β t0) (k • α s') ≤ |t0-t| + |s-s'| := by
    refine (dist_tri _ (β t) _).trans ?_
    rw [hβ.2.1]
    nth_rw 1 [← h]
    rw [distance_smul k (hΓ.1 k), hα.2.1]
  refine lt_of_le_of_ne hle fun heq => ?_
  have e1 : distance (k • α s') (β t) = |s-s'| := by
    rw [← h, distance_smul k (hΓ.1 k), hα.2.1, abs_sub_comm]
  rw [dist_symm] at heq
  have hp : 0 < |s-s'| := abs_pos.2 (sub_ne_zero.2 hs)
  have : ∃ b, k • α s' = β b := by
    rcases lt_or_gt_of_ne ht with h1 | h1
    · refine ⟨t-|s-s'|, on_line hβ.2.1 ht ?_ ?_⟩
      · rw [e1, sub_sub_cancel_left, abs_neg, abs_abs]
      · rw [heq, abs_of_pos (by linarith : 0 < t0-t), abs_of_neg (by linarith : t-|s-s'|-t0 < 0)]; ring
    · refine ⟨t+|s-s'|, on_line hβ.2.1 ht ?_ ?_⟩
      · rw [e1, add_sub_cancel_left, abs_abs]
      · rw [heq, abs_of_neg (by linarith : t0-t < 0), abs_of_pos (by linarith : 0 < t+|s-s'|-t0)]; ring
  obtain ⟨b, hb⟩ := this
  obtain ⟨δ, c0, -, h5⟩ := two_points (geo_smul hΓ k hα.2.1) hβ.2.1 hs h hb
  have h6 := h5 (0+T)
  have h7 := h5 0
  try simp only [] at h6 h7
  rw [← hα.2.2] at h6
  obtain ⟨n, h8, -⟩ := line_simple hΓ hβ sβ (h := k*A*k⁻¹) (u := δ*0+c0) (r := δ*(0+T)+c0) (by
    rw [← h7, mul_smul, inv_smul_smul, mul_smul, h6])
  exact hAB k n h8

lemma good_exists {Γ : Type*} [Group Γ] [MulAction Γ Half] (hΓ : CompactHyperbolicAction Γ) :
    ∃ A B : Γ, Good A B := by
  obtain ⟨φ0, _, _, _, g0, Hφ0, hne⟩ := odd_exists hΓ
  have one : ∀ {φ : Γ → ZMod 2}, (∀ g g', φ (g*g') = φ g + φ g') → φ 1 = 0 := fun {φ} add => by
    have := add 1 1; rw [mul_one] at this; exact (left_eq_add.1 this)
  have inv : ∀ {φ : Γ → ZMod 2}, (∀ g g', φ (g*g') = φ g + φ g') → ∀ g, φ g⁻¹ = - φ g := fun {φ} add g => by
    have := add g⁻¹ g
    rw [inv_mul_cancel, one add] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have conj : ∀ {φ : Γ → ZMod 2}, (∀ g g', φ (g*g') = φ g + φ g') → ∀ k g, φ (k*g*k⁻¹) = φ g :=
    fun {φ} add k g => by rw [add, add, inv add]; ring
  -- the shortest essential curve
  obtain ⟨A, ⟨φ1, h1, d1, S1, H1, hA1⟩, α, T, hα, sα, mα⟩ := min_simple hΓ
    {g | ∃ (φ : Γ → ZMod 2) (h : Γ) (d : ℝ → Half) (S : ℝ), LH φ h d S ∧ φ g ≠ 0} ⟨g0, φ0, _, _, _, Hφ0, hne⟩
    (fun k g ⟨φ, h, d, S, H, hh⟩ => ⟨φ, h, d, S, H, by rwa [conj H.2.1]⟩)
    (fun ⟨φ, h, d, S, H, hh⟩ => hh (one H.2.1)) (fun u v ⟨φ, h, d, S, H, hh⟩ => by
      by_cases hu : φ u = 0
      · exact Or.inr ⟨φ, h, d, S, H, fun hv => hh (by rw [H.2.1, hu, hv, add_zero])⟩
      · exact Or.inl ⟨φ, h, d, S, H, hu⟩)
  obtain ⟨φ, HA⟩ := LH_exists hΓ hα
  have add := HA.2.1
  have hAA : φ A = 0 := simple_zero hΓ HA hα sα ⟨1, fun t => ⟨t, (one_smul _ _).symm⟩⟩
  have add1 := H1.2.1
  have hφh : φ h1 ≠ 0 := by
    rw [← LH_symm hΓ H1 HA]
    · exact hA1
    intro k s s' t t' hs e1 e2
    -- otherwise the lines agree and `A` would not be crossed
    apply hA1
    refine simple_zero hΓ H1 hα sα ⟨k⁻¹, fun x => ?_⟩
    have htt : t ≠ t' := by
      intro h; subst h
      have := hα.2.1 s s'
      rw [← e1, ← e2, distance_eq, dist_self] at this
      exact hs (by linarith [abs_eq_zero.1 this.symm])
    obtain ⟨δ, c0, -, h5⟩ := two_points (geo_smul hΓ k H1.1.2.1) hα.2.1 htt e1 e2
    exact ⟨δ*x+c0, by rw [← h5]; exact (inv_smul_smul _ _).symm⟩
  -- the shortest curve crossing it oddly
  obtain ⟨B0, hB0, β0, S, hβ0, sβ0, mβ⟩ := min_simple hΓ {g | φ g ≠ 0} ⟨h1, hφh⟩
    (fun k g hh => by simp only [Set.mem_setOf_eq] at *; rwa [conj add])
    (by simp only [Set.mem_setOf_eq, not_not]; exact one add) (fun u v hh => by
      simp only [Set.mem_setOf_eq] at *
      by_contra hcon
      simp only [not_or, not_not] at hcon
      exact hh (by rw [add, hcon.1, hcon.2, add_zero]))
  simp only [Set.mem_setOf_eq] at hB0 mα mβ
  -- they meet
  have hmeet : ∃ s t, Orbit (Γ := Γ) (α s) (β0 t) := by
    by_contra hcon
    push Not at hcon
    exact hB0 (HA.2.2.1 _ _ _ hβ0 fun s t h => hcon t s (orbit_symm h))
  obtain ⟨s0, t0, k0, hk0⟩ := hmeet
  have shift : ∀ {w : Γ} {c : ℝ → Half} {R : ℝ} (r : ℝ) (k : Γ), AxisOf w c R → SimpleClosed Γ c R →
      AxisOf (k*w*k⁻¹) (fun t => k • c (t+r)) R ∧ SimpleClosed Γ (fun t => k • c (t+r)) R := by
    intro w c R r k hc sc
    have a : AxisOf (k*w*k⁻¹) (fun t => k • c (t+r)) R := by
      refine ⟨hc.1, fun s t => ?_, fun t => ?_⟩
      · try simp only []
        rw [distance_smul k (hΓ.1 k), hc.2.1]; congr 1; ring
      · try simp only []
        rw [mul_smul, inv_smul_smul, mul_smul, hc.2.2]; congr 2; ring
    refine ⟨a, ⟨a.1, a.2.1, _, a.2.2⟩, ?_⟩
    rintro s hs t ht ⟨g, hg⟩
    obtain ⟨n, -, h2⟩ := line_simple hΓ hc sc (h := k⁻¹*g*k) (u := s+r) (r := t+r) (by
      try simp only [] at hg
      rw [mul_smul, mul_smul, hg, inv_smul_smul])
    have h3 : t - s = n*R := by linarith
    have := int_mul_small (m := n) hc.1 (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2])
    rw [this] at h3; simp at h3; linarith
  obtain ⟨hα', sα'⟩ := shift s0 1 hα sα
  obtain ⟨hβ, sβ⟩ := shift t0 k0⁻¹ hβ0 sβ0
  obtain ⟨a, ha⟩ : ∃ a, a = fun t => (1:Γ) • α (t+s0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = fun t => k0⁻¹ • β0 (t+t0) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = k0⁻¹*B0*k0⁻¹⁻¹ := ⟨_, rfl⟩
  rw [one_mul, inv_one, mul_one] at hα'
  rw [← ha] at hα' sα'
  rw [← hb] at hβ sβ
  rw [← hB] at hβ
  have hAB : φ B ≠ 0 := by rw [hB, conj add]; exact hB0
  have hab : a 0 = b 0 := by
    rw [ha, hb]; simp only [zero_add, one_smul]; rw [← hk0, inv_smul_smul]
  have hT := hα.1
  have hS := hβ.1
  have hTS : T ≤ S := by
    have := mα B ⟨φ, _, _, _, HA, hAB⟩ (b 0)
    rwa [hβ.2.2, hβ.2.1, abs_sub_comm, abs_of_pos (by linarith), zero_add, sub_zero] at this
  have npow : ∀ n : ℤ, φ (A^n) = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, one add]
    | succ n ih => rw [zpow_add_one, add, ih, hAA, add_zero]
    | pred n ih => rw [zpow_sub_one, add, ih, inv add, hAA, neg_zero, add_zero]
  have hnp : ∀ (k : Γ) (n : ℤ), k*A*k⁻¹ ≠ B^n := by
    intro k n h
    -- `B` preserves the line `k α`
    have hk1 : AxisOf (B^n) (fun t => k • α (t+0)) T := h ▸ (shift 0 k hα sα).1
    have hline : ∃ x y, k • α x = b y ∧ k • α (x+T) = b (y+n*S) := by
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0, zpow_zero] at h
        have hA0 : A = 1 := by
          have := congrArg (fun z => k⁻¹*z*k) h
          simpa [mul_assoc] using this
        exact hA1 (by rw [hA0, one add1])
      rcases lt_or_gt_of_ne hn0 with hn | hn
      · have hr : AxisOf (B^n) (fun t => b (-t)) (-(n*S)) := by
          refine ⟨by have : (n:ℝ) < 0 := by exact_mod_cast hn
                     nlinarith, fun s t => ?_, fun t => ?_⟩
          · try simp only []
            rw [hβ.2.1, ← abs_neg]; congr 1; ring
          · try simp only []
            rw [axis_zpow hβ]; congr 1; ring
        obtain ⟨c0, hc0⟩ := axis_unique (B^n) (hΓ.1 _) hr.1 hk1.1 hr.2.1 hk1.2.1 hr.2.2 hk1.2.2
        have q := hc0 0
        simp only [zero_add, add_zero] at q
        refine ⟨0, -c0, q, ?_⟩
        rw [← axis_zpow hβ, ← q]
        have := hk1.2.2 0
        simp only [zero_add, add_zero] at this
        rw [zero_add]; exact this.symm
      · have hr : AxisOf (B^n) b (n*S) := by
          refine ⟨by have : (0:ℝ) < n := by exact_mod_cast hn
                     positivity, hβ.2.1, fun t => axis_zpow hβ n t⟩
        obtain ⟨c0, hc0⟩ := axis_unique (B^n) (hΓ.1 _) hr.1 hk1.1 hr.2.1 hk1.2.1 hr.2.2 hk1.2.2
        have q := hc0 0
        simp only [zero_add, add_zero] at q
        refine ⟨0, c0, q, ?_⟩
        rw [← axis_zpow hβ, ← q]
        have := hk1.2.2 0
        simp only [zero_add, add_zero] at this
        rw [zero_add]; exact this.symm
    obtain ⟨x, y, e1, e2⟩ := hline
    obtain ⟨δ, c0, -, h5⟩ := two_points (geo_smul hΓ k hα.2.1) hβ.2.1 (s := x) (t := x+T) (by linarith) e1 e2
    have hyy : y ≠ y+n*S := by
      intro h0
      rw [← h0, ← e1] at e2
      have h6 := MulAction.injective k e2
      have := hα.2.1 (x+T) x
      rw [h6, distance_eq, dist_self, add_sub_cancel_left, abs_of_pos hT] at this
      linarith
    obtain ⟨δ', c0', -, h6⟩ := two_points hβ.2.1 (geo_smul hΓ k hα.2.1) hyy e1.symm e2.symm
    have h7 := h6 0
    have h8 := h6 (0+S)
    try simp only [] at h7 h8
    rw [← hβ.2.2, h7] at h8
    obtain ⟨m, h9, -⟩ := line_simple hΓ hα sα (h := k⁻¹*B*k) (u := δ'*0+c0') (r := δ'*(0+S)+c0') (by
      rw [mul_smul, mul_smul, h8, inv_smul_smul])
    apply hAB
    have h10 : B = k*A^m*k⁻¹ := by rw [← h9]; group
    rw [h10, conj add, npow]
  refine ⟨A, B, a, T, b, S, hα', hβ, sα', sβ, hab, ?_⟩
  rintro s hs t ht ⟨k, hk⟩
  by_cases s00 : s = 0
  · refine ⟨s00, ?_⟩
    rw [s00, hab] at hk
    exact (sβ.2 0 ⟨le_rfl, hS⟩ t ht ⟨k, hk⟩).symm
  by_cases t00 : t = 0
  · refine ⟨?_, t00⟩
    rw [t00, ← hab] at hk
    exact sα'.2 s hs 0 ⟨le_rfl, hT⟩ ⟨k, hk⟩
  exfalso
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm s00)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm t00)
  have hsT := hs.2
  have htS := ht.2
  -- the four corner loops
  have d1 : distance (b 0) (k • b 0) < t + s := by
    have := corner_lt hΓ hα' hβ sβ hnp hk (s' := 0) (t0 := 0) s00 t00
    rwa [hab, zero_sub, abs_neg, sub_zero, abs_of_pos hs0, abs_of_pos ht0] at this
  have d2 : distance (b 0) ((k*A) • b 0) < t + (T-s) := by
    have := corner_lt hΓ hα' hβ sβ hnp hk (s' := 0+T) (t0 := 0) (by linarith) t00
    rwa [← hα'.2.2, hab, ← mul_smul, zero_sub, abs_neg, abs_of_pos ht0, abs_sub_comm, zero_add,
      abs_of_pos (by linarith : 0 < T-s)] at this
  have d3 : distance (k • b 0) ((B*k⁻¹) • k • b 0) < (S-t) + s := by
    have := corner_lt hΓ hα' hβ sβ hnp hk (s' := 0) (t0 := 0+S) s00 (by linarith)
    rwa [← hβ.2.2, hab, sub_zero, abs_of_pos hs0, zero_add, abs_of_pos (by linarith : 0 < S-t), dist_symm] at this |>
      fun h => by rwa [mul_smul, inv_smul_smul]
  have d4 : distance ((k*A) • b 0) ((B*(k*A)⁻¹) • (k*A) • b 0) < (S-t) + (T-s) := by
    have := corner_lt hΓ hα' hβ sβ hnp hk (s' := 0+T) (t0 := 0+S) (by linarith) (by linarith)
    rw [← hα'.2.2, ← hβ.2.2, hab, ← mul_smul, zero_add, zero_add, abs_of_pos (by linarith : 0 < S-t), abs_sub_comm s T,
      abs_of_pos (by linarith : 0 < T-s), dist_symm] at this
    rwa [mul_smul (B), inv_smul_smul]
  have mα' : ∀ g y, distance y (g • y) < T → φ1 g = 0 := by
    intro g y hy
    by_contra hcon
    exact absurd (mα g ⟨φ1, _, _, _, H1, hcon⟩ y) (not_le.2 hy)
  have mβ' : ∀ g y, distance y (g • y) < S → φ g = 0 := by
    intro g y hy
    by_contra hcon
    exact absurd (mβ g hcon y) (not_le.2 hy)
  have fin : ∀ (w u v : Γ) (p q r : Half) (x y : ℝ), x ≤ T/2 → y ≤ S/2 →
      distance p (w • p) < y + x → distance q (u • q) < (S-y) + x → distance r (v • r) < y + (T-x) →
      (φ w = 0 → φ u ≠ 0) → (φ1 w = 0 → φ1 v = 0 → φ1 A = 0) → False := by
    intro w u v p q r x y hx hy e1 e2 e3 c1 c2
    have w0 := mβ' w p (by linarith)
    have c3 : y < x := by
      by_contra hcon
      push Not at hcon
      exact c1 w0 (mβ' u q (by linarith))
    exact hA1 (c2 (mα' w p (by linarith)) (mα' v r (by linarith)))
  rcases le_total s (T/2) with h2 | h2 <;> rcases le_total t (S/2) with h3 | h3
  · refine fin k (B*k⁻¹) (k*A) _ _ _ s t h2 h3 d1 d3 d2 (fun w0 => ?_) (fun w0 v0 => ?_)
    · rw [add, inv add, w0, neg_zero, add_zero]; exact hAB
    · rwa [add1, w0, zero_add] at v0
  · refine fin (B*k⁻¹) k (B*(k*A)⁻¹) _ _ _ s (S-t) h2 (by linarith) d3 (by linarith) d4 (fun w0 => ?_) (fun w0 v0 => ?_)
    · intro hc
      rw [add, inv add, hc, neg_zero, add_zero] at w0; exact hAB w0
    · rw [add1, inv add1, add1] at v0
      rw [add1, inv add1] at w0
      linear_combination w0 - v0
  · refine fin (k*A) (B*(k*A)⁻¹) k _ _ _ (T-s) t (by linarith) h3 d2 d4 (by linarith) (fun w0 => ?_) (fun w0 v0 => ?_)
    · rw [add, inv add, w0, neg_zero, add_zero]; exact hAB
    · rwa [add1, v0, zero_add] at w0
  · refine fin (B*(k*A)⁻¹) (k*A) (B*k⁻¹) _ _ _ (T-s) (S-t) (by linarith) (by linarith) d4 (by linarith) (by linarith)
      (fun w0 => ?_) (fun w0 v0 => ?_)
    · intro hc
      rw [add, inv add, hc, neg_zero, add_zero] at w0; exact hAB w0
    · rw [add1, inv add1, add1] at w0
      rw [add1, inv add1] at v0
      linear_combination v0 - w0

/-- Geometric core: an invariant null set without closed geodesics, approximated by simple
closed geodesics. -/
lemma core {Γ : Type*} [Group Γ] [MulAction Γ Half]
    (D : Set Plane) (hΓ : CompactHyperbolicAction Γ) (hD : FundamentalRegion Γ D) :
    ∃ Λ : Set Half, IsClosed Λ ∧ (∀ g : Γ, ∀ p, p ∈ Λ → g • p ∈ Λ) ∧
      MeasureTheory.volume ((Subtype.val '' Λ : Set Plane) ∩ D) = 0 ∧
      (∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → ∃ t, c t ∉ Λ) ∧
      ∀ φ : Half → ℝ, Continuous φ → (∀ g : Γ, ∀ p, φ (g • p) = φ p) → (∀ p, 0 ≤ φ p) →
        (∀ p, φ p ≤ 1) → (∀ p ∈ Λ, φ p = 0) → ∀ ε : ℝ, 0 < ε →
        ∃ c : ℝ → Half, ∃ T : ℝ, SimpleClosed Γ c T ∧ ∫ t in (0:ℝ)..T, φ (c t) < ε * T := by
  haveI := countable_group hΓ
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  -- one stage of the construction
  have stage : ∀ (n : ℕ) (q : {q : Γ × Γ // Good q.1 q.2}), ∃ (k : ℕ) (Z W' : Set Half), 1 ≤ k ∧
      IsClosed W' ∧ (∀ g : Γ, ∀ p, p ∈ W' → g • p ∈ W') ∧
      MeasureTheory.volume ((Subtype.val '' W' : Set Plane) ∩ (D ∩ Metric.closedBall 0 n))
        ≤ ENNReal.ofReal (1/((n:ℝ)+1)) ∧
      (∀ w ∈ Submonoid.closure {q.1.1^k*q.1.2, q.1.1}, ∀ c T, AxisOf w c T → ∀ t, c t ∈ W') ∧
      (∀ c T, Closed Γ c T → (∀ t, c t ∈ Z) →
        ∀ t, ∃ a S, AxisOf q.1.1 a S ∧ ∃ s, Orbit (Γ := Γ) (c t) (a s)) ∧
      (∀ i ≤ n, ∀ c T, AxisOf (e i) c T → (∀ t, c t ∈ W') → ∀ t, c t ∈ Z) := by
    intro n q
    obtain ⟨Z, z1, z2, z3, z4, z5⟩ := good_near hΓ q.2
    have hP : ∀ i, ∃ p : Half, (∃ c T, AxisOf (e i) c T ∧ ∃ t, c t ∉ Z) →
        p ∉ Z ∧ ∃ c T, AxisOf (e i) c T ∧ ∃ t, c t = p := by
      intro i
      by_cases h : ∃ c T, AxisOf (e i) c T ∧ ∃ t, c t ∉ Z
      · obtain ⟨c, T, h1, t, ht⟩ := h
        exact ⟨c t, fun _ => ⟨ht, c, T, h1, t, rfl⟩⟩
      · exact ⟨⟨(0,1), (one_pos : (0:ℝ) < 1)⟩, fun h' => absurd h' h⟩
    choose P hP using hP
    obtain ⟨W, W', w1, w2, w3, w4, w5, w6, w7, w8⟩ := thicken hΓ D hD.1 hD.2.1 Z z1 z2
      (MeasureTheory.measure_mono_null Set.inter_subset_left z3) n P
    obtain ⟨k, hk, hkW⟩ := z5 W w1 w5 w2
    refine ⟨k, Z, W', hk, w4, w6, w8, fun w hw c T hc t => w3 (hkW w hw c T hc t), z4, ?_⟩
    intro i hi c T hc hcW
    by_contra hcon
    push Not at hcon
    obtain ⟨p1, c', T', hc', t', ht'⟩ := hP i ⟨c, T, hc, hcon⟩
    obtain ⟨u, hu⟩ := axis_unique (e i) (hΓ.1 _) hc.1 hc'.1 hc.2.1 hc'.2.1 hc.2.2 hc'.2.2
    refine w7 i hi p1 ?_
    rw [← ht', hu]
    exact hcW _
  choose k Z W' k1 s1 s2 s3 s4 s5 s6 using stage
  obtain ⟨A0, B0, h0⟩ := good_exists hΓ
  let Q : ℕ → {q : Γ × Γ // Good q.1 q.2} := fun n => Nat.rec ⟨(A0, B0), h0⟩
    (fun n q => ⟨(q.1.1^(k n q)*q.1.2, q.1.1), good_twist hΓ q.2 (k1 n q)⟩) n
  have hQ1 : ∀ n, (Q (n+1)).1.1 = (Q n).1.1^(k n (Q n))*(Q n).1.2 := fun n => rfl
  have hQ2 : ∀ n, (Q (n+1)).1.2 = (Q n).1.1 := fun n => rfl
  let M : ℕ → Submonoid Γ := fun n => Submonoid.closure {(Q n).1.1, (Q n).1.2}
  have hM : Antitone M := by
    apply antitone_nat_of_succ_le
    intro n
    have a1 : (Q n).1.1 ∈ M n := Submonoid.subset_closure (by simp)
    have a2 : (Q n).1.2 ∈ M n := Submonoid.subset_closure (by simp)
    refine Submonoid.closure_le.2 ?_
    rintro x (hx | hx)
    · rw [hx, hQ1]; exact mul_mem (pow_mem a1 _) a2
    · rw [Set.mem_singleton_iff.1 hx, hQ2]; exact a1
  let V : ℕ → Set Half := fun n => W' n (Q n)
  have hV : ∀ n m, n < m → ∀ c T, AxisOf (Q m).1.1 c T → ∀ t, c t ∈ V n := by
    intro n m hnm c T hc
    have : (Q m).1.1 ∈ M (n+1) := hM hnm (Submonoid.subset_closure (by simp))
    exact s4 n (Q n) _ this c T hc
  refine ⟨⋂ n, V n, isClosed_iInter fun n => s1 n _, ?_, ?_, ?_, ?_⟩
  · intro g p hp
    rw [Set.mem_iInter] at hp ⊢
    exact fun n => s2 n _ g p (hp n)
  · have hm : ∀ m : ℕ, MeasureTheory.volume
        ((Subtype.val '' (⋂ n, V n) : Set Plane) ∩ (D ∩ Metric.closedBall 0 (m:ℝ))) = 0 := by
      intro m
      have hl : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) Filter.atTop (nhds 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def] using this
      refine le_antisymm (ge_of_tendsto hl ?_) bot_le
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      refine le_trans (MeasureTheory.measure_mono ?_) (s3 n (Q n))
      refine Set.inter_subset_inter (Set.image_mono (Set.iInter_subset _ n))
        (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by exact_mod_cast hn)))
    have hcov : (Subtype.val '' (⋂ n, V n) : Set Plane) ∩ D ⊆
        ⋃ m : ℕ, (Subtype.val '' (⋂ n, V n) : Set Plane) ∩ (D ∩ Metric.closedBall 0 (m:ℝ)) := by
      intro p hp
      obtain ⟨m, hm⟩ := exists_nat_ge (dist p 0)
      exact Set.mem_iUnion.2 ⟨m, hp.1, hp.2, hm⟩
    exact MeasureTheory.measure_mono_null hcov (MeasureTheory.measure_iUnion_null hm)
  · intro c T hc
    by_contra hcon
    push Not at hcon
    obtain ⟨g, hg⟩ := hc.2.2
    obtain ⟨i, hi⟩ := he g
    have hax : AxisOf (e i) c T := ⟨hc.1, hc.2.1, by rw [hi]; exact hg⟩
    have hin : ∀ n t, c t ∈ V n := fun n t => Set.mem_iInter.1 (hcon t) n
    have b1 := s5 i (Q i) c T hc (s6 i (Q i) i le_rfl c T hax (hin i))
    have b2 := s5 (i+1) (Q (i+1)) c T hc (s6 (i+1) (Q (i+1)) i (Nat.le_succ i) c T hax (hin (i+1)))
    exact no_common hΓ (Q (i+1)).2 hc b2 b1
  · intro φ hφ hφi _ _ hφ0 ε hε
    obtain ⟨-, -, -, K, hK, hKc⟩ := id hΓ
    obtain ⟨F, hF⟩ := (hK.inter_right (isClosed_le continuous_const hφ : IsClosed {p | ε/2 ≤ φ p})).elim_finite_subfamily_closed
      V (fun n => s1 n _) (by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro p ⟨⟨-, h1⟩, h2⟩
        have h1' : ε/2 ≤ φ p := h1
        rw [hφ0 p h2] at h1'
        linarith)
    let m := F.sup id + 1
    obtain ⟨c, T, d, S, hc, -, hcs, -⟩ := (Q m).2
    refine ⟨c, T, hcs, ?_⟩
    have hsmall : ∀ t, φ (c t) ≤ ε/2 := by
      intro t
      by_contra hcon
      push Not at hcon
      obtain ⟨g, hg⟩ := hKc (c t)
      have : g • c t ∈ (K ∩ {p | ε/2 ≤ φ p}) ∩ ⋂ i ∈ F, V i := by
        refine ⟨⟨hg, ?_⟩, ?_⟩
        · change ε/2 ≤ φ (g • c t); rw [hφi]; exact hcon.le
        · refine Set.mem_iInter₂.2 fun i hi => s2 i _ g _ (hV i m ?_ c T hc t)
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [hF] at this
      exact this
    have hcc : Continuous (fun t => φ (c t)) := hφ.comp (geod_continuous hc.2.1)
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hc.1.le (hcc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := ε/2)) (fun x _ => hsmall x)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    nlinarith [hc.1]

end Prove2MeSteinerbergerHyperbolicGeodesics.Proof_nonattaining_base_function

open Prove2MeSteinerbergerHyperbolicGeodesics.Proof_nonattaining_base_function

theorem Prove2MeSteinerbergerHyperbolicGeodesics.nonattaining_base_function {Γ : Type*} [Group Γ] [MulAction Γ Half]
    (D : Set Plane) (hΓ : CompactHyperbolicAction Γ) (hD : FundamentalRegion Γ D) :
    ∃ f : Plane → ℝ, SmoothMeanZero Γ D f ∧ ∃ M : ℝ, 0 < M ∧
      (∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → |mean f c T| < M) ∧
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ → Half, ∃ T : ℝ,
        SimpleClosed Γ c T ∧ M-ε < mean f c T) ∧
      ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∀ c : ℝ → Half, ∀ T : ℝ,
        Closed Γ c T → T ≤ L → |mean f c T| ≤ M-η := by
  obtain ⟨Λ, hc, hinv, hvol, hncl, happ⟩ := core D hΓ hD
  obtain ⟨h0, hs, hi, hz, hp⟩ := exists_inv hΓ Λ hc hinv
  obtain ⟨hDm, hDU, -, hInt, hA⟩ := hD
  have hnn : ∀ p ∈ Upper, 0 ≤ h0 p := by
    intro p hpU
    by_cases h : (⟨p, hpU⟩ : Half) ∈ Λ
    · exact (hz _ h).ge
    · exact (hp _ h).le
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let H : ℕ → Plane → ℝ := fun n p => h0 p / (h0 p + δ n)
  have hHs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (H n) Upper := fun n =>
    hs.div (hs.add contDiffOn_const) (fun p hpU => (add_pos_of_nonneg_of_pos (hnn p hpU) (hδ n)).ne')
  have hH0 : ∀ n, ∀ p ∈ Upper, 0 ≤ H n p := fun n p hpU =>
    div_nonneg (hnn p hpU) (add_pos_of_nonneg_of_pos (hnn p hpU) (hδ n)).le
  have hH1 : ∀ n, ∀ p ∈ Upper, H n p ≤ 1 := fun n p hpU =>
    (div_le_one (add_pos_of_nonneg_of_pos (hnn p hpU) (hδ n))).2 (by linarith [hδ n])
  have hρ0 : ∀ p, 0 ≤ areaDensity p := fun p => by unfold areaDensity; positivity
  have hmeas : ∀ n, MeasureTheory.AEStronglyMeasurable (fun p => H n p * areaDensity p)
      (MeasureTheory.volume.restrict D) := fun n =>
    (((hHs n).continuousOn.mono hDU).aestronglyMeasurable hDm).mul hInt.aestronglyMeasurable
  have hbd : ∀ n, ∀ᵐ p ∂(MeasureTheory.volume.restrict D), ‖H n p * areaDensity p‖ ≤ areaDensity p := by
    intro n
    filter_upwards [MeasureTheory.ae_restrict_mem hDm] with p hpD
    rw [Real.norm_of_nonneg (mul_nonneg (hH0 n p (hDU hpD)) (hρ0 p))]
    exact mul_le_of_le_one_left (hρ0 p) (hH1 n p (hDU hpD))
  have hHint : ∀ n, MeasureTheory.Integrable (fun p => H n p * areaDensity p)
      (MeasureTheory.volume.restrict D) := fun n => hInt.mono' (hmeas n) (hbd n)
  have hlim : Filter.Tendsto (fun n => ∫ p in D, H n p * areaDensity p) Filter.atTop
      (nhds (∫ p in D, areaDensity p)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence areaDensity hmeas hInt hbd ?_
    have hae : ∀ᵐ p ∂(MeasureTheory.volume.restrict D), p ∉ (Subtype.val '' Λ : Set Plane) := by
      rw [MeasureTheory.ae_iff]
      simp only [not_not, Set.setOf_mem_eq]
      rwa [MeasureTheory.Measure.restrict_apply' hDm]
    filter_upwards [MeasureTheory.ae_restrict_mem hDm, hae] with p hpD hpΛ
    have hpos : 0 < h0 p := hp ⟨p, hDU hpD⟩ (fun h => hpΛ ⟨_, h, rfl⟩)
    have e1 : Filter.Tendsto (fun n => h0 p + δ n) Filter.atTop (nhds (h0 p + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add _
    have e2 := ((tendsto_const_nhds (x := h0 p)).div e1 (by simpa using hpos.ne')).mul_const (areaDensity p)
    simpa [hpos.ne'] using e2
  set A := ∫ p in D, areaDensity p with hAdef
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (half_lt_self hA))).exists
  set I := ∫ p in D, H n p * areaDensity p with hIdef
  let a := I / A
  have haA : a * A = I := div_mul_cancel₀ _ hA.ne'
  have ha : 1/2 < a := by
    rw [lt_div_iff₀ hA]; linarith
  have hHi : ∀ g : Γ, ∀ p : Half, H n (g • p).val = H n p.val := fun g p => by
    simp only [H, hi]
  have hHc : Continuous (fun p : Half => H n p.val) :=
    (hHs n).continuousOn.comp_continuous continuous_subtype_val (fun p => p.property)
  have hmean : ∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T →
      mean (fun p => a - H n p) c T = a - (∫ t in (0:ℝ)..T, H n (c t).val)/T := by
    intro c T hcl
    have hcc : Continuous (fun t => H n (c t).val) := hHc.comp (geod_continuous hcl.2.1)
    simp only [mean]
    rw [intervalIntegral.integral_sub (by simp) (hcc.intervalIntegrable _ _)]
    have := hcl.1.ne'
    simp
    field_simp
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => a - H n p) Upper := contDiffOn_const.sub (hHs n)
  have hfi : ∀ g : Γ, ∀ p : Half, (fun p => a - H n p) (g • p).val = (fun p => a - H n p) p.val :=
    fun g p => by simp only [hHi]
  have hstrict : ∀ c : ℝ → Half, ∀ T : ℝ, Closed Γ c T → |mean (fun p => a - H n p) c T| < a := by
    intro c T hcl
    rw [hmean c T hcl]
    have hcc : Continuous (fun t => H n (c t).val) := hHc.comp (geod_continuous hcl.2.1)
    have hT := hcl.1
    have i1 : 0 < ∫ t in (0:ℝ)..T, H n (c t).val := by
      obtain ⟨t, ht⟩ := hncl c T hcl
      obtain ⟨g, hg⟩ := hcl.2.2
      have hper : Function.Periodic (fun t => H n (c t).val) T := by
        intro t; simp only [← hg, hHi]
      have := hper.intervalIntegral_add_eq 0 t
      rw [zero_add] at this
      rw [this]
      refine intervalIntegral.integral_pos (by linarith) hcc.continuousOn
        (fun x _ => hH0 n _ (c x).property) ⟨t, ⟨le_rfl, by linarith⟩, ?_⟩
      exact div_pos (hp _ ht) (add_pos (hp _ ht) (hδ n))
    have i2 : ∫ t in (0:ℝ)..T, H n (c t).val ≤ T := by
      have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le (hcc.intervalIntegrable _ _)
        (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => hH1 n _ (c x).property)
      simpa using this
    have j1 : 0 < (∫ t in (0:ℝ)..T, H n (c t).val)/T := div_pos i1 hT
    have j2 : (∫ t in (0:ℝ)..T, H n (c t).val)/T ≤ 1 := (div_le_one hT).2 i2
    rw [abs_lt]; constructor <;> linarith
  refine ⟨fun p => a - H n p, ⟨?_, hfi, ?_, ?_⟩, a, by linarith, hstrict, ?_, ?_⟩
  · exact contDiffOn_infty.1 hfs
  · have := (hInt.const_mul a).sub (hHint n)
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [sub_mul]
  · have : ∀ p, (a - H n p) * areaDensity p = a * areaDensity p - H n p * areaDensity p :=
      fun p => sub_mul _ _ _
    simp only [this]
    rw [MeasureTheory.integral_sub (hInt.const_mul a) (hHint n), MeasureTheory.integral_const_mul]
    rw [← hAdef, ← hIdef, haA, sub_self]
  · intro ε hε
    obtain ⟨c, T, hcl, hlt⟩ := happ (fun p => H n p.val) hHc hHi (fun p => hH0 n _ p.property)
      (fun p => hH1 n _ p.property) (fun p hpΛ => by simp [H, hz p hpΛ]) ε hε
    refine ⟨c, T, hcl, ?_⟩
    rw [hmean c T hcl.1]
    have := (div_lt_iff₀ hcl.1.1).2 hlt
    linarith
  · intro L _
    exact gap hΓ _ hfs.continuousOn hfi a hstrict L
