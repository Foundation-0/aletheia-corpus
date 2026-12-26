-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeDandelionConnectivity.Proof_sharp_connectivity_sum.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeDandelionConnectivity

open Prove2MeDandelionConnectivity

open scoped BigOperators

namespace Prove2MeDandelionConnectivity.Proof_sharp_connectivity_sum

theorem cA {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} : Gᶜ.Adj i j ↔ i ≠ j ∧ ¬ G.Adj i j := SimpleGraph.compl_adj _ _ _
theorem ml {a b c : ℝ} (h : b ≤ c) (k : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h k
theorem mr {a b c : ℝ} (h : b ≤ c) (k : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h k
theorem mn {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := mul_nonneg h k
theorem sn {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.2 h
theorem idx {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ∃ i0 i1 : Fin n, i0 ≠ i1 ∧
    (laplacianHermitian G).eigenvalues i1 = algebraicConnectivity hn G ∧
    (∀ i, i ≠ i0 → algebraicConnectivity hn G ≤ (laplacianHermitian G).eigenvalues i) ∧
    (∀ i, (laplacianHermitian G).eigenvalues i0 ≤ (laplacianHermitian G).eigenvalues i) := by
  classical
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have key : ∀ k, (laplacianHermitian G).eigenvalues (e k) = (laplacianHermitian G).eigenvalues₀ k := by
    intro k
    simp only [Matrix.IsHermitian.eigenvalues]
    congr 1
    exact e.symm_apply_apply k
  refine ⟨e ⟨n-1, by rw [hc]; omega⟩, e ⟨n-2, by rw [hc]; omega⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    omega
  · rw [key]; rfl
  · intro i hi
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [key]
    apply (laplacianHermitian G).eigenvalues₀_antitone
    have h1 : k.val ≠ n-1 := by
      intro h; apply hi; congr 1; exact Fin.ext h
    have h2 := k.isLt
    show k.val ≤ n-2
    omega
  · intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [key, key]
    apply (laplacianHermitian G).eigenvalues₀_antitone
    have h2 := k.isLt
    show k.val ≤ n-1
    omega
noncomputable def lap {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, adjacency G i j * (f i - f j)
theorem lap_eq {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (i : Fin n) :
    (laplacian G).mulVec f i = lap G f i := by
  classical
  rw [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [lap, degree, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Matrix.mulVec, dotProduct]
theorem adj_one {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} (h : G.Adj i j) : adjacency G i j = 1 := by
  simp only [adjacency]; exact if_pos h
theorem adj_zero {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} (h : ¬ G.Adj i j) : adjacency G i j = 0 := by
  simp only [adjacency]; exact if_neg h
theorem adj_symm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : adjacency G i j = adjacency G j i := by
  by_cases h : G.Adj i j
  · rw [adj_one h, adj_one h.symm]
  · rw [adj_zero h, adj_zero fun k => h k.symm]
theorem adj_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : 0 ≤ adjacency G i j := by
  by_cases h : G.Adj i j
  · rw [adj_one h]; norm_num
  · rw [adj_zero h]
theorem lap_symm {n : ℕ} (G : SimpleGraph (Fin n)) (f g : Fin n → ℝ) :
    ∑ i, g i * lap G f i = (1/2) * ∑ i, ∑ j, adjacency G i j * ((f i - f j) * (g i - g j)) := by
  have h1 : ∑ i, g i * lap G f i = ∑ i, ∑ j, adjacency G i j * (g i * (f i - f j)) := by
    simp only [lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, g i * lap G f i = ∑ i, ∑ j, adjacency G i j * (g j * (f j - f i)) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [adj_symm]
  have : ∑ i, g i * lap G f i + ∑ i, g i * lap G f i = ∑ i, ∑ j, adjacency G i j * ((f i - f j) * (g i - g j)) := by
    nth_rw 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith
theorem lap_selfadj {n : ℕ} (G : SimpleGraph (Fin n)) (f g : Fin n → ℝ) :
    ∑ i, g i * lap G f i = ∑ i, f i * lap G g i := by
  rw [lap_symm, lap_symm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem const_of_energy {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (f : Fin n → ℝ)
    (h : ∑ i, f i * lap G f i = 0) : ∀ i j, f i = f j := by
  have hE := lap_symm G f f
  rw [h] at hE
  have h0 : ∑ i, ∑ j, adjacency G i j * ((f i - f j) * (f i - f j)) = 0 := by linarith
  have nn : ∀ i j, 0 ≤ adjacency G i j * ((f i - f j) * (f i - f j)) := fun i j =>
    mn (adj_nonneg G i j) (mul_self_nonneg _)
  have h1 : ∀ i j, G.Adj i j → f i = f j := by
    intro i j hij
    have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).1 h0 i (Finset.mem_univ _)
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 a j (Finset.mem_univ _)
    rw [adj_one hij, one_mul, mul_self_eq_zero] at b
    linarith
  intro i j
  obtain ⟨p⟩ := hG.preconnected i j
  induction p with
  | nil => rfl
  | cons h _ ih => exact (h1 _ _ h).trans ih
theorem lap_sum {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) : ∑ i, lap G f i = 0 := by
  have := lap_symm G f (fun _ => 1)
  simpa using this
theorem spec {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    0 < algebraicConnectivity hn G ∧
    (∃ f : Fin n → ℝ, f ≠ 0 ∧ ∑ i, f i = 0 ∧ ∀ i, lap G f i = algebraicConnectivity hn G * f i) ∧
    (∀ v : Fin n → ℝ, ∑ i, v i = 0 →
      algebraicConnectivity hn G * ∑ i, v i ^ 2 ≤ ∑ i, v i * lap G v i) := by
  classical
  obtain ⟨i0, i1, hne, h1, hge, hmin⟩ := idx hn G
  set hH := laplacianHermitian G
  let u : Fin n → Fin n → ℝ := fun k => (hH.eigenvectorBasis k).ofLp
  have hu : ∀ k i, lap G (u k) i = hH.eigenvalues k * u k i := by
    intro k i
    rw [← lap_eq]
    have := congrFun (hH.mulVec_eigenvectorBasis k) i
    simpa using this
  have horth : ∀ k l, ∑ i, u k i * u l i = if k = l then 1 else 0 := by
    intro k l
    have := orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal k l
    rw [← this]
    simp [PiLp.inner_apply, u, mul_comm]
  have hen : ∀ k, hH.eigenvalues k = ∑ i, u k i * lap G (u k) i := by
    intro k
    have := horth k k
    simp only [if_true] at this
    calc _ = hH.eigenvalues k * ∑ i, u k i * u k i := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hu]; ring
  have hpos : ∀ k, 0 ≤ hH.eigenvalues k := by
    intro k
    rw [hen, lap_symm]
    have : 0 ≤ ∑ i, ∑ j, adjacency G i j * ((u k i - u k j) * (u k i - u k j)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mn (adj_nonneg G i j) (mul_self_nonneg _)
    linarith
  -- orthogonal to one if eigenvalue nonzero
  have hsum : ∀ k, hH.eigenvalues k ≠ 0 → ∑ i, u k i = 0 := by
    intro k hk
    have h := lap_sum G (u k)
    simp only [hu, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left hk
  have hconst : ∀ k, hH.eigenvalues k = 0 → ∀ i j, u k i = u k j := by
    intro k hk
    apply const_of_energy G hG
    rw [← hen, hk]
  have parseval : ∀ v w : Fin n → ℝ, ∑ i, v i * w i = ∑ k, (∑ i, u k i * v i) * (∑ i, u k i * w i) := by
    intro v w
    have := hH.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 w)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    rw [← Finset.sum_congr rfl (fun i _ => mul_comm (w i) (v i)), ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h00 : hH.eigenvalues i0 = 0 := by
    by_contra h
    have hall : ∀ k, ∑ i, u k i = 0 := fun k => hsum k (by
      have a := hmin k
      have b := hpos i0
      intro hk
      apply h; linarith)
    have := parseval (fun _ => 1) (fun _ => 1)
    simp [hall] at this
    omega
  have hzero : ∀ k, k ≠ i0 → hH.eigenvalues k ≠ 0 := by
    intro k hk h
    have a := hconst k h
    have b := hconst i0 h00
    have c := horth k i0
    have d := horth k k
    have e := horth i0 i0
    rw [if_neg hk] at c
    simp only [if_true] at d e
    have c' : ∑ i, u k i * u i0 i = n * (u k k * u i0 k) := by
      rw [Finset.sum_congr rfl fun i _ => by rw [a i k, b i k]]; simp
    have d' : ∑ i, u k i * u k i = n * (u k k * u k k) := by
      rw [Finset.sum_congr rfl fun i _ => by rw [a i k]]; simp
    have e' : ∑ i, u i0 i * u i0 i = n * (u i0 k * u i0 k) := by
      rw [Finset.sum_congr rfl fun i _ => by rw [b i k]]; simp
    rw [c'] at c; rw [d'] at d; rw [e'] at e
    have : (n * (u k k * u k k)) * (n * (u i0 k * u i0 k)) = (n * (u k k * u i0 k)) * (n * (u k k * u i0 k)) := by ring
    rw [c, d, e] at this
    norm_num at this
  refine ⟨?_, ⟨u i1, ?_, ?_, ?_⟩, ?_⟩
  · rw [← h1]; exact lt_of_le_of_ne (hpos i1) (Ne.symm (hzero i1 hne.symm))
  · intro h
    have := horth i1 i1
    simp [h] at this
  · exact hsum i1 (hzero i1 hne.symm)
  · intro i; rw [← h1]; exact hu i1 i
  · intro v hv
    have hk : ∀ k, ∑ i, u k i * lap G v i = hH.eigenvalues k * ∑ i, u k i * v i := by
      intro k
      rw [lap_selfadj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hu]; ring
    have h2 : ∑ i, v i ^ 2 = ∑ k, (∑ i, u k i * v i) * (∑ i, u k i * v i) := by
      rw [← parseval]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, parseval v (lap G v), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hk]
    by_cases hk0 : k = i0
    · have : ∑ i, u k i * v i = 0 := by
        subst hk0
        rw [Finset.sum_congr rfl fun i _ => by rw [hconst k h00 i k], ← Finset.mul_sum, hv, mul_zero]
      rw [this]; simp
    · have := mr (hge k hk0) (mul_self_nonneg (∑ i, u k i * v i))
      linarith
theorem gd_dandelion (n : ℕ) (hn : 4 ≤ n) : GeneralizedDandelion (dandelion n) := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp, ?_⟩
  intro x
  have e0 : x = ⟨0, by omega⟩ ↔ x.val = 0 := Fin.ext_iff
  have e1 : x = ⟨1, by omega⟩ ↔ x.val = 1 := Fin.ext_iff
  have e2 : x = ⟨2, by omega⟩ ↔ x.val = 2 := Fin.ext_iff
  have e0' : ⟨0, by omega⟩ = x ↔ x.val = 0 := by rw [eq_comm]; exact e0
  have e1' : ⟨1, by omega⟩ = x ↔ x.val = 1 := by rw [eq_comm]; exact e1
  have e2' : ⟨2, by omega⟩ = x ↔ x.val = 2 := by rw [eq_comm]; exact e2
  simp only [dandelion, ne_eq, e0, e1, e2, e0', e1', e2']
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro k <;> simp at k ⊢ <;> omega
theorem gd_conn {n : ℕ} (G : SimpleGraph (Fin n)) (h : GeneralizedDandelion G) : G.Connected := by
  obtain ⟨l, w, h, h1, h2, h3, H⟩ := h
  have hw : G.Reachable h w := (((H w).2.2).2 ⟨h3, Ne.symm h1⟩).reachable
  have hl : G.Reachable h l := hw.trans (((H l).2.1).2 (Or.inl rfl)).reachable
  have all : ∀ x, G.Reachable h x := by
    intro x
    by_cases a : x = h
    · rw [a]
    by_cases b : x = l
    · rw [b]; exact hl
    exact (((H x).2.2).2 ⟨a, b⟩).reachable
  have : Nonempty (Fin n) := ⟨h⟩
  exact ⟨fun x y => (all x).symm.trans (all y)⟩
def cell {n : ℕ} (l w h : Fin n) : Finset (Fin n) := Finset.univ.filter fun x => x ≠ l ∧ x ≠ w ∧ x ≠ h
theorem mem_cell {n : ℕ} {l w h x : Fin n} : x ∈ cell l w h ↔ x ≠ l ∧ x ≠ w ∧ x ≠ h := by simp [cell]
theorem split4 {n : ℕ} {l w h : Fin n} (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (F : Fin n → ℝ) :
    ∑ i, F i = F l + F w + F h + ∑ i ∈ cell l w h, F i := by
  classical
  have e : (Finset.univ : Finset (Fin n)) = insert l (insert w (insert h (cell l w h))) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, mem_cell, true_iff]; tauto
  rw [e, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp [mem_cell]
  · simp [mem_cell, h3]
  · simp [mem_cell, h1, h2]
theorem cell_card {n : ℕ} {l w h : Fin n} (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) :
    ((cell l w h).card : ℝ) = n - 3 := by
  have := split4 h1 h2 h3 (fun _ => 1)
  simp at this
  linarith
theorem cell_sum_const {n : ℕ} {l w h : Fin n} (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (F : Fin n → ℝ) (c : ℝ)
    (hF : ∀ p ∈ cell l w h, F p = c) : ∑ i ∈ cell l w h, F i = (n - 3) * c := by
  rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, cell_card h1 h2 h3]
theorem cell_nonempty {n : ℕ} (hn : 4 ≤ n) {l w h : Fin n} (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) :
    (cell l w h).Nonempty := by
  have := cell_card h1 h2 h3
  rw [← Finset.card_pos]
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have : (0:ℝ) < (cell l w h).card := by rw [this]; linarith
  exact_mod_cast this
theorem gd_conn' {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (h : GeneralizedDandelion G) : Gᶜ.Connected := by
  obtain ⟨l, w, h, h1, h2, h3, H⟩ := h
  have hx : ∀ x, x ≠ w → Gᶜ.Reachable l x := by
    intro x hx
    by_cases a : l = x
    · rw [a]
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.compl_adj]
    exact ⟨a, fun k => hx (((H x).1).1 k)⟩
  obtain ⟨p, hp⟩ := cell_nonempty hn h1 h2 h3
  obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
  have hw : Gᶜ.Reachable l w := by
    refine (hx p p2).trans (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.compl_adj]
    exact ⟨p2, fun k => (((H p).2.1).1 k.symm).elim p1 p3⟩
  have all : ∀ x, Gᶜ.Reachable l x := by
    intro x
    by_cases a : x = w
    · rw [a]; exact hw
    · exact hx x a
  have : Nonempty (Fin n) := ⟨h⟩
  exact ⟨fun x y => (all x).symm.trans (all y)⟩
theorem cell_const {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (f : Fin n → ℝ) (lam k c : ℝ)
    (hk : lam < k)
    (H : ∀ p ∈ P, ∑ j ∈ P, adjacency G p j * (f p - f j) + k * f p - c = lam * f p) :
    ∀ p ∈ P, (k - lam) * f p = c := by
  intro p hp
  obtain ⟨a, ha, hmax⟩ := P.exists_max_image f ⟨p, hp⟩
  obtain ⟨b, hb, hmin⟩ := P.exists_min_image f ⟨p, hp⟩
  have e1 := H a ha
  have e2 := H b hb
  have s1 : 0 ≤ ∑ j ∈ P, adjacency G a j * (f a - f j) := Finset.sum_nonneg fun j hj =>
    mn (adj_nonneg G a j) (sn (hmax j hj))
  have s2 : ∑ j ∈ P, adjacency G b j * (f b - f j) ≤ 0 := Finset.sum_nonpos fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (adj_nonneg G b j) (sub_nonpos.2 (hmin j hj))
  have m1 := ml (hmax p hp) (sub_pos.2 hk).le
  have m2 := ml (hmin p hp) (sub_pos.2 hk).le
  linarith
theorem cubic_unique (n : ℝ) (hn : 4 ≤ n) (t u : ℝ) (t0 : 0 < t) (t1 : t < 1) (u0 : 0 < u) (u1 : u < 1)
    (ht : t^3-(n+2)*t^2+(3*n-2)*t-n = 0) (hu : u^3-(n+2)*u^2+(3*n-2)*u-n = 0) : t = u := by
  have h : (t - u) * (t^2+t*u+u^2-(n+2)*(t+u)+(3*n-2)) = 0 := by linear_combination ht - hu
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exfalso
    nlinarith [mn (sn hn) (by linarith : (0:ℝ) ≤ 2 - t - u), sq_nonneg (1-t), sq_nonneg (1-u),
      mul_pos (sub_pos.2 t1) (sub_pos.2 u1)]
theorem cubic_unique' (n : ℝ) (hn : 4 ≤ n) (t u : ℝ) (t0 : 0 < t) (t1 : t < 1) (u0 : 0 < u) (u1 : u < 1)
    (ht : (n-t)^3-(n+2)*(n-t)^2+(3*n-2)*(n-t)-n = 0) (hu : (n-u)^3-(n+2)*(n-u)^2+(3*n-2)*(n-u)-n = 0) : t = u := by
  have h : (t - u) * ((n-t)^2+(n-t)*(n-u)+(n-u)^2-(n+2)*((n-t)+(n-u))+(3*n-2)) = 0 := by linear_combination hu - ht
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exfalso
    nlinarith [mn (sn hn) (by linarith : (0:ℝ) ≤ 2 - t - u), sq_nonneg (1-t), sq_nonneg (1-u),
      mul_pos (sub_pos.2 t1) (sub_pos.2 u1), sq_nonneg (n-4)]
theorem gd_red {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hg : GeneralizedDandelion G) :
    ∃ t : ℝ, t = algebraicConnectivity (by omega) G ∧ 0 < t ∧ t < 1 ∧ t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t0, ⟨f, f0, fs, hf⟩, R⟩ := spec (by omega : 2 ≤ n) G (gd_conn G hg)
  obtain ⟨l, w, h, h1, h2, h3, H⟩ := hg
  have al : ∀ j, adjacency G l j = if j = w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).1.2 a)
    · exact adj_zero fun k => a ((H j).1.1 k)
  have aw : ∀ j, adjacency G w j = if j = l ∨ j = h then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).2.1.2 a)
    · exact adj_zero fun k => a ((H j).2.1.1 k)
  have ah : ∀ j, adjacency G h j = if j ≠ h ∧ j ≠ l then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).2.2.2 a)
    · exact adj_zero fun k => a ((H j).2.2.1 k)
  have rl : ∀ v : Fin n → ℝ, lap G v l = v l - v w := by
    intro v; simp [lap, al]
  have rw' : ∀ v : Fin n → ℝ, lap G v w = 2 * v w - v l - v h := by
    intro v
    rw [lap, split4 h1 h2 h3, Finset.sum_eq_zero]
    · simp [aw, h1, h3]; ring
    · intro j hj
      obtain ⟨p1, p2, p3⟩ := mem_cell.1 hj
      simp [aw, p1, p3]
  have rp : ∀ v : Fin n → ℝ, ∀ p ∈ cell l w h, lap G v p = ∑ j ∈ cell l w h, adjacency G p j * (v p - v j) + 1 * v p - v h := by
    intro v p hp
    obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
    rw [lap, split4 h1 h2 h3, adj_symm G p l, adj_symm G p w, adj_symm G p h]
    simp [al, aw, ah, p1, p2, p3]; ring
  set t := algebraicConnectivity (by omega : 2 ≤ n) G with ht
  have t1 : t < 1 := by
    let v : Fin n → ℝ := fun i => if i = l then n - 2 else if i = w then 0 else -1
    have vl : v l = n - 2 := by simp [v]
    have vw : v w = 0 := by simp [v, h1.symm]
    have vh : v h = -1 := by simp [v, h2.symm, h3.symm]
    have vp : ∀ p ∈ cell l w h, v p = -1 := by
      intro p hp
      obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
      simp [v, p1, p2]
    have s1 : ∑ i, v i = 0 := by
      rw [split4 h1 h2 h3, cell_sum_const h1 h2 h3 _ (-1) vp, vl, vw, vh]; ring
    have s2 : ∑ i, v i ^ 2 = (n-2)^2 + (n-2) := by
      rw [split4 h1 h2 h3, cell_sum_const h1 h2 h3 _ 1 (fun p hp => by rw [vp p hp]; norm_num), vl, vw, vh]; ring
    have s3 : lap G v h = -1 := by
      have := lap_sum G v
      rw [split4 h1 h2 h3, rl, rw', vl, vw, vh, Finset.sum_eq_zero] at this
      · linarith
      · intro p hp
        rw [rp v p hp, vp p hp, vh, Finset.sum_eq_zero]
        · ring
        · intro j hj; rw [vp j hj]; ring
    have s4 : ∑ i, v i * lap G v i = (n-2)^2 + 1 := by
      rw [split4 h1 h2 h3, s3, rl, vl, vw, vh, Finset.sum_eq_zero]
      · ring
      · intro p hp
        rw [rp v p hp, vp p hp, vh, Finset.sum_eq_zero]
        · ring
        · intro j hj; rw [vp j hj]; ring
    have := R v s1
    rw [s2, s4] at this
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  refine ⟨t, rfl, t0, t1, ?_⟩
  have hc := cell_const G (cell l w h) f t 1 (f h) t1 (fun p hp => by rw [← rp f p hp]; exact hf p)
  have hc' : ∀ p ∈ cell l w h, f p = f h / (1 - t) := by
    intro p hp
    rw [eq_div_iff (by linarith), mul_comm]; exact hc p hp
  set d := f h / (1 - t) with hd
  have ehd : f h = (1 - t) * d := by rw [hd]; field_simp [(by linarith : (1 - t) ≠ 0)]
  rw [split4 h1 h2 h3, cell_sum_const h1 h2 h3 _ d hc'] at fs
  have e1 := hf l
  have e2 := hf w
  rw [rl] at e1
  rw [rw'] at e2
  have ew : f w = (1 - t) * f l := by linarith
  rw [ew, ehd] at e2 fs
  by_contra hq
  have hl : f l = 0 := by
    have : f l * (t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n) = 0 := by linear_combination (-(n-2-t)) * e2 - (1-t) * fs
    exact (mul_eq_zero.1 this).resolve_right hq
  have hdz : d = 0 := by
    rw [hl] at fs
    have : d * (n - 2 - t) = 0 := by linear_combination fs
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  apply f0
  funext i
  by_cases a : i = l
  · rw [a, hl]; rfl
  by_cases b : i = w
  · rw [b, ew, hl]; simp
  by_cases c : i = h
  · rw [c, ehd, hdz]; simp
  rw [hc' i (mem_cell.2 ⟨a, b, c⟩), hdz]; rfl
theorem gd_blue {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hg : GeneralizedDandelion G) :
    ∃ s : ℝ, s = algebraicConnectivity (by omega) Gᶜ ∧ 0 < s ∧ s < 1 ∧
      (n-s)^3-((n:ℝ)+2)*(n-s)^2+(3*n-2)*(n-s)-n = 0 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t0, ⟨f, f0, fs, hf⟩, R⟩ := spec (by omega : 2 ≤ n) Gᶜ (gd_conn' hn G hg)
  obtain ⟨l, w, h, h1, h2, h3, H⟩ := hg
  have al : ∀ j, adjacency Gᶜ l j = if j ≠ l ∧ j ≠ w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨a.1.symm, fun k => a.2 ((H j).1.1 k)⟩)
    · exact adj_zero fun k => a ⟨k.ne.symm, fun e => (cA.1 k).2 ((H j).1.2 e)⟩
  have aw : ∀ j, adjacency Gᶜ w j = if j ≠ l ∧ j ≠ h ∧ j ≠ w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨a.2.2.symm, fun k => ((H j).2.1.1 k).elim a.1 a.2.1⟩)
    · refine adj_zero fun k => a ⟨fun e => ?_, fun e => ?_, k.ne.symm⟩
      · exact (cA.1 k).2 ((H j).2.1.2 (Or.inl e))
      · exact (cA.1 k).2 ((H j).2.1.2 (Or.inr e))
  have ah : ∀ j, adjacency Gᶜ h j = if j = l then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨by rw [a]; exact h2.symm, fun k => ((H j).2.2.1 k).2 a⟩)
    · exact adj_zero fun k => (cA.1 k).2 ((H j).2.2.2 ⟨k.ne.symm, a⟩)
  have rh : ∀ v : Fin n → ℝ, lap Gᶜ v h = v h - v l := by
    intro v; simp [lap, ah]
  have rw' : ∀ v : Fin n → ℝ, lap Gᶜ v w = ∑ p ∈ cell l w h, (v w - v p) := by
    intro v
    rw [lap, split4 h1 h2 h3]
    have : ∀ p ∈ cell l w h, adjacency Gᶜ w p * (v w - v p) = v w - v p := by
      intro j hj
      obtain ⟨p1, p2, p3⟩ := mem_cell.1 hj
      simp [aw, p1, p2, p3]
    rw [Finset.sum_congr rfl this]
    simp [aw]
  have rp : ∀ v : Fin n → ℝ, ∀ p ∈ cell l w h, lap Gᶜ v p = ∑ j ∈ cell l w h, adjacency Gᶜ p j * (v p - v j) + 2 * v p - (v l + v w) := by
    intro v p hp
    obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
    rw [lap, split4 h1 h2 h3, adj_symm Gᶜ p l, adj_symm Gᶜ p w, adj_symm Gᶜ p h, al, aw, ah,
      if_pos ⟨p1, p2⟩, if_pos ⟨p1, p3, p2⟩, if_neg p1]
    ring
  set t := algebraicConnectivity (by omega : 2 ≤ n) Gᶜ with ht
  have t1 : t < 1 := by
    let v : Fin n → ℝ := fun i => if i = h then n - 2 else if i = l then 0 else -1
    have vl : v l = 0 := by simp [v, h2]
    have vw : v w = -1 := by simp [v, h1.symm, h3]
    have vh : v h = n - 2 := by simp [v]
    have vp : ∀ p ∈ cell l w h, v p = -1 := by
      intro p hp
      obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
      simp [v, p1, p3]
    have s1 : ∑ i, v i = 0 := by
      rw [split4 h1 h2 h3, cell_sum_const h1 h2 h3 _ (-1) vp, vl, vw, vh]; ring
    have s2 : ∑ i, v i ^ 2 = (n-2)^2 + (n-2) := by
      rw [split4 h1 h2 h3, cell_sum_const h1 h2 h3 _ 1 (fun p hp => by rw [vp p hp]; norm_num), vl, vw, vh]; ring
    have s5 : ∀ p ∈ cell l w h, lap Gᶜ v p = -1 := by
      intro p hp
      rw [rp v p hp, vp p hp, vl, vw, Finset.sum_eq_zero]
      · ring
      · intro j hj; rw [vp j hj]; ring
    have s6 : lap Gᶜ v w = 0 := by
      rw [rw', Finset.sum_eq_zero]
      intro j hj; rw [vp j hj, vw]; ring
    have s4 : ∑ i, v i * lap Gᶜ v i = (n-2)^2 + (n-3) := by
      rw [split4 h1 h2 h3, s6, rh, vl, vw, vh, cell_sum_const h1 h2 h3 _ 1 (fun p hp => by rw [vp p hp, s5 p hp]; norm_num)]
      ring
    have := R v s1
    rw [s2, s4] at this
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  refine ⟨t, rfl, t0, t1, ?_⟩
  have hc := cell_const Gᶜ (cell l w h) f t 2 (f l + f w) (by linarith) (fun p hp => by rw [← rp f p hp]; exact hf p)
  have hc' : ∀ p ∈ cell l w h, f p = (f l + f w) / (2 - t) := by
    intro p hp
    rw [eq_div_iff (by linarith), mul_comm]; exact hc p hp
  set d := (f l + f w) / (2 - t) with hd
  have ehd : f l + f w = (2 - t) * d := by rw [hd]; field_simp [(by linarith : (2 - t) ≠ 0)]
  rw [split4 h1 h2 h3, cell_sum_const h1 h2 h3 _ d hc'] at fs
  have e1 := hf h
  have e2 := hf w
  rw [rh] at e1
  rw [rw', cell_sum_const h1 h2 h3 _ (f w - d) (fun p hp => by rw [hc' p hp])] at e2
  have ew : f l = (1 - t) * f h := by linarith
  rw [ew] at ehd fs
  by_contra hq
  have hw : f w = 0 := by
    have : f w * ((n-t)^3-((n:ℝ)+2)*(n-t)^2+(3*n-2)*(n-t)-n) = 0 := by
      linear_combination ((n - 3)*(t - 2)) * ehd + (-n*t + n + t^2 - t + 1) * e2 + (-(n - 3)*(t - 1)) * fs
    exact (mul_eq_zero.1 this).resolve_right hq
  have hdz : d = 0 := by
    rw [hw] at e2
    have : d * (n - 3) = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have hh : f h = 0 := by
    rw [hw, hdz] at ehd
    have : f h * (1 - t) = 0 := by linear_combination ehd
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  apply f0
  funext i
  by_cases a : i = l
  · rw [a, ew, hh]; simp
  by_cases b : i = w
  · rw [b, hw]; simp
  by_cases c : i = h
  · rw [c, hh]; simp
  rw [hc' i (mem_cell.2 ⟨a, b, c⟩), hdz]; rfl
theorem gd_sum {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hg : GeneralizedDandelion G) :
    connectivitySum (by omega) G = connectivitySum (by omega) (dandelion n) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t, e1, a1, b1, c1⟩ := gd_red hn G hg
  obtain ⟨t', e2, a2, b2, c2⟩ := gd_red hn _ (gd_dandelion n hn)
  obtain ⟨s, e3, a3, b3, c3⟩ := gd_blue hn G hg
  obtain ⟨s', e4, a4, b4, c4⟩ := gd_blue hn _ (gd_dandelion n hn)
  unfold connectivitySum
  rw [← e1, ← e2, ← e3, ← e4, cubic_unique n hn' t t' a1 b1 a2 b2 c1 c2, cubic_unique' n hn' s s' a3 b3 a4 b4 c3 c4]
theorem sum_compl {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    connectivitySum hn Gᶜ = connectivitySum hn G := by
  unfold connectivitySum
  rw [compl_compl, add_comm]
def DoubleLeaf {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ l w h : Fin n, l ≠ w ∧ l ≠ h ∧ w ≠ h ∧ ∀ x : Fin n,
    (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l)
theorem cell_row_sum {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ p ∈ P, ∑ j ∈ P, adjacency G p j * (f p - f j) = 0 := by
  have h : ∑ p ∈ P, ∑ j ∈ P, adjacency G p j * (f p - f j) = - ∑ p ∈ P, ∑ j ∈ P, adjacency G p j * (f p - f j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [adj_symm G j i]; ring
  linarith
theorem cell_energy {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (f : Fin n → ℝ) :
    0 ≤ ∑ p ∈ P, f p * ∑ j ∈ P, adjacency G p j * (f p - f j) := by
  have h : ∑ p ∈ P, f p * ∑ j ∈ P, adjacency G p j * (f p - f j) = ∑ p ∈ P, ∑ j ∈ P, adjacency G p j * (f j * (f j - f p)) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [adj_symm G j i]; ring
  have h2 : ∑ p ∈ P, f p * ∑ j ∈ P, adjacency G p j * (f p - f j) + ∑ p ∈ P, f p * ∑ j ∈ P, adjacency G p j * (f p - f j)
      = ∑ p ∈ P, ∑ j ∈ P, adjacency G p j * (f p - f j)^2 := by
    nth_rw 2 [h]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have : 0 ≤ ∑ p ∈ P, ∑ j ∈ P, adjacency G p j * (f p - f j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mn (adj_nonneg G i j) (sq_nonneg _)
  linarith
theorem flow_sign {n : ℕ} (G : SimpleGraph (Fin n)) (R Q : Finset (Fin n)) (hd : Disjoint R Q) (f : Fin n → ℝ)
    (mR mQ cR cQ : ℝ) (hR : 0 < mR) (hQ : 0 < mQ)
    (H1 : ∀ p ∈ R, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) + mR * f p = cR)
    (H2 : ∀ p ∈ Q, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) + mQ * f p = cQ) :
    ∃ F : ℝ, F + mR * ∑ p ∈ R, f p = R.card * cR ∧ -F + mQ * ∑ p ∈ Q, f p = Q.card * cQ ∧
      0 ≤ (cR / mR - cQ / mQ) * F := by
  have e0 := cell_row_sum G (R ∪ Q) f
  have e1 := cell_energy G (R ∪ Q) f
  rw [Finset.sum_union hd] at e0 e1
  refine ⟨∑ p ∈ R, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j), ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl H1, Finset.sum_const, nsmul_eq_mul]
  · have : -∑ p ∈ R, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) = ∑ p ∈ Q, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) := by linarith
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl H2, Finset.sum_const, nsmul_eq_mul]
  · have a1 : ∑ p ∈ R, f p * ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) ≤ ∑ p ∈ R, (cR / mR) * ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := H1 p hp
      set k := ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j)
      have : cR / mR = f p + k / mR := by rw [← h]; field_simp; ring
      rw [this]
      have : 0 ≤ k / mR * k := by rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg k) hR.le
      linarith
    have a2 : ∑ p ∈ Q, f p * ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) ≤ ∑ p ∈ Q, (cQ / mQ) * ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := H2 p hp
      set k := ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j)
      have : cQ / mQ = f p + k / mQ := by rw [← h]; field_simp; ring
      rw [this]
      have : 0 ≤ k / mQ * k := by rw [div_mul_eq_mul_div]; exact div_nonneg (mul_self_nonneg k) hQ.le
      linarith
    rw [← Finset.mul_sum] at a1 a2
    have : ∑ p ∈ Q, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) = -∑ p ∈ R, ∑ j ∈ R ∪ Q, adjacency G p j * (f p - f j) := by linarith
    rw [this] at a2
    linarith
open Classical in
noncomputable def Rc {n : ℕ} (G : SimpleGraph (Fin n)) (l w h : Fin n) : Finset (Fin n) := (cell l w h).filter fun p => G.Adj w p
open Classical in
noncomputable def Qc {n : ℕ} (G : SimpleGraph (Fin n)) (l w h : Fin n) : Finset (Fin n) := (cell l w h).filter fun p => ¬ G.Adj w p
theorem RQ_disj {n : ℕ} (G : SimpleGraph (Fin n)) (l w h : Fin n) : Disjoint (Rc G l w h) (Qc G l w h) := by
  classical
  unfold Rc Qc; exact Finset.disjoint_filter_filter_not _ _ _
theorem RQ_union {n : ℕ} (G : SimpleGraph (Fin n)) (l w h : Fin n) : Rc G l w h ∪ Qc G l w h = cell l w h := by
  classical
  unfold Rc Qc; exact Finset.filter_union_filter_not_eq _ _
theorem RQ_card {n : ℕ} (G : SimpleGraph (Fin n)) {l w h : Fin n} (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) :
    ((Rc G l w h).card : ℝ) + (Qc G l w h).card = n - 3 := by
  rw [← cell_card h1 h2 h3, ← RQ_union G l w h, Finset.card_union_of_disjoint (RQ_disj G l w h)]
  push_cast; ring
theorem cell_zero {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (f m : Fin n → ℝ)
    (H : ∀ p ∈ P, 0 < m p ∧ ∑ j ∈ P, adjacency G p j * (f p - f j) + m p * f p = 0) : ∀ p ∈ P, f p = 0 := by
  have e := cell_energy G P f
  have : ∑ p ∈ P, f p * ∑ j ∈ P, adjacency G p j * (f p - f j) = - ∑ p ∈ P, m p * f p ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := (H p hp).2
    rw [eq_neg_of_add_eq_zero_left this]; ring
  have nn : ∀ p ∈ P, 0 ≤ m p * f p ^ 2 := fun p hp => mn (H p hp).1.le (sq_nonneg _)
  have z : ∑ p ∈ P, m p * f p ^ 2 = 0 := le_antisymm (by linarith) (Finset.sum_nonneg nn)
  intro p hp
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z p hp
  exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 this).resolve_left (H p hp).1.ne')
theorem mem_Rc {n : ℕ} {G : SimpleGraph (Fin n)} {l w h p : Fin n} : p ∈ Rc G l w h ↔ p ∈ cell l w h ∧ G.Adj w p := by
  classical
  unfold Rc; exact Finset.mem_filter
theorem mem_Qc {n : ℕ} {G : SimpleGraph (Fin n)} {l w h p : Fin n} : p ∈ Qc G l w h ↔ p ∈ cell l w h ∧ ¬ G.Adj w p := by
  classical
  unfold Qc; exact Finset.mem_filter
theorem dl_red {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) {l w h : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) G) (x1 : x < 1) (r : ℝ) (hr' : r = (Rc G l w h).card) :
    (2-x)*(x^2-3*x+1)+r*(1-x)^2+(2-x+r)/(n-1-x) ≤ 0 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t0, ⟨f, f0, fs, hf⟩, -⟩ := spec (by omega : 2 ≤ n) G hG
  rw [← hx] at t0 hf
  have al : ∀ j, adjacency G l j = if j = w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).1.2 a)
    · exact adj_zero fun k => a ((H j).1.1 k)
  have ah : ∀ j, adjacency G h j = if j ≠ h ∧ j ≠ l then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).2.2 a)
    · exact adj_zero fun k => a ((H j).2.1 k)
  have rl : f l - f w = x * f l := by rw [← hf l]; simp [lap, al]
  have rh : (n:ℝ) * f h - f h + f l = x * f h := by
    rw [← hf h]
    have a : ∀ j, adjacency G h j * (f h - f j) = (f h - f j) - if j = l then f h - f l else 0 := by
      intro j
      rw [ah]
      by_cases c : j = l
      · subst c; simp
      by_cases d : j = h
      · subst d; simp [c]
      · simp [c, d]
    rw [lap, Finset.sum_congr rfl fun j _ => a j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, fs]
    simp; ring
  have hU := RQ_union G l w h
  have sR : ∑ p ∈ Rc G l w h, adjacency G w p * (f w - f p) = r * f w - ∑ p ∈ Rc G l w h, f p := by
    rw [Finset.sum_congr rfl (g := fun p => f w - f p) (fun p hp => by rw [adj_one (mem_Rc.1 hp).2, one_mul]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hr']
  have sQ : ∑ p ∈ Qc G l w h, adjacency G w p * (f w - f p) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [adj_zero (mem_Qc.1 hp).2, zero_mul])
  have rw0 : 2 * f w - f l - f h + (r * f w - ∑ p ∈ Rc G l w h, f p) = x * f w := by
    rw [← hf w, lap, split4 h1 h2 h3, ← hU, Finset.sum_union (RQ_disj G l w h), sR, sQ, adj_symm G w l, adj_symm G w h, al, ah,
      if_pos rfl, if_pos ⟨h3, h1.symm⟩]
    ring
  have rp : ∀ p ∈ cell l w h, ∑ j ∈ Rc G l w h ∪ Qc G l w h, adjacency G p j * (f p - f j) + adjacency G w p * (f p - f w) + f p - f h = x * f p := by
    intro p hp
    obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
    rw [← hf p, lap, split4 h1 h2 h3, adj_symm G p l, adj_symm G p w, adj_symm G p h, al, ah, hU, if_neg p2, if_pos ⟨p3, p1⟩]
    ring
  obtain ⟨F, F1, F2, F3⟩ := flow_sign G _ _ (RQ_disj G l w h) f (2 - x) (1 - x) (f w + f h) (f h) (by linarith) (by linarith)
    (fun p hp => by have := rp p (mem_Rc.1 hp).1; rw [adj_one (mem_Rc.1 hp).2] at this; linarith)
    (fun p hp => by have := rp p (mem_Qc.1 hp).1; rw [adj_zero (mem_Qc.1 hp).2] at this; linarith)
  rw [← hr'] at F1
  have hN : 0 < (n:ℝ) - 1 - x := by linarith
  have el : f l = -(n - 1 - x) * f h := by linear_combination rh
  have ew : f w = -(1 - x) * (n - 1 - x) * f h := by linear_combination -rl + (1-x) * el
  have hne : f h ≠ 0 := by
    intro h0
    have l0 : f l = 0 := by rw [el, h0]; ring
    have w0 : f w = 0 := by rw [ew, h0]; ring
    have c0 := cell_zero G (cell l w h) f (fun p => adjacency G w p + (1 - x)) (fun p hp => ⟨by
      have := adj_nonneg G w p; linarith, by
      have := rp p hp; rw [hU, h0, w0] at this; linarith⟩)
    apply f0; funext i
    by_cases a : i = l
    · rw [a, l0]; rfl
    by_cases b : i = w
    · rw [b, w0]; rfl
    by_cases c : i = h
    · rw [c, h0]; rfl
    · exact c0 i (mem_cell.2 ⟨a, b, c⟩)
  have hk : 0 < ((1-x)*(n-1-x)-1)/(2-x) + 1/(1-x) := by
    have a : 1/(2-x) < 1/(1-x) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have b : 0 < (1-x)*(n-1-x)/(2-x) := div_pos (mul_pos (by linarith) hN) (by linarith)
    rw [sub_div]; linarith
  have hF : f h * F ≤ 0 := by
    have : (f w + f h) / (2 - x) - f h / (1 - x) = -(((1-x)*(n-1-x)-1)/(2-x) + 1/(1-x)) * f h := by rw [ew]; ring
    rw [this] at F3
    by_contra hc
    push Not at hc
    have := mul_pos hk hc
    linarith
  have e : f h * F = f h ^ 2 * ((n-1-x) * ((2-x)*(x^2-3*x+1)+r*(1-x)^2) + (2-x+r)) := by
    have : F = r * (f w + f h) - (2 - x) * ∑ p ∈ Rc G l w h, f p := by linarith
    have s : ∑ p ∈ Rc G l w h, f p = 2 * f w - f l - f h + r * f w - x * f w := by linarith
    rw [this, s, el, ew]; ring
  have e2 : (n-1-x) * ((2-x)*(x^2-3*x+1)+r*(1-x)^2) + (2-x+r) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (pow_pos (abs_pos.2 hne) 2) hc
    rw [sq_abs] at this
    linarith
  have e3 : (2-x)*(x^2-3*x+1)+r*(1-x)^2+(2-x+r)/(n-1-x) = ((n-1-x) * ((2-x)*(x^2-3*x+1)+r*(1-x)^2) + (2-x+r))/(n-1-x) := by
    field_simp
  rw [e3]
  exact div_nonpos_of_nonpos_of_nonneg e2 hN.le
theorem dl_blue {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : Gᶜ.Connected) {l w h : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) Gᶜ) (x1 : x < 1) (q : ℝ) (hr' : q = (Qc G l w h).card) :
    x^2-2*x+q*(1-x)+q/(n-1-x) ≤ 0 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t0, ⟨f, f0, fs, hf⟩, -⟩ := spec (by omega : 2 ≤ n) Gᶜ hG
  rw [← hx] at t0 hf
  have al : ∀ j, adjacency Gᶜ l j = if j ≠ l ∧ j ≠ w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨a.1.symm, fun k => a.2 ((H j).1.1 k)⟩)
    · exact adj_zero fun k => a ⟨k.ne.symm, fun e => (cA.1 k).2 ((H j).1.2 e)⟩
  have ah : ∀ j, adjacency Gᶜ h j = if j = l then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨by rw [a]; exact h2.symm, fun k => ((H j).2.1 k).2 a⟩)
    · exact adj_zero fun k => (cA.1 k).2 ((H j).2.2 ⟨k.ne.symm, a⟩)
  have rh : f h - f l = x * f h := by rw [← hf h]; simp [lap, ah]
  have rl : (n:ℝ) * f l - f l + f w = x * f l := by
    rw [← hf l]
    have a : ∀ j, adjacency Gᶜ l j * (f l - f j) = (f l - f j) - if j = w then f l - f w else 0 := by
      intro j
      rw [al]
      by_cases c : j = w
      · subst c; simp
      by_cases d : j = l
      · subst d; simp [c]
      · simp [c, d]
    rw [lap, Finset.sum_congr rfl fun j _ => a j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, fs]
    simp; ring
  have aR : ∀ p ∈ Rc G l w h, adjacency Gᶜ w p = 0 := fun p hp =>
    adj_zero fun k => (cA.1 k).2 (mem_Rc.1 hp).2
  have aQ : ∀ p ∈ Qc G l w h, adjacency Gᶜ w p = 1 := fun p hp =>
    adj_one (cA.2 ⟨(mem_cell.1 (mem_Qc.1 hp).1).2.1.symm, (mem_Qc.1 hp).2⟩)
  have hU := RQ_union G l w h
  have hU' : Qc G l w h ∪ Rc G l w h = cell l w h := by rw [Finset.union_comm]; exact hU
  have sQ : ∑ p ∈ Qc G l w h, adjacency Gᶜ w p * (f w - f p) = q * f w - ∑ p ∈ Qc G l w h, f p := by
    rw [Finset.sum_congr rfl (g := fun p => f w - f p) (fun p hp => by rw [aQ p hp, one_mul]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hr']
  have sR : ∑ p ∈ Rc G l w h, adjacency Gᶜ w p * (f w - f p) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [aR p hp, zero_mul])
  have rw0 : q * f w - ∑ p ∈ Qc G l w h, f p = x * f w := by
    rw [← hf w, lap, split4 h1 h2 h3, ← hU, Finset.sum_union (RQ_disj G l w h), sR, sQ, adj_symm Gᶜ w l, adj_symm Gᶜ w h, al, ah,
      if_neg (fun k => k.2 rfl), if_neg h1.symm]
    ring
  have rp : ∀ p ∈ cell l w h, ∑ j ∈ Qc G l w h ∪ Rc G l w h, adjacency Gᶜ p j * (f p - f j) + adjacency Gᶜ w p * (f p - f w) + f p - f l = x * f p := by
    intro p hp
    obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
    rw [← hf p, lap, split4 h1 h2 h3, adj_symm Gᶜ p l, adj_symm Gᶜ p w, adj_symm Gᶜ p h, al, ah, hU', if_neg p1, if_pos ⟨p1, p2⟩]
    ring
  obtain ⟨F, F1, F2, F3⟩ := flow_sign Gᶜ _ _ (RQ_disj G l w h).symm f (2 - x) (1 - x) (f w + f l) (f l) (by linarith) (by linarith)
    (fun p hp => by have := rp p (mem_Qc.1 hp).1; rw [aQ p hp] at this; linarith)
    (fun p hp => by have := rp p (mem_Rc.1 hp).1; rw [aR p hp] at this; linarith)
  rw [← hr'] at F1
  have hN : 0 < (n:ℝ) - 1 - x := by linarith
  have ew : f w = -(n - 1 - x) * f l := by linear_combination rl
  have hne : f l ≠ 0 := by
    intro l0
    have w0 : f w = 0 := by rw [ew, l0]; ring
    have h0 : f h = 0 := by
      have : f h * (1 - x) = 0 := by rw [l0] at rh; linear_combination rh
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have c0 := cell_zero Gᶜ (cell l w h) f (fun p => adjacency Gᶜ w p + (1 - x)) (fun p hp => ⟨by
      have := adj_nonneg Gᶜ w p; linarith, by
      have := rp p hp; rw [hU', l0, w0] at this; linarith⟩)
    apply f0; funext i
    by_cases a : i = l
    · rw [a, l0]; rfl
    by_cases b : i = w
    · rw [b, w0]; rfl
    by_cases c : i = h
    · rw [c, h0]; rfl
    · exact c0 i (mem_cell.2 ⟨a, b, c⟩)
  have hk : 0 < ((n-1-x)-1)/(2-x) + 1/(1-x) := by
    have a : 1/(2-x) < 1/(1-x) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have b : 0 < (n-1-x)/(2-x) := div_pos hN (by linarith)
    rw [sub_div]; linarith
  have hF : f l * F ≤ 0 := by
    have : (f w + f l) / (2 - x) - f l / (1 - x) = -(((n-1-x)-1)/(2-x) + 1/(1-x)) * f l := by rw [ew]; ring
    rw [this] at F3
    by_contra hc
    push Not at hc
    have := mul_pos hk hc
    linarith
  have e : f l * F = f l ^ 2 * ((n-1-x) * (x^2-2*x+q*(1-x)) + q) := by
    have : F = q * (f w + f l) - (2 - x) * ∑ p ∈ Qc G l w h, f p := by linarith
    have s : ∑ p ∈ Qc G l w h, f p = q * f w - x * f w := by linarith
    rw [this, s, ew]; ring
  have e2 : (n-1-x) * (x^2-2*x+q*(1-x)) + q ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (pow_pos (abs_pos.2 hne) 2) hc
    rw [sq_abs] at this
    linarith
  have e3 : x^2-2*x+q*(1-x)+q/(n-1-x) = ((n-1-x) * (x^2-2*x+q*(1-x)) + q)/(n-1-x) := by
    field_simp
  rw [e3]
  exact div_nonpos_of_nonpos_of_nonneg e2 hN.le
noncomputable def Phi (n r x : ℝ) : ℝ := (2-x)*(x^2-3*x+1)+r*(1-x)^2+(2-x+r)/(n-1-x)
noncomputable def Psi (n q x : ℝ) : ℝ := x^2-2*x+q*(1-x)+q/(n-1-x)
theorem Phi_anti (n r x X : ℝ) (hn : 4 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n - 3) (h : x ≤ X) (hX : X ≤ 1) : Phi n r X ≤ Phi n r x := by
  unfold Phi
  have a : (2-X)*(X^2-3*X+1) ≤ (2-x)*(x^2-3*x+1) := by
    have : 0 ≤ (X - x) * (2*(1-x)+2*(1-X)+(1-x)^2+(1-x)*(1-X)+(1-X)^2) := by
      have := sn h; have := sn hX; have := sn (h.trans hX); positivity
    linear_combination this
  have b : r*(1-X)^2 ≤ r*(1-x)^2 := by
    apply ml _ hr
    nlinarith
  have c : (2-X+r)/(n-1-X) ≤ (2-x+r)/(n-1-x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linear_combination mn (sn h) (sn hrn)
  linarith
theorem Psi_anti (n q x X : ℝ) (hn : 4 ≤ n) (hq : 0 ≤ q) (h : x ≤ X) (hX : X ≤ 1) : Psi n q X ≤ Psi n q x := by
  unfold Psi
  have a : X^2-2*X ≤ x^2-2*x := by nlinarith
  have c : 1/(n-1-X) - 1/(n-1-x) ≤ X - x := by
    have e1 : (0:ℝ) < n-1-X := by linarith
    have e2 : (0:ℝ) < n-1-x := by linarith
    rw [div_sub_div _ _ e1.ne' e2.ne', div_le_iff₀ (mul_pos e1 e2)]
    have : 1 ≤ (n-1-X)*(n-1-x) := by nlinarith
    nlinarith [mn (sn h) (sn this)]
  have d := ml c hq
  have e : q/(n-1-X) = q * (1/(n-1-X)) := by ring
  have e' : q/(n-1-x) = q * (1/(n-1-x)) := by ring
  rw [e, e']; linarith
theorem X_low (n r x : ℝ) (hn : 4 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n - 3) (hx : x < 1 → Phi n r x ≤ 0) (X : ℝ) (hX : X < 1) (h : 0 < Phi n r X) : X < x := by
  by_contra hc
  push Not at hc
  have := Phi_anti n r x X hn hr hrn hc hX.le
  linarith [hx (by linarith)]
theorem Y_low (n q x : ℝ) (hn : 4 ≤ n) (hr : 0 ≤ q) (hx : x < 1 → Psi n q x ≤ 0) (X : ℝ) (hX : X < 1) (h : 0 < Psi n q X) : X < x := by
  by_contra hc
  push Not at hc
  have := Psi_anti n q x X hn hr hc hX.le
  linarith [hx (by linarith)]
theorem T_up (n t : ℝ) (hn : 4 ≤ n) (t0 : 0 < t) (t1 : t < 1) (ht : t^3-(n+2)*t^2+(3*n-2)*t-n = 0) (T : ℝ) (hT : T ≤ 1)
    (h : Phi n 0 T < 0) : t < T := by
  by_contra hc
  push Not at hc
  have := Phi_anti n 0 T t hn le_rfl (by linarith) hc t1.le
  have e : Phi n 0 t = 0 := by
    unfold Phi
    have : n - 1 - t ≠ 0 := by linarith
    field_simp
    linear_combination (-(2-t)) * ht
  linarith
theorem S_up (n s : ℝ) (hn : 4 ≤ n) (s0 : 0 < s) (s1 : s < 1) (hs : (n-s)^3-(n+2)*(n-s)^2+(3*n-2)*(n-s)-n = 0) (S : ℝ) (hS : S ≤ 1)
    (h : Psi n (n-3) S < 0) : s < S := by
  by_contra hc
  push Not at hc
  have := Psi_anti n (n-3) S s hn (by linarith) hc s1.le
  have e : Psi n (n-3) s = 0 := by
    unfold Psi
    have : n - 1 - s ≠ 0 := by linarith
    field_simp
    linear_combination hs
  linarith
theorem XY {q : ℕ} {x y t s T S : ℝ} (N : ℝ) (R Q : ℕ) (X Y : ℝ) (hq : q = Q) (hT : t < T) (hS : s < S) (hx : x < 1 → Phi N R x ≤ 0) (hy : y < 1 → Psi N q y ≤ 0)
    (h : 4 ≤ N ∧ (R:ℝ) ≤ N - 3 ∧ X < 1 ∧ Y < 1 ∧ T + S ≤ X + Y := by norm_num) (h1 : 0 < Phi N R X := by norm_num [Phi]) (h2 : 0 < Psi N Q Y := by norm_num [Psi]) : t + s < x + y := by
  subst hq
  have a := X_low N R x h.1 (Nat.cast_nonneg _) h.2.1 hx X h.2.2.1 h1
  have b := Y_low N q y h.1 (Nat.cast_nonneg _) hy Y h.2.2.2.1 h2
  linarith [h.2.2.2.2]
set_option maxHeartbeats 2000000 in
theorem scalarA_small (n r q : ℕ) (hrq : r + q + 3 = n) (hr : 1 ≤ r) (hq : 2 ≤ q) (hn : 7 ≤ n) (hn2 : n < 20) (x y t s : ℝ)
    (hx : x < 1 → Phi n r x ≤ 0) (hy : y < 1 → Psi n q y ≤ 0) (t0 : 0 < t) (t1 : t < 1) (s0 : 0 < s) (s1 : s < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hs : (n-s)^3-((n:ℝ)+2)*(n-s)^2+(3*n-2)*(n-s)-n = 0) : t + s < x + y := by
  interval_cases n <;> push_cast at ht hs hx hy
  · have hT := T_up 7 t (by norm_num) t0 t1 ht (233/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 7 s (by norm_num) s0 s1 hs (949/1000) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 2 := by omega
    interval_cases r
    · exact XY 7 1 3 (149/250) (867/1000) (by omega) hT hS hx hy
    · exact XY 7 2 2 (1407/2000) (1453/2000) (by omega) hT hS hx hy
  · have hT := T_up 8 t (by norm_num) t0 t1 ht (181/400) (by norm_num) (by norm_num [Phi])
    have hS := S_up 8 s (by norm_num) s0 s1 hs (483/500) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 3 := by omega
    interval_cases r
    · exact XY 8 1 4 (1147/2000) (229/250) (by omega) hT hS hx hy
    · exact XY 8 2 3 (669/1000) (67/80) (by omega) hT hS hx hy
    · exact XY 8 3 2 (301/400) (281/400) (by omega) hT hS hx hy
  · have hT := T_up 9 t (by norm_num) t0 t1 ht (443/1000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 9 s (by norm_num) s0 s1 hs (122/125) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 4 := by omega
    interval_cases r
    · exact XY 9 1 5 (279/500) (471/500) (by omega) hT hS hx hy
    · exact XY 9 2 4 (1293/2000) (1787/2000) (by omega) hT hS hx hy
    · exact XY 9 3 3 (1441/2000) (817/1000) (by omega) hT hS hx hy
    · exact XY 9 4 2 (1577/2000) (343/500) (by omega) hT hS hx hy
  · have hT := T_up 10 t (by norm_num) t0 t1 ht (871/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 10 s (by norm_num) s0 s1 hs (491/500) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 5 := by omega
    interval_cases r
    · exact XY 10 1 6 (1093/2000) (383/400) (by omega) hT hS hx hy
    · exact XY 10 2 5 (63/100) (1849/2000) (by omega) hT hS hx hy
    · exact XY 10 3 4 (1397/2000) (1753/2000) (by omega) hT hS hx hy
    · exact XY 10 4 3 (1517/2000) (1603/2000) (by omega) hT hS hx hy
    · exact XY 10 5 2 (1631/2000) (673/1000) (by omega) hT hS hx hy
  · have hT := T_up 11 t (by norm_num) t0 t1 ht (43/100) (by norm_num) (by norm_num [Phi])
    have hS := S_up 11 s (by norm_num) s0 s1 hs (493/500) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 6 := by omega
    interval_cases r
    · exact XY 11 1 7 (43/80) (121/125) (by omega) hT hS hx hy
    · exact XY 11 2 6 (247/400) (118/125) (by omega) hT hS hx hy
    · exact XY 11 3 5 (341/500) (1823/2000) (by omega) hT hS hx hy
    · exact XY 11 4 4 (737/1000) (108/125) (by omega) hT hS hx hy
    · exact XY 11 5 3 (63/80) (1579/2000) (by omega) hT hS hx hy
    · exact XY 11 6 2 (209/250) (1327/2000) (by omega) hT hS hx hy
  · have hT := T_up 12 t (by norm_num) t0 t1 ht (851/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 12 s (by norm_num) s0 s1 hs (989/1000) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 7 := by omega
    interval_cases r
    · exact XY 12 1 8 (1061/2000) (1949/2000) (by omega) hT hS hx hy
    · exact XY 12 2 7 (76/125) (1913/2000) (by omega) hT hS hx hy
    · exact XY 12 3 6 (1339/2000) (933/1000) (by omega) hT hS hx hy
    · exact XY 12 4 5 (1443/2000) (1801/2000) (by omega) hT hS hx hy
    · exact XY 12 5 4 (307/400) (1707/2000) (by omega) hT hS hx hy
    · exact XY 12 6 3 (81/100) (1561/2000) (by omega) hT hS hx hy
    · exact XY 12 7 2 (853/1000) (1311/2000) (by omega) hT hS hx hy
  · have hT := T_up 13 t (by norm_num) t0 t1 ht (843/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 13 s (by norm_num) s0 s1 hs (991/1000) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 8 := by omega
    interval_cases r
    · exact XY 13 1 9 (1049/2000) (1959/2000) (by omega) hT hS hx hy
    · exact XY 13 2 8 (1201/2000) (1931/2000) (by omega) hT hS hx hy
    · exact XY 13 3 7 (33/50) (237/250) (by omega) hT hS hx hy
    · exact XY 13 4 6 (709/1000) (1849/2000) (by omega) hT hS hx hy
    · exact XY 13 5 5 (94/125) (223/250) (by omega) hT hS hx hy
    · exact XY 13 6 4 (791/1000) (1691/2000) (by omega) hT hS hx hy
    · exact XY 13 7 3 (1657/2000) (309/400) (by omega) hT hS hx hy
    · exact XY 13 8 2 (1733/2000) (1299/2000) (by omega) hT hS hx hy
  · have hT := T_up 14 t (by norm_num) t0 t1 ht (837/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 14 s (by norm_num) s0 s1 hs (397/400) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 9 := by omega
    interval_cases r
    · exact XY 14 1 10 (13/25) (983/1000) (by omega) hT hS hx hy
    · exact XY 14 2 9 (297/500) (243/250) (by omega) hT hS hx hy
    · exact XY 14 3 8 (1303/2000) (479/500) (by omega) hT hS hx hy
    · exact XY 14 4 7 (699/1000) (1881/2000) (by omega) hT hS hx hy
    · exact XY 14 5 6 (37/50) (917/1000) (by omega) hT hS hx hy
    · exact XY 14 6 5 (1553/2000) (177/200) (by omega) hT hS hx hy
    · exact XY 14 7 4 (811/1000) (1677/2000) (by omega) hT hS hx hy
    · exact XY 14 8 3 (211/250) (1533/2000) (by omega) hT hS hx hy
    · exact XY 14 9 2 (439/500) (161/250) (by omega) hT hS hx hy
  · have hT := T_up 15 t (by norm_num) t0 t1 ht (831/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 15 s (by norm_num) s0 s1 hs (497/500) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 10 := by omega
    interval_cases r
    · exact XY 15 1 11 (129/250) (1971/2000) (by omega) hT hS hx hy
    · exact XY 15 2 10 (1177/2000) (1953/2000) (by omega) hT hS hx hy
    · exact XY 15 3 9 (129/200) (1931/2000) (by omega) hT hS hx hy
    · exact XY 15 4 8 (691/1000) (1903/2000) (by omega) hT hS hx hy
    · exact XY 15 5 7 (1461/2000) (467/500) (by omega) hT hS hx hy
    · exact XY 15 6 6 (153/200) (911/1000) (by omega) hT hS hx hy
    · exact XY 15 7 5 (797/1000) (879/1000) (by omega) hT hS hx hy
    · exact XY 15 8 4 (827/1000) (333/400) (by omega) hT hS hx hy
    · exact XY 15 9 3 (1713/2000) (761/1000) (by omega) hT hS hx hy
    · exact XY 15 10 2 (71/80) (1279/2000) (by omega) hT hS hx hy
  · have hT := T_up 16 t (by norm_num) t0 t1 ht (827/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 16 s (by norm_num) s0 s1 hs (1989/2000) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 11 := by omega
    interval_cases r
    · exact XY 16 1 12 (41/80) (247/250) (by omega) hT hS hx hy
    · exact XY 16 2 11 (73/125) (49/50) (by omega) hT hS hx hy
    · exact XY 16 3 10 (1279/2000) (971/1000) (by omega) hT hS hx hy
    · exact XY 16 4 9 (171/250) (24/25) (by omega) hT hS hx hy
    · exact XY 16 5 8 (289/400) (1893/2000) (by omega) hT hS hx hy
    · exact XY 16 6 7 (1511/2000) (1857/2000) (by omega) hT hS hx hy
    · exact XY 16 7 6 (1571/2000) (1811/2000) (by omega) hT hS hx hy
    · exact XY 16 8 5 (1627/2000) (1747/2000) (by omega) hT hS hx hy
    · exact XY 16 9 4 (1681/2000) (331/400) (by omega) hT hS hx hy
    · exact XY 16 10 3 (347/400) (1513/2000) (by omega) hT hS hx hy
    · exact XY 16 11 2 (1791/2000) (1271/2000) (by omega) hT hS hx hy
  · have hT := T_up 17 t (by norm_num) t0 t1 ht (823/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 17 s (by norm_num) s0 s1 hs (1991/2000) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 12 := by omega
    interval_cases r
    · exact XY 17 1 13 (1019/2000) (1979/2000) (by omega) hT hS hx hy
    · exact XY 17 2 12 (29/50) (983/1000) (by omega) hT hS hx hy
    · exact XY 17 3 11 (1269/2000) (1951/2000) (by omega) hT hS hx hy
    · exact XY 17 4 10 (1357/2000) (1933/2000) (by omega) hT hS hx hy
    · exact XY 17 5 9 (1431/2000) (1911/2000) (by omega) hT hS hx hy
    · exact XY 17 6 8 (299/400) (1883/2000) (by omega) hT hS hx hy
    · exact XY 17 7 7 (1553/2000) (231/250) (by omega) hT hS hx hy
    · exact XY 17 8 6 (803/1000) (901/1000) (by omega) hT hS hx hy
    · exact XY 17 9 5 (207/250) (869/1000) (by omega) hT hS hx hy
    · exact XY 17 10 4 (341/400) (1647/2000) (by omega) hT hS hx hy
    · exact XY 17 11 3 (877/1000) (301/400) (by omega) hT hS hx hy
    · exact XY 17 12 2 (903/1000) (253/400) (by omega) hT hS hx hy
  · have hT := T_up 18 t (by norm_num) t0 t1 ht (819/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 18 s (by norm_num) s0 s1 hs (249/250) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 13 := by omega
    interval_cases r
    · exact XY 18 1 14 (507/1000) (991/1000) (by omega) hT hS hx hy
    · exact XY 18 2 13 (1153/2000) (1971/2000) (by omega) hT hS hx hy
    · exact XY 18 3 12 (1261/2000) (979/1000) (by omega) hT hS hx hy
    · exact XY 18 4 11 (1347/2000) (1943/2000) (by omega) hT hS hx hy
    · exact XY 18 5 10 (1419/2000) (481/500) (by omega) hT hS hx hy
    · exact XY 18 6 9 (741/1000) (951/1000) (by omega) hT hS hx hy
    · exact XY 18 7 8 (1537/2000) (15/16) (by omega) hT hS hx hy
    · exact XY 18 8 7 (397/500) (23/25) (by omega) hT hS hx hy
    · exact XY 18 9 6 (327/400) (897/1000) (by omega) hT hS hx hy
    · exact XY 18 10 5 (21/25) (1731/2000) (by omega) hT hS hx hy
    · exact XY 18 11 4 (69/80) (1639/2000) (by omega) hT hS hx hy
    · exact XY 18 12 3 (177/200) (749/1000) (by omega) hT hS hx hy
    · exact XY 18 13 2 (909/1000) (1259/2000) (by omega) hT hS hx hy
  · have hT := T_up 19 t (by norm_num) t0 t1 ht (51/125) (by norm_num) (by norm_num [Phi])
    have hS := S_up 19 s (by norm_num) s0 s1 hs (1993/2000) (by norm_num) (by norm_num [Psi])
    have hr2 : r ≤ 14 := by omega
    interval_cases r
    · exact XY 19 1 15 (1009/2000) (124/125) (by omega) hT hS hx hy
    · exact XY 19 2 14 (1147/2000) (987/1000) (by omega) hT hS hx hy
    · exact XY 19 3 13 (1253/2000) (1963/2000) (by omega) hT hS hx hy
    · exact XY 19 4 12 (669/1000) (39/40) (by omega) hT hS hx hy
    · exact XY 19 5 11 (1409/2000) (387/400) (by omega) hT hS hx hy
    · exact XY 19 6 10 (147/200) (1917/2000) (by omega) hT hS hx hy
    · exact XY 19 7 9 (381/500) (379/400) (by omega) hT hS hx hy
    · exact XY 19 8 8 (1573/2000) (467/500) (by omega) hT hS hx hy
    · exact XY 19 9 7 (809/1000) (1833/2000) (by omega) hT hS hx hy
    · exact XY 19 10 6 (1661/2000) (1787/2000) (by omega) hT hS hx hy
    · exact XY 19 11 5 (851/1000) (431/500) (by omega) hT hS hx hy
    · exact XY 19 12 4 (871/1000) (1633/2000) (by omega) hT hS hx hy
    · exact XY 19 13 3 (223/250) (373/500) (by omega) hT hS hx hy
    · exact XY 19 14 2 (1829/2000) (627/1000) (by omega) hT hS hx hy
theorem red_rows {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) {l w h : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) G) (x1 : x < 1) (r : ℝ) (hr' : r = (Rc G l w h).card) :
    ∃ g : Fin n → ℝ, g w = (1-x)*(n-1-x) ∧ ∑ p ∈ Rc G l w h, g p = (2+r-x)*((1-x)*(n-1-x)) - (n-1-x) + 1 ∧
      ∀ p ∈ cell l w h, ∑ j ∈ cell l w h, adjacency G p j * (g p - g j) + adjacency G w p * (g p - g w) + (1 - x) * g p = -1 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t0, ⟨f, f0, fs, hf⟩, -⟩ := spec (by omega : 2 ≤ n) G hG
  rw [← hx] at t0 hf
  have al : ∀ j, adjacency G l j = if j = w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).1.2 a)
    · exact adj_zero fun k => a ((H j).1.1 k)
  have ah : ∀ j, adjacency G h j = if j ≠ h ∧ j ≠ l then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one ((H j).2.2 a)
    · exact adj_zero fun k => a ((H j).2.1 k)
  have rl : f l - f w = x * f l := by rw [← hf l]; simp [lap, al]
  have rh : (n:ℝ) * f h - f h + f l = x * f h := by
    rw [← hf h]
    have a : ∀ j, adjacency G h j * (f h - f j) = (f h - f j) - if j = l then f h - f l else 0 := by
      intro j
      rw [ah]
      by_cases c : j = l
      · subst c; simp
      by_cases d : j = h
      · subst d; simp [c]
      · simp [c, d]
    rw [lap, Finset.sum_congr rfl fun j _ => a j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, fs]
    simp; ring
  have hU := RQ_union G l w h
  have sR : ∑ p ∈ Rc G l w h, adjacency G w p * (f w - f p) = r * f w - ∑ p ∈ Rc G l w h, f p := by
    rw [Finset.sum_congr rfl (g := fun p => f w - f p) (fun p hp => by rw [adj_one (mem_Rc.1 hp).2, one_mul]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hr']
  have sQ : ∑ p ∈ Qc G l w h, adjacency G w p * (f w - f p) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [adj_zero (mem_Qc.1 hp).2, zero_mul])
  have rw0 : 2 * f w - f l - f h + (r * f w - ∑ p ∈ Rc G l w h, f p) = x * f w := by
    rw [← hf w, lap, split4 h1 h2 h3, ← hU, Finset.sum_union (RQ_disj G l w h), sR, sQ, adj_symm G w l, adj_symm G w h, al, ah,
      if_pos rfl, if_pos ⟨h3, h1.symm⟩]
    ring
  have rp : ∀ p ∈ cell l w h, ∑ j ∈ Rc G l w h ∪ Qc G l w h, adjacency G p j * (f p - f j) + adjacency G w p * (f p - f w) + f p - f h = x * f p := by
    intro p hp
    obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
    rw [← hf p, lap, split4 h1 h2 h3, adj_symm G p l, adj_symm G p w, adj_symm G p h, al, ah, hU, if_neg p2, if_pos ⟨p3, p1⟩]
    ring
  have hN : 0 < (n:ℝ) - 1 - x := by linarith
  have el : f l = -(n - 1 - x) * f h := by linear_combination rh
  have ew : f w = -(1 - x) * (n - 1 - x) * f h := by linear_combination -rl + (1-x) * el
  have hne : f h ≠ 0 := by
    intro h0
    have l0 : f l = 0 := by rw [el, h0]; ring
    have w0 : f w = 0 := by rw [ew, h0]; ring
    have c0 := cell_zero G (cell l w h) f (fun p => adjacency G w p + (1 - x)) (fun p hp => ⟨by
      have := adj_nonneg G w p; linarith, by
      have := rp p hp; rw [hU, h0, w0] at this; linarith⟩)
    apply f0; funext i
    by_cases a : i = l
    · rw [a, l0]; rfl
    by_cases b : i = w
    · rw [b, w0]; rfl
    by_cases c : i = h
    · rw [c, h0]; rfl
    · exact c0 i (mem_cell.2 ⟨a, b, c⟩)
  refine ⟨fun i => (-1 / f h) * f i, ?_, ?_, ?_⟩
  · show (-1 / f h) * f w = _
    rw [ew]; field_simp
  · have s : ∑ p ∈ Rc G l w h, f p = 2 * f w - f l - f h + r * f w - x * f w := by linarith
    rw [← Finset.mul_sum, s, el, ew]; field_simp; ring
  · intro p hp
    have a := rp p hp
    rw [hU] at a
    have b : ∑ j ∈ cell l w h, adjacency G p j * (-1 / f h * f p - -1 / f h * f j) = (-1 / f h) * ∑ j ∈ cell l w h, adjacency G p j * (f p - f j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j ∈ cell l w h, adjacency G p j * (-1 / f h * f p - -1 / f h * f j) + adjacency G w p * (-1 / f h * f p - -1 / f h * f w) + (1 - x) * (-1 / f h * f p) = -1
    rw [b]
    have c : (-1 / f h) * f h = -1 := by field_simp
    linear_combination (-1 / f h) * a + c
theorem blue_rows {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : Gᶜ.Connected) {l w h : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) Gᶜ) (x1 : x < 1) (q : ℝ) (hr' : q = (Qc G l w h).card) :
    ∃ g : Fin n → ℝ, g w = n-1-x ∧ ∑ p ∈ Qc G l w h, g p = (q-x)*(n-1-x) ∧
      ∀ p ∈ cell l w h, ∑ j ∈ cell l w h, adjacency Gᶜ p j * (g p - g j) + adjacency Gᶜ w p * (g p - g w) + (1 - x) * g p = -1 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t0, ⟨f, f0, fs, hf⟩, -⟩ := spec (by omega : 2 ≤ n) Gᶜ hG
  rw [← hx] at t0 hf
  have al : ∀ j, adjacency Gᶜ l j = if j ≠ l ∧ j ≠ w then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨a.1.symm, fun k => a.2 ((H j).1.1 k)⟩)
    · exact adj_zero fun k => a ⟨k.ne.symm, fun e => (cA.1 k).2 ((H j).1.2 e)⟩
  have ah : ∀ j, adjacency Gᶜ h j = if j = l then 1 else 0 := by
    intro j; split_ifs with a
    · exact adj_one (cA.2 ⟨by rw [a]; exact h2.symm, fun k => ((H j).2.1 k).2 a⟩)
    · exact adj_zero fun k => (cA.1 k).2 ((H j).2.2 ⟨k.ne.symm, a⟩)
  have rh : f h - f l = x * f h := by rw [← hf h]; simp [lap, ah]
  have rl : (n:ℝ) * f l - f l + f w = x * f l := by
    rw [← hf l]
    have a : ∀ j, adjacency Gᶜ l j * (f l - f j) = (f l - f j) - if j = w then f l - f w else 0 := by
      intro j
      rw [al]
      by_cases c : j = w
      · subst c; simp
      by_cases d : j = l
      · subst d; simp [c]
      · simp [c, d]
    rw [lap, Finset.sum_congr rfl fun j _ => a j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, fs]
    simp; ring
  have aR : ∀ p ∈ Rc G l w h, adjacency Gᶜ w p = 0 := fun p hp =>
    adj_zero fun k => (cA.1 k).2 (mem_Rc.1 hp).2
  have aQ : ∀ p ∈ Qc G l w h, adjacency Gᶜ w p = 1 := fun p hp =>
    adj_one (cA.2 ⟨(mem_cell.1 (mem_Qc.1 hp).1).2.1.symm, (mem_Qc.1 hp).2⟩)
  have hU := RQ_union G l w h
  have hU' : Qc G l w h ∪ Rc G l w h = cell l w h := by rw [Finset.union_comm]; exact hU
  have sQ : ∑ p ∈ Qc G l w h, adjacency Gᶜ w p * (f w - f p) = q * f w - ∑ p ∈ Qc G l w h, f p := by
    rw [Finset.sum_congr rfl (g := fun p => f w - f p) (fun p hp => by rw [aQ p hp, one_mul]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hr']
  have sR : ∑ p ∈ Rc G l w h, adjacency Gᶜ w p * (f w - f p) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [aR p hp, zero_mul])
  have rw0 : q * f w - ∑ p ∈ Qc G l w h, f p = x * f w := by
    rw [← hf w, lap, split4 h1 h2 h3, ← hU, Finset.sum_union (RQ_disj G l w h), sR, sQ, adj_symm Gᶜ w l, adj_symm Gᶜ w h, al, ah,
      if_neg (fun k => k.2 rfl), if_neg h1.symm]
    ring
  have rp : ∀ p ∈ cell l w h, ∑ j ∈ Qc G l w h ∪ Rc G l w h, adjacency Gᶜ p j * (f p - f j) + adjacency Gᶜ w p * (f p - f w) + f p - f l = x * f p := by
    intro p hp
    obtain ⟨p1, p2, p3⟩ := mem_cell.1 hp
    rw [← hf p, lap, split4 h1 h2 h3, adj_symm Gᶜ p l, adj_symm Gᶜ p w, adj_symm Gᶜ p h, al, ah, hU', if_neg p1, if_pos ⟨p1, p2⟩]
    ring
  have hN : 0 < (n:ℝ) - 1 - x := by linarith
  have ew : f w = -(n - 1 - x) * f l := by linear_combination rl
  have hne : f l ≠ 0 := by
    intro l0
    have w0 : f w = 0 := by rw [ew, l0]; ring
    have h0 : f h = 0 := by
      have : f h * (1 - x) = 0 := by rw [l0] at rh; linear_combination rh
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have c0 := cell_zero Gᶜ (cell l w h) f (fun p => adjacency Gᶜ w p + (1 - x)) (fun p hp => ⟨by
      have := adj_nonneg Gᶜ w p; linarith, by
      have := rp p hp; rw [hU', l0, w0] at this; linarith⟩)
    apply f0; funext i
    by_cases a : i = l
    · rw [a, l0]; rfl
    by_cases b : i = w
    · rw [b, w0]; rfl
    by_cases c : i = h
    · rw [c, h0]; rfl
    · exact c0 i (mem_cell.2 ⟨a, b, c⟩)
  refine ⟨fun i => (-1 / f l) * f i, ?_, ?_, ?_⟩
  · show (-1 / f l) * f w = _
    rw [ew]; field_simp
  · have s : ∑ p ∈ Qc G l w h, f p = q * f w - x * f w := by linarith
    rw [← Finset.mul_sum, s, ew]; field_simp; ring
  · intro p hp
    have a := rp p hp
    rw [hU'] at a
    have b : ∑ j ∈ cell l w h, adjacency Gᶜ p j * (-1 / f l * f p - -1 / f l * f j) = (-1 / f l) * ∑ j ∈ cell l w h, adjacency Gᶜ p j * (f p - f j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j ∈ cell l w h, adjacency Gᶜ p j * (-1 / f l * f p - -1 / f l * f j) + adjacency Gᶜ w p * (-1 / f l * f p - -1 / f l * f w) + (1 - x) * (-1 / f l * f p) = -1
    rw [b]
    have c : (-1 / f l) * f l = -1 := by field_simp
    linear_combination (-1 / f l) * a + c
theorem T_big (n t : ℝ) (hn : 20 ≤ n) (t0 : 0 < t) (t1 : t < 1) (ht : t^3-(n+2)*t^2+(3*n-2)*t-n = 0) : t < 407/1000 := by
  refine T_up n t (by linarith) t0 t1 ht _ (by norm_num) ?_
  unfold Phi
  have : (2-407/1000+0)/(n-1-407/1000) ≤ (2-407/1000+0)/(20-1-407/1000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  norm_num at this ⊢
  linarith
theorem Phi_pos (n r X c : ℝ) (hN : 0 < n-1-X) (hc : c*(n-1-X) ≤ 2-X+r) (h : 0 < (2-X)*(X^2-3*X+1)+r*(1-X)^2+c) : 0 < Phi n r X := by
  unfold Phi
  have := (le_div_iff₀ hN).2 hc
  linarith
theorem Psi_pos (n q X c : ℝ) (hN : 0 < n-1-X) (hc : c*(n-1-X) ≤ q) (h : 0 < X^2-2*X+q*(1-X)+c) : 0 < Psi n q X := by
  unfold Psi
  have := (le_div_iff₀ hN).2 hc
  linarith
theorem dl_blue1 {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : Gᶜ.Connected) {l w h : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) Gᶜ) (x1 : x < 1) (v : Fin n) (hv : Qc G l w h = {v}) :
    Phi n (∑ j ∈ Rc G l w h, adjacency Gᶜ v j) x ≤ 0 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have t0 := (spec (by omega : 2 ≤ n) Gᶜ hG).1
  rw [← hx] at t0
  obtain ⟨g, gw, gs, gr⟩ := blue_rows hn G hG h1 h2 h3 H x hx x1 1 (by rw [hv]; simp)
  rw [hv, Finset.sum_singleton] at gs
  have hU := RQ_union G l w h
  have hd := RQ_disj G l w h
  rw [hv] at hU hd
  have vQ : v ∈ Qc G l w h := by rw [hv]; simp
  have aR : ∀ p ∈ Rc G l w h, adjacency Gᶜ w p = 0 := fun p hp =>
    adj_zero fun k => (cA.1 k).2 (mem_Rc.1 hp).2
  have aQ : adjacency Gᶜ w v = 1 :=
    adj_one (cA.2 ⟨(mem_cell.1 (mem_Qc.1 vQ).1).2.1.symm, (mem_Qc.1 vQ).2⟩)
  have hN : 0 < (n:ℝ) - 1 - x := by linarith
  have rv := gr v (mem_Qc.1 vQ).1
  rw [← hU, Finset.sum_union hd, Finset.sum_singleton, sub_self, mul_zero, aQ, gw] at rv
  have gvpos : 0 < g v := by rw [gs]; exact mul_pos (by linarith) hN
  have bd : ∀ p ∈ Rc G l w h, g p ≤ (g v - 1)/(2 - x) := by
    intro p hp
    obtain ⟨a, ha, hmax⟩ := (Rc G l w h).exists_max_image g ⟨p, hp⟩
    refine (hmax p hp).trans ?_
    have ra := gr a (mem_Rc.1 ha).1
    rw [← hU, Finset.sum_union hd, Finset.sum_singleton, aR a ha] at ra
    have : 0 ≤ ∑ j ∈ Rc G l w h, adjacency Gᶜ a j * (g a - g j) := Finset.sum_nonneg fun j hj =>
      mn (adj_nonneg _ a j) (sn (hmax j hj))
    rw [le_div_iff₀ (by linarith)]
    by_cases c : Gᶜ.Adj a v
    · rw [adj_one c] at ra; linarith
    · rw [adj_zero c] at ra
      have : g a < 0 := by
        by_contra hc
        push Not at hc
        have := mn (sub_pos.2 x1).le hc
        linarith
      linarith
  set m := ∑ j ∈ Rc G l w h, adjacency Gᶜ v j with hm
  have hF : m * (g v - (g v - 1)/(2-x)) ≤ ∑ j ∈ Rc G l w h, adjacency Gᶜ v j * (g v - g j) := by
    rw [hm, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => ml (by linarith [bd j hj]) (adj_nonneg _ _ _)
  have h2x : 0 < 2 - x := by linarith
  have key : m * (g v - (g v - 1)/(2-x)) + (2-x)*g v - (n-1-x) + 1 ≤ 0 := by linarith
  have e : Phi n m x = (2-x)/(n-1-x) * (m * (g v - (g v - 1)/(2-x)) + (2-x)*g v - (n-1-x) + 1) := by
    rw [gs]; unfold Phi; field_simp; ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (div_pos h2x hN).le key
theorem scalarA_big (n r q : ℕ) (hrq : r + q + 3 = n) (hr : 1 ≤ r) (hq : 2 ≤ q) (hn : 20 ≤ n) (x y t s : ℝ)
    (hx : x < 1 → Phi n r x ≤ 0) (hy : y < 1 → Psi n q y ≤ 0) (t0 : 0 < t) (t1 : t < 1) (s1 : s < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) : t + s < x + y := by
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hT := T_big n t hn' t0 t1 ht
  have e : (r:ℝ) + q + 3 = n := by exact_mod_cast hrq
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have fx := fun X hX h => X_low n r x (by linarith) r0 (by linarith) hx X hX h
  have fy := fun X hX h => Y_low n q y (by linarith) q0 hy X hX h
  have cs : r = 1 ∨ (2 ≤ r ∧ 10 ≤ q) ∨ (8 ≤ r ∧ 4 ≤ q) ∨ (q = 3) ∨ (q = 2) := by omega
  rcases cs with c | ⟨c, d⟩ | ⟨c, d⟩ | c | c
  · subst c
    push_cast at *
    have a := fx (465/1000) (by norm_num) (Phi_pos _ _ _ 0 (by linarith) (by norm_num) (by norm_num))
    have b := fy (985/1000) (by norm_num) (Psi_pos _ _ _ (8/10) (by linarith) (by linarith) (by linarith))
    linarith
  · have c' : (2:ℝ) ≤ r := by exact_mod_cast c
    have d' : (10:ℝ) ≤ q := by exact_mod_cast d
    have a := fx (525/1000) (by norm_num) (Phi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
    have b := fy (9/10) (by norm_num) (Psi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
    linarith
  · have c' : (8:ℝ) ≤ r := by exact_mod_cast c
    have d' : (4:ℝ) ≤ q := by exact_mod_cast d
    have a := fx (68/100) (by norm_num) (Phi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
    have b := fy (76/100) (by norm_num) (Psi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
    linarith
  · subst c
    push_cast at *
    have a := fx (8/10) (by norm_num) (Phi_pos _ _ _ (7/10) (by linarith) (by linarith) (by linarith))
    have b := fy (69/100) (by norm_num) (Psi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
    linarith
  · subst c
    push_cast at *
    have a := fx (83/100) (by norm_num) (Phi_pos _ _ _ (8/10) (by linarith) (by linarith) (by linarith))
    have b := fy (58/100) (by norm_num) (Psi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
    linarith
set_option maxHeartbeats 2000000 in
theorem scalarC_small (n : ℕ) (hn : n = 5 ∨ 10 ≤ n) (hn2 : n < 20) (x y t s : ℝ)
    (hx : x < 1 → Phi n (n-4) x ≤ 0) (hy : y < 1 → Phi n 1 y ≤ 0) (t0 : 0 < t) (t1 : t < 1) (s0 : 0 < s) (s1 : s < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hs : (n-s)^3-((n:ℝ)+2)*(n-s)^2+(3*n-2)*(n-s)-n = 0) : t + s < x + y := by
  have hn3 : 5 ≤ n := by omega
  interval_cases n <;> push_cast at ht hs hx hy
  · have hT := T_up 5 t (by norm_num) t0 t1 ht (519/1000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 5 s (by norm_num) s0 s1 hs (83/100) (by norm_num) (by norm_num [Psi])
    have a := X_low 5 1 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (697/1000) (by norm_num) (by norm_num [Phi])
    have b := X_low 5 1 y (by norm_num) (by norm_num) (by norm_num) hy (697/1000) (by norm_num) (by norm_num [Phi])
    linarith
  · omega
  · omega
  · omega
  · omega
  · have hT := T_up 10 t (by norm_num) t0 t1 ht (871/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 10 s (by norm_num) s0 s1 hs (491/500) (by norm_num) (by norm_num [Psi])
    have a := X_low 10 6 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (1753/2000) (by norm_num) (by norm_num [Phi])
    have b := X_low 10 1 y (by norm_num) (by norm_num) (by norm_num) hy (1093/2000) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 11 t (by norm_num) t0 t1 ht (43/100) (by norm_num) (by norm_num [Phi])
    have hS := S_up 11 s (by norm_num) s0 s1 hs (493/500) (by norm_num) (by norm_num [Psi])
    have a := X_low 11 7 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (89/100) (by norm_num) (by norm_num [Phi])
    have b := X_low 11 1 y (by norm_num) (by norm_num) (by norm_num) hy (43/80) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 12 t (by norm_num) t0 t1 ht (851/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 12 s (by norm_num) s0 s1 hs (989/1000) (by norm_num) (by norm_num [Psi])
    have a := X_low 12 8 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (1801/2000) (by norm_num) (by norm_num [Phi])
    have b := X_low 12 1 y (by norm_num) (by norm_num) (by norm_num) hy (1061/2000) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 13 t (by norm_num) t0 t1 ht (843/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 13 s (by norm_num) s0 s1 hs (991/1000) (by norm_num) (by norm_num [Psi])
    have a := X_low 13 9 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (1819/2000) (by norm_num) (by norm_num [Phi])
    have b := X_low 13 1 y (by norm_num) (by norm_num) (by norm_num) hy (1049/2000) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 14 t (by norm_num) t0 t1 ht (837/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 14 s (by norm_num) s0 s1 hs (397/400) (by norm_num) (by norm_num [Psi])
    have a := X_low 14 10 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (917/1000) (by norm_num) (by norm_num [Phi])
    have b := X_low 14 1 y (by norm_num) (by norm_num) (by norm_num) hy (13/25) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 15 t (by norm_num) t0 t1 ht (831/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 15 s (by norm_num) s0 s1 hs (497/500) (by norm_num) (by norm_num [Psi])
    have a := X_low 15 11 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (1847/2000) (by norm_num) (by norm_num [Phi])
    have b := X_low 15 1 y (by norm_num) (by norm_num) (by norm_num) hy (129/250) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 16 t (by norm_num) t0 t1 ht (827/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 16 s (by norm_num) s0 s1 hs (1989/2000) (by norm_num) (by norm_num [Psi])
    have a := X_low 16 12 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (1857/2000) (by norm_num) (by norm_num [Phi])
    have b := X_low 16 1 y (by norm_num) (by norm_num) (by norm_num) hy (41/80) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 17 t (by norm_num) t0 t1 ht (823/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 17 s (by norm_num) s0 s1 hs (1991/2000) (by norm_num) (by norm_num [Psi])
    have a := X_low 17 13 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (1867/2000) (by norm_num) (by norm_num [Phi])
    have b := X_low 17 1 y (by norm_num) (by norm_num) (by norm_num) hy (1019/2000) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 18 t (by norm_num) t0 t1 ht (819/2000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 18 s (by norm_num) s0 s1 hs (249/250) (by norm_num) (by norm_num [Psi])
    have a := X_low 18 14 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (15/16) (by norm_num) (by norm_num [Phi])
    have b := X_low 18 1 y (by norm_num) (by norm_num) (by norm_num) hy (507/1000) (by norm_num) (by norm_num [Phi])
    linarith
  · have hT := T_up 19 t (by norm_num) t0 t1 ht (51/125) (by norm_num) (by norm_num [Phi])
    have hS := S_up 19 s (by norm_num) s0 s1 hs (1993/2000) (by norm_num) (by norm_num [Psi])
    have a := X_low 19 15 x (by norm_num) (by norm_num) (by norm_num) (by convert hx using 2; norm_num) (941/1000) (by norm_num) (by norm_num [Phi])
    have b := X_low 19 1 y (by norm_num) (by norm_num) (by norm_num) hy (1009/2000) (by norm_num) (by norm_num [Phi])
    linarith
theorem scalarC_big (n : ℕ) (hn : 20 ≤ n) (x y t s : ℝ)
    (hx : x < 1 → Phi n (n-4) x ≤ 0) (hy : y < 1 → Phi n 1 y ≤ 0) (t0 : 0 < t) (t1 : t < 1) (s1 : s < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) : t + s < x + y := by
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hT := T_big n t hn' t0 t1 ht
  have a := X_low n (n-4) x (by linarith) (by linarith) (by linarith) hx (944/1000) (by norm_num)
    (Phi_pos _ _ _ (9446/10000) (by linarith) (by linarith) (by linarith))
  have b := X_low n 1 y (by linarith) (by norm_num) (by linarith) hy (465/1000) (by norm_num)
    (Phi_pos _ _ _ 0 (by linarith) (by linarith) (by linarith))
  linarith
theorem Phi_mono_r (n r r' x : ℝ) (hN : 0 < n-1-x) (h : r ≤ r') : Phi n r x ≤ Phi n r' x := by
  unfold Phi
  have a := mr h (sq_nonneg (1-x))
  have b : (2-x+r)/(n-1-x) ≤ (2-x+r')/(n-1-x) := div_le_div_of_nonneg_right (by linarith) hN.le
  linarith
theorem dl_red1 {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) {l w h : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) G) (x1 : x < 1) (v : Fin n) (hv : Qc G l w h = {v})
    (r k : ℝ) (hr : r = (Rc G l w h).card) (hk : k = ∑ j ∈ Rc G l w h, adjacency G v j) :
    ((n-1-x)*((2-x)*(x^2-3*x+1)+r*(1-x)^2)+(2-x+r))*((3-x)*(1-x)+k*(2-x)) + k*(((1-x)*(n-1-x)-1)*(1-x)+(2-x)) ≤ 0 := by
  classical
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have t0 := (spec (by omega : 2 ≤ n) G hG).1
  rw [← hx] at t0
  obtain ⟨g, gw, gs, gr⟩ := red_rows hn G hG h1 h2 h3 H x hx x1 r hr
  have hU := RQ_union G l w h
  have hd := RQ_disj G l w h
  rw [hv] at hU hd
  have vQ : v ∈ Qc G l w h := by rw [hv]; simp
  have hN : 0 < (n:ℝ) - 1 - x := by linarith
  have hW : 0 < (1-x)*((n:ℝ)-1-x) := mul_pos (by linarith) hN
  set W := (1-x)*((n:ℝ)-1-x) with hWd
  have rv := gr v (mem_Qc.1 vQ).1
  rw [← hU, Finset.sum_union hd, Finset.sum_singleton, sub_self, mul_zero, adj_zero (mem_Qc.1 vQ).2] at rv
  have rR : ∀ p ∈ Rc G l w h, ∑ j ∈ cell l w h, adjacency G p j * (g p - g j) = W - 1 - (2-x) * g p := by
    intro p hp
    have := gr p (mem_Rc.1 hp).1
    rw [adj_one (mem_Rc.1 hp).2, gw] at this
    linarith
  have tot := cell_row_sum G (cell l w h) g
  nth_rw 1 [← hU] at tot
  rw [Finset.sum_union hd, Finset.sum_singleton, Finset.sum_congr rfl rR, Finset.sum_sub_distrib, ← Finset.mul_sum, gs,
    Finset.sum_const, nsmul_eq_mul, ← hr, ← hU, Finset.sum_union hd, Finset.sum_singleton, sub_self, mul_zero] at tot
  have rR' : ∀ p ∈ Rc G l w h, ∑ j ∈ Rc G l w h, adjacency G p j * (g p - g j) + adjacency G p v * (g p - g v) + (2-x) * g p = W - 1 := by
    intro p hp
    have := rR p hp
    rw [← hU, Finset.sum_union hd, Finset.sum_singleton] at this
    linarith
  have hgv : (2-x) * g v ≤ W - 1 := by
    by_contra hc
    push Not at hc
    have lt : ∀ p ∈ Rc G l w h, g p < g v := by
      intro p hp
      obtain ⟨a, ha, hmax⟩ := (Rc G l w h).exists_max_image g ⟨p, hp⟩
      refine (hmax p hp).trans_lt ?_
      have ra := rR' a ha
      have : 0 ≤ ∑ j ∈ Rc G l w h, adjacency G a j * (g a - g j) := Finset.sum_nonneg fun j hj =>
        mn (adj_nonneg _ a j) (sn (hmax j hj))
      by_contra hc2
      push Not at hc2
      have a1 := mn (adj_nonneg G a v) (sn hc2)
      have a2 := ml hc2 (by linarith : 0 ≤ 2 - x)
      linarith
    have : 0 ≤ ∑ j ∈ Rc G l w h, adjacency G v j * (g v - g j) := Finset.sum_nonneg fun j hj =>
        mn (adj_nonneg _ v j) (sn (lt j hj).le)
    have a3 : (1-x) * g v ≤ -1 := by linarith
    have a4 : g v < 0 := by
      by_contra hc2
      push Not at hc2
      have := mn (sub_pos.2 x1).le hc2
      linarith
    linarith
  have bd : ∀ p ∈ Rc G l w h, W - 1 + g v ≤ (3-x) * g p := by
    intro p hp
    obtain ⟨a, ha, hmin⟩ := (Rc G l w h).exists_min_image g ⟨p, hp⟩
    refine le_trans ?_ (ml (hmin p hp) (by linarith : 0 ≤ 3 - x))
    have ra := rR' a ha
    have : ∑ j ∈ Rc G l w h, adjacency G a j * (g a - g j) ≤ 0 := Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (adj_nonneg _ a j) (sub_nonpos.2 (hmin j hj))
    by_cases c : G.Adj a v
    · rw [adj_one c] at ra; linarith
    · rw [adj_zero c] at ra
      have : (2-x) * g v ≤ (2-x) * g a := by linarith
      have := le_of_mul_le_mul_left this (by linarith)
      linarith
  have hF : (3-x) * ∑ j ∈ Rc G l w h, adjacency G v j * (g v - g j) ≤ k * ((2-x) * g v - (W - 1)) := by
    rw [hk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := ml (bd j hj) (adj_nonneg G v j)
    linarith
  set E := ∑ j ∈ Rc G l w h, adjacency G v j * (g v - g j)
  have h4 := ml hF (sub_pos.2 x1).le
  have egv : (1-x) * g v = -1 - E := by linarith
  have eE : E = (2-x)*((2 + r - x) * W - (n - 1 - x) + 1) - r * (W - 1) := by linarith
  have h5 : (1-x) * (k * ((2-x) * g v - (W - 1))) = k * ((2-x) * (-1 - E) - (W-1)*(1-x)) := by
    rw [← egv]; ring
  rw [h5] at h4
  have h6 : (n-1-x)*((2-x)*(x^2-3*x+1)+r*(1-x)^2)+(2-x+r) = E := by
    rw [eE, hWd]; ring
  rw [h6]
  linarith
theorem dl_red6 (G : SimpleGraph (Fin 6)) (hG : G.Connected) {l w h : Fin 6}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) G) (x1 : x < 1) (p u : Fin 6) (hp : Rc G l w h = {p})
    (hu : u ∈ Qc G l w h) (hpu : G.Adj p u) (hfp : 0 < (3-x)*((1-x)*(5-x)) - (5-x) + 1) :
    0 ≤ ((1-x)*(5-x)-1)*(2-x) - (2-x)^2*((3-x)*((1-x)*(5-x)) - (5-x) + 1) - (1-x)*((3-x)*((1-x)*(5-x)) - (5-x) + 1) - 1 := by
  classical
  obtain ⟨g, gw, gs, gr⟩ := red_rows (by omega) G hG h1 h2 h3 H x hx x1 1 (by rw [hp]; simp)
  rw [hp, Finset.sum_singleton] at gs
  push_cast at gs gw
  have gs' : g p = (3-x)*((1-x)*(5-x)) - (5-x) + 1 := by rw [gs]; ring
  rw [← gs'] at hfp ⊢
  have hU := RQ_union G l w h
  have hd := RQ_disj G l w h
  rw [hp] at hU hd
  have pR : p ∈ Rc G l w h := by rw [hp]; simp
  have rp := gr p (mem_Rc.1 pR).1
  rw [← hU, Finset.sum_union hd, Finset.sum_singleton, sub_self, mul_zero, adj_one (mem_Rc.1 pR).2, gw] at rp
  have h2x : 0 < 2 - x := by linarith
  have bd : ∀ q ∈ Qc G l w h, (2-x) * g q ≤ g p - 1 := by
    intro q hq
    obtain ⟨a, ha, hmax⟩ := (Qc G l w h).exists_max_image g ⟨q, hq⟩
    refine (ml (hmax q hq) h2x.le).trans ?_
    have ra := gr a (mem_Qc.1 ha).1
    rw [← hU, Finset.sum_union hd, Finset.sum_singleton, adj_zero (mem_Qc.1 ha).2] at ra
    have : 0 ≤ ∑ j ∈ Qc G l w h, adjacency G a j * (g a - g j) := Finset.sum_nonneg fun j hj =>
        mn (adj_nonneg _ a j) (sn (hmax j hj))
    by_cases c : G.Adj a p
    · rw [adj_one c] at ra; linarith
    · rw [adj_zero c] at ra
      have : g a < 0 := by
        by_contra hc2
        push Not at hc2
        have := mn (sub_pos.2 x1).le hc2
        linarith
      linarith
  have t : ∀ q ∈ Qc G l w h, 0 ≤ adjacency G p q * (g p - g q) := by
    intro q hq
    apply mn (adj_nonneg _ _ _)
    by_contra hc
    push Not at hc
    have a := mul_lt_mul_of_pos_left (sub_neg.1 hc) h2x
    have b := mul_pos (sub_pos.2 x1) hfp
    linarith [bd q hq]
  have s := Finset.single_le_sum t hu
  rw [adj_one hpu, one_mul] at s
  have b := bd u hu
  have s2 : g p - g u ≤ (1-x)*(5-x) - 1 - (2-x) * g p := by linarith
  have := ml s2 h2x.le
  linarith
theorem dl_blue6 (G : SimpleGraph (Fin 6)) (hG : Gᶜ.Connected) {l w h : Fin 6}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (x : ℝ) (hx : x = algebraicConnectivity (by omega) Gᶜ) (x1 : x < 1) (p : Fin 6) (hp : Rc G l w h = {p})
    (hq : (Qc G l w h).card = 2) (hpu : ∀ u ∈ Qc G l w h, ¬ G.Adj p u) :
    (3-x)*((2-x)^2*(5-x) - 2*((5-x)-1)) + (1-x)*(2-x)*(5-x) + 2 = 0 := by
  classical
  obtain ⟨g, gw, gs, gr⟩ := blue_rows (by omega) G hG h1 h2 h3 H x hx x1 2 (by rw [hq]; norm_num)
  push_cast at gs gw
  have hU := RQ_union G l w h
  have hd := RQ_disj G l w h
  rw [hp] at hU hd
  have pR : p ∈ Rc G l w h := by rw [hp]; simp
  have hpn : ∀ u ∈ Qc G l w h, p ≠ u := fun u hu e => (Finset.disjoint_left.1 (RQ_disj G l w h) pR) (e ▸ hu)
  have ap : ∀ u ∈ Qc G l w h, adjacency Gᶜ p u * (g p - g u) = g p - g u := fun u hu => by
    rw [adj_one (cA.2 ⟨hpn u hu, hpu u hu⟩), one_mul]
  have rp := gr p (mem_Rc.1 pR).1
  rw [adj_zero (fun k => (cA.1 k).2 (mem_Rc.1 pR).2)] at rp
  have rR : ∀ q ∈ Qc G l w h, ∑ j ∈ cell l w h, adjacency Gᶜ q j * (g q - g j) = (5 - x) - 1 - (2-x) * g q := by
    intro q hq'
    have := gr q (mem_Qc.1 hq').1
    rw [adj_one (cA.2 ⟨(mem_cell.1 (mem_Qc.1 hq').1).2.1.symm, (mem_Qc.1 hq').2⟩), gw] at this
    linarith
  have tot := cell_row_sum Gᶜ (cell l w h) g
  nth_rw 1 [← hU] at tot
  have e1 : ∑ j ∈ cell l w h, adjacency Gᶜ p j * (g p - g j) = 2 * g p - (2-x)*(5-x) := by
    rw [← hU, Finset.sum_union hd, Finset.sum_singleton, sub_self, mul_zero, Finset.sum_congr rfl ap, Finset.sum_sub_distrib, gs,
      Finset.sum_const, hq]
    norm_num
  rw [Finset.sum_union hd, Finset.sum_singleton, e1, Finset.sum_congr rfl rR, Finset.sum_sub_distrib, ← Finset.mul_sum, gs,
    Finset.sum_const, hq] at tot
  rw [e1] at rp
  norm_num at tot
  linear_combination (-(3-x)) * tot + 2 * rp
theorem dl_six (G : SimpleGraph (Fin 6)) (hG : G.Connected) (hC : Gᶜ.Connected) {l w h : Fin 6}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (hr : (Rc G l w h).card = 1) (hq : (Qc G l w h).card = 2) (x y t s : ℝ)
    (hx : x = algebraicConnectivity (by omega) G) (hy : y = algebraicConnectivity (by omega) Gᶜ)
    (t0 : 0 < t) (t1 : t < 1) (s0 : 0 < s) (s1 : s < 1)
    (ht : t^3-(((6:ℕ):ℝ)+2)*t^2+(3*((6:ℕ):ℝ)-2)*t-((6:ℕ):ℝ) = 0)
    (hs : (((6:ℕ):ℝ)-s)^3-(((6:ℕ):ℝ)+2)*(((6:ℕ):ℝ)-s)^2+(3*((6:ℕ):ℝ)-2)*(((6:ℕ):ℝ)-s)-((6:ℕ):ℝ) = 0) : t + s < x + y := by
  have hT := T_up ((6:ℕ):ℝ) t (by norm_num) t0 t1 ht (243/500) (by norm_num) (by norm_num [Phi])
  have hS := S_up ((6:ℕ):ℝ) s (by norm_num) s0 s1 hs (457/500) (by norm_num) (by norm_num [Psi])
  have hX := X_low ((6:ℕ):ℝ) 1 x (by norm_num) (by norm_num) (by norm_num)
    (fun x1 => by have := dl_red (by omega) G hG h1 h2 h3 H x hx x1 1 (by rw [hr]; norm_num); exact this) (631/1000) (by norm_num) (by norm_num [Phi])
  have hY := Y_low ((6:ℕ):ℝ) 2 y (by norm_num) (by norm_num)
    (fun x1 => by have := dl_blue (by omega) G hC h1 h2 h3 H y hy x1 2 (by rw [hq]; norm_num); exact this) (763/1000) (by norm_num) (by norm_num [Psi])
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hr
  by_contra hcon
  push Not at hcon
  by_cases c : ∃ u ∈ Qc G l w h, G.Adj p u
  · obtain ⟨u, u1, u2⟩ := c
    obtain ⟨d, hd⟩ : ∃ d, d = 637/1000 - x := ⟨_, rfl⟩
    have d0 : 0 ≤ d := by linarith
    have ex : x = 637/1000 - d := by linarith
    have hfp : 0 < (3-x)*((1-x)*(5-x)) - (5-x) + 1 := by
      have : (3-x)*((1-x)*(5-x)) - (5-x) + 1 = (379446147/1000000000)*d^0 + (11751307/1000000)*d^1 + (7089/1000)*d^2 + (1/1)*d^3 := by rw [ex]; ring
      rw [this]; positivity
    have a := dl_red6 G hG h1 h2 h3 H x hx (by linarith) p u hp u1 u2 hfp
    have b : 0 < (1046985093427043/1000000000000000)*d^0 + (4097089527761/200000000000)*d^1 + (5381884747/100000000)*d^2 + (3938569/100000)*d^3 + (2163/200)*d^4 + (1/1)*d^5 := by positivity
    rw [ex] at a
    linarith
  · push Not at c
    obtain ⟨d, hd⟩ : ∃ d, d = 769/1000 - y := ⟨_, rfl⟩
    have d0 : 0 ≤ d := by linarith
    have ex : y = 769/1000 - d := by linarith
    have a := dl_blue6 G hC h1 h2 h3 H y hy (by linarith) p hp hq c
    have b : 0 < (3090448915321/1000000000000)*d^0 + (7144513141/250000000)*d^1 + (15278583/500000)*d^2 + (2481/250)*d^3 + (1/1)*d^4 := by positivity
    rw [ex] at a
    linarith
theorem dl_q1_small {n : ℕ} (hn : 6 ≤ n) (hn2 : n ≤ 9) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected) {l w h v : Fin n}
    (h1 : l ≠ w) (h2 : l ≠ h) (h3 : w ≠ h) (H : ∀ x, (G.Adj l x ↔ x = w) ∧ (G.Adj h x ↔ x ≠ h ∧ x ≠ l))
    (hv : Qc G l w h = {v}) (hm : 1 ≤ ∑ j ∈ Rc G l w h, adjacency Gᶜ v j) (x y t s : ℝ)
    (hx : x = algebraicConnectivity (by omega) G) (hy : y = algebraicConnectivity (by omega) Gᶜ)
    (t0 : 0 < t) (t1 : t < 1) (s0 : 0 < s) (s1 : s < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hs : (n-s)^3-((n:ℝ)+2)*(n-s)^2+(3*n-2)*(n-s)-n = 0) : t + s < x + y := by
  classical
  have hrc := RQ_card G h1 h2 h3
  rw [hv, Finset.card_singleton] at hrc
  have hr4 : ((Rc G l w h).card : ℝ) = n - 4 := by push_cast at hrc; linarith
  have vQ : v ∈ Qc G l w h := by rw [hv]; simp
  have hm2 : ∑ j ∈ Rc G l w h, adjacency Gᶜ v j = 1 ∨ 2 ≤ ∑ j ∈ Rc G l w h, adjacency Gᶜ v j := by
    have e : ∑ j ∈ Rc G l w h, adjacency Gᶜ v j = (((Rc G l w h).filter fun j => Gᶜ.Adj v j).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases c : Gᶜ.Adj v j
      · rw [adj_one c, if_pos c]
      · rw [adj_zero c, if_neg c]
    rw [e] at hm ⊢
    have : 1 ≤ ((Rc G l w h).filter fun j => Gᶜ.Adj v j).card := by exact_mod_cast hm
    rcases Nat.eq_or_lt_of_le this with c | c
    · left; rw [← c]; norm_num
    · right; exact_mod_cast c
  have hk : ∑ j ∈ Rc G l w h, adjacency G v j = n - 4 - ∑ j ∈ Rc G l w h, adjacency Gᶜ v j := by
    rw [← hr4, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro j hj
      have hne : v ≠ j := fun e => (Finset.disjoint_left.1 (RQ_disj G l w h) hj) (e ▸ vQ)
      by_cases c : G.Adj v j
      · rw [adj_one c, adj_zero (fun k => (cA.1 k).2 c)]; norm_num
      · rw [adj_zero c, adj_one (cA.2 ⟨hne, c⟩)]; norm_num
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have PX : x < 1 → Phi n (n-4) x ≤ 0 := fun x1 => by
    rw [← hr4]; exact dl_red (by omega) G hG h1 h2 h3 H x hx x1 _ rfl
  have PY := fun y1 => dl_blue1 (by omega) G hC h1 h2 h3 H y hy y1 v hv
  have PR := fun x1 => dl_red1 (by omega) G hG h1 h2 h3 H x hx x1 v hv _ _ hr4.symm rfl
  rw [hk] at PR
  clear hx hy hk hr4 hrc hm H
  generalize ∑ j ∈ Rc G l w h, adjacency Gᶜ v j = m at *
  rcases hm2 with rfl | hm2
  · clear hv vQ hG hC h1 h2 h3
    have hns : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    by_contra hcon
    push Not at hcon
    rcases hns with e | e | e | e
    · have en : (n:ℝ) = 6 := by rw [e]; norm_num
      rw [en] at ht hs PX PY PR hn'
      clear e en
      have hT := T_up 6 t (by norm_num) t0 t1 ht (243/500) (by norm_num) (by norm_num [Phi])
      have hS := S_up 6 s (by norm_num) s0 s1 hs (457/500) (by norm_num) (by norm_num [Psi])
      have hY := X_low 6 1 y (by norm_num) (by norm_num) (by norm_num) PY (631/1000) (by norm_num) (by norm_num [Phi])
      obtain ⟨d, hd⟩ : ∃ d, d = (769/1000) - x := ⟨_, rfl⟩
      have d0 : 0 ≤ d := by linarith
      have ex : x = (769/1000) - d := by linarith
      have a := PR (by linarith)
      have b : 0 < (1147593710127745881/1000000000000000000)*d^0 + (8542406206477953/500000000000000)*d^1 + (14605283990963/200000000000)*d^2 + (5050011891/50000000)*d^3 + (10901083/200000)*d^4 + (6193/500)*d^5 + (1/1)*d^6 := by positivity
      rw [ex] at a
      linarith
    · have en : (n:ℝ) = 7 := by rw [e]; norm_num
      rw [en] at ht hs PX PY PR hn'
      clear e en
      have hT := T_up 7 t (by norm_num) t0 t1 ht (233/500) (by norm_num) (by norm_num [Phi])
      have hS := S_up 7 s (by norm_num) s0 s1 hs (949/1000) (by norm_num) (by norm_num [Psi])
      have hY := X_low 7 1 y (by norm_num) (by norm_num) (by norm_num) PY (149/250) (by norm_num) (by norm_num [Phi])
      obtain ⟨d, hd⟩ : ∃ d, d = (819/1000) - x := ⟨_, rfl⟩
      have d0 : 0 ≤ d := by linarith
      have ex : x = (819/1000) - d := by linarith
      have a := PR (by linarith)
      have b : 0 < (2006992232363941081/1000000000000000000)*d^0 + (15506995995969703/500000000000000)*d^1 + (27852436997363/200000000000)*d^2 + (8760656741/50000000)*d^3 + (16032283/200000)*d^4 + (7543/500)*d^5 + (1/1)*d^6 := by positivity
      rw [ex] at a
      linarith
    · have en : (n:ℝ) = 8 := by rw [e]; norm_num
      rw [en] at ht hs PX PY PR hn'
      clear e en
      have hT := T_up 8 t (by norm_num) t0 t1 ht (453/1000) (by norm_num) (by norm_num [Phi])
      have hS := S_up 8 s (by norm_num) s0 s1 hs (483/500) (by norm_num) (by norm_num [Psi])
      have hY := X_low 8 1 y (by norm_num) (by norm_num) (by norm_num) PY (573/1000) (by norm_num) (by norm_num [Phi])
      obtain ⟨d, hd⟩ : ∃ d, d = (423/500) - x := ⟨_, rfl⟩
      have d0 : 0 ≤ d := by linarith
      have ex : x = (423/500) - d := by linarith
      have a := PR (by linarith)
      have b : 0 < (47679907227464589/15625000000000000)*d^0 + (790250568473721/15625000000000)*d^1 + (3011182820123/12500000000)*d^2 + (1775554783/6250000)*d^3 + (5622287/50000)*d^4 + (4481/250)*d^5 + (1/1)*d^6 := by positivity
      rw [ex] at a
      linarith
    · have en : (n:ℝ) = 9 := by rw [e]; norm_num
      rw [en] at ht hs PX PY PR hn'
      clear e en
      have hT := T_up 9 t (by norm_num) t0 t1 ht (443/1000) (by norm_num) (by norm_num [Phi])
      have hS := S_up 9 s (by norm_num) s0 s1 hs (122/125) (by norm_num) (by norm_num [Psi])
      have hY := X_low 9 1 y (by norm_num) (by norm_num) (by norm_num) PY (279/500) (by norm_num) (by norm_num [Phi])
      obtain ⟨d, hd⟩ : ∃ d, d = (861/1000) - x := ⟨_, rfl⟩
      have d0 : 0 ≤ d := by linarith
      have ex : x = (861/1000) - d := by linarith
      have a := PR (by linarith)
      have b : 0 < (4477479358060393161/1000000000000000000)*d^0 + (39011131324584097/500000000000000)*d^1 + (77408517063123/200000000000)*d^2 + (21704495619/50000000)*d^3 + (30237963/200000)*d^4 + (10417/500)*d^5 + (1/1)*d^6 := by positivity
      rw [ex] at a
      linarith
  · have PY2 : y < 1 → Phi n 2 y ≤ 0 := fun y1 => (Phi_mono_r _ _ _ _ (by linarith) hm2).trans (PY y1)
    have hns : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hns with e | e | e | e
    · have en : (n:ℝ) = 6 := by rw [e]; norm_num
      rw [en] at ht hs PX PY2 hn'
      have hT := T_up 6 t (by norm_num) t0 t1 ht (243/500) (by norm_num) (by norm_num [Phi])
      have hS := S_up 6 s (by norm_num) s0 s1 hs (457/500) (by norm_num) (by norm_num [Psi])
      have hY := X_low 6 2 y (by norm_num) (by norm_num) (by norm_num) PY2 (763/1000) (by norm_num) (by norm_num [Phi])
      have hX := X_low 6 (6-4) x (by norm_num) (by norm_num) (by norm_num) PX (763/1000) (by norm_num) (by norm_num [Phi])
      linarith
    · have en : (n:ℝ) = 7 := by rw [e]; norm_num
      rw [en] at ht hs PX PY2 hn'
      have hT := T_up 7 t (by norm_num) t0 t1 ht (233/500) (by norm_num) (by norm_num [Phi])
      have hS := S_up 7 s (by norm_num) s0 s1 hs (949/1000) (by norm_num) (by norm_num [Psi])
      have hY := X_low 7 2 y (by norm_num) (by norm_num) (by norm_num) PY2 (703/1000) (by norm_num) (by norm_num [Phi])
      have hX := X_low 7 (7-4) x (by norm_num) (by norm_num) (by norm_num) PX (807/1000) (by norm_num) (by norm_num [Phi])
      linarith
    · have en : (n:ℝ) = 8 := by rw [e]; norm_num
      rw [en] at ht hs PX PY2 hn'
      have hT := T_up 8 t (by norm_num) t0 t1 ht (453/1000) (by norm_num) (by norm_num [Phi])
      have hS := S_up 8 s (by norm_num) s0 s1 hs (483/500) (by norm_num) (by norm_num [Psi])
      have hY := X_low 8 2 y (by norm_num) (by norm_num) (by norm_num) PY2 (669/1000) (by norm_num) (by norm_num [Phi])
      have hX := X_low 8 (8-4) x (by norm_num) (by norm_num) (by norm_num) PX (837/1000) (by norm_num) (by norm_num [Phi])
      linarith
    · have en : (n:ℝ) = 9 := by rw [e]; norm_num
      rw [en] at ht hs PX PY2 hn'
      have hT := T_up 9 t (by norm_num) t0 t1 ht (443/1000) (by norm_num) (by norm_num [Phi])
      have hS := S_up 9 s (by norm_num) s0 s1 hs (122/125) (by norm_num) (by norm_num [Psi])
      have hY := X_low 9 2 y (by norm_num) (by norm_num) (by norm_num) PY2 (323/500) (by norm_num) (by norm_num [Phi])
      have hX := X_low 9 (9-4) x (by norm_num) (by norm_num) (by norm_num) PX (859/1000) (by norm_num) (by norm_num [Phi])
      linarith
theorem strict_dl {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ GeneralizedDandelion G) (h2 : ¬ GeneralizedDandelion Gᶜ) (hd : DoubleLeaf G) :
    connectivitySum (by omega) (dandelion n) < connectivitySum (by omega) G := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t, e2, t0, t1, ht⟩ := gd_red hn _ (gd_dandelion n hn)
  obtain ⟨s, e4, s0, s1, hs⟩ := gd_blue hn _ (gd_dandelion n hn)
  obtain ⟨l, w, h, a1, a2, a3, H⟩ := hd
  unfold connectivitySum
  rw [← e2, ← e4]
  obtain ⟨x, hx⟩ : ∃ x, x = algebraicConnectivity (by omega) G := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = algebraicConnectivity (by omega) Gᶜ := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have hc := RQ_card G a1 a2 a3
  have hc' : (Rc G l w h).card + (Qc G l w h).card + 3 = n := by
    have : (((Rc G l w h).card + (Qc G l w h).card + 3 : ℕ) : ℝ) = n := by push_cast; linarith
    exact_mod_cast this
  have awl : G.Adj w l := ((H w).1.2 rfl).symm
  have awh : G.Adj w h := ((H w).2.2 ⟨a3, a1.symm⟩).symm
  have hr : 1 ≤ (Rc G l w h).card := by
    by_contra hcon
    have e : Rc G l w h = ∅ := Finset.card_eq_zero.1 (by omega)
    apply h1
    refine ⟨l, w, h, a1, a2, a3, fun z => ⟨(H z).1, ⟨fun k => ?_, ?_⟩, (H z).2⟩⟩
    · by_contra hz
      push Not at hz
      have : z ∈ Rc G l w h := mem_Rc.2 ⟨mem_cell.2 ⟨hz.1, k.ne.symm, hz.2⟩, k⟩
      rw [e] at this
      simp at this
    · rintro (k | k)
      · rw [k]; exact awl
      · rw [k]; exact awh
  have hq : 1 ≤ (Qc G l w h).card := by
    by_contra hcon
    have e : Qc G l w h = ∅ := Finset.card_eq_zero.1 (by omega)
    have iso : ∀ z, ¬ Gᶜ.Adj w z := by
      intro z k
      rw [SimpleGraph.compl_adj] at k
      by_cases c1 : z = l
      · exact k.2 (c1 ▸ awl)
      by_cases c2 : z = h
      · exact k.2 (c2 ▸ awh)
      have : z ∈ Qc G l w h := mem_Qc.2 ⟨mem_cell.2 ⟨c1, k.1.symm, c2⟩, k.2⟩
      rw [e] at this
      simp at this
    obtain ⟨p⟩ := hC.preconnected w l
    cases p with
    | nil => exact a1 rfl
    | cons k _ => exact iso _ k
  have hX : x < 1 → Phi n (Rc G l w h).card x ≤ 0 := fun x1 => dl_red hn G hG a1 a2 a3 H x hx x1 _ rfl
  have hY : y < 1 → Psi n (Qc G l w h).card y ≤ 0 := fun x1 => dl_blue hn G hC a1 a2 a3 H y hy x1 _ rfl
  by_cases q2 : 2 ≤ (Qc G l w h).card
  · by_cases n7 : 7 ≤ n
    · by_cases n20 : n < 20
      · exact scalarA_small n _ _ hc' hr q2 n7 n20 x y t s hX hY t0 t1 s0 s1 ht hs
      · exact scalarA_big n _ _ hc' hr q2 (by omega) x y t s hX hY t0 t1 s1 ht
    · obtain rfl : n = 6 := by omega
      exact dl_six G hG hC a1 a2 a3 H (by omega) (by omega) x y t s hx hy t0 t1 s0 s1 ht hs
  have q1 : (Qc G l w h).card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 q1
  have vQ : v ∈ Qc G l w h := by rw [hv]; simp
  obtain ⟨v1, v2, v3⟩ := mem_cell.1 (mem_Qc.1 vQ).1
  have hm : 1 ≤ ∑ j ∈ Rc G l w h, adjacency Gᶜ v j := by
    by_cases c : ∃ u ∈ Rc G l w h, Gᶜ.Adj v u
    · obtain ⟨u, u1, u2⟩ := c
      rw [← adj_one u2]
      exact Finset.single_le_sum (f := fun j => adjacency Gᶜ v j) (fun j _ => adj_nonneg _ _ _) u1
    · exfalso
      push Not at c
      apply h2
      have allc : ∀ z, z ≠ l → z ≠ w → z ≠ h → z ≠ v → G.Adj w z := by
        intro z c1 c2 c3 c4
        by_contra hz
        have : z ∈ Qc G l w h := mem_Qc.2 ⟨mem_cell.2 ⟨c1, c2, c3⟩, hz⟩
        rw [hv] at this
        exact c4 (Finset.mem_singleton.1 this)
      have wv : Gᶜ.Adj w v := cA.2 ⟨v2.symm, (mem_Qc.1 vQ).2⟩
      have lv : Gᶜ.Adj l v := cA.2 ⟨v1.symm, fun k => v2 ((H v).1.1 k)⟩
      refine ⟨w, v, l, v2.symm, a1.symm, v1, fun z => ⟨⟨fun k => ?_, ?_⟩, ⟨fun k => ?_, ?_⟩, ⟨fun k => ⟨k.ne.symm, ?_⟩, fun k => ?_⟩⟩⟩
      · rw [SimpleGraph.compl_adj] at k
        by_contra hz
        exact k.2 (allc z (fun e => k.2 (e ▸ awl)) k.1.symm (fun e => k.2 (e ▸ awh)) hz)
      · intro k; rw [k]; exact wv
      · by_contra hz
        push Not at hz
        have zh : z ≠ h := by
          intro e
          rw [SimpleGraph.compl_adj, e] at k
          exact k.2 ((H v).2.2 ⟨v3, v1⟩).symm
        exact c z (mem_Rc.2 ⟨mem_cell.2 ⟨hz.2, hz.1, zh⟩, allc z hz.2 hz.1 zh k.ne.symm⟩) k
      · rintro (k | k)
        · rw [k]; exact wv.symm
        · rw [k]; exact lv.symm
      · intro e
        rw [SimpleGraph.compl_adj, e] at k
        exact k.2 awl.symm
      · exact cA.2 ⟨k.1.symm, fun e => k.2 ((H z).1.1 e)⟩
  by_cases small : 6 ≤ n ∧ n ≤ 9
  · exact dl_q1_small small.1 small.2 G hG hC a1 a2 a3 H hv hm x y t s hx hy t0 t1 s0 s1 ht hs
  have hY' : y < 1 → Phi n 1 y ≤ 0 := fun y1 =>
    (Phi_mono_r _ _ _ _ (by linarith) hm).trans (dl_blue1 hn G hC a1 a2 a3 H y hy y1 v hv)
  have hr4 : ((Rc G l w h).card : ℝ) = n - 4 := by rw [q1] at hc; push_cast at hc; linarith
  rw [hr4] at hX
  by_cases n20 : n < 20
  · exact scalarC_small n (by omega) n20 x y t s hX hY' t0 t1 s0 s1 ht hs
  · exact scalarC_big n (by omega) x y t s hX hY' t0 t1 s1 ht
theorem D_lt (n : ℕ) (hn : 4 ≤ n) (t s : ℝ) (t0 : 0 < t) (t1 : t < 1) (s0 : 0 < s) (s1 : s < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hs : (n-s)^3-((n:ℝ)+2)*(n-s)^2+(3*n-2)*(n-s)-n = 0) : t + s < 142/100 := by
  by_cases h20 : 20 ≤ n
  · have := T_big n t (by exact_mod_cast h20) t0 t1 ht
    linarith
  have h19 : n < 20 := by omega
  interval_cases n <;> push_cast at ht hs
  · have hT := T_up 4 t (by norm_num) t0 t1 ht (293/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 4 s (by norm_num) s0 s1 hs (293/500) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 5 t (by norm_num) t0 t1 ht (519/1000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 5 s (by norm_num) s0 s1 hs (83/100) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 6 t (by norm_num) t0 t1 ht (243/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 6 s (by norm_num) s0 s1 hs (457/500) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 7 t (by norm_num) t0 t1 ht (233/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 7 s (by norm_num) s0 s1 hs (949/1000) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 8 t (by norm_num) t0 t1 ht (453/1000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 8 s (by norm_num) s0 s1 hs (483/500) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 9 t (by norm_num) t0 t1 ht (443/1000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 9 s (by norm_num) s0 s1 hs (122/125) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 10 t (by norm_num) t0 t1 ht (109/250) (by norm_num) (by norm_num [Phi])
    have hS := S_up 10 s (by norm_num) s0 s1 hs (491/500) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 11 t (by norm_num) t0 t1 ht (43/100) (by norm_num) (by norm_num [Phi])
    have hS := S_up 11 s (by norm_num) s0 s1 hs (493/500) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 12 t (by norm_num) t0 t1 ht (213/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 12 s (by norm_num) s0 s1 hs (989/1000) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 13 t (by norm_num) t0 t1 ht (211/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 13 s (by norm_num) s0 s1 hs (991/1000) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 14 t (by norm_num) t0 t1 ht (419/1000) (by norm_num) (by norm_num [Phi])
    have hS := S_up 14 s (by norm_num) s0 s1 hs (993/1000) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 15 t (by norm_num) t0 t1 ht (52/125) (by norm_num) (by norm_num [Phi])
    have hS := S_up 15 s (by norm_num) s0 s1 hs (497/500) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 16 t (by norm_num) t0 t1 ht (207/500) (by norm_num) (by norm_num [Phi])
    have hS := S_up 16 s (by norm_num) s0 s1 hs (199/200) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 17 t (by norm_num) t0 t1 ht (103/250) (by norm_num) (by norm_num [Phi])
    have hS := S_up 17 s (by norm_num) s0 s1 hs (249/250) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 18 t (by norm_num) t0 t1 ht (41/100) (by norm_num) (by norm_num [Phi])
    have hS := S_up 18 s (by norm_num) s0 s1 hs (249/250) (by norm_num) (by norm_num [Psi])
    linarith
  · have hT := T_up 19 t (by norm_num) t0 t1 ht (51/125) (by norm_num) (by norm_num [Phi])
    have hS := S_up 19 s (by norm_num) s0 s1 hs (997/1000) (by norm_num) (by norm_num [Psi])
    linarith
theorem extrema {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    ∃ (g : Fin n → ℝ) (m : ℝ) (a b : Fin n), g a = 1 ∧ g b = 0 ∧ (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
      (∀ i, lap G g i = algebraicConnectivity hn G * (g i - m)) ∧ ∑ i, g i = n * m ∧
      ∑ j, (adjacency G a j * (1 - g j) + adjacency G b j * g j) = algebraicConnectivity hn G := by
  classical
  obtain ⟨-, ⟨f, f0, fs, hf⟩, -⟩ := spec hn G hG
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ f ne
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ f ne
  have hab : f b < f a := by
    by_contra hc
    push Not at hc
    have e : ∀ i, f i = f a := fun i => le_antisymm (ha i (Finset.mem_univ _)) (hc.trans (hb i (Finset.mem_univ _)))
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, nsmul_eq_mul] at fs
    have hn0 : ((Finset.univ : Finset (Fin n)).card : ℝ) ≠ 0 := by simp; omega
    have fa := (mul_eq_zero.1 fs).resolve_left hn0
    apply f0; funext i; rw [e i, fa]; rfl
  have hR : 0 < f a - f b := sub_pos.2 hab
  have hl : ∀ i, lap G (fun i => (f i - f b) / (f a - f b)) i = algebraicConnectivity hn G * ((f i - f b) / (f a - f b) - (-f b / (f a - f b))) := by
    intro i
    have : lap G (fun i => (f i - f b) / (f a - f b)) i = lap G f i / (f a - f b) := by
      unfold lap
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hf]; ring
  refine ⟨fun i => (f i - f b) / (f a - f b), -f b / (f a - f b), a, b, div_self hR.ne', by simp, ?_, hl, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (sn (hb i (Finset.mem_univ _))) hR.le,
      (div_le_one hR).2 (by linarith [ha i (Finset.mem_univ _)])⟩
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, fs]
    simp; ring
  · have e1 := hl a
    have e2 := hl b
    unfold lap at e1 e2
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j, adjacency G a j * (1 - (f j - f b) / (f a - f b)) = ∑ j, adjacency G a j * ((f a - f b) / (f a - f b) - (f j - f b) / (f a - f b)) := by
      rw [div_self hR.ne']
    have h2 : ∑ j, adjacency G b j * ((f j - f b) / (f a - f b)) = - ∑ j, adjacency G b j * ((f b - f b) / (f a - f b) - (f j - f b) / (f a - f b)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j, adjacency G a j * (1 - (f j - f b) / (f a - f b)) + ∑ j, adjacency G b j * ((f j - f b) / (f a - f b)) = _
    rw [h1, h2, e1, e2, div_self hR.ne']; ring
theorem extrema_cost {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n → ℝ) (a b : Fin n) (ha : g a = 1) (hb : g b = 0)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (lam : ℝ)
    (hl : ∑ j, (adjacency G a j * (1 - g j) + adjacency G b j * g j) = lam) :
    2 * adjacency G a b + ∑ j, adjacency G a j * adjacency G b j ≤ lam := by
  classical
  have hab : a ≠ b := by intro e; rw [e, hb] at ha; norm_num at ha
  have e : 2 * adjacency G a b = ∑ j, ((if j = b then adjacency G a b else 0) + (if j = a then adjacency G a b else 0)) := by
    rw [Finset.sum_add_distrib]; simp; ring
  rw [e, ← Finset.sum_add_distrib, ← hl]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases c : j = b
  · subst c
    rw [if_pos rfl, if_neg hab.symm, hb, adj_zero (G.irrefl (v := j))]; linarith
  by_cases d : j = a
  · subst d
    rw [if_neg c, if_pos rfl, ha, adj_zero (G.irrefl (v := j)), adj_symm G b j]; linarith
  rw [if_neg c, if_neg d]
  obtain ⟨g0, g1⟩ := hg j
  by_cases p : G.Adj a j <;> by_cases q : G.Adj b j <;> simp only [adj_one, adj_zero, p, q, not_false_eq_true] <;> linarith
theorem extrema_far {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (lam : ℝ) (h1 : lam < 1)
    (h : 2 * adjacency G a b + ∑ j, adjacency G a j * adjacency G b j ≤ lam) :
    ¬ G.Adj a b ∧ ∀ j, ¬ (G.Adj a j ∧ G.Adj b j) := by
  have nn : ∀ j ∈ Finset.univ, 0 ≤ adjacency G a j * adjacency G b j := fun j _ => mn (adj_nonneg _ _ _) (adj_nonneg _ _ _)
  constructor
  · intro k
    rw [adj_one k] at h
    linarith [Finset.sum_nonneg nn]
  · rintro j ⟨k1, k2⟩
    have := Finset.single_le_sum nn (Finset.mem_univ j)
    rw [adj_one k1, adj_one k2] at this
    linarith [adj_nonneg G a b]
theorem split5 {n : ℕ} {a b c d : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : a ≠ d) (h5 : b ≠ d) (h6 : c ≠ d)
    (F : Fin n → ℝ) : ∑ i, F i = F a + F b + F c + F d + ∑ i ∈ (cell a b c).erase d, F i := by
  rw [split4 h1 h2 h3, ← Finset.add_sum_erase (cell a b c) F (mem_cell.2 ⟨h4.symm, h5.symm, h6.symm⟩)]
  ring
theorem leaves_red {n : ℕ} (G : SimpleGraph (Fin n)) (x m : ℝ) (f : Fin n → ℝ) (a b c d : Fin n)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : a ≠ d) (h5 : b ≠ d) (h6 : c ≠ d)
    (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hf : ∀ i, lap G f i = x * (f i - m))
    (hcd : G.Adj c d) (la : ∀ j, G.Adj a j ↔ j = c) (lb : ∀ j, G.Adj b j ↔ j = d) : 2 + x^2 ≤ n * x := by
  classical
  have ra : 1 - f c = x * (1 - m) := by
    have := hf a
    rw [lap, Finset.sum_eq_single c (fun j _ hj => by rw [adj_zero (fun k => hj ((la j).1 k)), zero_mul]) (by simp),
      adj_one ((la c).2 rfl), fa] at this
    linarith
  have rb : f d = x * m := by
    have := hf b
    rw [lap, Finset.sum_eq_single d (fun j _ hj => by rw [adj_zero (fun k => hj ((lb j).1 k)), zero_mul]) (by simp),
      adj_one ((lb d).2 rfl), fb] at this
    linarith
  have hD : f c - f d = 1 - x := by linarith
  have e : ∑ j, (adjacency G c j * (f c - f j) + adjacency G d j * (f j - f d)) = x * (f c - f d) := by
    have e1 := hf c
    have e2 := hf d
    unfold lap at e1 e2
    have : ∑ j, adjacency G d j * (f j - f d) = - ∑ j, adjacency G d j * (f d - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_add_distrib, e1, this, e2]; ring
  rw [split5 h1 h2 h3 h4 h5 h6] at e
  have cE : ∑ i ∈ (cell a b c).erase d, (1:ℝ) = n - 4 := by
    have := split5 h1 h2 h3 h4 h5 h6 (fun _ => (1:ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this ⊢
    linarith
  have low : ∑ i ∈ (cell a b c).erase d, (-x) ≤ ∑ j ∈ (cell a b c).erase d, (adjacency G c j * (f c - f j) + adjacency G d j * (f j - f d)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨g0, g1⟩ := f01 j
    obtain ⟨c0, c1⟩ := f01 c
    obtain ⟨d0, d1⟩ := f01 d
    by_cases p : G.Adj c j <;> by_cases q : G.Adj d j <;> simp only [adj_one, adj_zero, p, q, not_false_eq_true] <;> linarith
  have cE' : ∑ i ∈ (cell a b c).erase d, (-x) = -(n - 4) * x := by
    rw [← cE, Finset.sum_const, Finset.sum_const]; simp
  rw [cE'] at low
  rw [adj_one ((la c).2 rfl).symm, adj_one ((lb d).2 rfl).symm, adj_one hcd, adj_one hcd.symm,
    adj_zero (G.irrefl (v := c)), adj_zero (G.irrefl (v := d)),
    adj_zero (fun k => h6 ((la d).1 k.symm).symm), adj_zero (fun k => h6 ((lb c).1 k.symm)), fa, fb] at e
  rw [hD] at e
  linarith
theorem leaves_blue {n : ℕ} (G : SimpleGraph (Fin n)) (y k : ℝ) (g : Fin n → ℝ) (a b c d u v : Fin n)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : a ≠ d) (h5 : b ≠ d) (h6 : c ≠ d)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hg : ∀ i, lap Gᶜ g i = y * (g i - k)) (y1 : y < 2)
    (gm : ∑ i, g i = n * k)
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (la : ∀ j, G.Adj a j ↔ j = c) (lb : ∀ j, G.Adj b j ↔ j = d)
    (hu : u ∈ (cell a b c).erase d) (hv : v ∈ (cell a b c).erase d) (cu : Gᶜ.Adj c u) (dv : Gᶜ.Adj d v) (huv : u ≠ v) :
    (n - 1 - y) * (g b - g a) = 1 ∧ (1 - (g b - g a)) * (3 - y) + (2 - y) ≤ y * (3 - y) := by
  classical
  have ca : ∀ j, j ≠ a → j ≠ c → adjacency Gᶜ a j = 1 := fun j j1 j2 =>
    adj_one (cA.2 ⟨j1.symm, fun e => j2 ((la j).1 e)⟩)
  have cb : ∀ j, j ≠ b → j ≠ d → adjacency Gᶜ b j = 1 := fun j j1 j2 =>
    adj_one (cA.2 ⟨j1.symm, fun e => j2 ((lb j).1 e)⟩)
  have ra : n * g a - n * k - (g a - 1) = y * (g a - k) := by
    rw [← hg a, lap]
    have e : ∀ j, adjacency Gᶜ a j * (g a - g j) = (g a - g j) - if j = c then g a - g c else 0 := by
      intro j
      by_cases p : j = c
      · rw [p, adj_zero (fun e => (cA.1 e).2 ((la c).2 rfl))]; simp
      by_cases q : j = a
      · rw [q]; simp [h2]
      · rw [ca j q p]; simp [p]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, gm]
    simp [gc]
  have rb : n * g b - n * k - (g b - 0) = y * (g b - k) := by
    rw [← hg b, lap]
    have e : ∀ j, adjacency Gᶜ b j * (g b - g j) = (g b - g j) - if j = d then g b - g d else 0 := by
      intro j
      by_cases p : j = d
      · rw [p, adj_zero (fun e => (cA.1 e).2 ((lb d).2 rfl))]; simp
      by_cases q : j = b
      · rw [q]; simp [h5]
      · rw [cb j q p]; simp [p]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_sub_distrib, gm]
    simp [gd]
  refine ⟨by linear_combination rb - ra, ?_⟩
  set E := (cell a b c).erase d with hE
  have mE : ∀ j ∈ E, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
    intro j hj
    have := Finset.mem_erase.1 hj
    have h := mem_cell.1 this.2
    exact ⟨h.1, h.2.1, h.2.2, this.1⟩
  have row : ∀ e ∈ E, (g e - g a) + (g e - g b) + adjacency Gᶜ c e * (g e - 1) + adjacency Gᶜ d e * g e
      + ∑ j ∈ E, adjacency Gᶜ e j * (g e - g j) = y * (g e - k) := by
    intro e he
    obtain ⟨m1, m2, m3, m4⟩ := mE e he
    rw [← hg e, lap, split5 h1 h2 h3 h4 h5 h6, adj_symm Gᶜ e a, adj_symm Gᶜ e b, adj_symm Gᶜ e c, adj_symm Gᶜ e d,
      ca e m1 m3, cb e m2 m4, gc, gd]
    ring
  have up : (3 - y) * g u ≤ g a + g b + 1 - y * k := by
    obtain ⟨e, he, hmax⟩ := E.exists_max_image g ⟨u, hu⟩
    refine (ml (hmax u hu) (by linarith)).trans ?_
    have r := row e he
    have s : 0 ≤ ∑ j ∈ E, adjacency Gᶜ e j * (g e - g j) := Finset.sum_nonneg fun j hj =>
      mn (adj_nonneg _ _ _) (sn (hmax j hj))
    obtain ⟨g0, g1⟩ := g01 e
    have s2 := mn (adj_nonneg Gᶜ d e) g0
    by_cases p : Gᶜ.Adj c e
    · rw [adj_one p] at r; linarith
    · rw [adj_zero p] at r; linarith
  have lo : g a + g b - y * k ≤ (3 - y) * g v := by
    obtain ⟨e, he, hmin⟩ := E.exists_min_image g ⟨v, hv⟩
    refine le_trans ?_ (ml (hmin v hv) (by linarith))
    have r := row e he
    have s : ∑ j ∈ E, adjacency Gᶜ e j * (g e - g j) ≤ 0 := Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (adj_nonneg _ _ _) (sub_nonpos.2 (hmin j hj))
    obtain ⟨g0, g1⟩ := g01 e
    have s2 := mul_nonpos_of_nonneg_of_nonpos (adj_nonneg Gᶜ c e) (sub_nonpos.2 g1)
    by_cases p : Gᶜ.Adj d e
    · rw [adj_one p] at r; linarith
    · rw [adj_zero p] at r; linarith
  have nn : ∀ j, 0 ≤ adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j := fun j =>
    add_nonneg (mn (adj_nonneg _ _ _) (sn (g01 j).2)) (mn (adj_nonneg _ _ _) (g01 j).1)
  have cost : (1 - g b) + g a + (1 - g u) + g v ≤ y := by
    rw [split5 h1 h2 h3 h4 h5 h6] at hgy
    have s := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) (fun i _ _ => nn i)
    rw [Finset.sum_pair huv, adj_one cu, adj_one dv] at s
    rw [adj_symm Gᶜ d a, ca d h4.symm h6.symm, adj_symm Gᶜ c b, cb c h3.symm h6] at hgy
    have t1 := nn c
    have t2 := nn d
    have t3 := mn (adj_nonneg Gᶜ c a) (sn (g01 a).2)
    have t4 := mn (adj_nonneg Gᶜ d b) (g01 b).1
    have t5 := mn (adj_nonneg Gᶜ d u) (g01 u).1
    have t6 := mn (adj_nonneg Gᶜ c v) (sn (g01 v).2)
    linarith
  have := mr cost (by linarith : 0 ≤ 3 - y)
  linarith
theorem leaves_scalar (n x y t G : ℝ) (hn : 6 ≤ n) (x0 : 0 < x) (y2 : y < 2) (t0 : 0 < t) (t1 : t < 1)
    (ht : t^3-(n+2)*t^2+(3*n-2)*t-n = 0) (hst : x + y < 1 + t) (hx : 2 + x^2 ≤ n * x)
    (hG : (n - 1 - y) * G = 1) (hy : (1 - G) * (3 - y) + (2 - y) ≤ y * (3 - y)) : False := by
  have th : t < 1/2 := by
    refine T_up n t (by linarith) t0 t1 ht _ (by norm_num) ?_
    unfold Phi
    have : (2-1/2+0)/(n-1-1/2) ≤ (2-1/2+0)/(6-1-1/2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  obtain ⟨w, rfl⟩ : ∃ w, y = 1 + w := ⟨y - 1, by ring⟩
  have hN : 0 < n - 2 - w := by linarith
  have eG : G = 1/(n-2-w) := by
    rw [eq_div_iff hN.ne']; linear_combination hG
  have hy' : w^2-3*w+1 ≤ G*(2-w) := by linarith
  have w0 : 0 < w := by
    by_contra hc
    push Not at hc
    have : G * (2-w) ≤ 1 := by
      rw [eG, one_div_mul_eq_div, div_le_one hN]; linarith
    have hw : w = 0 ∨ w < 0 := by rcases hc.eq_or_lt with h | h; exact Or.inl h; exact Or.inr h
    rcases hw with h | h
    · rw [h] at eG hy'
      have : G * 2 < 1 := by
        rw [eG, one_div_mul_eq_div, div_lt_one (by linarith)]; linarith
      linarith
    · have := sq_nonneg w
      linarith
  have hGw : G * (2-w) ≤ 2/(n-2) := by
    rw [eG, one_div_mul_eq_div, div_le_div_iff₀ hN (by linarith)]
    have := mn w0.le (by linarith : 0 ≤ n - 4)
    linarith
  have hM : 0 < n - 1 - t := by linarith
  have et : 3*t - t^2 = 1 + 1/(n-1-t) := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hM.ne']; linear_combination ht
  have ht2 : 1/(n-1-t) ≤ 1/(n-3/2) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hxn : 2/n < x := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [sq_nonneg x, mul_pos x0 x0]
  have he : 2/n < t - w := by linarith
  have p : 0 < 2/n := div_pos (by norm_num) (by linarith)
  have h1 : (2/n)*(2+2/n) ≤ (t-w)*(3-t-w) :=
    mul_le_mul he.le (by linarith) (by linarith) (by linarith)
  have h2 : (t-w)*(3-t-w) = (3*t-t^2) + (w^2-3*w) := by ring
  have h3 : 2/(n-2) + 1/(n-3/2) < (2/n)*(2+2/n) := by
    have a : (2/n)*(2+2/n) = 4*(n+1)/n^2 := by field_simp; ring
    rw [a, div_add_div _ _ (by linarith) (by linarith), div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
    have : 0 < (n-6)^3 + 13*(n-6)^2 + 46*(n-6) + 36 := by
      have := sn hn; positivity
    linarith
  linarith
theorem compl_entry {n : ℕ} (G : SimpleGraph (Fin n)) : ∀ i j, i ≠ j → adjacency Gᶜ i j = 1 - adjacency G i j := by
  intro i j h
  by_cases p : G.Adj i j
  · rw [adj_one p, adj_zero (fun q => (cA.1 q).2 p)]; ring
  · rw [adj_zero p, adj_one (cA.2 ⟨h, p⟩)]; ring
noncomputable def ty {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d j : Fin n) : ℝ := by
  classical
  exact if (G.Adj c j ∧ G.Adj d j) ∨ (G.Adj a j ∧ ¬ G.Adj c j) ∨ (G.Adj b j ∧ ¬ G.Adj d j) then 1 else 0
theorem ty01 {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d j : Fin n) : 0 ≤ ty G a b c d j ∧ ty G a b c d j ≤ 1 := by
  unfold ty; split_ifs <;> norm_num
theorem tyF {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (a b c d j : Fin n) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (h1 : G.Adj c j ∨ G.Adj d j) (h2 : ¬ (G.Adj a j ∧ G.Adj b j)) :
    ty G a b c d j * (f c - f d) - (1 - ty G a b c d j) * (1 - (f c - f d)) - (adjacency G a j * (1 - f j) + adjacency G b j * f j)
      ≤ adjacency G c j * (f c - f j) - adjacency G d j * (f d - f j) := by
  obtain ⟨g0, g1⟩ := f01 j
  obtain ⟨c0, c1⟩ := f01 c
  obtain ⟨d0, d1⟩ := f01 d
  clear f01
  unfold ty
  by_cases p : G.Adj a j <;> by_cases q : G.Adj b j <;> by_cases r : G.Adj c j <;> by_cases s : G.Adj d j <;>
    simp only [adj_one, adj_zero, p, q, r, s, not_false_eq_true, not_true_eq_false, and_true, and_false, or_true, or_false, true_and, false_and, true_or, false_or, if_true, if_false] at h1 h2 ⊢ <;> linarith
theorem tyG {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n → ℝ) (a b c d j : Fin n) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (ja : a ≠ j) (jb : b ≠ j) (jc : c ≠ j) (jd : d ≠ j)
    (h1 : G.Adj c j ∨ G.Adj d j) :
    (1 - ty G a b c d j) * (g b - g a) - ty G a b c d j * (1 - (g b - g a)) - (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      ≤ adjacency Gᶜ b j * (g b - g j) - adjacency Gᶜ a j * (g a - g j) := by
  obtain ⟨g0, g1⟩ := g01 j
  obtain ⟨c0, c1⟩ := g01 a
  obtain ⟨d0, d1⟩ := g01 b
  clear g01
  rw [compl_entry G c j jc, compl_entry G d j jd, compl_entry G a j ja, compl_entry G b j jb]
  unfold ty
  by_cases p : G.Adj a j <;> by_cases q : G.Adj b j <;> by_cases r : G.Adj c j <;> by_cases s : G.Adj d j <;>
    simp only [adj_one, adj_zero, p, q, r, s, not_false_eq_true, not_true_eq_false, and_true, and_false, or_true, or_false, true_and, false_and, true_or, false_or, if_true, if_false] at h1 ⊢ <;> linarith
theorem pairF {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (x m : ℝ) (hf : ∀ i, lap G f i = x * (f i - m)) (c d : Fin n) :
    ∑ j, (adjacency G c j * (f c - f j) - adjacency G d j * (f d - f j)) = x * (f c - f d) := by
  have e1 := hf c
  have e2 := hf d
  unfold lap at e1 e2
  rw [Finset.sum_sub_distrib, e1, e2]; ring
theorem path_small {n : ℕ} (G : SimpleGraph (Fin n))
    (h1 : ¬ DoubleLeaf G) (h2 : ¬ DoubleLeaf Gᶜ) (a b c d : Fin n) (n1 : a ≠ b)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c)
    (hl : ¬ ((∀ j, G.Adj a j → j = c) ∧ (∀ j, G.Adj b j → j = d)))
    (hl2 : ¬ ((∀ j, Gᶜ.Adj c j → j = b) ∧ (∀ j, Gᶜ.Adj d j → j = a))) : (6:ℝ) ≤ n := by
  classical
  have n2 : a ≠ c := hac.ne
  have n3 : b ≠ c := by rintro rfl; exact hab hac
  have n4 : a ≠ d := by rintro rfl; exact hab hbd.symm
  have n5 : b ≠ d := hbd.ne
  have n6 : c ≠ d := hcd.ne
  have mE : ∀ j, j ∈ (cell a b c).erase d ↔ j ≠ d ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
    intro j; rw [Finset.mem_erase, mem_cell]
  obtain ⟨j, hj, ej⟩ : ∃ j, j ∈ (cell a b c).erase d ∧ (G.Adj a j ∨ G.Adj b j) := by
    by_contra q
    push Not at q
    refine hl ⟨fun j r => ?_, fun j r => ?_⟩
    · by_contra jc
      exact (q j ((mE j).2 ⟨fun e => had (e ▸ r), r.ne.symm, fun e => hab (e ▸ r), jc⟩)).1 r
    · by_contra jd
      exact (q j ((mE j).2 ⟨jd, fun e => hab (e ▸ r).symm, r.ne.symm, fun e => hbc (e ▸ r)⟩)).2 r
  obtain ⟨i, hi, ei⟩ : ∃ i, i ∈ (cell a b c).erase d ∧ (¬ G.Adj c i ∨ ¬ G.Adj d i) := by
    by_contra q
    push Not at q
    refine hl2 ⟨fun j r => ?_, fun j r => ?_⟩
    · obtain ⟨r1, r2⟩ := cA.1 r
      by_contra jb
      exact r2 (q j ((mE j).2 ⟨fun e => r2 (e ▸ hcd), fun e => r2 (e ▸ hac.symm), jb, r1.symm⟩)).1
    · obtain ⟨r1, r2⟩ := cA.1 r
      by_contra ja
      exact r2 (q j ((mE j).2 ⟨r1.symm, ja, fun e => r2 (e ▸ hbd.symm), fun e => r2 (e ▸ hcd.symm)⟩)).2
  have cnt := split5 n1 n2 n3 n4 n5 n6 (fun _ => (1:ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cnt
  by_contra small
  push Not at small
  have card1 : ((cell a b c).erase d).card ≤ 1 := by
    have : (((cell a b c).erase d).card : ℝ) < 2 := by linarith
    have : ((cell a b c).erase d).card < 2 := by exact_mod_cast this
    omega
  have one : ∀ l, l ∈ (cell a b c).erase d → l = j := fun l hl => Finset.card_le_one.1 card1 l hl j hj
  have hij := one i hi
  subst hij
  have all : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = i := by
    intro x
    by_contra q
    push Not at q
    exact q.2.2.2.2 (one x ((mE x).2 ⟨q.2.2.2.1, q.1, q.2.1, q.2.2.1⟩))
  obtain ⟨i1, i2, i3, i4⟩ := (mE i).1 hi
  have D := dom i i4 i1
  have hba : ¬ G.Adj b a := fun q => hab q.symm
  have hda : ¬ G.Adj d a := fun q => had q.symm
  have hcb : ¬ G.Adj c b := fun q => hbc q.symm
  rcases ej with e | e
  · have e' : ¬ G.Adj b i := fun q => hab' i ⟨e, q⟩
    by_cases r : G.Adj c i
    · have r' : ¬ G.Adj d i := by tauto
      refine h1 ⟨b, d, c, n5, n3, n6.symm, fun x => ?_⟩
      rcases all x with rfl | rfl | rfl | rfl | rfl <;>
        simp [*, hac.symm, hbd.symm, hcd.symm, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, Ne.symm i1, Ne.symm i2, Ne.symm i3, Ne.symm i4]
    · have r' : G.Adj d i := by tauto
      refine h2 ⟨d, a, b, n4.symm, n5.symm, n1, fun x => ?_⟩
      rcases all x with rfl | rfl | rfl | rfl | rfl <;>
        simp [SimpleGraph.compl_adj, *, hac.symm, hbd.symm, hcd.symm, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, Ne.symm i1, Ne.symm i2, Ne.symm i3, Ne.symm i4]
  · have e' : ¬ G.Adj a i := fun q => hab' i ⟨q, e⟩
    by_cases r : G.Adj d i
    · have r' : ¬ G.Adj c i := by tauto
      refine h1 ⟨a, c, d, n2, n4, n6, fun x => ?_⟩
      rcases all x with rfl | rfl | rfl | rfl | rfl <;>
        simp [*, hac.symm, hbd.symm, hcd.symm, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, Ne.symm i1, Ne.symm i2, Ne.symm i3, Ne.symm i4]
    · have r' : G.Adj c i := by tauto
      refine h2 ⟨c, b, a, n3.symm, n2.symm, n1.symm, fun x => ?_⟩
      rcases all x with rfl | rfl | rfl | rfl | rfl <;>
        simp [SimpleGraph.compl_adj, *, hac.symm, hbd.symm, hcd.symm, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, Ne.symm i1, Ne.symm i2, Ne.symm i3, Ne.symm i4]
theorem split6' {n : ℕ} {a b c d T W : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : a ≠ d) (h5 : b ≠ d) (h6 : c ≠ d)
    (Ta : T ≠ a) (Tb : T ≠ b) (Tc : T ≠ c) (Td : T ≠ d) (Wa : W ≠ a) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (TW : T ≠ W)
    (F : Fin n → ℝ) : ∑ i, F i = F a + F b + F c + F d + F T + F W + ∑ i ∈ (((cell a b c).erase d).erase T).erase W, F i := by
  rw [split5 h1 h2 h3 h4 h5 h6]
  have e1 : T ∈ (cell a b c).erase d := by rw [Finset.mem_erase, mem_cell]; exact ⟨Td, Ta, Tb, Tc⟩
  have e2 : W ∈ ((cell a b c).erase d).erase T := by rw [Finset.mem_erase, Finset.mem_erase, mem_cell]; exact ⟨TW.symm, Wd, Wa, Wb, Wc⟩
  rw [← Finset.add_sum_erase _ _ e1, ← Finset.add_sum_erase _ _ e2]; ring
theorem a01 {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : adjacency G i j = 0 ∨ adjacency G i j = 1 := by
  by_cases h : G.Adj i j
  · exact Or.inr (adj_one h)
  · exact Or.inl (adj_zero h)
theorem a11 {n : ℕ} (G : SimpleGraph (Fin n)) (i j k : Fin n) (h : ¬ (G.Adj i k ∧ G.Adj j k)) : adjacency G i k + adjacency G j k ≤ 1 := by
  by_cases h1 : G.Adj i k
  · rw [adj_one h1, adj_zero fun e => h ⟨h1, e⟩]; norm_num
  · rw [adj_zero h1]; linarith [(a01 G j k).elim (fun e => e ▸ (by norm_num : (0:ℝ) ≤ 1)) (fun e => e.le)]
theorem a12 {n : ℕ} (G : SimpleGraph (Fin n)) (i j k : Fin n) (h : G.Adj i k ∨ G.Adj j k) : 1 ≤ adjacency G i k + adjacency G j k := by
  rcases h with h | h
  · rw [adj_one h]; linarith [adj_nonneg G j k]
  · rw [adj_one h]; linarith [adj_nonneg G i k]
theorem irr0 {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : adjacency G i i = 0 := adj_zero (fun h => h.ne rfl)
theorem path_gen2 {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d T W : Fin n) (fa : f a = 1) (fb : f b = 0)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hab : ¬ G.Adj a b) (hcd : G.Adj c d)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c)
    (Ta : T ≠ a) (Tb : T ≠ b) (Tc : T ≠ c) (Td : T ≠ d) (Wa : W ≠ a) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (TW : T ≠ W)
    (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W)
    (ta tb tc td tw wb : ℝ) (eta : adjacency G a T = ta) (etb : adjacency G b T = tb) (etc : adjacency G c T = tc) (etd : adjacency G d T = td)
    (etw : adjacency G T W = tw) (ewb : adjacency G b W = wb)
    (ua ub uc ud uT uW va vb vc vd vT vW : ℝ)
    (hp : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → j ≠ T → j ≠ W →
      0 ≤ ua * (adjacency G a j * (1 - f j)) + ub * (adjacency G b j * (0 - f j)) + uc * (adjacency G c j * (f c - f j))
      + ud * (adjacency G d j * (f d - f j)) + uT * (adjacency G T j * (f T - f j)) + uW * (adjacency G W j * (f W - f j))
      + va * ((1 - adjacency G a j) * (g a - g j)) + vb * ((1 - adjacency G b j) * (g b - g j)) + vc * ((1 - adjacency G c j) * (1 - g j))
      + vd * ((1 - adjacency G d j) * (0 - g j)) + vT * ((1 - adjacency G T j) * (g T - g j)) + vW * ((1 - adjacency G W j) * (g W - g j))) :
    0 ≤ ua * (x*(1-m) - (1 - f c) - ta * (1 - f T)) + ub * (x*(0-m) + f d + tb * f T + wb * f W)
      + uc * (x*(f c-m) - (f c - 1) - (f c - f d) - tc * (f c - f T)) + ud * (x*(f d - m) - f d - (f d - f c) - td * (f d - f T) - (f d - f W))
      + uT * (x*(f T-m) - tc * (f T - f c) - td * (f T - f d) - tb * f T - ta * (f T - 1) - tw * (f T - f W))
      + uW * (x*(f W-m) - (f W - f d) - wb * f W - tw * (f W - f T))
      + va * (y*(g a-k) - (g a - g b) - g a - (1 - ta) * (g a - g T) - (g a - g W))
      + vb * (y*(g b-k) - (g b - g a) - (g b - 1) - (1 - tb) * (g b - g T) - (1 - wb) * (g b - g W))
      + vc * (y*(1-k) - (1 - g b) - (1 - tc) * (1 - g T) - (1 - g W)) + vd * (y*(0-k) + g a + (1 - td) * g T)
      + vT * (y*(g T-k) - (1 - ta) * (g T - g a) - (1 - tb) * (g T - g b) - (1 - tc) * (g T - 1) - (1 - td) * g T - (1 - tw) * (g T - g W))
      + vW * (y*(g W-k) - (g W - g a) - (1 - wb) * (g W - g b) - (g W - 1) - (1 - tw) * (g W - g T)) := by
  have n1 : a ≠ b := by intro e; rw [e, fb] at fa; norm_num at fa
  have n2 : a ≠ c := hac.ne
  have n3 : b ≠ c := by rintro rfl; exact hab hac
  have n4 : a ≠ d := by rintro rfl; exact hab hbd.symm
  have n5 : b ≠ d := hbd.ne
  have n6 : c ≠ d := hcd.ne
  have mE : ∀ j ∈ (((cell a b c).erase d).erase T).erase W, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d ∧ j ≠ T ∧ j ≠ W := by
    intro j hj
    simp only [Finset.mem_erase, mem_cell] at hj
    exact ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2, hj.2.2.1, hj.2.1, hj.1⟩
  have ce := compl_entry G
  have hsum := Finset.sum_nonneg (s := (((cell a b c).erase d).erase T).erase W)
    (f := fun j => ua * (adjacency G a j * (f a - f j)) + ub * (adjacency G b j * (f b - f j)) + uc * (adjacency G c j * (f c - f j))
      + ud * (adjacency G d j * (f d - f j)) + uT * (adjacency G T j * (f T - f j)) + uW * (adjacency G W j * (f W - f j))
      + va * (adjacency Gᶜ a j * (g a - g j)) + vb * (adjacency Gᶜ b j * (g b - g j)) + vc * (adjacency Gᶜ c j * (g c - g j))
      + vd * (adjacency Gᶜ d j * (g d - g j)) + vT * (adjacency Gᶜ T j * (g T - g j)) + vW * (adjacency Gᶜ W j * (g W - g j)))
    (fun j hj => by
      obtain ⟨ja, jb, jc, jd, jT, jW⟩ := mE j hj
      have := hp j ja jb jc jd jT jW
      simp only [ce a j ja.symm, ce b j jb.symm, ce c j jc.symm, ce d j jd.symm, ce T j jT.symm, ce W j jW.symm, fa, fb, gc, gd]
      exact this)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have ra := hf a
  have rb := hf b
  have rc := hf c
  have rd := hf d
  have rT := hf T
  have rW := hf W
  have ba := hg a
  have bb := hg b
  have bc := hg c
  have bd := hg d
  have bT' := hg T
  have bW := hg W
  unfold lap at ra rb rc rd rT rW ba bb bc bd bT' bW
  rw [split6' n1 n2 n3 n4 n5 n6 Ta Tb Tc Td Wa Wb Wc Wd TW] at ra rb rc rd rT rW ba bb bc bd bT' bW
  have S := irr0 G
  have S' := irr0 Gᶜ
  have aac := adj_one hac
  have aca := adj_one hac.symm
  have abd := adj_one hbd
  have adb := adj_one hbd.symm
  have acd := adj_one hcd
  have adc := adj_one hcd.symm
  have aab := adj_zero hab
  have aba := adj_zero fun e => hab (SimpleGraph.Adj.symm e)
  have aad := adj_zero had
  have ada := adj_zero fun e => had (SimpleGraph.Adj.symm e)
  have abc := adj_zero hbc
  have acb := adj_zero fun e => hbc (SimpleGraph.Adj.symm e)
  have acW := adj_zero cW
  have aWc := adj_zero fun e => cW (SimpleGraph.Adj.symm e)
  have adW := adj_one dW
  have aWd := adj_one dW.symm
  have aaW := adj_zero aW
  have aWa := adj_zero fun e => aW (SimpleGraph.Adj.symm e)
  have aTa := (adj_symm G T a).trans eta
  have aTb := (adj_symm G T b).trans etb
  have aTc := (adj_symm G T c).trans etc
  have aTd := (adj_symm G T d).trans etd
  have aWb := (adj_symm G W b).trans ewb
  have aWT := (adj_symm G W T).trans etw
  rw [S' a, ce a b n1, ce a c n2, ce a d n4, ce a T Ta.symm, ce a W Wa.symm, aab, aac, aad, aaW, eta, gc, gd] at ba
  rw [S' b, ce b a n1.symm, ce b c n3, ce b d n5, ce b T Tb.symm, ce b W Wb.symm, aba, abc, abd, etb, ewb, gc, gd] at bb
  rw [S' c, ce c a n2.symm, ce c b n3.symm, ce c d n6, ce c T Tc.symm, ce c W Wc.symm, aca, acb, acd, etc, acW] at bc
  rw [S' d, ce d a n4.symm, ce d b n5.symm, ce d c n6.symm, ce d T Td.symm, ce d W Wd.symm, ada, adb, adc, etd, adW] at bd
  rw [S' T, ce T a Ta, ce T b Tb, ce T c Tc, ce T d Td, ce T W TW, aTa, aTb, aTc, aTd, etw, gc, gd] at bT'
  rw [S' W, ce W a Wa, ce W b Wb, ce W c Wc, ce W d Wd, ce W T TW.symm, aWa, aWb, aWc, aWd, aWT, gc, gd] at bW
  rw [S a, aab, aac, aad, aaW, eta] at ra
  rw [S b, aba, abc, abd, etb, ewb] at rb
  rw [S c, aca, acb, acd, etc, acW] at rc
  rw [S d, ada, adb, adc, etd, adW] at rd
  rw [S T, aTa, aTb, aTc, aTd, etw] at rT
  rw [S W, aWa, aWb, aWc, aWd, aWT] at rW
  have ra' := eq_sub_of_add_eq' ra
  have rb' := eq_sub_of_add_eq' rb
  have rc' := eq_sub_of_add_eq' rc
  have rd' := eq_sub_of_add_eq' rd
  have rT' := eq_sub_of_add_eq' rT
  have rW' := eq_sub_of_add_eq' rW
  have ba' := eq_sub_of_add_eq' ba
  have bb' := eq_sub_of_add_eq' bb
  have bc' := eq_sub_of_add_eq' bc
  have bd' := eq_sub_of_add_eq' bd
  have bT'' := eq_sub_of_add_eq' bT'
  have bW' := eq_sub_of_add_eq' bW
  rw [ra', rb', rc', rd', rT', rW', ba', bb', bc', bd', bT'', bW', fa, fb, gc, gd] at hsum
  refine hsum.trans_eq ?_
  ring
theorem path_TW_gen {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d T W : Fin n) (fa : f a = 1) (fb : f b = 0)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hab : ¬ G.Adj a b) (hcd : G.Adj c d)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c)
    (Ta : T ≠ a) (Tb : T ≠ b) (Tc : T ≠ c) (Td : T ≠ d) (Wa : W ≠ a) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (TW : T ≠ W)
    (cT : G.Adj c T) (dT : ¬ G.Adj d T) (bT : ¬ G.Adj b T) (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W)
    (ua ub uc ud uT uW va vb vc vd vT vW : ℝ)
    (hp : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → j ≠ T → j ≠ W →
      0 ≤ ua * (adjacency G a j * (1 - f j)) + ub * (adjacency G b j * (0 - f j)) + uc * (adjacency G c j * (f c - f j))
      + ud * (adjacency G d j * (f d - f j)) + uT * (adjacency G T j * (f T - f j)) + uW * (adjacency G W j * (f W - f j))
      + va * ((1 - adjacency G a j) * (g a - g j)) + vb * ((1 - adjacency G b j) * (g b - g j)) + vc * ((1 - adjacency G c j) * (1 - g j))
      + vd * ((1 - adjacency G d j) * (0 - g j)) + vT * ((1 - adjacency G T j) * (g T - g j)) + vW * ((1 - adjacency G W j) * (g W - g j))) :
    0 ≤ ua * (x*(1-m) - (1 - f c) - adjacency G a T * (1 - f T)) + ub * (x*(0-m) + f d + adjacency G b W * f W)
      + uc * (x*(f c-m) - (f c - 1) - (f c - f d) - (f c - f T)) + ud * (x*(f d - m) - f d - (f d - f c) - (f d - f W))
      + uT * (x*(f T-m) - (f T - f c) - adjacency G a T * (f T - 1) - adjacency G T W * (f T - f W))
      + uW * (x*(f W-m) - (f W - f d) - adjacency G b W * f W - adjacency G T W * (f W - f T))
      + va * (y*(g a-k) - (g a - g b) - g a - (1 - adjacency G a T) * (g a - g T) - (g a - g W))
      + vb * (y*(g b-k) - (g b - g a) - (g b - 1) - (g b - g T) - (1 - adjacency G b W) * (g b - g W))
      + vc * (y*(1-k) - (1 - g b) - (1 - g W)) + vd * (y*(0-k) + g a + g T)
      + vT * (y*(g T-k) - (1 - adjacency G a T) * (g T - g a) - (g T - g b) - g T - (1 - adjacency G T W) * (g T - g W))
      + vW * (y*(g W-k) - (g W - g a) - (1 - adjacency G b W) * (g W - g b) - (g W - 1) - (1 - adjacency G T W) * (g W - g T)) := by
  have key := path_gen2 G x y f g m k a b c d T W fa fb hf gc gd hg hab hcd hac hbd had hbc Ta Tb Tc Td Wa Wb Wc Wd TW cW dW aW
    _ _ _ _ _ _ rfl (adj_zero bT) (adj_one cT) (adj_zero dT) rfl rfl ua ub uc ud uT uW va vb vc vd vT vW hp
  refine key.trans_eq ?_
  ring
theorem phi_M0 (x y q r Aa Ab Ac Ad AT AW fc fd fT fW ga gb gT gW F X : ℝ)
    (ha : Aa = 0 ∨ Aa = 1) (hb : Ab = 0 ∨ Ab = 1) (hc : Ac = 0 ∨ Ac = 1) (hd : Ad = 0 ∨ Ad = 1) (hT : AT = 0 ∨ AT = 1) (hW : AW = 0 ∨ AW = 1)
    (hab : Aa + Ab ≤ 1) (hcd : 1 ≤ Ac + Ad) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100)
    (hal : 1 - fc ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 1) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r)
    (F1 : F ≤ fT) (F2 : fW ≤ F) (X0 : 0 ≤ X) (X1 : X ≤ 1) (hreg : fd ≤ 1 - fc) (hreg2 : 1 - fc ≤ 2*fd) :
    0 ≤ 2 * (Aa * (1 - F)) + (-2) * (Ab * (0 - F)) + (193/100) * (Ac * (fc - F)) + (-2) * (Ad * (fd - F)) + 2 * (AT * (fT - F)) + (-2) * (AW * (fW - F))
      + (-66/100) * ((1 - Aa) * (ga - X)) + (76/100) * ((1 - Ab) * (gb - X)) + 2 * ((1 - Ac) * (1 - X)) + (-2) * ((1 - Ad) * (0 - X)) + (-66/100) * ((1 - AT) * (gT - X)) + (76/100) * ((1 - AW) * (gW - X)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases hT with rfl | rfl <;> rcases hW with rfl | rfl <;> linarith
theorem tot_M0 (x y q r fc fd fT fW ga gb gT gW ta wb : ℝ) (x0 : 0 < x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y)
    (hal : 1 - fc ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 1) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r) (hreg : fd ≤ 1 - fc) :
    2 * (x - q - (1 - fc) - ta * (1 - fT)) + (-2) * (-q + fd + wb * fW)
      + (193/100) * (x*fc - q - (fc - 1) - (fc - fd) - (fc - fT)) + (-2) * (x*fd - q - fd - (fd - fc) - (fd - fW))
      + 2 * (x*fT - q - (fT - fc) - ta * (fT - 1) - 0 * (fT - fW))
      + (-2) * (x*fW - q - (fW - fd) - wb * fW - 0 * (fW - fT))
      + (-66/100) * (y*ga - r - (ga - gb) - ga - (1 - ta) * (ga - gT) - (ga - gW))
      + (76/100) * (y*gb - r - (gb - ga) - (gb - 1) - (gb - gT) - (1 - wb) * (gb - gW))
      + 2 * (y - r - (1 - gb) - (1 - gW)) + (-2) * (-r + ga + gT)
      + (-66/100) * (y*gT - r - (1 - ta) * (gT - ga) - (gT - gb) - gT - (1 - 0) * (gT - gW))
      + (76/100) * (y*gW - r - (gW - ga) - (1 - wb) * (gW - gb) - (gW - 1) - (1 - 0) * (gW - gT)) < 0 := by
  nlinarith [mn x0.le (sn h1), mn x0.le (sn h2), mn x0.le (sn h3), mn x0.le h4,
    mn x0.le (sn hal), mn x0.le (sn hde), mn x0.le (sn x2),
    mn (x0.le.trans hxy) (sn hg1), mn (x0.le.trans hxy) (sn hg2), mn (x0.le.trans hxy) (sn hs),
    mn x0.le (sn hs), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (x0.le.trans hxy) ga0, mn (x0.le.trans hxy) gT0,
    mn (x0.le.trans hxy) (sn gb1), mn (x0.le.trans hxy) (sn gW1), mn x0.le (sn hreg)]
theorem phi_M1 (x y q r Aa Ab Ac Ad AT AW fc fd fT fW ga gb gT gW F X : ℝ)
    (ha : Aa = 0 ∨ Aa = 1) (hb : Ab = 0 ∨ Ab = 1) (hc : Ac = 0 ∨ Ac = 1) (hd : Ad = 0 ∨ Ad = 1) (hT : AT = 0 ∨ AT = 1) (hW : AW = 0 ∨ AW = 1)
    (hab : Aa + Ab ≤ 1) (hcd : 1 ≤ Ac + Ad) (x1 : 1/2 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100)
    (hal : 1 - fc ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 1) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r)
    (F1 : F ≤ fT) (F2 : fW ≤ F) (X0 : 0 ≤ X) (X1 : X ≤ 1) (hreg : 2*fd ≤ 1 - fc) :
    0 ≤ 2 * (Aa * (1 - F)) + (-2) * (Ab * (0 - F)) + (1758/1000) * (Ac * (fc - F)) + (-2) * (Ad * (fd - F)) + 2 * (AT * (fT - F)) + (-2) * (AW * (fW - F))
      + (-631/1000) * ((1 - Aa) * (ga - X)) + (971/1000) * ((1 - Ab) * (gb - X)) + 2 * ((1 - Ac) * (1 - X)) + (-2) * ((1 - Ad) * (0 - X)) + (-631/1000) * ((1 - AT) * (gT - X)) + (971/1000) * ((1 - AW) * (gW - X)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases hT with rfl | rfl <;> rcases hW with rfl | rfl <;> linarith
theorem tot_M1 (x y q r fc fd fT fW ga gb gT gW ta wb : ℝ) (x0 : 0 < x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y)
    (hal : 1 - fc ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 1) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r) (hreg : 2*fd ≤ 1 - fc) :
    2 * (x - q - (1 - fc) - ta * (1 - fT)) + (-2) * (-q + fd + wb * fW)
      + (1758/1000) * (x*fc - q - (fc - 1) - (fc - fd) - (fc - fT)) + (-2) * (x*fd - q - fd - (fd - fc) - (fd - fW))
      + 2 * (x*fT - q - (fT - fc) - ta * (fT - 1) - 0 * (fT - fW))
      + (-2) * (x*fW - q - (fW - fd) - wb * fW - 0 * (fW - fT))
      + (-631/1000) * (y*ga - r - (ga - gb) - ga - (1 - ta) * (ga - gT) - (ga - gW))
      + (971/1000) * (y*gb - r - (gb - ga) - (gb - 1) - (gb - gT) - (1 - wb) * (gb - gW))
      + 2 * (y - r - (1 - gb) - (1 - gW)) + (-2) * (-r + ga + gT)
      + (-631/1000) * (y*gT - r - (1 - ta) * (gT - ga) - (gT - gb) - gT - (1 - 0) * (gT - gW))
      + (971/1000) * (y*gW - r - (gW - ga) - (1 - wb) * (gW - gb) - (gW - 1) - (1 - 0) * (gW - gT)) < 0 := by
  nlinarith [mn x0.le (sn h1), mn x0.le (sn h2), mn x0.le (sn h3), mn x0.le h4,
    mn x0.le (sn hal), mn x0.le (sn hde), mn x0.le (sn x2),
    mn (x0.le.trans hxy) (sn hg1), mn (x0.le.trans hxy) (sn hg2), mn (x0.le.trans hxy) (sn hs),
    mn x0.le (sn hs), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (x0.le.trans hxy) ga0, mn (x0.le.trans hxy) gT0,
    mn (x0.le.trans hxy) (sn gb1), mn (x0.le.trans hxy) (sn gW1), mn x0.le (sn hreg)]
theorem phi_M2 (x y q r Aa Ab Ac Ad AT AW fc fd fT fW ga gb gT gW F X : ℝ)
    (ha : Aa = 0 ∨ Aa = 1) (hb : Ab = 0 ∨ Ab = 1) (hc : Ac = 0 ∨ Ac = 1) (hd : Ad = 0 ∨ Ad = 1) (hT : AT = 0 ∨ AT = 1) (hW : AW = 0 ∨ AW = 1)
    (hab : Aa + Ab ≤ 1) (hcd : 1 ≤ Ac + Ad) (x2 : x ≤ 1/2) (hs : x + y ≤ 142/100)
    (hal : 1 - fc ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 1) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r)
    (F1 : F ≤ fT) (F2 : fW ≤ F) (X0 : 0 ≤ X) (X1 : X ≤ 1)  :
    0 ≤ 2 * (Aa * (1 - F)) + (-2) * (Ab * (0 - F)) + 2 * (Ac * (fc - F)) + (-2) * (Ad * (fd - F)) + 2 * (AT * (fT - F)) + (-2) * (AW * (fW - F))
      + (-1) * ((1 - Aa) * (ga - X)) + 1 * ((1 - Ab) * (gb - X)) + 2 * ((1 - Ac) * (1 - X)) + (-2) * ((1 - Ad) * (0 - X)) + (-1) * ((1 - AT) * (gT - X)) + 1 * ((1 - AW) * (gW - X)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases hT with rfl | rfl <;> rcases hW with rfl | rfl <;> linarith
theorem tot_M2 (x y q r fc fd fT fW ga gb gT gW ta wb : ℝ) (x0 : 0 < x) (x2 : x ≤ 1/2) (hs : x + y ≤ 142/100) (hxy : x ≤ y)
    (hal : 1 - fc ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 1) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r)  :
    2 * (x - q - (1 - fc) - ta * (1 - fT)) + (-2) * (-q + fd + wb * fW)
      + 2 * (x*fc - q - (fc - 1) - (fc - fd) - (fc - fT)) + (-2) * (x*fd - q - fd - (fd - fc) - (fd - fW))
      + 2 * (x*fT - q - (fT - fc) - ta * (fT - 1) - 0 * (fT - fW))
      + (-2) * (x*fW - q - (fW - fd) - wb * fW - 0 * (fW - fT))
      + (-1) * (y*ga - r - (ga - gb) - ga - (1 - ta) * (ga - gT) - (ga - gW))
      + 1 * (y*gb - r - (gb - ga) - (gb - 1) - (gb - gT) - (1 - wb) * (gb - gW))
      + 2 * (y - r - (1 - gb) - (1 - gW)) + (-2) * (-r + ga + gT)
      + (-1) * (y*gT - r - (1 - ta) * (gT - ga) - (gT - gb) - gT - (1 - 0) * (gT - gW))
      + 1 * (y*gW - r - (gW - ga) - (1 - wb) * (gW - gb) - (gW - 1) - (1 - 0) * (gW - gT)) < 0 := by
  nlinarith [mn x0.le (sn h1), mn x0.le (sn h2), mn x0.le (sn h3), mn x0.le h4,
    mn x0.le (sn hal), mn x0.le (sn hde), mn x0.le (sn x2),
    mn (x0.le.trans hxy) (sn hg1), mn (x0.le.trans hxy) (sn hg2), mn (x0.le.trans hxy) (sn hs),
    mn x0.le (sn hs), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (x0.le.trans hxy) ga0, mn (x0.le.trans hxy) gT0,
    mn (x0.le.trans hxy) (sn gb1), mn (x0.le.trans hxy) (sn gW1)]
theorem path_TW {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ) (x0 : 0 < x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d T W : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d) (dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c)
    (Ta : T ≠ a) (Tb : T ≠ b) (Tc : T ≠ c) (Td : T ≠ d) (Wa : W ≠ a) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (TW : T ≠ W)
    (cT : G.Adj c T) (dT : ¬ G.Adj d T) (bT : ¬ G.Adj b T) (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W)
    (Tmax : ∀ j, j ≠ a → f j ≤ f T) (Wmin : ∀ j, j ≠ b → f W ≤ f j)
    (hal : 1 - f c ≤ x - x*m) (hde : f d ≤ x*m) (hg1 : g a + g T ≤ y*k) (hg2 : (1 - g b) + (1 - g W) ≤ y - y*k)
    (hTW : ¬ G.Adj T W) (hreg : f d ≤ 1 - f c) : False := by
  have gen := path_TW_gen G x y f g m k a b c d T W fa fb hf gc gd hg hab hcd hac hbd had hbc Ta Tb Tc Td Wa Wb Wc Wd TW cT dT bT cW dW aW
  by_cases x1 : x ≤ 1/2
  · have key := gen 2 (-2) 2 (-2) 2 (-2) (-1) 1 2 (-2) (-1) 1 (fun j ja jb jc jd jT jW =>
      phi_M2 x y (x*m) (y*k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _)
        (a11 G a b j (hab' j)) (a12 G c d j (dom j jc jd)) x1 hs hal hde (Tmax c hac.ne.symm) (Wmin d hbd.ne.symm) (f01 T).2 (f01 W).1
        (g01 a).1 (g01 T).1 (g01 b).2 (g01 W).2 hg1 hg2 (Tmax j ja) (Wmin j jb) (g01 j).1 (g01 j).2)
    have tt := tot_M2 x y (x*m) (y*k) (f c) (f d) (f T) (f W) (g a) (g b) (g T) (g W) (adjacency G a T) (adjacency G b W) x0 x1 hs hxy
      hal hde (Tmax c hac.ne.symm) (Wmin d hbd.ne.symm) (f01 T).2 (f01 W).1 (g01 a).1 (g01 T).1 (g01 b).2 (g01 W).2 hg1 hg2
    rw [adj_zero hTW] at key
    linarith
  push Not at x1
  by_cases h2 : 1 - f c ≤ 2 * f d
  · have key := gen 2 (-2) (193/100) (-2) 2 (-2) (-66/100) (76/100) 2 (-2) (-66/100) (76/100) (fun j ja jb jc jd jT jW =>
      phi_M0 x y (x*m) (y*k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _)
        (a11 G a b j (hab' j)) (a12 G c d j (dom j jc jd)) x2 hs hal hde (Tmax c hac.ne.symm) (Wmin d hbd.ne.symm) (f01 T).2 (f01 W).1
        (g01 a).1 (g01 T).1 (g01 b).2 (g01 W).2 hg1 hg2 (Tmax j ja) (Wmin j jb) (g01 j).1 (g01 j).2 hreg h2)
    have tt := tot_M0 x y (x*m) (y*k) (f c) (f d) (f T) (f W) (g a) (g b) (g T) (g W) (adjacency G a T) (adjacency G b W) x0 x2 hs hxy
      hal hde (Tmax c hac.ne.symm) (Wmin d hbd.ne.symm) (f01 T).2 (f01 W).1 (g01 a).1 (g01 T).1 (g01 b).2 (g01 W).2 hg1 hg2 hreg
    rw [adj_zero hTW] at key
    linarith
  push Not at h2
  · have key := gen 2 (-2) (1758/1000) (-2) 2 (-2) (-631/1000) (971/1000) 2 (-2) (-631/1000) (971/1000) (fun j ja jb jc jd jT jW =>
      phi_M1 x y (x*m) (y*k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _)
        (a11 G a b j (hab' j)) (a12 G c d j (dom j jc jd)) x1.le x2 hs hal hde (Tmax c hac.ne.symm) (Wmin d hbd.ne.symm) (f01 T).2 (f01 W).1
        (g01 a).1 (g01 T).1 (g01 b).2 (g01 W).2 hg1 hg2 (Tmax j ja) (Wmin j jb) (g01 j).1 (g01 j).2 h2.le)
    have tt := tot_M1 x y (x*m) (y*k) (f c) (f d) (f T) (f W) (g a) (g b) (g T) (g W) (adjacency G a T) (adjacency G b W) x0 x2 hs hxy
      hal hde (Tmax c hac.ne.symm) (Wmin d hbd.ne.symm) (f01 T).2 (f01 W).1 (g01 a).1 (g01 T).1 (g01 b).2 (g01 W).2 hg1 hg2 h2.le
    rw [adj_zero hTW] at key
    linarith
theorem path_TWr {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ) (x0 : 0 < x) (x2 : x < 71/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d T W : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d) (dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c)
    (Ta : T ≠ a) (Tb : T ≠ b) (Tc : T ≠ c) (Td : T ≠ d) (Wa : W ≠ a) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (TW : T ≠ W)
    (cT : G.Adj c T) (dT : ¬ G.Adj d T) (bT : ¬ G.Adj b T) (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W)
    (Tmax : ∀ j, j ≠ a → f j ≤ f T) (Wmin : ∀ j, j ≠ b → f W ≤ f j)
    (hal : 1 - f c ≤ x - x*m) (hde : f d ≤ x*m)
    (hTW : G.Adj T W) : False := by
  have gen := path_TW_gen G x y f g m k a b c d T W fa fb hf gc gd hg hab hcd hac hbd had hbc Ta Tb Tc Td Wa Wb Wc Wd TW cT dT bT cW dW aW
  have key := gen 1 (-1) 0 0 1 (-1) 0 0 0 0 0 0 (fun j ja jb _ _ _ _ => by
    have h1 := mn (adj_nonneg G a j) (sn (f01 j).2)
    have h2 := mn (adj_nonneg G b j) (f01 j).1
    have h3 := mn (adj_nonneg G T j) (sn (Tmax j ja))
    have h4 := mn (adj_nonneg G W j) (sn (Wmin j jb))
    linarith)
  rw [adj_one hTW] at key
  have h1 := Tmax c hac.ne.symm
  have h2 := Wmin d hbd.ne.symm
  have q0 : 0 ≤ x*m := (f01 d).1.trans hde
  nlinarith [mn x0.le (sn (f01 T).2), mn x0.le (f01 W).1, (f01 T).2, (f01 W).1, (f01 c).2, (f01 d).1]
theorem nb2 {n : ℕ} (G : SimpleGraph (Fin n)) (F : Fin n → ℝ) (F0 : ∀ i, 0 ≤ F i) (i u v : Fin n) (huv : u ≠ v) (hu : G.Adj i u) (hv : G.Adj i v) :
    F u + F v ≤ ∑ j, adjacency G i j * F j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩), adj_one hu, adj_one hv]
  have := Finset.sum_nonneg (s := (Finset.univ.erase u).erase v) fun j _ => mn (adj_nonneg G i j) (F0 j)
  linarith
theorem nb1 {n : ℕ} (G : SimpleGraph (Fin n)) (F : Fin n → ℝ) (F0 : ∀ i, 0 ≤ F i) (i u : Fin n) (hu : G.Adj i u) :
    F u ≤ ∑ j, adjacency G i j * F j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), adj_one hu]
  have := Finset.sum_nonneg (s := Finset.univ.erase u) fun j _ => mn (adj_nonneg G i j) (F0 j)
  linarith
theorem lap_flip {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n → ℝ) (y k : ℝ) (hg : ∀ i, lap G g i = y * (g i - k)) :
    ∀ i, lap G (fun i => 1 - g i) i = y * ((fun i => 1 - g i) i - (1 - k)) := by
  intro i
  have : lap G (fun i => 1 - g i) i = - lap G g i := by
    unfold lap
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hg]; ring
structure Cfg {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ) (f g : Fin n → ℝ) (m k : ℝ) (a b c d : Fin n) : Prop where
  x0 : 0 < x
  x2 : x < 71/100
  hs : x + y < 142/100
  hxy : x ≤ y
  fa : f a = 1
  fb : f b = 0
  f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  hf : ∀ i, lap G f i = x * (f i - m)
  gc : g c = 1
  gd : g d = 0
  g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1
  hg : ∀ i, lap Gᶜ g i = y * (g i - k)
  hab : ¬ G.Adj a b
  hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)
  hcd : G.Adj c d
  dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j
  hac : G.Adj a c
  hbd : G.Adj b d
  had : ¬ G.Adj a d
  hbc : ¬ G.Adj b c
  eAB : (∃ j, j ≠ c ∧ G.Adj a j) ∨ (∃ j, j ≠ d ∧ G.Adj b j)
  eCD : (∃ j, j ≠ b ∧ Gᶜ.Adj c j) ∨ (∃ j, j ≠ a ∧ Gᶜ.Adj d j)
  eAD : (∃ j, j ≠ c ∧ G.Adj a j) ∨ (∃ j, j ≠ a ∧ Gᶜ.Adj d j)
  eBC : (∃ j, j ≠ d ∧ G.Adj b j) ∨ (∃ j, j ≠ b ∧ Gᶜ.Adj c j)
  eAC : (∃ j, j ≠ c ∧ G.Adj a j) ∨ (∃ j, j ≠ b ∧ Gᶜ.Adj c j)
  eBD : (∃ j, j ≠ d ∧ G.Adj b j) ∨ (∃ j, j ≠ a ∧ Gᶜ.Adj d j)
theorem Cfg.flip {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d) :
    Cfg G x y (fun i => 1 - f i) (fun i => 1 - g i) (1 - m) (1 - k) b a d c where
  x0 := h.x0
  x2 := h.x2
  hs := h.hs
  hxy := h.hxy
  fa := by simp [h.fb]
  fb := by simp [h.fa]
  f01 i := ⟨by linarith [(h.f01 i).2], by linarith [(h.f01 i).1]⟩
  hf := lap_flip G f x m h.hf
  gc := by simp [h.gd]
  gd := by simp [h.gc]
  g01 i := ⟨by linarith [(h.g01 i).2], by linarith [(h.g01 i).1]⟩
  hg := lap_flip Gᶜ g y k h.hg
  hab e := h.hab e.symm
  hab' j e := h.hab' j ⟨e.2, e.1⟩
  hcd := h.hcd.symm
  dom j h1 h2 := (h.dom j h2 h1).symm
  hac := h.hbd
  hbd := h.hac
  had := h.hbc
  hbc := h.had
  eAB := h.eAB.symm
  eCD := h.eCD.symm
  eAD := h.eBC
  eBC := h.eAD
  eAC := h.eBD
  eBD := h.eAC
theorem Cfg.sums {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d) :
    ∑ j, adjacency G a j * (1 - f j) = x - x*m ∧ ∑ j, adjacency G b j * f j = x*m ∧
    ∑ j, adjacency Gᶜ c j * (1 - g j) = y - y*k ∧ ∑ j, adjacency Gᶜ d j * g j = y*k := by
  have e1 := h.hf a
  have e2 := h.hf b
  have e3 := h.hg c
  have e4 := h.hg d
  unfold lap at e1 e2 e3 e4
  rw [h.fa] at e1
  rw [h.fb] at e2
  rw [h.gc] at e3
  rw [h.gd] at e4
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · have : ∑ j, adjacency G b j * f j = - ∑ j, adjacency G b j * (0 - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, e2]; ring
  · have : ∑ j, adjacency Gᶜ d j * g j = - ∑ j, adjacency Gᶜ d j * (0 - g j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, e4]; ring
theorem Cfg.bud {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d) :
    1 - f c ≤ x - x*m ∧ f d ≤ x*m := by
  obtain ⟨s1, s2, s3, s4⟩ := h.sums
  exact ⟨s1 ▸ nb1 G (fun j => 1 - f j) (fun i => sn (h.f01 i).2) a c h.hac, s2 ▸ nb1 G f (fun i => (h.f01 i).1) b d h.hbd⟩
theorem rest_TW1 {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (T W : Fin n) (Ta : T ≠ a) (Tc : T ≠ c) (Td : T ≠ d) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d)
    (Tmax : ∀ j, j ≠ a → f j ≤ f T) (Wmin : ∀ j, j ≠ b → f W ≤ f j) (dT : ¬ G.Adj d T) (cW : ¬ G.Adj c W) (hreg : f d ≤ 1 - f c) : False := by
  obtain ⟨s1, s2, s3, s4⟩ := h.sums
  obtain ⟨hal, hde⟩ := h.bud
  have F0 : ∀ i, 0 ≤ 1 - f i := fun i => sn (h.f01 i).2
  have F1 : ∀ i, 0 ≤ f i := fun i => (h.f01 i).1
  have cT : G.Adj c T := (h.dom T Tc Td).resolve_right dT
  have dW : G.Adj d W := (h.dom W Wc Wd).resolve_left cW
  have ncd := Tmax c h.hac.ne.symm
  have ndw := Wmin d h.hbd.ne.symm
  have x2 := h.x2
  have Tb : T ≠ b := by rintro rfl; exact h.hbc cT.symm
  have Wa : W ≠ a := by rintro rfl; exact h.had dW.symm
  have bT : ¬ G.Adj b T := fun e => by
    have := s2 ▸ nb1 G f F1 b T e
    linarith
  have aW : ¬ G.Adj a W := fun e => by
    have := s1 ▸ nb1 G (fun j => 1 - f j) F0 a W e
    linarith
  have TW : T ≠ W := by rintro rfl; exact dT dW
  have co : ∀ i j, i ≠ j → ¬ G.Adj i j → Gᶜ.Adj i j := fun i j p q => cA.2 ⟨p, q⟩
  by_cases hTW : G.Adj T W
  · exact path_TWr G x y h.x0 h.x2 f g m k a b c d T W h.fa h.fb h.f01 h.hf h.gc h.gd h.g01 h.hg h.hab h.hab' h.hcd h.dom h.hac h.hbd h.had h.hbc
      Ta Tb Tc Td Wa Wb Wc Wd TW cT dT bT cW dW aW Tmax Wmin hal hde hTW
  · have hg1 := s4 ▸ nb2 Gᶜ g (fun i => (h.g01 i).1) d a T Ta.symm (co _ _ (by rintro rfl; exact h.hab h.hbd.symm) fun e => h.had e.symm) (co _ _ Td.symm dT)
    have hg2 := s3 ▸ nb2 Gᶜ (fun j => 1 - g j) (fun i => sn (h.g01 i).2) c b W Wb.symm (co _ _ (by rintro rfl; exact h.hab h.hac) fun e => h.hbc e.symm) (co _ _ Wc.symm cW)
    exact path_TW G x y h.x0 h.x2.le h.hs.le h.hxy f g m k a b c d T W h.fa h.fb h.f01 h.hf h.gc h.gd h.g01 h.hg h.hab h.hab' h.hcd h.dom h.hac h.hbd h.had h.hbc
      Ta Tb Tc Td Wa Wb Wc Wd TW cT dT bT cW dW aW Tmax Wmin hal hde hg1 hg2 hTW hreg
theorem rest_TW {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (T W : Fin n) (Ta : T ≠ a) (Tc : T ≠ c) (Td : T ≠ d) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d)
    (Tmax : ∀ j, j ≠ a → f j ≤ f T) (Wmin : ∀ j, j ≠ b → f W ≤ f j) (dT : ¬ G.Adj d T) (cW : ¬ G.Adj c W) : False := by
  rcases le_total (f d) (1 - f c) with r | r
  · exact rest_TW1 h T W Ta Tc Td Wb Wc Wd Tmax Wmin dT cW r
  · exact rest_TW1 h.flip W T Wb Wd Wc Ta Td Tc (fun j hj => by have := Wmin j hj; linarith)
      (fun j hj => by have := Tmax j hj; linarith) cW dT (by linarith)
theorem Sd_facts {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (T : Fin n) (Ta : T ≠ a) (Tmax : ∀ j, j ≠ a → f j ≤ f T) (dT : G.Adj d T) (hT : f c < f T) :
    G.Adj a T ∧ (2 - x) * f T ≤ 1 ∧ 2 * (1 - f T) ≤ x - x*m := by
  obtain ⟨s1, s2, s3, s4⟩ := h.sums
  obtain ⟨hal, hde⟩ := h.bud
  have x0 := h.x0
  have x2 := h.x2
  have Td : T ≠ d := dT.ne.symm
  have had' : d ≠ a := by rintro rfl; exact h.hab h.hbd.symm
  have r := h.hf T
  unfold lap at r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨had', Finset.mem_univ d⟩), adj_one dT.symm, h.fa] at r
  have p0 : 0 ≤ ∑ j ∈ (Finset.univ.erase a).erase d, adjacency G T j * (f T - f j) := Finset.sum_nonneg fun j hj =>
    mn (adj_nonneg _ _ _) (sn (Tmax j (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1))
  have q0 := (h.f01 d).1
  have aT : G.Adj a T := by
    by_contra e
    rw [adj_zero fun q => e q.symm] at r
    have : (1 - x) * f T ≤ 0 := by linarith
    have : 0 < (1 - x) * f T := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨aT, ?_, ?_⟩
  · rw [adj_one aT.symm] at r; linarith
  · have := s1 ▸ nb2 G (fun j => 1 - f j) (fun i => sn (h.f01 i).2) a c T (by rintro rfl; exact lt_irrefl _ hT) h.hac aT
    linarith
theorem s1 (x p q al de : ℝ) (x2 : x < 71/100) (h : p + q = x) (al0 : al ≤ p) (de0 : de ≤ q) (h1 : 1 ≤ (2-x)*al + de + p) (h2 : 1 ≤ (2-x)*de + al + q) (h3 : 2*al ≤ p ∨ 2*de ≤ q) : False := by
  have a1 : 2 - x ≤ (3-x)*(al+de) := by nlinarith
  have a2 : 56/100 ≤ al + de := by
    by_contra r; push Not at r; nlinarith
  rcases h3 with h3 | h3
  · have : (2-x)*al ≥ 1 - x := by nlinarith
    have : 22/100 ≤ al := by
      by_contra r; push Not at r; nlinarith
    linarith
  · have : (2-x)*de ≥ 1 - x := by nlinarith
    have : 22/100 ≤ de := by
      by_contra r; push Not at r; nlinarith
    linarith
theorem s2 (x p q al de w : ℝ) (x2 : x < 71/100) (h : p + q = x) (al0 : al ≤ p) (h1 : (2-x)*(1-w) ≤ 1) (h2 : de + w ≤ q) (h3 : 2 ≤ p + (3-x)*al + de + w) (h4 : 2*w ≤ q) : False := by
  have a1 : 2 - x ≤ (3-x)*p := by nlinarith
  have : 22/100 ≤ w := by
      by_contra r; push Not at r; nlinarith
  have a2 : 56/100 ≤ p := by
    by_contra r; push Not at r; nlinarith
  linarith
theorem s4 (x p q al : ℝ) (x0 : 0 < x) (x2 : x < 71/100) (h : p + q = x) (q0 : 0 ≤ q) (h1 : 1 - x ≤ (2-x)*al) (h2 : 2*al ≤ p) :
   585/1000 ≤ x ∧ q ≤ 262/1000 ∧ q ≤ 21/10 * (x - 585/1000) := by
  have q1 : 2*(1-x) ≤ (2-x)*p := by nlinarith
  have xl : 585/1000 ≤ x := by
    by_contra r; push Not at r; nlinarith
  refine ⟨xl, ?_, ?_⟩
  · by_contra r; push Not at r; nlinarith
  · by_contra r; push Not at r; nlinarith
theorem s5 (x p q al w : ℝ) (x0 : 0 < x) (x2 : x < 71/100) (h : p + q = x) (hq : q ≤ 262/1000) (h2 : 2*al ≤ p) (hw : w ≤ q) (h3 : 2 ≤ x + (3-x)*(al + w)) : False := by
  have : (3-x)*(al+w) ≤ (3-x)*((x + 262/1000)/2) := ml (by linarith) (by linarith)
  nlinarith
theorem s3 (x y m r al : ℝ) (x2 : x ≤ 71/100) (x1 : 585/1000 ≤ x) (hs : x + y ≤ 142/100) (m0 : 0 ≤ m)
   (hq2 : x*m ≤ 21/10 * (x - 585/1000)) (h2 : 2*al ≤ x - x*m)
   (hr : r ≤ y) (h : (3-x)*(1-al-m)*(1-r) + (1-x+x*m+al-m)*(1-r) ≤ m*(y+(1-y)*r)) : False := by
  have m1 : m ≤ 37/100 := by
    by_contra e; push Not at e; nlinarith
  have hal : (2-x)*al ≤ (2-x)*((x-x*m)/2) := ml (by linarith) (by linarith)
  have hc : (4-x)*(1-(x-x*m)/2-m) ≤ (3-x)*(1-al-m) + (1-x+x*m+al-m) := by linarith
  have k1 : 0 ≤ 1-(x-x*m)/2-m := by nlinarith
  have k2 : x - 42/100 ≤ 1 - r := by linarith
  have k3 : ((4-x)*(1-(x-x*m)/2-m))*(1-r) ≤ ((3-x)*(1-al-m) + (1-x+x*m+al-m))*(1-r) := mr hc (by linarith)
  have k4 : m*(y+(1-y)*r) ≤ m := by nlinarith [mn m0 (mn (by linarith : 0 ≤ 1-y) (by linarith : 0 ≤ 1-r))]
  have k5 : ((4-x)*(1-(x-x*m)/2-m))*(x-42/100) ≤ ((4-x)*(1-(x-x*m)/2-m))*(1-r) := ml k2 (mn (by linarith) k1)
  have k6 : (329/100*(1-(x-x*m)/2-m))*(x-42/100) ≤ ((4-x)*(1-(x-x*m)/2-m))*(x-42/100) :=
    mr (mr (by linarith) k1) (by linarith)
  have k7 : (329/100*(1-(x-x*m)/2-m))*(x-42/100) ≤ m := by linarith
  have k8 : (329/100*(1-(x-x*m)/2-m))*(x-42/100)*x ≤ m*x := mr k7 (by linarith)
  have k9 : 0 ≤ (1-x/2)*(21/10 * (x - 585/1000) - x*m) := mn (by linarith) (by linarith)
  have k10 : (329/100*((1-x/2)*(x - 21/10 * (x - 585/1000))))*(x-42/100) ≤ (329/100*(1-(x-x*m)/2-m)*x)*(x-42/100) :=
    mr (by linarith) (by linarith)
  have k11 : (329/100*((645/1000)*(x - 21/10 * (x - 585/1000))))*(x-42/100) ≤ (329/100*((1-x/2)*(x - 21/10 * (x - 585/1000))))*(x-42/100) :=
    mr (ml (mr (by linarith) (by linarith)) (by norm_num)) (by linarith)
  have k12 : (329/100*((645/1000)*(x - 21/10 * (x - 585/1000))))*(x-42/100) ≤ 21/10 * (x - 585/1000) := by linarith
  nlinarith
theorem s6 (y r z : ℝ) (y1 : y ≤ 835/1000) (hr : r ≤ y) (h1 : 2*z ≤ r) (h : 2 - y ≤ (3-y)*z) : False := by
  have : (3-y)*z ≤ (3-y)*(y/2) := ml (by linarith) (by linarith)
  nlinarith
theorem s7 (y k ga e : ℝ) (y0 : 38/100 ≤ y) (y1 : y ≤ 104/100) (k0 : 0 ≤ k) (N1 : (5-y)*(k - ga) ≤ 1 - k) (he : e = y*k - ga) (h : 1 ≤ (3-y)*e) : False := by
  have a : (5-y)*e ≤ (y-1)*(5-y)*k + (1-k) := by subst he; linarith
  have b : (5-y) ≤ (3-y)*((y-1)*(5-y)*k + (1-k)) := by nlinarith
  have c : (y-1)*(5-y) ≤ 4/100*(5-y) := mr (by linarith) (by linarith)
  have d : (y-1)*(5-y)*k ≤ 1/5*k := mr (by linarith) k0
  have : (3-y)*((y-1)*(5-y)*k + (1-k)) ≤ (3-y)*1 := ml (by linarith) (by linarith)
  linarith
theorem s8 (n y k ga e : ℝ) (n6 : 6 ≤ n) (y0 : 38/100 ≤ y) (y1 : y ≤ 104/100) (k0 : 0 ≤ k) (k1 : k ≤ 1) (N1 : (n-1-y)*(k - ga) = 1 - k) (he : e = y*k - ga)
   (hk : 3 - y + y*k ≤ n*k) (h : 2 - y + y*k ≤ (5-y)*e) : False := by
  set s := k - ga with hs
  have e' : e = (y-1)*k + s := by rw [he, hs]; ring
  have s0 : 0 ≤ s := by
    by_contra r; push Not at r; nlinarith
  have N2 : (n - 204/100)*s ≤ 1 - k := by nlinarith
  rw [e'] at h
  have a : (5-y)*((y-1)*k) ≤ 19/100*k := by nlinarith
  have b : (5-y)*s ≤ 462/100*s := mr (by linarith) s0
  rcases le_total y 1 with c | c
  · nlinarith
  have s1 : 24/100 ≤ s := by nlinarith
  nlinarith
theorem s9 (y k ga r : ℝ) (y0 : 585/1000 ≤ y) (y1 : y ≤ 835/1000) (N1 : (5-y)*(k - ga) ≤ 1 - k) (hr : r = y*k) (h : ga ≤ r) :
    r ≤ 2072/10000 + 1156/1000*(y - 585/1000) ∧ ga ≤ 1/2 := by
  subst hr
  have a : (5-y)*((1-y)*k) ≤ (5-y)*(k-ga) := ml (by linarith) (by linarith)
  have b : k*(6-6*y+y^2) ≤ 1 := by linarith
  have pos : 0 < 6-6*y+y^2 := by nlinarith
  have k1 : k ≤ 1/(6-6*y+y^2) := by rw [le_div_iff₀ pos]; exact b
  have k2 : y*k ≤ y/(6-6*y+y^2) := by
    calc y*k ≤ y*(1/(6-6*y+y^2)) := ml k1 (by linarith)
      _ = _ := by ring
  constructor
  · refine k2.trans ?_
    rw [div_le_iff₀ pos]
    nlinarith [mn (mn (by linarith : 0 ≤ y - 585/1000) (by linarith : 0 ≤ 835/1000 - y)) (by linarith : 0 ≤ y), mn (by linarith : 0 ≤ y - 585/1000) (by linarith : 0 ≤ 835/1000 - y)]
  · refine h.trans (k2.trans ?_)
    rw [div_le_iff₀ pos]
    nlinarith
theorem s10 (x m : ℝ) (x0 : 0 < x) (x2 : x ≤ 71/100) (m0 : 0 ≤ m) (h : 2 - x ≤ (3-x)*(x - x*m)) : 585/1000 ≤ x ∧ 2*m ≤ 1 - x + x*m := by
  have q0 := mn x0.le m0
  have xl : 585/1000 ≤ x := by
    by_contra r; push Not at r; nlinarith
  have a : (3-x)*(x*m) ≤ 4*x - x^2 - 2 := by linarith
  have b : 229/100*(x*m) ≤ (3-x)*(x*m) := mr (by linarith) q0
  have c : 4*x - x^2 - 2 ≤ 2725/1000*x - 15935/10000 := by nlinarith [sq_nonneg (x - 6375/10000)]
  have e : x*m ≤ 1191/1000*x - 6958/10000 := by linarith
  refine ⟨xl, ?_⟩
  have f : (2-x)*(x*m) ≤ (2-x)*(1191/1000*x - 6958/10000) := ml e (by linarith)
  have g : (2-x)*(1191/1000*x - 6958/10000) ≤ x*(1-x) := by nlinarith
  have : x*((2-x)*m) ≤ x*(1-x) := by linarith
  have := le_of_mul_le_mul_left this x0
  linarith
theorem s11 (x y m ga : ℝ) (x2 : x ≤ 71/100) (y1 : y ≤ 835/1000) (m0 : 0 ≤ m) (g1 : ga ≤ 1/2)
   (h2 : 2*m ≤ 1 - x + x*m) (h : (3-x)*(1 - x + x*m - m)*(1-ga) ≤ m*(y+(1-y)*ga)) : False := by
  have a : m*(y+(1-y)*ga) ≤ m*1 := ml (by nlinarith) m0
  have b : (3-x)*(1 - x + x*m - m)*(1/2) ≤ (3-x)*(1 - x + x*m - m)*(1-ga) := ml (by linarith) (mn (by linarith) (by linarith))
  have c : 229/100*(1 - x + x*m - m) ≤ (3-x)*(1 - x + x*m - m) := mr (by linarith) (by linarith)
  nlinarith
theorem s12 (x y m r al z : ℝ) (x2 : x ≤ 71/100) (x1 : 585/1000 ≤ x) (hs : x + y ≤ 142/100) (m0 : 0 ≤ m) (hq2 : x*m ≤ 21/10 * (x - 585/1000)) (h2 : 2*al ≤ x - x*m)
   (hr : r ≤ y) (hz : 53/100 ≤ z) : 0 ≤ m*(z - r) + (1-r)*(1 - al - m) := by
  have m1 : m ≤ 37/100 := by
    by_contra e; push Not at e; nlinarith
  have m2 : m ≤ 36/10*(x - 585/1000) := by
    by_contra e; push Not at e; nlinarith
  have a : 4/10 ≤ 1 - al - m := by nlinarith
  have b : (x-42/100)*(4/10) ≤ (1-r)*(1-al-m) := mul_le_mul (by linarith) a (by norm_num) (by linarith)
  have c : m*(x - 89/100) ≤ m*(z-r) := ml (by linarith) m0
  have d : 0 ≤ m*(x-89/100) + (x-42/100)*(4/10) := by
    rcases le_total x (65/100) with e | e
    · nlinarith
    · nlinarith
  linarith
theorem nbL {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℝ) (i : Fin n) (S : Finset (Fin n)) (hS : ∀ j ∈ S, G.Adj i j)
    (h0 : ∀ j, j ∉ S → G.Adj i j → 0 ≤ H j) : ∑ j ∈ S, H j ≤ ∑ j, adjacency G i j * H j := by
  calc ∑ j ∈ S, H j = ∑ j ∈ S, adjacency G i j * H j := Finset.sum_congr rfl fun j hj => by rw [adj_one (hS j hj), one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ hj => by
      by_cases e : G.Adj i j
      · rw [adj_one e, one_mul]; exact h0 j hj e
      · rw [adj_zero e, zero_mul]
theorem lap_neg {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (i : Fin n) : ∑ j, adjacency G i j * (f j - f i) = - lap G f i := by
  unfold lap; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem Cfg.ne {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_, h.hac.ne, ?_, ?_, h.hbd.ne, h.hcd.ne⟩
  · rintro rfl; have := h.fa; rw [h.fb] at this; norm_num at this
  · rintro rfl; exact h.hab h.hbd.symm
  · rintro rfl; exact h.hab h.hac
theorem Cfg.blue {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d) :
    Gᶜ.Adj a b ∧ Gᶜ.Adj a d ∧ Gᶜ.Adj b c := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  exact ⟨cA.2 ⟨n1, h.hab⟩, cA.2 ⟨n3, h.had⟩, cA.2 ⟨n4, h.hbc⟩⟩
theorem rc0 {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (cmax : ∀ j, j ≠ a → f j ≤ f c) : 1 ≤ (2-x)*(1 - f c) + f d + (x - x*m) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  have r := h.hf c
  have := nbL G (fun j => f c - f j) c {a, d} (by simp [h.hac.symm, h.hcd]) (fun j hj _ => sn (cmax j (by rintro rfl; simp at hj)))
  rw [Finset.sum_pair n3] at this
  unfold lap at r
  rw [r, h.fa] at this
  linarith
theorem rc1 {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (cmax : ∀ j, j ≠ a → f j ≤ f c) (z : Fin n) (za : z ≠ a) (zd : z ≠ d) (cz : G.Adj c z) : 2 ≤ (x - x*m) + (3-x)*(1 - f c) + f d + f z := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  have r := h.hf c
  have := nbL G (fun j => f c - f j) c {a, d, z} (by simp [h.hac.symm, h.hcd, cz]) (fun j hj _ => sn (cmax j (by rintro rfl; simp at hj)))
  rw [Finset.sum_insert (by simp [n3, za.symm]), Finset.sum_pair zd.symm] at this
  unfold lap at r
  rw [r, h.fa] at this
  linarith
theorem rW {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (W z : Fin n) (Wmin : ∀ j, j ≠ b → f W ≤ f j) (dW : G.Adj d W) (zd : z ≠ d) (zb : z ≠ b) (Wz : G.Adj W z) : f d + f z ≤ x*m + (3-x)*f W := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  have r := lap_neg G f W
  rw [h.hf W] at r
  have fW := (h.f01 W).1
  by_cases bW : G.Adj W b
  · have := nbL G (fun j => f j - f W) W {b, d, z} (by simp [dW.symm, bW, Wz]) (fun j hj _ => sn (Wmin j (by rintro rfl; simp at hj)))
    rw [Finset.sum_insert (by simp [n5, zb.symm]), Finset.sum_pair zd.symm, r, h.fb] at this
    linarith
  · have := nbL G (fun j => f j - f W) W {d, z} (by simp [dW.symm, Wz]) (fun j hj e => sn (Wmin j (by rintro rfl; exact bW e)))
    rw [Finset.sum_pair zd.symm, r] at this
    linarith
theorem psum {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (hp : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → 0 ≤ m*(adjacency Gᶜ a j * (g j - g a) + adjacency Gᶜ c j * (1 - g j)) + (1 - g a)*(adjacency G c j * (f c - f j) - (m - f j)))
    (u : Fin n) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (ud : u ≠ d) :
    (3-x)*(f c - m)*(1 - g a) + (m*(adjacency Gᶜ a u * (g u - g a) + adjacency Gᶜ c u * (1 - g u)) + (1 - g a)*(adjacency G c u * (f c - f u) - (m - f u)))
      ≤ m*(y + (1-y)*g a) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  obtain ⟨b1, b2, b3⟩ := h.blue
  obtain ⟨s1, s2, s3, s4⟩ := h.sums
  have e0 : ∑ j, (m - f j) = 0 := by
    have := lap_sum G f
    simp only [h.hf] at this
    rw [← Finset.mul_sum] at this
    have e := (mul_eq_zero.1 this).resolve_left h.x0.ne'
    have : ∑ j, (m - f j) = - ∑ j, (f j - m) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, e, neg_zero]
  have e1 := lap_neg Gᶜ g a
  rw [h.hg a] at e1
  have e2 := h.hf c
  unfold lap at e2
  have T : ∑ j, (m*(adjacency Gᶜ a j * (g j - g a) + adjacency Gᶜ c j * (1 - g j)) + (1 - g a)*(adjacency G c j * (f c - f j) - (m - f j)))
      = m*(-(y*(g a - k)) + (y - y*k)) + (1 - g a)*(x*(f c - m) - 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, e0, e1, e2, s3]
  have S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b, c, d, u} : Finset (Fin n)))
    (f := fun j => m*(adjacency Gᶜ a j * (g j - g a) + adjacency Gᶜ c j * (1 - g j)) + (1 - g a)*(adjacency G c j * (f c - f j) - (m - f j)))
    (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hp j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1)
  rw [T, Finset.sum_insert (by simp [n1, n2, n3, ua.symm]), Finset.sum_insert (by simp [n4, n5, ub.symm]), Finset.sum_insert (by simp [n6, uc.symm]),
    Finset.sum_pair ud.symm, irr0 Gᶜ a, irr0 Gᶜ c, irr0 G c, adj_one b1, adj_one b2, adj_one b3.symm, adj_one h.hac.symm, adj_one h.hcd,
    adj_zero (fun e => h.hbc (SimpleGraph.Adj.symm e) : ¬ G.Adj c b), adj_zero (fun e => (cA.1 e).2 h.hac.symm : ¬ Gᶜ.Adj c a),
    adj_zero (fun e => (cA.1 e).2 h.hac : ¬ Gᶜ.Adj a c), adj_zero (fun e => (cA.1 e).2 h.hcd : ¬ Gᶜ.Adj c d),
    h.fa, h.fb, h.gc, h.gd] at S
  linarith
theorem phi_Z (x y q r Ab Ac Ad AT AW fc fd fT fW ga gb gT gW F X : ℝ)
    (hb : Ab = 0 ∨ Ab = 1) (hc : Ac = 0 ∨ Ac = 1) (hT : AT = 0 ∨ AT = 1) (hW : AW = 0 ∨ AW = 1)
    (x1 : 585/1000 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y) (hal : 1 - fc = x - q) (q0 : 0 ≤ q) (hde : fd ≤ q) (h1 : fT ≤ fc) (h2 : fW ≤ fd) (h3 : fW ≤ fT) (h4 : 0 ≤ fW) (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (gTb : gT ≤ gb) (gTW : gT ≤ gW) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r) (hr : r ≤ 2072/10000 + 1156/1000*(y - 585/1000))
    (F1 : F ≤ fc) (F2 : fW ≤ F) (X0 : gT ≤ X) (X1 : X ≤ 1) :
    0 ≤ (-2) * (0 * (1 - F)) + (-2) * (Ab * (0 - F)) + 2 * (Ac * (fc - F)) + 0 * (Ad * (fd - F)) + 0 * (AT * (fT - F)) + (-2) * (AW * (fW - F))
      + (-85/100) * ((1 - 0) * (ga - X)) + (425/1000) * ((1 - Ab) * (gb - X)) + 2 * ((1 - Ac) * (1 - X)) + 0 * ((1 - Ad) * (0 - X)) + (-8/10) * ((1 - AT) * (gT - X)) + (425/1000) * ((1 - AW) * (gW - X)) := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hT with rfl | rfl <;> rcases hW with rfl | rfl <;> linarith
theorem tot_Z (x y q r fc fd fT fW ga gb gT gW td wb : ℝ) (htd : td = 0 ∨ td = 1) (hwb : wb = 0 ∨ wb = 1)
    (x1 : 585/1000 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y) (hal : 1 - fc = x - q) (q0 : 0 ≤ q) (hde : fd ≤ q) (h1 : fT ≤ fc) (h2 : fW ≤ fd) (h3 : fW ≤ fT) (h4 : 0 ≤ fW) (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (gTb : gT ≤ gb) (gTW : gT ≤ gW) (hg1 : ga + gT ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r) (hr : r ≤ 2072/10000 + 1156/1000*(y - 585/1000)) :
    (-2) * (x*1 - q - (1 - fc) - 0 * (1 - fT)) + (-2) * (x*0 - q + fd + 0 * fT + wb * fW)
      + 2 * (x*fc - q - (fc - 1) - (fc - fd) - 1 * (fc - fT)) + (-2) * (x*fW - q - (fW - fd) - wb * fW - 1 * (fW - fT))
      + (-85/100) * (y*ga - r - (ga - gb) - ga - (1 - 0) * (ga - gT) - (ga - gW))
      + (425/1000) * (y*gb - r - (gb - ga) - (gb - 1) - (1 - 0) * (gb - gT) - (1 - wb) * (gb - gW))
      + 2 * (y*1 - r - (1 - gb) - (1 - 1) * (1 - gT) - (1 - gW))
      + (-8/10) * (y*gT - r - (1 - 0) * (gT - ga) - (1 - 0) * (gT - gb) - (1 - 1) * (gT - 1) - (1 - td) * gT - (1 - 1) * (gT - gW))
      + (425/1000) * (y*gW - r - (gW - ga) - (1 - wb) * (gW - gb) - (gW - 1) - (1 - 1) * (gW - gT)) < 0 := by
  obtain rfl : q = x - 1 + fc := by linarith
  rcases htd with rfl | rfl <;> rcases hwb with rfl | rfl
  · linarith [mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn h1), mn (sn hs) (sn h2), mn (sn hs) (sn h3), mn (sn hs) gT0, mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hs) (sn hr), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) (sn h1), mn (sn hxy) (sn h2), mn (sn hxy) (sn h3), mn (sn hxy) ga0, mn (sn hxy) gT0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
  · linarith [mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn h1), mn (sn hs) (sn h2), mn (sn hs) (sn h3), mn (sn hs) gT0, mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hs) (sn hr), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) (sn h1), mn (sn hxy) (sn h2), mn (sn hxy) (sn h3), mn (sn hxy) ga0, mn (sn hxy) gT0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
  · linarith [mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn h1), mn (sn hs) (sn h2), mn (sn hs) (sn h3), mn (sn hs) gT0, mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hs) (sn hr), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) (sn h1), mn (sn hxy) (sn h2), mn (sn hxy) (sn h3), mn (sn hxy) ga0, mn (sn hxy) gT0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
  · linarith [mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn h1), mn (sn hs) (sn h2), mn (sn hs) (sn h3), mn (sn hs) gT0, mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hs) (sn hr), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) (sn h1), mn (sn hxy) (sn h2), mn (sn hxy) (sn h3), mn (sn hxy) ga0, mn (sn hxy) gT0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
theorem redhi {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (cmax : ∀ j, j ≠ a → f j ≤ f c) (W : Fin n) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (Wmin : ∀ j, j ≠ b → f W ≤ f j) (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W) (Wa : W ≠ a)
    (hal : 2*(1 - f c) ≤ x - x*m) (hq : x*m ≤ 262/1000) (z : Fin n) (za : z ≠ a) (zd : z ≠ d) (cz : G.Adj c z) : ¬ G.Adj z b ∧ ¬ G.Adj z W := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  obtain ⟨s1', s2', s3', s4'⟩ := h.sums
  have r := rc1 h cmax z za zd cz
  have de := h.bud.2
  have q0 := (h.f01 d).1
  constructor
  · intro e
    have := s2' ▸ nb2 G f (fun i => (h.f01 i).1) b d z zd.symm h.hbd e.symm
    exact s5 x (x - x*m) (x*m) (1 - f c) 0 h.x0 h.x2 (by ring) hq hal (by linarith) (by linarith)
  · intro e
    have := rW h W z Wmin dW zd (by rintro rfl; exact h.hbc cz.symm) e.symm
    exact s5 x (x - x*m) (x*m) (1 - f c) (f W) h.x0 h.x2 (by ring) hq hal ((Wmin d n5.symm).trans de) (by linarith)
theorem c_A1 {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (cmax : ∀ j, j ≠ a → f j ≤ f c) (W : Fin n) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (Wmin : ∀ j, j ≠ b → f W ≤ f j) (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W) (Wa : W ≠ a) (u : Fin n) (uc : u ≠ c) (au : G.Adj a u) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  obtain ⟨b1, b2, b3⟩ := h.blue
  obtain ⟨s1', s2', s3', s4'⟩ := h.sums
  have hy := h.hs
  have x0 := h.x0
  have co : ∀ i j, i ≠ j → ¬ G.Adj i j → Gᶜ.Adj i j := fun i j p q => cA.2 ⟨p, q⟩
  have F0 : ∀ i, 0 ≤ 1 - f i := fun i => sn (h.f01 i).2
  have ua := au.ne.symm
  have hAu : ∀ j, j ≠ c → G.Adj a j → (1 - f c) + (1 - f j) ≤ x - x*m := fun j jc aj => s1' ▸ nb2 G (fun j => 1 - f j) F0 a c j jc.symm h.hac aj
  have hal : 2*(1 - f c) ≤ x - x*m := by linarith [hAu u uc au, cmax u ua]
  have q0 : 0 ≤ x*m := (h.f01 d).1.trans h.bud.2
  have m0 : 0 ≤ m := nonneg_of_mul_nonneg_right q0 x0
  have h0 := rc0 h cmax
  obtain ⟨x1, hq, hq2⟩ := s4 x (x - x*m) (x*m) (1 - f c) x0 h.x2 (by ring) q0 (by linarith [h.bud.2]) hal
  have y1 : y ≤ 835/1000 := by linarith
  have hbW := s3' ▸ nb2 Gᶜ (fun j => 1 - g j) (fun i => sn (h.g01 i).2) c b W Wb.symm b3.symm (co _ _ Wc.symm cW)
  have hry : y*k ≤ y := by linarith [(h.g01 b).2, (h.g01 W).2]
  obtain ⟨Z, hZ, Zm⟩ := (Finset.univ.erase d).exists_min_image g ⟨a, Finset.mem_erase.2 ⟨n3, Finset.mem_univ _⟩⟩
  have Zmin : ∀ j, j ≠ d → g Z ≤ g j := fun j hj => Zm j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have Zd := (Finset.mem_erase.1 hZ).1
  have hga := s4' ▸ nb1 Gᶜ g (fun i => (h.g01 i).1) d a b2.symm
  have Za := Zmin a n3
  have rZ := lap_neg Gᶜ g Z
  rw [h.hg Z] at rZ
  have gZ0 := (h.g01 Z).1
  have key : 2 - y ≤ (3-y)*g Z := by
    by_cases cc : Z = a ∨ G.Adj c Z
    · have zz : ¬ G.Adj Z b ∧ ¬ G.Adj Z W := by
        by_cases e : Z = a
        · rw [e]; exact ⟨h.hab, aW⟩
        · exact redhi h cmax W Wb Wc Wd Wmin cW dW aW Wa hal hq Z e Zd (cc.resolve_left e)
      have Zb : Z ≠ b := by
        rintro rfl; rcases cc with e | e
        · exact n1 e.symm
        · exact h.hbc e.symm
      have ZW : Z ≠ W := by
        rintro rfl; rcases cc with e | e
        · exact Wa e
        · exact cW e
      by_cases e : Gᶜ.Adj Z d
      · have := nbL Gᶜ (fun j => g j - g Z) Z {d, b, W} (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro j (rfl | rfl | rfl); exacts [e, co _ _ Zb zz.1, co _ _ ZW zz.2])
          (fun j hj _ => sn (Zmin j (by rintro rfl; simp at hj)))
        rw [Finset.sum_insert (by simp [n5.symm, Wd.symm]), Finset.sum_pair Wb.symm, rZ, h.gd] at this
        linarith
      · have := nbL Gᶜ (fun j => g j - g Z) Z {b, W} (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro j (rfl | rfl); exacts [co _ _ Zb zz.1, co _ _ ZW zz.2])
          (fun j hj e' => sn (Zmin j (by rintro rfl; exact e e')))
        rw [Finset.sum_pair Wb.symm, rZ] at this
        linarith
    · exfalso
      push Not at cc
      by_cases e : Z = c
      · rw [e, h.gc] at Za; linarith
      have dZ : G.Adj d Z := (h.dom Z e Zd).resolve_left cc.2
      have bc := co _ _ (Ne.symm e) cc.2
      have := nbL Gᶜ (fun j => g j - g Z) Z {c} (by simp only [Finset.mem_singleton]; rintro j rfl; exact bc.symm)
        (fun j hj e' => sn (Zmin j (by rintro rfl; exact (cA.1 e').2 dZ.symm)))
      rw [Finset.sum_singleton, rZ, h.gc] at this
      have t := s3' ▸ nb1 Gᶜ (fun j => 1 - g j) (fun i => sn (h.g01 i).2) c Z bc
      nlinarith
  by_cases D : ∃ z, z ≠ a ∧ Gᶜ.Adj d z
  · obtain ⟨z, za, dz⟩ := D
    have := s4' ▸ nb2 Gᶜ g (fun i => (h.g01 i).1) d a z za.symm b2.symm dz
    exact s6 y (y*k) (g Z) y1 hry (by linarith [Zmin z dz.ne.symm]) key
  · push Not at D
    have ga : g a = y*k := by
      rw [← s4', Finset.sum_eq_single a (fun j _ ja => by rw [adj_zero (D j ja), zero_mul]) (fun e => absurd (Finset.mem_univ _) e), adj_one b2.symm, one_mul]
    have z53 : 53/100 ≤ g Z := by
      by_contra e; push Not at e; nlinarith
    have al22 : 22/100 ≤ 1 - f c := by
      by_contra e; push Not at e; nlinarith [h.bud.2, h.x2]
    have m45 : m ≤ 45/100 := by
      by_contra e; push Not at e; nlinarith
    have x2 := h.x2
    have ce := compl_entry G
    have r1 : 0 ≤ 1 - g a := sn (h.g01 a).2
    have cm : 1 - x + x*m + (1 - f c) - m ≤ f c - m := by linarith
    have pt := psum h (fun j ja jb jc jd => by
      rw [ce a j ja.symm, ce c j jc.symm]
      by_cases e1 : G.Adj a j
      · have := hAu j jc e1
        by_cases e2 : G.Adj c j
        · rw [adj_one e1, adj_one e2]
          have := mn r1 (by linarith : 0 ≤ f c - m)
          linarith
        · rw [adj_one e1, adj_zero e2]
          have := mn r1 (by linarith : 0 ≤ f j - m)
          have := mn m0 (sn (h.g01 j).2)
          linarith
      · by_cases e2 : G.Adj c j
        · rw [adj_zero e1, adj_one e2]
          have := s12 x y m (g a) (1 - f c) (g j) x2.le x1 hy.le m0 hq2 hal (by linarith) (z53.trans (Zmin j jd))
          linarith
        · rw [adj_zero e1, adj_zero e2]
          have := mn r1 (h.f01 j).1
          linarith) u ua (by rintro rfl; exact h.hab au) uc (by rintro rfl; exact h.had au)
    rw [ce a u ua.symm, ce c u uc.symm] at pt
    have hu := hAu u uc au
    refine s3 x y m (g a) (1 - f c) x2.le x1 hy.le m0 hq2 hal (by linarith) ?_
    by_cases e2 : G.Adj c u
    · rw [adj_one au, adj_one e2] at pt
      have := mr cm r1
      linarith
    · rw [adj_one au, adj_zero e2] at pt
      have := mr (by linarith : 1 - x + x*m + (1 - f c) - m ≤ f u - m) r1
      have := mn m0 (sn (h.g01 u).2)
      linarith
theorem c_A0 {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d) (n6 : (6:ℝ) ≤ n)
    (cmax : ∀ j, j ≠ a → f j ≤ f c) (W : Fin n) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (Wmin : ∀ j, j ≠ b → f W ≤ f j) (cW : ¬ G.Adj c W) (dW : G.Adj d W) (aW : ¬ G.Adj a W) (Wa : W ≠ a) (hA : ∀ j, G.Adj a j → j = c) (z : Fin n) (za : z ≠ a) (dz : Gᶜ.Adj d z) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n7⟩ := h.ne
  obtain ⟨b1, b2, b3⟩ := h.blue
  obtain ⟨s1', s2', s3', s4'⟩ := h.sums
  have hy := h.hs
  have x0 := h.x0
  have x2 := h.x2
  have co : ∀ i j, i ≠ j → ¬ G.Adj i j → Gᶜ.Adj i j := fun i j p q => cA.2 ⟨p, q⟩
  have hal : 1 - f c = x - x*m := by
    rw [← s1', Finset.sum_eq_single c (fun j _ jc => by rw [adj_zero (fun e => jc (hA j e)), zero_mul]) (fun e => absurd (Finset.mem_univ _) e), adj_one h.hac, one_mul]
  have q0 : 0 ≤ x*m := (h.f01 d).1.trans h.bud.2
  have m0 : 0 ≤ m := nonneg_of_mul_nonneg_right q0 x0
  have h0 := rc0 h cmax
  have de := h.bud.2
  have x38 : 38/100 ≤ x := by
    rw [hal] at h0
    by_contra e; push Not at e; nlinarith [mn (by linarith : 0 ≤ 2 - x) q0]
  have y38 : 38/100 ≤ y := x38.trans h.hxy
  have y104 : y ≤ 104/100 := by linarith
  have hbW := s3' ▸ nb2 Gᶜ (fun j => 1 - g j) (fun i => sn (h.g01 i).2) c b W Wb.symm b3.symm (co _ _ Wc.symm cW)
  have hga := s4' ▸ nb2 Gᶜ g (fun i => (h.g01 i).1) d a z za.symm b2.symm dz
  have ga0 := (h.g01 a).1
  have k0 : 0 ≤ k := nonneg_of_mul_nonneg_right (by linarith [(h.g01 z).1] : 0 ≤ y*k) (by linarith)
  have k1 : k ≤ 1 := by
    by_contra e; push Not at e
    nlinarith [(h.g01 b).2, (h.g01 W).2]
  have sg : ∑ j, g j = n*k := by
    have := lap_sum Gᶜ g
    simp only [h.hg] at this
    rw [← Finset.mul_sum] at this
    have e := (mul_eq_zero.1 this).resolve_left (by linarith)
    rw [Finset.sum_sub_distrib] at e
    simp at e
    linarith
  have hk : 3 - y + y*k ≤ n*k := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({b, c, W} : Finset (Fin n))) (f := g) (fun j _ _ => (h.g01 j).1)
    rw [Finset.sum_insert (by simp [n4, Wb.symm]), Finset.sum_pair Wc.symm, sg, h.gc] at this
    linarith
  have N1 : ((n:ℝ)-1-y)*(k - g a) = 1 - k := by
    have e := h.hg a
    unfold lap at e
    have e2 : ∑ j, adjacency Gᶜ a j * (g a - g j) = ∑ j, (g a - g j) - (g a - g c) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => adjacency Gᶜ a j * (g a - g j)) (Finset.mem_univ c), ← Finset.add_sum_erase Finset.univ (fun j => g a - g j) (Finset.mem_univ c),
        adj_zero (fun e => (cA.1 e).2 h.hac : ¬ Gᶜ.Adj a c), zero_mul, zero_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j hj => ?_
      have jc := (Finset.mem_erase.1 hj).1
      by_cases ja : j = a
      · rw [ja, sub_self, mul_zero]
      · rw [adj_one (co _ _ (Ne.symm ja) fun e => jc (hA j e)), one_mul]
    rw [e2, Finset.sum_sub_distrib, sg, h.gc] at e
    simp at e
    linarith
  have ks : 0 ≤ k - g a := by
    by_contra e; push Not at e; nlinarith
  have N2 : (5-y)*(k - g a) ≤ 1 - k := by
    rw [← N1]; exact mr (by linarith) ks
  obtain ⟨Z, hZ, Zm⟩ := ((Finset.univ.erase d).erase a).exists_min_image g ⟨z, Finset.mem_erase.2 ⟨za, Finset.mem_erase.2 ⟨dz.ne.symm, Finset.mem_univ _⟩⟩⟩
  have Zmin : ∀ j, j ≠ a → j ≠ d → g Z ≤ g j := fun j h1 h2 => Zm j (Finset.mem_erase.2 ⟨h1, Finset.mem_erase.2 ⟨h2, Finset.mem_univ _⟩⟩)
  have Za := (Finset.mem_erase.1 hZ).1
  have Zd := (Finset.mem_erase.1 (Finset.mem_erase.1 hZ).2).1
  have Zz := Zmin z za dz.ne.symm
  have rZ := lap_neg Gᶜ g Z
  rw [h.hg Z] at rZ
  have gZ0 := (h.g01 Z).1
  have hZe : g Z ≤ y*k - g a := by linarith
  by_cases Zc : Z = c
  · rw [Zc, h.gc] at hZe
    exact s7 y k (g a) _ y38 y104 k0 N2 rfl (by nlinarith)
  have aZ : ¬ G.Adj a Z := fun e => Zc (hA Z e)
  have bZa := co _ _ (Ne.symm Za) aZ
  by_cases cZ : G.Adj c Z
  swap
  · have dZ : G.Adj d Z := (h.dom Z Zc Zd).resolve_left cZ
    have := nbL Gᶜ (fun j => g j - g Z) Z {c, a} (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro j (rfl | rfl); exacts [(co _ _ (Ne.symm Zc) cZ).symm, bZa.symm])
      (fun j hj e' => sn (Zmin j (by rintro rfl; simp at hj) (by rintro rfl; exact (cA.1 e').2 dZ.symm)))
    rw [Finset.sum_pair n2.symm, rZ, h.gc] at this
    have := ml hZe (by linarith : 0 ≤ 2 - y)
    exact s7 y k (g a) _ y38 y104 k0 N2 rfl (by linarith)
  have Zb : Z ≠ b := by rintro rfl; exact h.hbc cZ.symm
  have ZW : Z ≠ W := by rintro rfl; exact cW cZ
  have rc := rc1 h cmax Z Za Zd cZ
  rw [hal] at rc
  have ce := compl_entry G
  by_cases bZ : G.Adj b Z
  · have := s2' ▸ nb2 G f (fun i => (h.f01 i).1) b d Z (Ne.symm Zd) h.hbd bZ
    obtain ⟨x1, hm⟩ := s10 x m x0 x2.le m0 (by linarith)
    have y1 : y ≤ 835/1000 := by linarith
    obtain ⟨-, ga2⟩ := s9 y k (g a) (y*k) (x1.trans h.hxy) y1 N2 rfl (by linarith)
    have hp : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → 0 ≤ m*(adjacency Gᶜ a j * (g j - g a) + adjacency Gᶜ c j * (1 - g j)) + (1 - g a)*(adjacency G c j * (f c - f j) - (m - f j)) := by
      intro j ja jb jc jd
      rw [ce a j ja.symm, ce c j jc.symm, adj_zero (fun e => jc (hA j e))]
      by_cases e2 : G.Adj c j
      · rw [adj_one e2]
        have := mn m0 (h.g01 j).1
        have := mn m0 (by linarith : 0 ≤ 1 - 2*g a)
        have := mn (by linarith : 0 ≤ 1 - g a) (by linarith : 0 ≤ f c - 2*m)
        linarith
      · rw [adj_zero e2]
        have := mn (by linarith : 0 ≤ 1 - g a) (h.f01 j).1
        linarith
    have pt := psum h hp W Wa Wb Wc Wd
    have pw := hp W Wa Wb Wc Wd
    have fc' : f c = 1 - x + x*m := by linarith
    rw [fc'] at pt pw
    exact s11 x y m (g a) x2.le y1 m0 ga2 hm (by linarith)
  by_cases wZ : G.Adj W Z
  · have rw' := rW h W Z Wmin dW Zd Zb wZ
    have wd := Wmin d n5.symm
    have x1 : 585/1000 ≤ x := by
      have : (3-x)*f W ≤ (3-x)*(x*m) := ml (by linarith) (by linarith)
      by_contra e; push Not at e; nlinarith
    have y1 : y ≤ 835/1000 := by linarith
    obtain ⟨hr, -⟩ := s9 y k (g a) (y*k) (x1.trans h.hxy) y1 N2 rfl (by linarith)
    have f01 := h.f01
    have g01 := h.g01
    have hg1 : g a + g Z ≤ y*k := by linarith
    have wz := Wmin Z Zb
    have key := path_gen2 G x y f g m k a b c d Z W h.fa h.fb h.hf h.gc h.gd h.hg h.hab h.hcd h.hac h.hbd h.had h.hbc Za Zb Zc Zd Wa Wb Wc Wd ZW cW dW aW
      0 0 1 _ 1 _ (adj_zero aZ) (adj_zero bZ) (adj_one cZ) rfl (adj_one wZ.symm) rfl
      (-2) (-2) 2 0 0 (-2) (-85/100) (425/1000) 2 0 (-8/10) (425/1000) (fun j ja jb jc jd jT jW => by
        rw [adj_zero (fun e => jc (hA j e) : ¬ G.Adj a j)]
        exact phi_Z x y (x*m) (y*k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _)
          x1 x2.le hy.le h.hxy hal q0 de (cmax Z Za) wd wz (f01 W).1 ga0 gZ0 (g01 b).2 (g01 W).2 (Zmin b n1.symm n5) (Zmin W Wa Wd) hg1 hbW hr
          (cmax j ja) (Wmin j jb) (Zmin j ja jd) (g01 j).2)
    have tt := tot_Z x y (x*m) (y*k) (f c) (f d) (f Z) (f W) (g a) (g b) (g Z) (g W) (adjacency G d Z) (adjacency G b W) (a01 _ _ _) (a01 _ _ _)
          x1 x2.le hy.le h.hxy hal q0 de (cmax Z Za) wd wz (f01 W).1 ga0 gZ0 (g01 b).2 (g01 W).2 (Zmin b n1.symm n5) (Zmin W Wa Wd) hg1 hbW hr
    linarith
  · have c1 := co _ _ Zb fun e => bZ e.symm
    have c2 := co _ _ ZW fun e => wZ e.symm
    have hh := ml hZe (by linarith : 0 ≤ 4 - y)
    have : g a + g b + g W ≤ y*k + (4-y)*g Z := by
      by_cases e : Gᶜ.Adj Z d
      · have := nbL Gᶜ (fun j => g j - g Z) Z {d, a, b, W} (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro j (rfl | rfl | rfl | rfl); exacts [e, bZa.symm, c1, c2])
          (fun j hj _ => sn (Zmin j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)))
        rw [Finset.sum_insert (by simp [n3.symm, n5.symm, Wd.symm]), Finset.sum_insert (by simp [n1, Wa.symm]), Finset.sum_pair Wb.symm, rZ, h.gd] at this
        linarith
      · have := nbL Gᶜ (fun j => g j - g Z) Z {a, b, W} (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro j (rfl | rfl | rfl); exacts [bZa.symm, c1, c2])
          (fun j hj e' => sn (Zmin j (by rintro rfl; simp at hj) (by rintro rfl; exact e e')))
        rw [Finset.sum_insert (by simp [n1, Wa.symm]), Finset.sum_pair Wb.symm, rZ] at this
        linarith
    exact s8 n y k (g a) _ n6 y38 y104 k0 k1 N1 rfl hk (by linarith)
theorem rest_c {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (n6 : (6:ℝ) ≤ n) (cmax : ∀ j, j ≠ a → f j ≤ f c) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n7⟩ := h.ne
  obtain ⟨s1', s2', s3', s4'⟩ := h.sums
  obtain ⟨hal, hde⟩ := h.bud
  have x2 := h.x2
  have h0 := rc0 h cmax
  obtain ⟨W, hW, Wm⟩ := (Finset.univ.erase b).exists_min_image f ⟨d, Finset.mem_erase.2 ⟨n5.symm, Finset.mem_univ _⟩⟩
  have Wmin : ∀ j, j ≠ b → f W ≤ f j := fun j hj => Wm j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have Wb := (Finset.mem_erase.1 hW).1
  rcases le_or_gt (f d) (f W) with w | w
  · have h1 := rc0 h.flip (fun j hj => by linarith [Wmin j hj])
    refine s1 x (x - x*m) (x*m) (1 - f c) (f d) x2 (by ring) hal hde (by linarith) (by linarith) ?_
    rcases h.eAB with ⟨j, jc, e⟩ | ⟨j, jd, e⟩
    · have := s1' ▸ nb2 G (fun j => 1 - f j) (fun i => sn (h.f01 i).2) a c j jc.symm h.hac e
      exact Or.inl (by linarith [cmax j e.ne.symm])
    · have := s2' ▸ nb2 G f (fun i => (h.f01 i).1) b d j jd.symm h.hbd e
      exact Or.inr (by linarith [Wmin j e.ne.symm])
  have Wd : W ≠ d := by rintro rfl; exact lt_irrefl _ w
  have Wa : W ≠ a := by rintro rfl; have := h.fa; linarith [(h.f01 d).2]
  by_cases cW : G.Adj c W
  · obtain ⟨bW, u1, u2⟩ := Sd_facts h.flip W Wb (fun j hj => by linarith [Wmin j hj]) cW (by linarith)
    have := s2' ▸ nb2 G f (fun i => (h.f01 i).1) b d W Wd.symm h.hbd bW
    exact s2 x (x - x*m) (x*m) (1 - f c) (f d) (f W) x2 (by ring) hal (by linarith) this (by linarith [rc1 h cmax W Wa Wd cW]) (by linarith)
  have Wc : W ≠ c := by rintro rfl; linarith
  have dW : G.Adj d W := (h.dom W Wc Wd).resolve_left cW
  have aW : ¬ G.Adj a W := fun e => by
    have := s1' ▸ nb1 G (fun j => 1 - f j) (fun i => sn (h.f01 i).2) a W e
    linarith
  by_cases A : ∃ j, j ≠ c ∧ G.Adj a j
  · obtain ⟨u, uc, au⟩ := A
    exact c_A1 h cmax W Wb Wc Wd Wmin cW dW aW Wa u uc au
  · obtain ⟨z, za, dz⟩ := h.eAD.resolve_left A
    push Not at A
    exact c_A0 h n6 cmax W Wb Wc Wd Wmin cW dW aW Wa (fun j e => by_contra fun q => A j q e) z za dz
theorem phi_S0 (x y q r Aa Ab Ac Ad AT AW fc fd fT fW ga gb gT gW F X : ℝ)
    (ha : Aa = 0 ∨ Aa = 1) (hb : Ab = 0 ∨ Ab = 1) (hc : Ac = 0 ∨ Ac = 1) (hd : Ad = 0 ∨ Ad = 1) (hT : AT = 0 ∨ AT = 1) (hW : AW = 0 ∨ AW = 1)
    (hab : Aa + Ab ≤ 1) (hcd : 1 ≤ Ac + Ad) (x1 : 585/1000 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y) (hq : q ≤ 261/1000)
    (hal : (1 - fc) + (1 - fT) ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 7753/10000) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gT1 : gT ≤ 1) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga ≤ r) (hg2 : (1 - gb) + (1 - gW) + (1 - gT) ≤ y - r)
    (F1 : F ≤ fT) (F2 : fW ≤ F) (X0 : 0 ≤ X) (X1 : X ≤ 1) :
    0 ≤ 2 * (Aa * (1 - F)) + (-2) * (Ab * (0 - F)) + (1314/1000) * (Ac * (fc - F)) + (-1039/1000) * (Ad * (fd - F)) + 2 * (AT * (fT - F)) + (-2) * (AW * (fW - F))
      + (-2) * ((1 - Aa) * (ga - X)) + (1019/1000) * ((1 - Ab) * (gb - X)) + 2 * ((1 - Ac) * (1 - X)) + (-2) * ((1 - Ad) * (0 - X)) + (1019/1000) * ((1 - AT) * (gT - X)) + (1019/1000) * ((1 - AW) * (gW - X)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases hT with rfl | rfl <;> rcases hW with rfl | rfl <;> linarith
theorem phi_S1 (x y q r Aa Ab Ac Ad AT AW fc fd fT fW ga gb gT gW F X : ℝ)
    (ha : Aa = 0 ∨ Aa = 1) (hb : Ab = 0 ∨ Ab = 1) (hc : Ac = 0 ∨ Ac = 1) (hd : Ad = 0 ∨ Ad = 1) (hT : AT = 0 ∨ AT = 1) (hW : AW = 0 ∨ AW = 1)
    (hab : Aa + Ab ≤ 1) (hcd : 1 ≤ Ac + Ad) (x1 : 585/1000 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y) (hq : q ≤ 261/1000)
    (hal : (1 - fc) + (1 - fT) ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 7753/10000) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gT1 : gT ≤ 1) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r)
    (F1 : F ≤ fT) (F2 : fW ≤ F) (X0 : 0 ≤ X) (X1 : X ≤ 1) :
    0 ≤ 2 * (Aa * (1 - F)) + (-2) * (Ab * (0 - F)) + 2 * (Ac * (fc - F)) + (-922/1000) * (Ad * (fd - F)) + 2 * (AT * (fT - F)) + (-2) * (AW * (fW - F))
      + (-1319/1000) * ((1 - Aa) * (ga - X)) + (775/1000) * ((1 - Ab) * (gb - X)) + 2 * ((1 - Ac) * (1 - X)) + (-2) * ((1 - Ad) * (0 - X)) + 0 * ((1 - AT) * (gT - X)) + (775/1000) * ((1 - AW) * (gW - X)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases hT with rfl | rfl <;> rcases hW with rfl | rfl <;> linarith
theorem sd_x (x q fT : ℝ) (x2 : x < 71/100) (q0 : 0 ≤ q) (h1 : (2-x)*fT ≤ 1) (h2 : 2*(1-fT) ≤ x - q) : 585/1000 ≤ x ∧ q ≤ 261/1000 ∧ fT ≤ 7753/10000 := by
  have e3 : fT ≤ 7753/10000 := by
    by_contra r; push Not at r; nlinarith
  refine ⟨?_, by linarith, e3⟩
  by_contra r; push Not at r
  nlinarith
theorem tot_S0 (x y q r fc fd fT fW ga gb gT gW tw wb : ℝ) (htw : tw = 0 ∨ tw = 1) (hwb : wb = 0 ∨ wb = 1) (x1 : 585/1000 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y) (hq : q ≤ 261/1000)
    (hal : (1 - fc) + (1 - fT) ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 7753/10000) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gT1 : gT ≤ 1) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga ≤ r) (hg2 : (1 - gb) + (1 - gW) + (1 - gT) ≤ y - r) :
    2 * (x*1 - q - (1 - fc) - 1 * (1 - fT)) + (-2) * (x*0 - q + fd + 0 * fT + wb * fW)
      + (1314/1000) * (x*fc - q - (fc - 1) - (fc - fd) - 0 * (fc - fT)) + (-1039/1000) * (x*fd - q - fd - (fd - fc) - 1 * (fd - fT) - (fd - fW))
      + 2 * (x*fT - q - 0 * (fT - fc) - 1 * (fT - fd) - 0 * fT - 1 * (fT - 1) - tw * (fT - fW))
      + (-2) * (x*fW - q - (fW - fd) - wb * fW - tw * (fW - fT))
      + (-2) * (y*ga - r - (ga - gb) - ga - (1 - 1) * (ga - gT) - (ga - gW))
      + (1019/1000) * (y*gb - r - (gb - ga) - (gb - 1) - (1 - 0) * (gb - gT) - (1 - wb) * (gb - gW))
      + 2 * (y*1 - r - (1 - gb) - (1 - 0) * (1 - gT) - (1 - gW)) + (-2) * (y*0 - r + ga + (1 - 1) * gT)
      + (1019/1000) * (y*gT - r - (1 - 1) * (gT - ga) - (1 - 0) * (gT - gb) - (1 - 0) * (gT - 1) - (1 - 1) * gT - (1 - tw) * (gT - gW))
      + (1019/1000) * (y*gW - r - (gW - ga) - (1 - wb) * (gW - gb) - (gW - 1) - (1 - tw) * (gW - gT)) < 0 := by
  have x0 : 0 ≤ x := by linarith
  rcases htw with rfl | rfl <;> rcases hwb with rfl | rfl
  · linarith [mn x0 (sn hs), mn x0 (sn h1), mn x0 (sn h3), mn x0 h4, mn x0 (sn gT1), mn x0 (sn gb1), mn x0 (sn gW1), mn x0 (sn hg1), mn x0 (sn hg2), mn (sn x1) (sn x1), mn (sn x1) h4, mn (sn x2) (sn hal), mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn gT1), mn (sn hs) (sn gb1), mn (sn hs) (sn gW1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde)]
  · linarith [mn x0 (sn hs), mn x0 (sn h1), mn x0 (sn h3), mn x0 h4, mn x0 (sn gT1), mn x0 (sn gb1), mn x0 (sn gW1), mn x0 (sn hg1), mn x0 (sn hg2), mn (sn x1) (sn x1), mn (sn x1) h4, mn (sn x2) (sn hal), mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn gT1), mn (sn hs) (sn gb1), mn (sn hs) (sn gW1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde)]
  · linarith [mn x0 (sn hs), mn x0 (sn h3), mn x0 (sn hg1), mn x0 (sn hg2), mn (sn x2) (sn hq), mn (sn x2) (sn hal), mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn h2), mn (sn hs) (sn gT1), mn (sn hs) (sn gb1), mn (sn hs) (sn gW1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) (sn h2), mn (sn hxy) ga0]
  · linarith [mn x0 (sn hs), mn x0 (sn h3), mn x0 (sn hg1), mn x0 (sn hg2), mn (sn x2) (sn hq), mn (sn x2) (sn hal), mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn h2), mn (sn hs) (sn gT1), mn (sn hs) (sn gb1), mn (sn hs) (sn gW1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) (sn h2), mn (sn hxy) ga0]
theorem tot_S1 (x y q r fc fd fT fW ga gb gT gW tw wb : ℝ) (htw : tw = 0 ∨ tw = 1) (hwb : wb = 0 ∨ wb = 1) (x1 : 585/1000 ≤ x) (x2 : x ≤ 71/100) (hs : x + y ≤ 142/100) (hxy : x ≤ y) (hq : q ≤ 261/1000)
    (hal : (1 - fc) + (1 - fT) ≤ x - q) (hde : fd ≤ q) (h1 : fc ≤ fT) (h2 : fW ≤ fd) (h3 : fT ≤ 7753/10000) (h4 : 0 ≤ fW)
    (ga0 : 0 ≤ ga) (gT0 : 0 ≤ gT) (gT1 : gT ≤ 1) (gb1 : gb ≤ 1) (gW1 : gW ≤ 1) (hg1 : ga ≤ r) (hg2 : (1 - gb) + (1 - gW) ≤ y - r) :
    2 * (x*1 - q - (1 - fc) - 1 * (1 - fT)) + (-2) * (x*0 - q + fd + 0 * fT + wb * fW)
      + 2 * (x*fc - q - (fc - 1) - (fc - fd) - 1 * (fc - fT)) + (-922/1000) * (x*fd - q - fd - (fd - fc) - 1 * (fd - fT) - (fd - fW))
      + 2 * (x*fT - q - 1 * (fT - fc) - 1 * (fT - fd) - 0 * fT - 1 * (fT - 1) - tw * (fT - fW))
      + (-2) * (x*fW - q - (fW - fd) - wb * fW - tw * (fW - fT))
      + (-1319/1000) * (y*ga - r - (ga - gb) - ga - (1 - 1) * (ga - gT) - (ga - gW))
      + (775/1000) * (y*gb - r - (gb - ga) - (gb - 1) - (1 - 0) * (gb - gT) - (1 - wb) * (gb - gW))
      + 2 * (y*1 - r - (1 - gb) - (1 - 1) * (1 - gT) - (1 - gW)) + (-2) * (y*0 - r + ga + (1 - 1) * gT)
      + 0 * (y*gT - r - (1 - 1) * (gT - ga) - (1 - 0) * (gT - gb) - (1 - 1) * (gT - 1) - (1 - 1) * gT - (1 - tw) * (gT - gW))
      + (775/1000) * (y*gW - r - (gW - ga) - (1 - wb) * (gW - gb) - (gW - 1) - (1 - tw) * (gW - gT)) < 0 := by
  have x0 : 0 ≤ x := by linarith
  rcases htw with rfl | rfl <;> rcases hwb with rfl | rfl
  · linarith [mn x0 (sn hq), mn x0 h4, mn (sn x1) h4, mn (sn x2) (sn x2), mn (sn x2) (sn hal), mn (sn x2) (sn h2), mn (sn x2) (sn gW1), mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn gb1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) ga0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
  · linarith [mn x0 (sn hq), mn x0 h4, mn (sn x1) h4, mn (sn x2) (sn x2), mn (sn x2) (sn hal), mn (sn x2) (sn h2), mn (sn x2) (sn gW1), mn (sn hs) (sn hs), mn (sn hs) (sn hde), mn (sn hs) (sn gb1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hde), mn (sn hxy) ga0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
  · linarith [mn (sn x2) (sn x2), mn (sn x2) (sn hal), mn (sn x2) (sn h2), mn (sn x2) (sn gW1), mn (sn hs) (sn hs), mn (sn hs) (sn hq), mn (sn hs) (sn hde), mn (sn hs) (sn gb1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hq), mn (sn hxy) (sn hde), mn (sn hxy) ga0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
  · linarith [mn (sn x2) (sn x2), mn (sn x2) (sn hal), mn (sn x2) (sn h2), mn (sn x2) (sn gW1), mn (sn hs) (sn hs), mn (sn hs) (sn hq), mn (sn hs) (sn hde), mn (sn hs) (sn gb1), mn (sn hs) (sn hg1), mn (sn hs) (sn hg2), mn (sn hxy) (sn hxy), mn (sn hxy) (sn hq), mn (sn hxy) (sn hde), mn (sn hxy) ga0, mn (sn hxy) (sn gb1), mn (sn hxy) (sn gW1)]
theorem nb3 {n : ℕ} (G : SimpleGraph (Fin n)) (F : Fin n → ℝ) (F0 : ∀ i, 0 ≤ F i) (i u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : G.Adj i u) (hv : G.Adj i v) (hw : G.Adj i w) :
    F u + F v + F w ≤ ∑ j, adjacency G i j * F j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hvw.symm, Finset.mem_erase.2 ⟨huw.symm, Finset.mem_univ w⟩⟩), adj_one hu, adj_one hv, adj_one hw]
  have := Finset.sum_nonneg (s := ((Finset.univ.erase u).erase v).erase w) fun j _ => mn (adj_nonneg G i j) (F0 j)
  linarith
theorem rest_Sd1 {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (T W : Fin n) (Ta : T ≠ a) (Wb : W ≠ b) (Wc : W ≠ c) (Wd : W ≠ d) (Tmax : ∀ j, j ≠ a → f j ≤ f T) (Wmin : ∀ j, j ≠ b → f W ≤ f j)
    (dT : G.Adj d T) (hT : f c < f T) (cW : ¬ G.Adj c W) : False := by
  obtain ⟨aT, t1, t2⟩ := Sd_facts h T Ta Tmax dT hT
  obtain ⟨s1, s2, s3, s4⟩ := h.sums
  obtain ⟨hal0, hde⟩ := h.bud
  have x2 := h.x2
  obtain ⟨x1, hq, t3⟩ := sd_x x (x*m) (f T) x2 ((h.f01 d).1.trans hde) t1 t2
  have hal := s1 ▸ nb2 G (fun j => 1 - f j) (fun i => sn (h.f01 i).2) a c T (by rintro rfl; exact lt_irrefl _ hT) h.hac aT
  have wd := Wmin d h.hbd.ne.symm
  have Tc : T ≠ c := by rintro rfl; exact lt_irrefl _ hT
  have Td : T ≠ d := dT.ne.symm
  have Tb : T ≠ b := by rintro rfl; exact h.hab aT
  have TW : T ≠ W := by rintro rfl; linarith
  have Wa : W ≠ a := by rintro rfl; exact cW h.hac.symm
  have dW : G.Adj d W := (h.dom W Wc Wd).resolve_left cW
  have aW : ¬ G.Adj a W := fun e => by
    have := s1 ▸ nb1 G (fun j => 1 - f j) (fun i => sn (h.f01 i).2) a W e
    linarith
  have bT : ¬ G.Adj b T := fun e => h.hab' T ⟨aT, e⟩
  have co : ∀ i j, i ≠ j → ¬ G.Adj i j → Gᶜ.Adj i j := fun i j p q => cA.2 ⟨p, q⟩
  have hg1 := s4 ▸ nb1 Gᶜ g (fun i => (h.g01 i).1) d a (co _ _ (by rintro rfl; exact h.hab h.hbd.symm) fun e => h.had e.symm)
  have cb := co c b (by rintro rfl; exact h.hab h.hac) fun e => h.hbc e.symm
  have f01 := h.f01
  have g01 := h.g01
  have gen := path_gen2 G x y f g m k a b c d T W h.fa h.fb h.hf h.gc h.gd h.hg h.hab h.hcd h.hac h.hbd h.had h.hbc Ta Tb Tc Td Wa Wb Wc Wd TW cW dW aW
  by_cases cT : G.Adj c T
  · have hg2 := s3 ▸ nb2 Gᶜ (fun j => 1 - g j) (fun i => sn (h.g01 i).2) c b W Wb.symm cb (co _ _ Wc.symm cW)
    have key := gen 1 0 1 1 _ _ (adj_one aT) (adj_zero bT) (adj_one cT) (adj_one dT) rfl rfl
      2 (-2) 2 (-922/1000) 2 (-2) (-1319/1000) (775/1000) 2 (-2) 0 (775/1000) (fun j ja jb jc jd jT jW =>
      phi_S1 x y (x*m) (y*k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _)
        (a11 G a b j (h.hab' j)) (a12 G c d j (h.dom j jc jd)) x1 x2.le h.hs.le h.hxy hq hal hde (Tmax c h.hac.ne.symm) wd t3 (f01 W).1
        (g01 a).1 (g01 T).1 (g01 T).2 (g01 b).2 (g01 W).2 hg1 hg2 (Tmax j ja) (Wmin j jb) (g01 j).1 (g01 j).2)
    have tt := tot_S1 x y (x*m) (y*k) (f c) (f d) (f T) (f W) (g a) (g b) (g T) (g W) (adjacency G T W) (adjacency G b W) (a01 _ _ _) (a01 _ _ _) x1 x2.le h.hs.le h.hxy hq
      hal hde (Tmax c h.hac.ne.symm) wd t3 (f01 W).1 (g01 a).1 (g01 T).1 (g01 T).2 (g01 b).2 (g01 W).2 hg1 hg2
    linarith
  · have hg2 := s3 ▸ nb3 Gᶜ (fun j => 1 - g j) (fun i => sn (h.g01 i).2) c b W T Wb.symm Tb.symm TW.symm cb (co _ _ Wc.symm cW) (co _ _ Tc.symm cT)
    have key := gen 1 0 0 1 _ _ (adj_one aT) (adj_zero bT) (adj_zero cT) (adj_one dT) rfl rfl
      2 (-2) (1314/1000) (-1039/1000) 2 (-2) (-2) (1019/1000) 2 (-2) (1019/1000) (1019/1000) (fun j ja jb jc jd jT jW =>
      phi_S0 x y (x*m) (y*k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _) (a01 _ _ _)
        (a11 G a b j (h.hab' j)) (a12 G c d j (h.dom j jc jd)) x1 x2.le h.hs.le h.hxy hq hal hde (Tmax c h.hac.ne.symm) wd t3 (f01 W).1
        (g01 a).1 (g01 T).1 (g01 T).2 (g01 b).2 (g01 W).2 hg1 hg2 (Tmax j ja) (Wmin j jb) (g01 j).1 (g01 j).2)
    have tt := tot_S0 x y (x*m) (y*k) (f c) (f d) (f T) (f W) (g a) (g b) (g T) (g W) (adjacency G T W) (adjacency G b W) (a01 _ _ _) (a01 _ _ _) x1 x2.le h.hs.le h.hxy hq
      hal hde (Tmax c h.hac.ne.symm) wd t3 (f01 W).1 (g01 a).1 (g01 T).1 (g01 T).2 (g01 b).2 (g01 W).2 hg1 hg2
    linarith
theorem rest_Sd {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (T W : Fin n) (Ta : T ≠ a) (Wb : W ≠ b) (Tmax : ∀ j, j ≠ a → f j ≤ f T) (Wmin : ∀ j, j ≠ b → f W ≤ f j)
    (dT : G.Adj d T) (hT : f c < f T) (hW : f W < f d) : False := by
  by_cases cW : G.Adj c W
  · obtain ⟨-, t1, t2⟩ := Sd_facts h T Ta Tmax dT hT
    obtain ⟨-, u1, u2⟩ := Sd_facts h.flip W Wb (fun j hj => by linarith [Wmin j hj]) cW (by linarith)
    have x0 := h.x0
    have x2 := h.x2
    nlinarith
  · have := h.bud
    have x2 := h.x2
    exact rest_Sd1 h T W Ta Wb (by rintro rfl; linarith) (by rintro rfl; exact lt_irrefl _ hW) Tmax Wmin dT hT cW
theorem rest_all {n : ℕ} {G : SimpleGraph (Fin n)} {x y : ℝ} {f g : Fin n → ℝ} {m k : ℝ} {a b c d : Fin n} (h : Cfg G x y f g m k a b c d)
    (n6 : (6:ℝ) ≤ n) : False := by
  obtain ⟨hal, hde⟩ := h.bud
  have x2 := h.x2
  obtain ⟨T, hT, Tm⟩ := (Finset.univ.erase a).exists_max_image f ⟨c, Finset.mem_erase.2 ⟨h.hac.ne.symm, Finset.mem_univ _⟩⟩
  obtain ⟨W, hW, Wm⟩ := (Finset.univ.erase b).exists_min_image f ⟨d, Finset.mem_erase.2 ⟨h.hbd.ne.symm, Finset.mem_univ _⟩⟩
  have Tmax : ∀ j, j ≠ a → f j ≤ f T := fun j hj => Tm j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have Wmin : ∀ j, j ≠ b → f W ≤ f j := fun j hj => Wm j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have Ta := (Finset.mem_erase.1 hT).1
  have Wb := (Finset.mem_erase.1 hW).1
  have Tmax' : ∀ j, j ≠ a → 1 - f T ≤ 1 - f j := fun j hj => by linarith [Tmax j hj]
  have Wmin' : ∀ j, j ≠ b → 1 - f j ≤ 1 - f W := fun j hj => by linarith [Wmin j hj]
  rcases le_or_gt (f T) (f c) with t | t
  · exact rest_c h n6 fun j hj => (Tmax j hj).trans t
  rcases le_or_gt (f d) (f W) with w | w
  · exact rest_c h.flip n6 fun j hj => by linarith [Wmin j hj]
  by_cases dT : G.Adj d T
  · exact rest_Sd h T W Ta Wb Tmax Wmin dT t w
  by_cases cW : G.Adj c W
  · exact rest_Sd h.flip W T Wb Ta Wmin' Tmax' cW (by linarith) (by linarith)
  exact rest_TW h T W Ta (by rintro rfl; exact lt_irrefl _ t) (by rintro rfl; linarith) Wb (by rintro rfl; linarith) (by rintro rfl; exact lt_irrefl _ w)
    Tmax Wmin dT cW
theorem core_path_rest {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ DoubleLeaf G) (h2 : ¬ DoubleLeaf Gᶜ) (x y : ℝ) (hx : x = algebraicConnectivity (by omega) G)
    (hy : y = algebraicConnectivity (by omega) Gᶜ) (hxy : x ≤ y) (hs : x + y < 142/100) (t : ℝ) (t0 : 0 < t) (t1 : t < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hst : x + y < 1 + t)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m)) (fm : ∑ i, f i = n * m)
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k)) (gm : ∑ i, g i = n * k)
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c)
    (hl : ¬ ((∀ j, G.Adj a j → j = c) ∧ (∀ j, G.Adj b j → j = d)))
    (hl2 : ¬ ((∀ j, Gᶜ.Adj c j → j = b) ∧ (∀ j, Gᶜ.Adj d j → j = a))) : False := by
  have n6 : (6:ℝ) ≤ n := path_small G h1 h2 a b c d (by intro e; rw [e, fb] at fa; norm_num at fa) hab hab' hcd dom hac hbd had hbc hl hl2
  have x0 : 0 < x := by rw [hx]; exact (spec (by omega) G hG).1
  have ds : ∀ (H : SimpleGraph (Fin n)) (l w h : Fin n), H.Adj l w → ¬ H.Adj l h → l ≠ h → w ≠ h → ¬ DoubleLeaf H →
      (∃ j, j ≠ w ∧ H.Adj l j) ∨ (∃ j, j ≠ l ∧ Hᶜ.Adj h j) := by
    intro H l w h e1 e2 e3 e4 e5
    by_contra q
    push Not at q
    obtain ⟨q1, q2⟩ := q
    refine e5 ⟨l, w, h, e1.ne, e3, e4, fun z => ⟨⟨fun k => ?_, fun k => k ▸ e1⟩, ⟨fun k => ⟨k.ne.symm, fun e => e2 (e ▸ k).symm⟩, fun k => ?_⟩⟩⟩
    · by_contra zw; exact q1 z zw k
    · by_contra r; exact q2 z k.2 (cA.2 ⟨k.1.symm, r⟩)
  have nn : ¬ DoubleLeaf Gᶜ := h2
  have n1 : a ≠ b := by intro e; rw [e, fb] at fa; norm_num at fa
  have n3 : b ≠ c := by rintro rfl; exact hab hac
  have n4 : a ≠ d := by rintro rfl; exact hab hbd.symm
  have cb : Gᶜ.Adj c b := cA.2 ⟨n3.symm, fun e => hbc e.symm⟩
  have da : Gᶜ.Adj d a := cA.2 ⟨n4.symm, fun e => had e.symm⟩
  have ca : ¬ Gᶜ.Adj c a := fun e => (cA.1 e).2 hac.symm
  have db : ¬ Gᶜ.Adj d b := fun e => (cA.1 e).2 hbd.symm
  have eAC := ds Gᶜ c b a cb ca hac.ne.symm n1.symm h2
  have eBD := ds Gᶜ d a b da db hbd.ne.symm n1 h2
  rw [compl_compl] at eAC eBD
  exact rest_all (G := G) (x := x) (y := y) (f := f) (g := g) (m := m) (k := k) (a := a) (b := b) (c := c) (d := d)
    { x0 := x0, x2 := by linarith, hs := hs, hxy := hxy, fa := fa, fb := fb, f01 := f01, hf := hf, gc := gc, gd := gd, g01 := g01, hg := hg
      hab := hab, hab' := hab', hcd := hcd, dom := dom, hac := hac, hbd := hbd, had := had, hbc := hbc
      eAB := by
        by_contra q
        push Not at q
        exact hl ⟨fun j r => by_contra fun e => q.1 j e r, fun j r => by_contra fun e => q.2 j e r⟩
      eCD := by
        by_contra q
        push Not at q
        exact hl2 ⟨fun j r => by_contra fun e => q.1 j e r, fun j r => by_contra fun e => q.2 j e r⟩
      eAD := ds G a c d hac had n4 hcd.ne h1
      eBC := ds G b d c hbd hbc n3 hcd.ne.symm h1
      eAC := eAC.symm.imp (fun ⟨j, p, q⟩ => ⟨j, p, q⟩) (fun ⟨j, p, q⟩ => ⟨j, p, q⟩)
      eBD := eBD.symm.imp (fun ⟨j, p, q⟩ => ⟨j, p, q⟩) (fun ⟨j, p, q⟩ => ⟨j, p, q⟩) } n6
theorem core_path {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ DoubleLeaf G) (h2 : ¬ DoubleLeaf Gᶜ) (x y : ℝ) (hx : x = algebraicConnectivity (by omega) G)
    (hy : y = algebraicConnectivity (by omega) Gᶜ) (hxy : x ≤ y) (hs : x + y < 142/100) (t : ℝ) (t0 : 0 < t) (t1 : t < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hst : x + y < 1 + t)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m)) (fm : ∑ i, f i = n * m)
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k)) (gm : ∑ i, g i = n * k)
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) : False := by
  classical
  by_cases hl : (∀ j, G.Adj a j → j = c) ∧ (∀ j, G.Adj b j → j = d)
  · have la : ∀ j, G.Adj a j ↔ j = c := fun j => ⟨hl.1 j, fun e => e ▸ hac⟩
    have lb : ∀ j, G.Adj b j ↔ j = d := fun j => ⟨hl.2 j, fun e => e ▸ hbd⟩
    have n1 : a ≠ b := by intro e; rw [e, fb] at fa; norm_num at fa
    have n2 : a ≠ c := hac.ne
    have n3 : b ≠ c := by rintro rfl; exact hab hac
    have n4 : a ≠ d := by rintro rfl; exact hab hbd.symm
    have n5 : b ≠ d := hbd.ne
    have n6 : c ≠ d := hcd.ne
    have mE : ∀ j, j ∈ (cell a b c).erase d ↔ j ≠ d ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
      intro j; rw [Finset.mem_erase, mem_cell]
    have hu : ∃ u ∈ (cell a b c).erase d, Gᶜ.Adj c u := by
      by_contra hcon
      push Not at hcon
      apply h1
      refine ⟨b, d, c, n5, n3, n6.symm, fun z => ⟨lb z, fun k => ⟨k.ne.symm, fun e => hbc (e ▸ k).symm⟩, fun k => ?_⟩⟩
      by_cases za : z = a
      · rw [za]; exact hac.symm
      by_cases zd : z = d
      · rw [zd]; exact hcd
      by_contra e
      exact hcon z ((mE z).2 ⟨zd, za, k.2, k.1⟩) (cA.2 ⟨k.1.symm, e⟩)
    have hv : ∃ v ∈ (cell a b c).erase d, Gᶜ.Adj d v := by
      by_contra hcon
      push Not at hcon
      apply h1
      refine ⟨a, c, d, n2, n4, n6, fun z => ⟨la z, fun k => ⟨k.ne.symm, fun e => had (e ▸ k).symm⟩, fun k => ?_⟩⟩
      by_cases zb : z = b
      · rw [zb]; exact hbd.symm
      by_cases zc : z = c
      · rw [zc]; exact hcd.symm
      by_contra e
      exact hcon z ((mE z).2 ⟨k.1, k.2, zb, zc⟩) (cA.2 ⟨k.1.symm, e⟩)
    obtain ⟨u, u1, u2⟩ := hu
    obtain ⟨v, v1, v2⟩ := hv
    have huv : u ≠ v := by
      rintro rfl
      have := (mE u).1 u1
      rcases dom u this.2.2.2 this.1 with e | e
      · exact (cA.1 u2).2 e
      · exact (cA.1 v2).2 e
    have x0 : 0 < x := by rw [hx]; exact (spec (by omega) G hG).1
    have n6' : (6:ℝ) ≤ n := by
      have := split5 n1 n2 n3 n4 n5 n6 (fun _ => (1:ℝ))
      have c2 : 2 ≤ ((cell a b c).erase d).card := by
        rw [← Finset.card_pair huv]
        exact Finset.card_le_card (Finset.insert_subset u1 (Finset.singleton_subset_iff.2 v1))
      have c2' : (2:ℝ) ≤ ((cell a b c).erase d).card := by exact_mod_cast c2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      linarith
    have r1 := leaves_red G x m f a b c d n1 n2 n3 n4 n5 n6 fa fb f01 hf hcd la lb
    obtain ⟨r2, r3⟩ := leaves_blue G y k g a b c d u v n1 n2 n3 n4 n5 n6 gc gd g01 hg (by linarith) gm hgy la lb u1 v1 u2 v2 huv
    exact leaves_scalar n x y t _ n6' x0 (by linarith) t0 t1 ht hst r1 r2 r3
  by_cases hl2 : (∀ j, Gᶜ.Adj c j → j = b) ∧ (∀ j, Gᶜ.Adj d j → j = a)
  · have n1 : a ≠ b := by intro e; rw [e, fb] at fa; norm_num at fa
    have n2 : a ≠ c := hac.ne
    have n3 : b ≠ c := by rintro rfl; exact hab hac
    have n4 : a ≠ d := by rintro rfl; exact hab hbd.symm
    have n5 : b ≠ d := hbd.ne
    have n6 : c ≠ d := hcd.ne
    have bcb : Gᶜ.Adj c b := cA.2 ⟨n3.symm, fun e => hbc e.symm⟩
    have bda : Gᶜ.Adj d a := cA.2 ⟨n4.symm, fun e => had e.symm⟩
    have bba : Gᶜ.Adj b a := cA.2 ⟨n1.symm, fun e => hab e.symm⟩
    have la : ∀ j, Gᶜ.Adj c j ↔ j = b := fun j => ⟨hl2.1 j, fun e => e ▸ bcb⟩
    have lb : ∀ j, Gᶜ.Adj d j ↔ j = a := fun j => ⟨hl2.2 j, fun e => e ▸ bda⟩
    have mE : ∀ j, j ∈ (cell d c a).erase b ↔ j ≠ b ∧ j ≠ d ∧ j ≠ c ∧ j ≠ a := by
      intro j; rw [Finset.mem_erase, mem_cell]
    have hu : ∃ u ∈ (cell d c a).erase b, G.Adj a u := by
      by_contra hcon
      push Not at hcon
      apply h2
      refine ⟨c, b, a, n3.symm, n2.symm, n1.symm, fun z => ⟨la z, fun k => ⟨k.ne.symm, fun e => ?_⟩, fun k => ?_⟩⟩
      · exact (cA.1 k).2 (e ▸ hac)
      · refine cA.2 ⟨k.1.symm, fun e => ?_⟩
        exact hcon z ((mE z).2 ⟨fun q => hab (q ▸ e), fun q => had (q ▸ e), k.2, k.1⟩) e
    have hv : ∃ v ∈ (cell d c a).erase b, G.Adj b v := by
      by_contra hcon
      push Not at hcon
      apply h2
      refine ⟨d, a, b, n4.symm, n5.symm, n1, fun z => ⟨lb z, fun k => ⟨k.ne.symm, fun e => ?_⟩, fun k => ?_⟩⟩
      · exact (cA.1 k).2 (e ▸ hbd)
      · refine cA.2 ⟨k.1.symm, fun e => ?_⟩
        exact hcon z ((mE z).2 ⟨k.1, k.2, fun q => hbc (q ▸ e), fun q => hab (q ▸ e).symm⟩) e
    obtain ⟨u, u1, u2⟩ := hu
    obtain ⟨v, v1, v2⟩ := hv
    have huv : u ≠ v := by
      rintro rfl
      exact hab' u ⟨u2, v2⟩
    have x0 : 0 < x := by rw [hx]; exact (spec (by omega) G hG).1
    have n6' : (6:ℝ) ≤ n := by
      have := split5 n6.symm n4.symm n2.symm n5.symm n3.symm n1 (fun _ => (1:ℝ))
      have c2 : 2 ≤ ((cell d c a).erase b).card := by
        rw [← Finset.card_pair huv]
        exact Finset.card_le_card (Finset.insert_subset u1 (Finset.singleton_subset_iff.2 v1))
      have c2' : (2:ℝ) ≤ ((cell d c a).erase b).card := by exact_mod_cast c2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      linarith
    have r1 := leaves_red Gᶜ y k g c d b a n6 n3.symm n5.symm n2.symm n4.symm n1.symm gc gd g01 hg bba la lb
    obtain ⟨r2, r3⟩ := leaves_blue Gᶜ x m f d c a b u v n6.symm n4.symm n2.symm n5.symm n3.symm n1 fa fb f01
      (by rw [compl_compl]; exact hf) (by linarith) fm (by rw [compl_compl]; exact hfx) lb la u1 v1
      (by rw [compl_compl]; exact u2) (by rw [compl_compl]; exact v2) huv
    exact leaves_scalar n y x t _ n6' (by linarith) (by linarith) t0 t1 ht (by linarith) r1 r2 r3
  exact core_path_rest hn G hG hC h1 h2 x y hx hy hxy hs t t0 t1 ht hst f g m k a b c d fa fb f01 hf fm hfx gc gd g01 hg gm hgy hab hab'
      hcd dom hac hbd had hbc hl hl2
theorem split6 {n : ℕ} {a b c d w : Fin n} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : a ≠ d) (h5 : b ≠ d) (h6 : c ≠ d)
    (wa : w ≠ a) (wb : w ≠ b) (wc : w ≠ c) (wd : w ≠ d) (F : Fin n → ℝ) :
    ∑ i, F i = F a + F b + F c + F d + F w + ∑ i ∈ ((cell a b c).erase d).erase w, F i := by
  rw [split5 h1 h2 h3 h4 h5 h6, ← Finset.add_sum_erase ((cell a b c).erase d) F
    (Finset.mem_erase.2 ⟨wd, mem_cell.2 ⟨wa, wb, wc⟩⟩)]
  ring
theorem two_scalar (x z N M : ℝ) (hx0 : 0 < x) (hx : x < 42/100) (hz0 : 0 ≤ z) (hz : z < 42/100) (hN : 0 ≤ N)
    (h1 : (2-x+N)*(1-x) ≤ x*M + x) (h2 : (1-z+M)*(1-z) ≤ z*(1+N)+z) : False := by
  have a1 : 118/100 + 138/100*N ≤ M := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hx0 (sub_pos.2 h), mn hN (sn hx.le), mul_pos hx0 (sub_pos.2 hx)]
  nlinarith [mn hN (sn hz.le), mn hz0 (sn hz.le), mn (sn a1) (sn hz.le)]
theorem core_two_gen {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d w : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c w) (hw2 : Gᶜ.Adj d w)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ w → G.Adj c j ∨ G.Adj d j)
    (hac : G.Adj a c) (hbd : G.Adj b d) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) : False := by
  have n1 : a ≠ b := by intro e; rw [e, fb] at fa; norm_num at fa
  have n2 : a ≠ c := hac.ne
  have n3 : b ≠ c := by rintro rfl; exact hab hac
  have n4 : a ≠ d := by rintro rfl; exact hab hbd.symm
  have n5 : b ≠ d := hbd.ne
  have n6 : c ≠ d := hcd.ne
  have cw := (cA.1 hw1).2
  have dw := (cA.1 hw2).2
  have w1 : w ≠ a := by rintro rfl; exact cw hac.symm
  have w2 : w ≠ b := by rintro rfl; exact dw hbd.symm
  have w3 : w ≠ c := hw1.ne.symm
  have w4 : w ≠ d := hw2.ne.symm
  have mE : ∀ j ∈ ((cell a b c).erase d).erase w, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d ∧ j ≠ w := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase, mem_cell] at hj
    exact ⟨hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2, hj.2.1, hj.1⟩
  have sF := Finset.sum_le_sum fun j hj => tyF G f a b c d j f01 (dom j (mE j hj).2.2.1 (mE j hj).2.2.2.1 (mE j hj).2.2.2.2) (hab' j)
  have sG := Finset.sum_le_sum fun j hj => tyG G g a b c d j g01 (mE j hj).1.symm (mE j hj).2.1.symm (mE j hj).2.2.1.symm (mE j hj).2.2.2.1.symm
    (dom j (mE j hj).2.2.1 (mE j hj).2.2.2.1 (mE j hj).2.2.2.2)
  have eF := pairF G f x m hf c d
  have eG := pairF Gᶜ g y k hg b a
  have gw : 0 ≤ 1 - (g b - g a) + (adjacency Gᶜ b w * (g b - g w) - adjacency Gᶜ a w * (g a - g w)) := by
    have := hab' w
    obtain ⟨g0, g1⟩ := g01 w
    obtain ⟨c0, c1⟩ := g01 a
    obtain ⟨d0, d1⟩ := g01 b
    rw [compl_entry G b w w2.symm, compl_entry G a w w1.symm]
    by_cases p : G.Adj a w <;> by_cases q : G.Adj b w <;> simp only [adj_one, adj_zero, p, q, not_false_eq_true] <;>
      first | (exfalso; exact this ⟨p, q⟩) | linarith
  have fw : 0 ≤ adjacency G a w * (1 - f w) + adjacency G b w * f w :=
    add_nonneg (mn (adj_nonneg _ _ _) (sn (f01 w).2)) (mn (adj_nonneg _ _ _) (f01 w).1)
  rw [split6 n1 n2 n3 n4 n5 n6 w1 w2 w3 w4] at eF eG hfx hgy
  have hN : 0 ≤ ∑ j ∈ ((cell a b c).erase d).erase w, ty G a b c d j := Finset.sum_nonneg fun j _ => (ty01 G a b c d j).1
  have hM : 0 ≤ ∑ j ∈ ((cell a b c).erase d).erase w, (1 - ty G a b c d j) := Finset.sum_nonneg fun j _ => sn (ty01 G a b c d j).2
  have cF : 0 ≤ ∑ j ∈ ((cell a b c).erase d).erase w, (adjacency G a j * (1 - f j) + adjacency G b j * f j) := Finset.sum_nonneg fun j _ =>
    add_nonneg (mn (adj_nonneg _ _ _) (sn (f01 j).2)) (mn (adj_nonneg _ _ _) (f01 j).1)
  have cG : 0 ≤ ∑ j ∈ ((cell a b c).erase d).erase w, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) := Finset.sum_nonneg fun j _ =>
    add_nonneg (mn (adj_nonneg _ _ _) (sn (g01 j).2)) (mn (adj_nonneg _ _ _) (g01 j).1)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at sF sG
  generalize ∑ j ∈ ((cell a b c).erase d).erase w, ty G a b c d j = N at *
  generalize ∑ j ∈ ((cell a b c).erase d).erase w, (1 - ty G a b c d j) = M at *
  rw [compl_entry G b a n1.symm, compl_entry G b c n3, compl_entry G b d n5, compl_entry G a b n1, compl_entry G a c n2, compl_entry G a d n4,
    adj_zero (Gᶜ.irrefl (v := a)), adj_zero (Gᶜ.irrefl (v := b))] at eG
  rw [compl_entry G c a n2.symm, compl_entry G c b n3.symm, compl_entry G c d n6, compl_entry G d a n4.symm, compl_entry G d b n5.symm, compl_entry G d c n6.symm,
    adj_zero (Gᶜ.irrefl (v := c)), adj_zero (Gᶜ.irrefl (v := d)), adj_one hw1, adj_one hw2] at hgy
  simp only [adj_symm G c a, adj_symm G d a, adj_symm G c b, adj_symm G d b, adj_symm G d c, adj_symm G b a, adj_one hac, adj_one hbd, adj_one hcd,
    adj_zero hab, adj_zero had, adj_zero hbc, adj_zero cw, adj_zero dw, adj_zero (G.irrefl (v := a)), adj_zero (G.irrefl (v := b)),
    adj_zero (G.irrefl (v := c)), adj_zero (G.irrefl (v := d)), fa, fb, gc, gd] at eF eG hfx hgy
  obtain ⟨c0, c1⟩ := f01 c
  obtain ⟨d0, d1⟩ := f01 d
  obtain ⟨a0, a1⟩ := g01 a
  obtain ⟨b0, b1⟩ := g01 b
  have hP : 1 - (f c - f d) ≤ x := by linarith
  have hU : 1 - (g b - g a) ≤ y - 1 := by linarith
  have k1 : (2 - x + N) * (f c - f d) ≤ (1 - (f c - f d)) * M + x := by linarith
  have k2 : (2 - y + M) * (g b - g a) ≤ (1 - (g b - g a)) * (1 + N) + (y - 1) := by linarith
  generalize f c - f d = D at *
  generalize g b - g a = D' at *
  refine two_scalar x (y-1) N M x0 hx1 (by linarith) (by linarith) hN ?_ ?_
  · nlinarith [mn (sn hP) (by linarith : 0 ≤ 2 - x + N), mn (sn hP) hM]
  · nlinarith [mn (sn hU) (by linarith : 0 ≤ 2 - y + M), mn (sn hU) (by linarith : 0 ≤ 1 + N)]
theorem core_two_T {n : ℕ} (G : SimpleGraph (Fin n)) (y : ℝ) (y1 : 1 ≤ y) (y2 : y < 138/100)
    (g : Fin n → ℝ) (k : ℝ) (b c d e : Fin n)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hcd : G.Adj c d) (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b) (hbe : G.Adj b e) (hce : ¬ G.Adj c e) (hde : G.Adj d e)
    (hT : ∀ j, G.Adj c j → j ≠ d → ¬ G.Adj e j ∧ ¬ G.Adj b j) : False := by
  have cd : c ≠ d := hcd.ne
  have cb : c ≠ b := hw1.ne
  have db : d ≠ b := hw2.ne
  have be : b ≠ e := hbe.ne
  have de : d ≠ e := hde.ne
  have nce : c ≠ e := by rintro rfl; exact (cA.1 hw1).2 hbe.symm
  have B01 : ∀ i j, 0 ≤ adjacency Gᶜ i j ∧ adjacency Gᶜ i j ≤ 1 := by
    intro i j
    by_cases p : Gᶜ.Adj i j
    · rw [adj_one p]; norm_num
    · rw [adj_zero p]; norm_num
  have rc : ∑ j, adjacency Gᶜ c j * (1 - g j) = y * (1 - k) := by
    have := hg c; unfold lap at this; rwa [gc] at this
  have rd : ∑ j, adjacency Gᶜ d j * g j = y * k := by
    rw [Finset.sum_add_distrib, rc] at hgy; linarith
  have nc : ∀ j, 0 ≤ adjacency Gᶜ c j * (1 - g j) := fun j => mn (B01 _ _).1 (sn (g01 j).2)
  have nd : ∀ j, 0 ≤ adjacency Gᶜ d j * g j := fun j => mn (B01 _ _).1 (g01 j).1
  have bT : ∀ j, G.Adj c j → j ≠ d → Gᶜ.Adj j b ∧ Gᶜ.Adj j e := by
    intro j h1 h2
    refine ⟨cA.2 ⟨?_, fun q => (hT j h1 h2).2 q.symm⟩, cA.2 ⟨?_, fun q => (hT j h1 h2).1 q.symm⟩⟩
    · rintro rfl; exact (cA.1 hw1).2 h1
    · rintro rfl; exact hce h1
  -- every `T` vertex has value one and is red to `d`
  have key : ∀ l, G.Adj c l → l ≠ d → g l = 1 ∧ adjacency Gᶜ d l = 0 := by
    classical
    intro l0 l1 l2
    obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d).exists_min_image g ⟨l0, by simp [l1, l2]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
    obtain ⟨j1, j2⟩ := hj
    obtain ⟨jb, je⟩ := bT j j1 j2
    have tw : ∀ l ∈ Finset.univ, adjacency Gᶜ j l * (g j - g l) ≤ adjacency Gᶜ c l * (1 - g l) + (if l = b then g j - 1 else 0)
        + (if l = e then g j - 1 else 0) + (if l = d then adjacency Gᶜ d j * g j else 0) := by
      intro l _
      obtain ⟨g0, g1⟩ := g01 l
      obtain ⟨h0, h1⟩ := g01 j
      by_cases lb : l = b
      · subst lb
        rw [if_pos rfl, if_neg be, if_neg db.symm, adj_one hw1, adj_one jb]; linarith
      by_cases le : l = e
      · subst le
        rw [if_neg lb, if_pos rfl, if_neg de.symm, adj_one je, adj_one (cA.2 ⟨nce, hce⟩)]; linarith
      by_cases ld : l = d
      · subst ld
        rw [if_neg lb, if_neg le, if_pos rfl, gd, adj_symm Gᶜ j l]
        linarith [nc l, (B01 c l).1]
      rw [if_neg lb, if_neg le, if_neg ld]
      by_cases lc : l = c
      · subst lc
        rw [gc, adj_symm Gᶜ j l, adj_zero (fun q => (cA.1 q).2 j1)]; linarith [(B01 l l).1]
      by_cases q : G.Adj c l
      · have := hmin l ⟨q, ld⟩
        linarith [nc l, mn (B01 j l).1 (sn this)]
      · rw [adj_one (cA.2 ⟨Ne.symm lc, q⟩)]
        by_cases r : Gᶜ.Adj j l
        · rw [adj_one r]; linarith
        · rw [adj_zero r]; linarith
    have s := Finset.sum_le_sum tw
    have rj := hg j
    unfold lap at rj
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at s
    rw [rj, rc] at s
    obtain ⟨h0, h1⟩ := g01 j
    have jd : ¬ Gᶜ.Adj d j := by
      intro q
      rw [adj_one q] at s
      have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, j}) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
        (fun i _ _ => add_nonneg (nc i) (nd i))
      rw [hgy, Finset.sum_pair jb.ne.symm, adj_one hw1, adj_one hw2, adj_one q] at u
      have := nc j
      nlinarith
    rw [adj_zero jd] at s
    have gj : g j = 1 := by nlinarith
    have gl : g l0 = 1 := le_antisymm (g01 l0).2 (gj ▸ hmin l0 ⟨l1, l2⟩)
    refine ⟨gl, adj_zero fun q => ?_⟩
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, l0}) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      (fun i _ _ => add_nonneg (nc i) (nd i))
    rw [hgy, Finset.sum_pair (bT l0 l1 l2).1.ne.symm, adj_one hw1, adj_one hw2, adj_one q, gl] at u
    linarith
  have gb : g b = 1 := by
    have tw : ∀ l ∈ Finset.univ, adjacency Gᶜ e l * (g e - g l) ≤ adjacency Gᶜ c l * (1 - g l) + (if l = b then g b - 1 else 0)
        + (if l = c then g e - 1 else 0) + (if l = e then g e - 1 else 0) := by
      intro l _
      obtain ⟨g0, g1⟩ := g01 l
      obtain ⟨h0, h1⟩ := g01 e
      by_cases lb : l = b
      · subst lb
        rw [if_pos rfl, if_neg be, if_neg cb.symm, adj_one hw1, adj_zero (fun q => (cA.1 q).2 hbe.symm)]; linarith
      by_cases lc : l = c
      · subst lc
        rw [if_neg lb, if_pos rfl, if_neg nce, gc, adj_one (cA.2 ⟨nce.symm, fun q => hce q.symm⟩)]; linarith
      by_cases le : l = e
      · subst le
        rw [if_neg lb, if_neg lc, if_pos rfl, adj_one (cA.2 ⟨nce, hce⟩)]; linarith
      rw [if_neg lb, if_neg lc, if_neg le]
      by_cases ld : l = d
      · subst ld
        rw [adj_zero (fun q => (cA.1 q).2 hde.symm)]; linarith [nc l]
      by_cases q : G.Adj c l
      · rw [(key l q ld).1]
        linarith [mn (B01 e l).1 (sn h1)]
      · rw [adj_one (cA.2 ⟨Ne.symm lc, q⟩)]
        by_cases r : Gᶜ.Adj e l
        · rw [adj_one r]; linarith
        · rw [adj_zero r]; linarith
    have s := Finset.sum_le_sum tw
    have re := hg e
    unfold lap at re
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at s
    rw [re, rc] at s
    obtain ⟨h0, h1⟩ := g01 e
    obtain ⟨b0, b1⟩ := g01 b
    nlinarith
  have rb := hg b
  unfold lap at rb
  rw [gb] at rb
  have s1 := Finset.single_le_sum (f := fun j => adjacency Gᶜ b j * (1 - g j)) (fun j _ => mn (B01 b j).1 (sn (g01 j).2)) (Finset.mem_univ d)
  have s2 := Finset.single_le_sum (f := fun j => adjacency Gᶜ d j * g j) (fun j _ => nd j) (Finset.mem_univ b)
  rw [rb, gd, adj_one hw2.symm] at s1
  rw [rd, gb, adj_one hw2] at s2
  linarith
theorem core_two_ov {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (b c d : Fin n) (fa : f c = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (hfx : ∑ j, (adjacency G c j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab' : ∀ j, ¬ (G.Adj c j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) : False := by
  classical
  have cb : c ≠ b := hw1.ne
  have ncb := (cA.1 hw1).2
  have ndb := (cA.1 hw2).2
  have na : ∀ j, 0 ≤ adjacency G c j * (1 - f j) := fun j => mn (adj_nonneg _ _ _) (sn (f01 j).2)
  have nb : ∀ j, 0 ≤ adjacency G b j * f j := fun j => mn (adj_nonneg _ _ _) (f01 j).1
  have rb : ∑ j, adjacency G b j * f j = x * m := by
    have := hf b; unfold lap at this; rw [fb] at this
    have h2 : ∑ j, adjacency G b j * f j = - ∑ j, adjacency G b j * (0 - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  have ra : ∑ j, adjacency G c j * (1 - f j) = x - x * m := by
    rw [Finset.sum_add_distrib, rb] at hfx; linarith
  have fN : ∀ j, G.Adj c j → 1 - f j ≤ x - x * m := by
    intro j h
    have := Finset.single_le_sum (f := fun j => adjacency G c j * (1 - f j)) (fun j _ => na j) (Finset.mem_univ j)
    rwa [ra, adj_one h, one_mul] at this
  have fR : ∀ j, G.Adj b j → f j ≤ x * m := by
    intro j h
    have := Finset.single_le_sum (f := fun j => adjacency G b j * f j) (fun j _ => nb j) (Finset.mem_univ j)
    rwa [rb, adj_one h, one_mul] at this
  have xm0 : 0 ≤ x * m := rb ▸ Finset.sum_nonneg fun j _ => nb j
  have xm1 : 0 ≤ x - x * m := ra ▸ Finset.sum_nonneg fun j _ => na j
  obtain ⟨r, hr⟩ : ∃ r, G.Adj b r := by
    have : Nontrivial (Fin n) := ⟨c, b, cb⟩
    exact hG.preconnected.exists_adj_of_nontrivial b
  obtain ⟨e, he, hmin⟩ := (Finset.univ.erase b).exists_min_image f ⟨c, by simp [cb]⟩
  have heb : e ≠ b := (Finset.mem_erase.1 he).1
  have hmin' : ∀ j, j ≠ b → f e ≤ f j := fun j hj => hmin j (by simp [hj])
  have fe : f e ≤ x * m := (hmin' r hr.ne.symm).trans (fR r hr)
  have fd := fN d hcd
  have e0 := (f01 e).1
  have hec : e ≠ c := by rintro rfl; linarith
  have hed : e ≠ d := by rintro rfl; linarith
  have nce : ¬ G.Adj c e := fun q => by linarith [fN e q]
  have hde : G.Adj d e := (dom e hec hed heb).resolve_left nce
  have re : ∑ j, adjacency G e j * (f j - f e) = x * m - x * f e := by
    have := hf e; unfold lap at this
    have h2 : ∑ j, adjacency G e j * (f j - f e) = - ∑ j, adjacency G e j * (f e - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), fb] at re
  have ne : ∀ j ∈ Finset.univ.erase b, 0 ≤ adjacency G e j * (f j - f e) := fun j hj =>
    mn (adj_nonneg _ _ _) (sn (hmin j hj))
  have db : d ≠ b := hw2.ne
  have s1 := Finset.single_le_sum ne (Finset.mem_erase.2 ⟨db, Finset.mem_univ d⟩)
  rw [adj_one hde.symm, one_mul] at s1
  have xe : x * f e ≤ x * x := by nlinarith
  have hbe : G.Adj b e := by
    by_contra q
    rw [adj_zero (fun r => q r.symm)] at re
    nlinarith
  rw [adj_one hbe.symm] at re
  have x38 : 38/100 < x := by
    by_contra q
    push Not at q
    nlinarith
  refine core_two_T G y hy1 (by linarith) g k b c d e gc gd g01 hg hgy hcd hw1 hw2 hbe nce hde ?_
  intro j j1 j2
  refine ⟨fun q => ?_, fun q => hab' j ⟨j1, q⟩⟩
  have jb : j ≠ b := by rintro rfl; exact ncb j1
  have s2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {d, j}) (t := Finset.univ.erase b) (f := fun j => adjacency G e j * (f j - f e))
    (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [db, jb]) (fun i hi _ => ne i hi)
  rw [Finset.sum_pair j2.symm, adj_one hde.symm, adj_one q] at s2
  have := fN j j1
  nlinarith
theorem sB1 (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 36/100) : 0 < (58/100+x)^2*(1-3*x+x^2) - (42/100-x)*(x*(1-3*x+x^2)+(2*x-x^2)) := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 36/100 - u := ⟨36/100 - x, by ring⟩
  have : 0 ≤ u := by linarith
  have h2 : u ≤ 36/100 := by linarith
  nlinarith [mn this (sn h2), mn (mn this this) (sn h2), sq_nonneg (u*u), sq_nonneg u]
theorem sB0 (x : ℝ) (h0 : 0 < x) (h1 : x < 42/100) : 0 < (58/100+x)^2*(1-x)^2 - (42/100-x)*(x*(1-x)^2+x) := by
  have b : (58/100)^2 ≤ ((58/100+x)*(1-x))^2 := by
    have : 58/100 ≤ (58/100+x)*(1-x) := by nlinarith
    exact pow_le_pow_left₀ (by norm_num) this 2
  nlinarith [mul_pos h0 (sub_pos.2 h1), mn (mul_pos h0 (sub_pos.2 h1)).le (sq_nonneg (1-x)), sq_nonneg (x-21/100), mn (mul_pos h0 (sub_pos.2 h1)).le (by nlinarith : 0 ≤ 1 - (1-x)^2)]
theorem elimNM (x z N M D X : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 42/100 - x) (x0 : 0 < x) (hM : 0 ≤ M) (D0 : 0 < D) (hX : 0 ≤ X)
    (h1 : (2-x+N)*D ≤ X*M + X) (h2 : (1-z+M)*(1-z) ≤ z*(1+N)+z)
    (h3 : 0 < (58/100+x)^2*D - (42/100-x)*(x*D+X)) : False := by
  have h4 : 0 < (1-z)^2*D - z*(x*D+X) := by
    have a1 : (58/100+x)^2 ≤ (1-z)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mr a1 D0.le, mr z1 (by positivity : 0 ≤ x*D+X)]
  have h5 : 0 < (1-z)*D - z*X := by nlinarith [mn z0 (mul_pos x0 D0).le, mn (mn z0 (by linarith : 0 ≤ 1 - z)) D0.le]
  nlinarith [ml h1 z0, mr h2 D0.le, mn h5.le hM]
theorem smallD (x z N M D X P : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 6/100) (x0 : 0 < x) (x1 : x < 42/100) (hM : 0 ≤ M) (hN : 0 ≤ N) (hX : X ≤ 67/100)
    (hP : P ≤ 67/100)
    (h1 : (2-x+N)*D ≤ P*M + X) (h2 : (1-z+M)*(1-z) ≤ z*(1+N)+z) : D ≤ 6/100 := by
  by_contra h
  push Not at h
  have a1 : 94/100*(94/100+M) ≤ 6/100*(2+N) := by
    nlinarith [mn hM (sn z1), mn hN (sn z1), mn z0 (sn z1)]
  nlinarith [mr hP hM, mul_pos (by linarith : 0 < 2 - x + N) (sub_pos.2 h)]
theorem tyF' {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (a e c d j : Fin n) (hj : f j ≤ 1) (hc : f c ≤ 1) (ej : f e ≤ f j) (ed : f e ≤ f d)
    (h1 : G.Adj c j ∨ G.Adj d j) :
    ty G a e c d j * (f c - f d) - (1 - ty G a e c d j) * ((1 - f c) + (f d - f e)) - (adjacency G a j * (1 - f j) + adjacency G e j * (f j - f e))
      ≤ adjacency G c j * (f c - f j) - adjacency G d j * (f d - f j) := by
  unfold ty
  by_cases p : G.Adj a j <;> by_cases q : G.Adj e j <;> by_cases r : G.Adj c j <;> by_cases s : G.Adj d j <;>
    simp only [adj_one, adj_zero, p, q, r, s, not_false_eq_true, not_true_eq_false, and_true, and_false, or_true, or_false, true_and, false_and, true_or, false_or, if_true, if_false] at h1 ⊢ <;> linarith
theorem T0_count {n : ℕ} (G : SimpleGraph (Fin n)) (y : ℝ) (y1 : 1 ≤ y) (y2 : y < 142/100)
    (g : Fin n → ℝ) (k : ℝ) (a b c d e : Fin n)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b) (heb : e ≠ b) (hce : Gᶜ.Adj c e) (hed : e ≠ d)
    (hca : G.Adj c a) (hda : Gᶜ.Adj d a) (hea : ¬ G.Adj e a) (hba : ¬ G.Adj b a) (T0 : Finset (Fin n))
    (hT : ∀ j, G.Adj c j → j ≠ d → j ∉ T0 → ¬ G.Adj e j ∧ ¬ G.Adj b j) (haT : a ∉ T0) : (2-y)*(2-y) ≤ (y-1)*(1+T0.card) := by
  classical
  have db : d ≠ b := hw2.ne
  have B01 : ∀ i j, 0 ≤ adjacency Gᶜ i j ∧ adjacency Gᶜ i j ≤ 1 := by
    intro i j
    by_cases p : Gᶜ.Adj i j
    · rw [adj_one p]; norm_num
    · rw [adj_zero p]; norm_num
  have rc : ∑ j, adjacency Gᶜ c j * (1 - g j) = y * (1 - k) := by
    have := hg c; unfold lap at this; rwa [gc] at this
  have nc : ∀ j, 0 ≤ adjacency Gᶜ c j * (1 - g j) := fun j => mn (B01 _ _).1 (sn (g01 j).2)
  have nd : ∀ j, 0 ≤ adjacency Gᶜ d j * g j := fun j => mn (B01 _ _).1 (g01 j).1
  have ba : b ≠ a := by rintro rfl; exact (cA.1 hw1).2 hca
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d ∧ j ∉ T0).exists_min_image g ⟨a, by simp [hca, hda.ne.symm, haT]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  obtain ⟨j1, j2, j3⟩ := hj
  have ga := hmin a ⟨hca, hda.ne.symm, haT⟩
  have ga2 : g a ≤ y - 1 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, a}) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      (fun i _ _ => add_nonneg (nc i) (nd i))
    rw [hgy, Finset.sum_pair ba, adj_one hw1, adj_one hw2, adj_one hda] at u
    linarith [nc a]
  have jb : Gᶜ.Adj j b := by
    refine cA.2 ⟨?_, fun q => (hT j j1 j2 j3).2 q.symm⟩
    rintro rfl; exact (cA.1 hw1).2 j1
  have je : Gᶜ.Adj j e := by
    refine cA.2 ⟨?_, fun q => (hT j j1 j2 j3).1 q.symm⟩
    rintro rfl; exact (cA.1 hce).2 j1
  have tw : ∀ l ∈ Finset.univ, adjacency Gᶜ j l * (g j - g l) ≤ adjacency Gᶜ c l * (1 - g l) + (if l = b then g j - 1 else 0)
      + (if l = e then g j - 1 else 0) + (if l = d then g j else 0) + (if l ∈ T0 then g j else 0) := by
    intro l _
    obtain ⟨g0, g1⟩ := g01 l
    obtain ⟨h0, h1⟩ := g01 j
    have tp : (0:ℝ) ≤ (if l ∈ T0 then g j else 0) := by split_ifs <;> linarith
    by_cases lb : l = b
    · subst lb
      rw [if_pos rfl, if_neg heb.symm, if_neg db.symm, adj_one hw1, adj_one jb]; linarith
    by_cases le : l = e
    · subst le
      rw [if_neg lb, if_pos rfl, if_neg hed, adj_one je, adj_one hce]; linarith
    by_cases ld : l = d
    · subst ld
      rw [if_neg lb, if_neg le, if_pos rfl, gd]
      linarith [mul_le_of_le_one_left h0 (B01 j l).2, (B01 c l).1]
    rw [if_neg lb, if_neg le, if_neg ld]
    by_cases lc : l = c
    · subst lc
      rw [gc, adj_symm Gᶜ j l, adj_zero (fun q => (cA.1 q).2 j1)]; linarith [(B01 l l).1]
    by_cases q : G.Adj c l
    · by_cases t : l ∈ T0
      · rw [if_pos t]
        by_cases r : Gᶜ.Adj j l
        · rw [adj_one r]; linarith [nc l]
        · rw [adj_zero r]; linarith [nc l]
      · have := hmin l ⟨q, ld, t⟩
        linarith [nc l, mn (B01 j l).1 (sn this)]
    · rw [adj_one (cA.2 ⟨Ne.symm lc, q⟩)]
      by_cases r : Gᶜ.Adj j l
      · rw [adj_one r]; linarith
      · rw [adj_zero r]; linarith
  have s := Finset.sum_le_sum tw
  have rj := hg j
  unfold lap at rj
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at s
  rw [rj, rc] at s
  have c0 : (0:ℝ) ≤ T0.card := Nat.cast_nonneg _
  have gz : g j ≤ y - 1 := ga.trans ga2
  nlinarith [ml gz c0]
theorem T0_min {n : ℕ} (G : SimpleGraph (Fin n)) (y : ℝ) (y1 : 1 ≤ y) (y2 : y < 142/100)
    (g : Fin n → ℝ) (k : ℝ) (a b c d e : Fin n)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b) (heb : e ≠ b) (hce : Gᶜ.Adj c e) (hed : e ≠ d)
    (hca : G.Adj c a) (hda : Gᶜ.Adj d a) (hea : ¬ G.Adj e a) (hba : ¬ G.Adj b a) (T0 : Finset (Fin n))
    (hT : ∀ j, G.Adj c j → j ≠ d → j ∉ T0 → ¬ G.Adj e j ∧ ¬ G.Adj b j) (haT : a ∉ T0) :
    ∃ j, G.Adj c j ∧ j ≠ d ∧ j ∉ T0 ∧ (∀ l, G.Adj c l ∧ l ≠ d ∧ l ∉ T0 → g j ≤ g l) ∧ g j ≤ y - 1 ∧ (2-y)*(1 - g j) ≤ (1+T0.card)*g j := by
  classical
  have db : d ≠ b := hw2.ne
  have B01 : ∀ i j, 0 ≤ adjacency Gᶜ i j ∧ adjacency Gᶜ i j ≤ 1 := by
    intro i j
    by_cases p : Gᶜ.Adj i j
    · rw [adj_one p]; norm_num
    · rw [adj_zero p]; norm_num
  have rc : ∑ j, adjacency Gᶜ c j * (1 - g j) = y * (1 - k) := by
    have := hg c; unfold lap at this; rwa [gc] at this
  have nc : ∀ j, 0 ≤ adjacency Gᶜ c j * (1 - g j) := fun j => mn (B01 _ _).1 (sn (g01 j).2)
  have nd : ∀ j, 0 ≤ adjacency Gᶜ d j * g j := fun j => mn (B01 _ _).1 (g01 j).1
  have ba : b ≠ a := by rintro rfl; exact (cA.1 hw1).2 hca
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d ∧ j ∉ T0).exists_min_image g ⟨a, by simp [hca, hda.ne.symm, haT]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  obtain ⟨j1, j2, j3⟩ := hj
  have ga := hmin a ⟨hca, hda.ne.symm, haT⟩
  have ga2 : g a ≤ y - 1 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, a}) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      (fun i _ _ => add_nonneg (nc i) (nd i))
    rw [hgy, Finset.sum_pair ba, adj_one hw1, adj_one hw2, adj_one hda] at u
    linarith [nc a]
  have jb : Gᶜ.Adj j b := by
    refine cA.2 ⟨?_, fun q => (hT j j1 j2 j3).2 q.symm⟩
    rintro rfl; exact (cA.1 hw1).2 j1
  have je : Gᶜ.Adj j e := by
    refine cA.2 ⟨?_, fun q => (hT j j1 j2 j3).1 q.symm⟩
    rintro rfl; exact (cA.1 hce).2 j1
  have tw : ∀ l ∈ Finset.univ, adjacency Gᶜ j l * (g j - g l) ≤ adjacency Gᶜ c l * (1 - g l) + (if l = b then g j - 1 else 0)
      + (if l = e then g j - 1 else 0) + (if l = d then g j else 0) + (if l ∈ T0 then g j else 0) := by
    intro l _
    obtain ⟨g0, g1⟩ := g01 l
    obtain ⟨h0, h1⟩ := g01 j
    have tp : (0:ℝ) ≤ (if l ∈ T0 then g j else 0) := by split_ifs <;> linarith
    by_cases lb : l = b
    · subst lb
      rw [if_pos rfl, if_neg heb.symm, if_neg db.symm, adj_one hw1, adj_one jb]; linarith
    by_cases le : l = e
    · subst le
      rw [if_neg lb, if_pos rfl, if_neg hed, adj_one je, adj_one hce]; linarith
    by_cases ld : l = d
    · subst ld
      rw [if_neg lb, if_neg le, if_pos rfl, gd]
      linarith [mul_le_of_le_one_left h0 (B01 j l).2, (B01 c l).1]
    rw [if_neg lb, if_neg le, if_neg ld]
    by_cases lc : l = c
    · subst lc
      rw [gc, adj_symm Gᶜ j l, adj_zero (fun q => (cA.1 q).2 j1)]; linarith [(B01 l l).1]
    by_cases q : G.Adj c l
    · by_cases t : l ∈ T0
      · rw [if_pos t]
        by_cases r : Gᶜ.Adj j l
        · rw [adj_one r]; linarith [nc l]
        · rw [adj_zero r]; linarith [nc l]
      · have := hmin l ⟨q, ld, t⟩
        linarith [nc l, mn (B01 j l).1 (sn this)]
    · rw [adj_one (cA.2 ⟨Ne.symm lc, q⟩)]
      by_cases r : Gᶜ.Adj j l
      · rw [adj_one r]; linarith
      · rw [adj_zero r]; linarith
  have s := Finset.sum_le_sum tw
  have rj := hg j
  unfold lap at rj
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at s
  rw [rj, rc] at s
  have c0 : (0:ℝ) ≤ T0.card := Nat.cast_nonneg _
  have gz : g j ≤ y - 1 := ga.trans ga2
  exact ⟨j, j1, j2, j3, hmin, gz, by linarith⟩
theorem low_flow {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (x m th H : ℝ) (b c d : Fin n) (x1 : x < 1) (fb : f b = 0)
    (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hf : ∀ i, lap G f i = x * (f i - m)) (rb : ∑ j, adjacency G b j * f j = x * m)
    (cH : H ≤ f c) (dH : H ≤ f d) (hH : th < H) (U : Finset (Fin n)) (hU : ∀ v, v ∈ U ↔ v ≠ b ∧ f v ≤ th)
    (hcb : c ≠ b) (hdb : d ≠ b) (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) :
    (U.card : ℝ) * (H - x*m - (1-x)*th) ≤ x * m := by
  classical
  have e0 := cell_row_sum G U f
  have cU : c ∈ Uᶜ := by rw [Finset.mem_compl, hU]; intro h; linarith [h.2]
  have dU : d ∈ Uᶜ := by rw [Finset.mem_compl, hU]; intro h; linarith [h.2]
  have bU : b ∈ Uᶜ := by rw [Finset.mem_compl, hU]; intro h; exact h.1 rfl
  have pt : ∀ v ∈ U, x * (f v - m) - ∑ j ∈ U, adjacency G v j * (f v - f j) ≤ adjacency G b v * f v + (f v - H) := by
    intro v hv
    obtain ⟨v1, v2⟩ := (hU v).1 hv
    have := hf v
    unfold lap at this
    rw [← this, ← Finset.sum_add_sum_compl U, add_sub_cancel_left, ← Finset.add_sum_erase _ _ bU, fb, adj_symm G v b, sub_zero]
    refine add_le_add le_rfl ?_
    have np : ∀ j ∈ Uᶜ.erase b, adjacency G v j * (f v - f j) ≤ 0 := by
      intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      rw [Finset.mem_compl, hU] at j2
      refine mul_nonpos_of_nonneg_of_nonpos (adj_nonneg _ _ _) ?_
      by_contra q
      exact j2 ⟨j1, by linarith⟩
    have vc : v ≠ c := by rintro rfl; linarith
    have vd : v ≠ d := by rintro rfl; linarith
    rcases dom v vc vd v1 with k | k
    · have s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hcb, cU⟩)) (f := fun j => -(adjacency G v j * (f v - f j))) (fun i hi _ => neg_nonneg.2 (np i hi))
      rw [Finset.sum_singleton, Finset.sum_neg_distrib, adj_one k.symm] at s
      linarith
    · have s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hdb, dU⟩)) (f := fun j => -(adjacency G v j * (f v - f j))) (fun i hi _ => neg_nonneg.2 (np i hi))
      rw [Finset.sum_singleton, Finset.sum_neg_distrib, adj_one k.symm] at s
      linarith
  have s := Finset.sum_le_sum pt
  rw [Finset.sum_sub_distrib, e0, Finset.sum_add_distrib] at s
  have s2 : ∑ v ∈ U, adjacency G b v * f v ≤ x * m := by
    rw [← rb]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => mn (adj_nonneg _ _ _) (f01 i).1
  have s3 : ∑ v ∈ U, (H - x*m - (1-x)*th) ≤ ∑ v ∈ U, (x * (f v - m) - (f v - H)) := by
    refine Finset.sum_le_sum fun v hv => ?_
    nlinarith [((hU v).1 hv).2]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at s3
  linarith
theorem lift_ineq (Q R C C0 D D0 P P0 : ℝ) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hD : D0 ≤ D) (hP : P ≤ P0) (hC : C ≤ C0)
    (h : Q * D ≤ P * R + C) : Q * D0 ≤ P0 * R + C0 := by
  have h1 := ml hD hQ
  have h2 := mr hP hR
  linarith
theorem sq_facts (x : ℝ) (x0 : 0 < x) (x1 : x < 42/100) : 2*x - x^2 ≤ 67/100 ∧ 0 ≤ 2*x - x^2 ∧ 3*x - x^2 ≤ 109/100 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
theorem D0_pos (x : ℝ) (x0 : 0 < x) (x1 : x ≤ 36/100) : 0 < 1-3*x+x^2 := by nlinarith
theorem K13_lem (z K : ℝ) (z0 : 0 ≤ z) (z1 : z < 6/100) (h : (1-z)*(1-z) ≤ z*(1+K)) : 13 ≤ K := by
  by_contra q
  push Not at q
  nlinarith [mn z0 (sn q.le)]
theorem dl_lem (x u : ℝ) (x0 : 0 < x) (x1 : x < 42/100) (h : u ≤ x) : 18/100 ≤ 94/100 - x + u - u - (1-x)*(u+15/100) := by
  nlinarith [mn (by linarith : 0 ≤ 1 - x) (sn h)]
set_option maxHeartbeats 1000000 in
theorem core_two_B {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d e : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j)
    (rb : ∑ j, adjacency G b j * f j = x * m) (ra : ∑ j, adjacency G a j * (1 - f j) = x - x * m)
    (fN : ∀ j, G.Adj a j → 1 - f j ≤ x - x * m) (fR : ∀ j, G.Adj b j → f j ≤ x * m)
    (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d) (hmin : ∀ j, j ≠ b → f e ≤ f j) (fe : f e ≤ x * m)
    (hae : ¬ G.Adj a e)
    (hac : G.Adj a c) (had : ¬ G.Adj a d) (hbe : ¬ G.Adj e c) (hde : G.Adj e d) : False := by
  classical
  have cw := (cA.1 hw1).2
  have dw := (cA.1 hw2).2
  have e0 := (f01 e).1
  have xm1 : x * m ≤ x := by
    have : 0 ≤ x - x * m := ra ▸ Finset.sum_nonneg fun j _ => mn (adj_nonneg _ _ _) (sn (f01 j).2)
    linarith
  have n1 : a ≠ e := by rintro rfl; linarith
  have n2 : a ≠ c := hac.ne
  have n4 : a ≠ d := by rintro rfl; exact hae hde.symm
  have n6 : c ≠ d := hcd.ne
  have w1 : b ≠ a := by rintro rfl; exact cw hac.symm
  have w3 : b ≠ c := hw1.ne.symm
  have w4 : b ≠ d := hw2.ne.symm
  have mE : ∀ j ∈ ((cell a e c).erase d).erase b, j ≠ a ∧ j ≠ e ∧ j ≠ c ∧ j ≠ d ∧ j ≠ b := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase, mem_cell] at hj
    exact ⟨hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2, hj.2.1, hj.1⟩
  have fed := hmin d w4.symm
  have re : ∑ j, adjacency G e j * (f j - f e) = x * m - x * f e := by
    have := hf e; unfold lap at this
    have h2 : ∑ j, adjacency G e j * (f j - f e) = - ∑ j, adjacency G e j * (f e - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  have re' := re
  have sF := Finset.sum_le_sum fun j hj => tyF' G f a e c d j (f01 j).2 (f01 c).2 (hmin j (mE j hj).2.2.2.2) fed
    (dom j (mE j hj).2.2.1 (mE j hj).2.2.2.1 (mE j hj).2.2.2.2)
  have sG := Finset.sum_le_sum fun j hj => tyG G g a e c d j g01 (mE j hj).1.symm (mE j hj).2.1.symm (mE j hj).2.2.1.symm (mE j hj).2.2.2.1.symm
    (dom j (mE j hj).2.2.1 (mE j hj).2.2.2.1 (mE j hj).2.2.2.2)
  have eF := pairF G f x m hf c d
  have eG := pairF Gᶜ g y k hg e a
  have gw : 0 ≤ 1 - (g e - g a) + (adjacency Gᶜ e b * (g e - g b) - adjacency Gᶜ a b * (g a - g b)) := by
    obtain ⟨g0, g1⟩ := g01 b
    obtain ⟨c0, c1⟩ := g01 a
    obtain ⟨d0, d1⟩ := g01 e
    rw [compl_entry G e b heb, compl_entry G a b w1.symm]
    by_cases p : G.Adj a b <;> by_cases q : G.Adj e b <;> simp only [adj_one, adj_zero, p, q, not_false_eq_true] <;>
      first | (exfalso; exact hab p) | linarith
  have hA : adjacency G e b = 0 ∨ adjacency G e b = 1 := by
    by_cases p : G.Adj e b
    · right; exact adj_one p
    · left; exact adj_zero p
  rw [split6 n1 n2 hec n4 hed n6 w1 heb.symm w3 w4] at eF eG hgy re ra
  have hNN : 0 ≤ ∑ j ∈ ((cell a e c).erase d).erase b, ty G a e c d j := Finset.sum_nonneg fun j _ => (ty01 G a e c d j).1
  have hM : 0 ≤ ∑ j ∈ ((cell a e c).erase d).erase b, (1 - ty G a e c d j) := Finset.sum_nonneg fun j _ => sn (ty01 G a e c d j).2
  have cF : 0 ≤ ∑ j ∈ ((cell a e c).erase d).erase b, adjacency G a j * (1 - f j) := Finset.sum_nonneg fun j _ =>
    mn (adj_nonneg _ _ _) (sn (f01 j).2)
  have cF2 : 0 ≤ ∑ j ∈ ((cell a e c).erase d).erase b, adjacency G e j * (f j - f e) := Finset.sum_nonneg fun j hj =>
    mn (adj_nonneg _ _ _) (sn (hmin j (mE j hj).2.2.2.2))
  have cG : 0 ≤ ∑ j ∈ ((cell a e c).erase d).erase b, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) := Finset.sum_nonneg fun j _ =>
    add_nonneg (mn (adj_nonneg _ _ _) (sn (g01 j).2)) (mn (adj_nonneg _ _ _) (g01 j).1)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at sF sG
  rw [Finset.sum_add_distrib] at sF
  generalize ∑ j ∈ ((cell a e c).erase d).erase b, ty G a e c d j = N at *
  generalize ∑ j ∈ ((cell a e c).erase d).erase b, (1 - ty G a e c d j) = M at *
  have hgy' := hgy
  rw [compl_entry G e a n1.symm, compl_entry G e c hec, compl_entry G e d hed, compl_entry G a e n1, compl_entry G a c n2, compl_entry G a d n4,
    adj_zero (Gᶜ.irrefl (v := a)), adj_zero (Gᶜ.irrefl (v := e))] at eG
  rw [compl_entry G c a n2.symm, compl_entry G c e hec.symm, compl_entry G c d n6, compl_entry G d a n4.symm, compl_entry G d e hed.symm, compl_entry G d c n6.symm,
    adj_zero (Gᶜ.irrefl (v := c)), adj_zero (Gᶜ.irrefl (v := d)), adj_one hw1, adj_one hw2] at hgy
  simp only [adj_symm G c a, adj_symm G d a, adj_symm G c e, adj_symm G d e, adj_symm G d c, adj_symm G e a, adj_one hac, adj_one hde, adj_one hcd,
    adj_zero hae, adj_zero had, adj_zero hbe, adj_zero cw, adj_zero dw, adj_zero hab, adj_zero (G.irrefl (v := a)), adj_zero (G.irrefl (v := e)),
    adj_zero (G.irrefl (v := c)), adj_zero (G.irrefl (v := d)), fa, fb, gc, gd] at eF eG re ra hgy
  obtain ⟨c0, c1⟩ := f01 c
  obtain ⟨d0, d1⟩ := f01 d
  obtain ⟨a0, a1⟩ := g01 a
  obtain ⟨b0, b1⟩ := g01 e
  have hU : 1 - (g e - g a) ≤ y - 1 := by linarith
  have k2 : (1 - (y-1) + M) * (g e - g a) ≤ (1 - (g e - g a)) * (1 + N) + (y - 1) := by linarith
  have k2' : (1 - (y-1) + M) * (1 - (y-1)) ≤ (y-1) * (1 + N) + (y - 1) :=
    lift_ineq _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) hU le_rfl k2
  have ff : x * f e ≤ x * x := ml (fe.trans xm1) x0.le
  have xf0 : 0 ≤ x * f e := mn x0.le e0
  have fex : f e ≤ x := fe.trans xm1
  rcases hA with hA | hA
  · rw [hA] at re
    have hP : (1 - f c) + (f d - f e) ≤ x - x * f e := by linarith
    have k1 : (2 - x + N) * (f c - f d) ≤ ((1 - f c) + (f d - f e)) * M + (x - x * f e) := by linarith
    have hD : (1-x)^2 ≤ f c - f d := by
      have := mn (by linarith : 0 ≤ 1 - x) (sn fex)
      linarith
    have k1' : (2 - x + N) * (1-x)^2 ≤ x * M + x :=
      lift_ineq _ _ _ _ _ _ _ _ (by linarith) hM hD (by linarith) (by linarith) k1
    exact elimNM x (y-1) N M _ x (by linarith) (by linarith) x0 hM (pow_pos (by linarith) 2) x0.le k1' k2' (sB0 x x0 hx1)
  · have heb' : G.Adj e b := by
      by_contra q; rw [adj_zero q] at hA; norm_num at hA
    rw [hA] at re
    have hP : (1 - f c) + (f d - f e) ≤ x - x * f e + f e := by linarith
    have k1 : (2 - x + N) * (f c - f d) ≤ ((1 - f c) + (f d - f e)) * M + (x - x * f e + f e) := by linarith
    have hX : x - x * f e + f e ≤ 2*x - x^2 := by
      have := mn (by linarith : 0 ≤ 1 - x) (sn fex)
      linarith
    obtain ⟨q1, q2, q3⟩ := sq_facts x x0 hx1
    have hD : 1-3*x+x^2 ≤ f c - f d := by linarith
    by_cases h36 : x ≤ 36/100
    · have k1' : (2 - x + N) * (1-3*x+x^2) ≤ (2*x-x^2) * M + (2*x-x^2) :=
        lift_ineq _ _ _ _ _ _ _ _ (by linarith) hM hD (hP.trans hX) hX k1
      exact elimNM x (y-1) N M _ _ (by linarith) (by linarith) x0 hM (D0_pos x x0 h36) q2 k1' k2' (sB1 x x0 h36)
    push Not at h36
    have hX2 : 2*x - x^2 ≤ 67/100 := q1
    have D6 : f c - f d ≤ 6/100 := smallD x (y-1) N M _ _ _ (by linarith) (by linarith) x0 hx1 hM hNN (hX.trans hX2) ((hP.trans hX).trans hX2) k1 k2'
    have fc := fN c hac
    have cnt := T0_count G y hy1 (by linarith) g k a b c d e gc gd g01 hg (by rw [split6 n1 n2 hec n4 hed n6 w1 heb.symm w3 w4]; exact hgy') hw1 hw2 heb
      (cA.2 ⟨hec.symm, fun q => hbe q.symm⟩) hed hac.symm (cA.2 ⟨n4.symm, fun q => had q.symm⟩)
      (fun q => hae q.symm) (fun q => hab q.symm) (Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d ∧ (G.Adj e j ∨ G.Adj b j))
      (fun j j1 j2 j3 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at j3; tauto)
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨-, -, q | q⟩; exacts [hae q.symm, hab q.symm])
    have lf := low_flow G f x m (x*m + 15/100) (94/100 - x + x*m) b c d (by linarith) fb f01 hf rb (by linarith) (by linarith) (by linarith)
      (Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 15/100) (by simp) w3.symm w4.symm dom
    have sub : (Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d ∧ (G.Adj e j ∨ G.Adj b j)) ⊆ (Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 15/100) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨j1, j2, j3⟩ := hj
      have jb : j ≠ b := by rintro rfl; exact cw j1
      refine ⟨jb, ?_⟩
      rcases j3 with q | q
      · have s2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {d, j}) (t := Finset.univ.erase b) (f := fun j => adjacency G e j * (f j - f e))
          (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [w4.symm, jb])
          (fun i hi _ => mn (adj_nonneg _ _ _) (sn (hmin i (Finset.mem_erase.1 hi).1)))
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), fb, hA] at re'
        rw [Finset.sum_pair j2.symm, adj_one hde, adj_one q] at s2
        have hh : (3 - x) * f e ≤ (3 - x) * (x*m) := ml fe (by linarith)
        have hh2 : (2 - x) * (x*m) ≤ (2 - x) * x := ml xm1 (by linarith)
        linarith
      · linarith [fR j q]
    have ccard : ((Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d ∧ (G.Adj e j ∨ G.Adj b j)).card : ℝ) ≤ ((Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 15/100).card : ℝ) := by
      exact_mod_cast Finset.card_le_card sub
    generalize ((Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d ∧ (G.Adj e j ∨ G.Adj b j)).card : ℝ) = K at *
    generalize ((Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 15/100).card : ℝ) = K' at *
    have K13 : 13 ≤ K := K13_lem (y-1) K (by linarith) (by linarith) (by
      have e : 1 - (y-1) = 2 - y := by ring
      rw [e]; exact cnt)
    have dl := dl_lem x (x*m) x0 hx1 xm1
    have := ml dl (by linarith : 0 ≤ K')
    linarith
theorem T_key {n : ℕ} (G : SimpleGraph (Fin n)) (y : ℝ) (y1 : 1 ≤ y) (y2 : y < 138/100)
    (g : Fin n → ℝ) (k : ℝ) (b c d : Fin n)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (bT : ∀ j, G.Adj c j → j ≠ d → Gᶜ.Adj j b ∧ ∃ e, e ≠ b ∧ e ≠ d ∧ Gᶜ.Adj c e ∧ Gᶜ.Adj j e)
    (l0 : Fin n) (l1 : G.Adj c l0) (l2 : l0 ≠ d) : g l0 = 1 ∧ adjacency Gᶜ d l0 = 0 := by
  classical
  have db : d ≠ b := hw2.ne
  have B01 : ∀ i j, 0 ≤ adjacency Gᶜ i j ∧ adjacency Gᶜ i j ≤ 1 := by
    intro i j
    by_cases p : Gᶜ.Adj i j
    · rw [adj_one p]; norm_num
    · rw [adj_zero p]; norm_num
  have rc : ∑ j, adjacency Gᶜ c j * (1 - g j) = y * (1 - k) := by
    have := hg c; unfold lap at this; rwa [gc] at this
  have nc : ∀ j, 0 ≤ adjacency Gᶜ c j * (1 - g j) := fun j => mn (B01 _ _).1 (sn (g01 j).2)
  have nd : ∀ j, 0 ≤ adjacency Gᶜ d j * g j := fun j => mn (B01 _ _).1 (g01 j).1
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => G.Adj c j ∧ j ≠ d).exists_min_image g ⟨l0, by simp [l1, l2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  obtain ⟨j1, j2⟩ := hj
  obtain ⟨jb, e, be', de', ce, je⟩ := bT j j1 j2
  have be : b ≠ e := be'.symm
  have de : d ≠ e := de'.symm
  have tw : ∀ l ∈ Finset.univ, adjacency Gᶜ j l * (g j - g l) ≤ adjacency Gᶜ c l * (1 - g l) + (if l = b then g j - 1 else 0)
      + (if l = e then g j - 1 else 0) + (if l = d then adjacency Gᶜ d j * g j else 0) := by
    intro l _
    obtain ⟨g0, g1⟩ := g01 l
    obtain ⟨h0, h1⟩ := g01 j
    by_cases lb : l = b
    · subst lb
      rw [if_pos rfl, if_neg be, if_neg db.symm, adj_one hw1, adj_one jb]; linarith
    by_cases le : l = e
    · subst le
      rw [if_neg lb, if_pos rfl, if_neg de.symm, adj_one je, adj_one ce]; linarith
    by_cases ld : l = d
    · subst ld
      rw [if_neg lb, if_neg le, if_pos rfl, gd, adj_symm Gᶜ j l]
      linarith [nc l, (B01 c l).1]
    rw [if_neg lb, if_neg le, if_neg ld]
    by_cases lc : l = c
    · subst lc
      rw [gc, adj_symm Gᶜ j l, adj_zero (fun q => (cA.1 q).2 j1)]; linarith [(B01 l l).1]
    by_cases q : G.Adj c l
    · have := hmin l ⟨q, ld⟩
      linarith [nc l, mn (B01 j l).1 (sn this)]
    · rw [adj_one (cA.2 ⟨Ne.symm lc, q⟩)]
      by_cases r : Gᶜ.Adj j l
      · rw [adj_one r]; linarith
      · rw [adj_zero r]; linarith
  have s := Finset.sum_le_sum tw
  have rj := hg j
  unfold lap at rj
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at s
  rw [rj, rc] at s
  obtain ⟨h0, h1⟩ := g01 j
  have jd : ¬ Gᶜ.Adj d j := by
    intro q
    rw [adj_one q] at s
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, j}) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      (fun i _ _ => add_nonneg (nc i) (nd i))
    rw [hgy, Finset.sum_pair jb.ne.symm, adj_one hw1, adj_one hw2, adj_one q] at u
    have := nc j
    nlinarith
  rw [adj_zero jd] at s
  have gj : g j = 1 := by nlinarith
  have gl : g l0 = 1 := le_antisymm (g01 l0).2 (gj ▸ hmin l0 ⟨l1, l2⟩)
  refine ⟨gl, adj_zero fun q => ?_⟩
  have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, l0}) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
    (fun i _ _ => add_nonneg (nc i) (nd i))
  rw [hgy, Finset.sum_pair (bT l0 l1 l2).1.ne.symm, adj_one hw1, adj_one hw2, adj_one q, gl] at u
  linarith
theorem phi_low (x p : ℝ) (x1 : x < 42/100) (p0 : 0 ≤ p) (h : 1 - x ≤ (2 - x) * p) : 36/100 ≤ p := by
  by_contra q
  push Not at q
  nlinarith
theorem low_num (x p : ℝ) (x0 : 0 < x) (x1 : x < 42/100) (h : p ≤ x) : (2 - x) * p - (1 - x) ≤ 84/1000 := by
  nlinarith [mn (by linarith : 0 ≤ 2 - x) (sn h)]
theorem core_two_A1 {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx38 : 38/100 < x) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d e : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) (hac : a ≠ c) (had : a ≠ d)
    (rb : ∑ j, adjacency G b j * f j = x * m) (ra : ∑ j, adjacency G a j * (1 - f j) = x - x * m)
    (fN : ∀ j, G.Adj a j → 1 - f j ≤ x - x * m) (fR : ∀ j, G.Adj b j → f j ≤ x * m)
    (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d) (hmin : ∀ j, j ≠ b → f e ≤ f j) (fe : f e ≤ x * m)
    (hae : ¬ G.Adj a e) (hbe : G.Adj b e) (h0 : G.Adj a d) (h1 : G.Adj e d)
    (h2 : ∀ j, j ≠ d → ¬ (G.Adj a j ∧ G.Adj e j)) (hce : ¬ G.Adj c e) : False := by
  classical
  have ncb := (cA.1 hw1).2
  have ndb := (cA.1 hw2).2
  have cb : c ≠ b := hw1.ne
  have db : d ≠ b := hw2.ne
  have e0 := (f01 e).1
  have xm1 : x * m ≤ x := by
    have : 0 ≤ x - x * m := ra ▸ Finset.sum_nonneg fun j _ => mn (adj_nonneg _ _ _) (sn (f01 j).2)
    linarith
  have fd := fN d h0
  have re : ∑ j, adjacency G e j * (f j - f e) = x * m - x * f e := by
    have := hf e; unfold lap at this
    have h2 : ∑ j, adjacency G e j * (f j - f e) = - ∑ j, adjacency G e j * (f e - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), fb, adj_one hbe.symm] at re
  have ne : ∀ j ∈ Finset.univ.erase b, 0 ≤ adjacency G e j * (f j - f e) := fun j hj =>
    mn (adj_nonneg _ _ _) (sn (hmin j (Finset.mem_erase.1 hj).1))
  have s1 := Finset.single_le_sum ne (Finset.mem_erase.2 ⟨db, Finset.mem_univ d⟩)
  rw [adj_one h1, one_mul] at s1
  have p36 : 36/100 ≤ f e := phi_low x (f e) hx1 e0 (by linarith)
  have hR : ∀ j, G.Adj b j → j = e := by
    intro j hj
    by_contra q
    have s2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {e, j}) (f := fun j => adjacency G b j * f j)
      (fun i _ _ => mn (adj_nonneg _ _ _) (f01 i).1)
    rw [Finset.sum_pair (Ne.symm q), adj_one hbe, adj_one hj, rb] at s2
    linarith [hmin j hj.ne.symm]
  have hlow : ∀ j, j ≠ d → j ≠ b → G.Adj e j → f j ≤ x*m + 84/1000 := by
    intro j j1 j2 j3
    have s2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {d, j}) (t := Finset.univ.erase b) (f := fun j => adjacency G e j * (f j - f e))
      (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [db, j2]) (fun i hi _ => ne i hi)
    rw [Finset.sum_pair (Ne.symm j1), adj_one h1, adj_one j3] at s2
    have := low_num x (f e) x0 hx1 (fe.trans xm1)
    linarith
  by_cases hT : ∃ j, G.Adj c j ∧ j ≠ d ∧ G.Adj e j
  · obtain ⟨j, j1, j2, j3⟩ := hT
    have jb : j ≠ b := by rintro rfl; exact ncb j1
    have fj := hlow j j2 jb j3
    have fin : ∀ c' : Fin n, c' ≠ b → 1 - x + x*m ≤ f c' → (∀ j, j ≠ c' → j ≠ d → j ≠ b → G.Adj c' j ∨ G.Adj d j) → False := by
      intro c' cb' hc' dom'
      have dl : 28/100 ≤ (1 - x + x*m) - x*m - (1-x)*(x*m+84/1000) := by
        nlinarith [mn (by linarith : 0 ≤ 1 - x) (sn xm1)]
      have lf := low_flow G f x m (x*m + 84/1000) (1 - x + x*m) b c' d (by linarith) fb f01 hf rb hc' (by linarith) (by linarith)
        (Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 84/1000) (by simp) cb' db dom'
      have c2 : 2 ≤ (Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 84/1000).card := by
        rw [← Finset.card_pair (show e ≠ j from fun q => hce (q ▸ j1))]
        refine Finset.card_le_card (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨heb, by linarith⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨jb, fj⟩
      have c2' : (2:ℝ) ≤ (Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 84/1000).card := by exact_mod_cast c2
      have := ml dl (by linarith : (0:ℝ) ≤ (Finset.univ.filter fun v => v ≠ b ∧ f v ≤ x*m + 84/1000).card)
      linarith
    by_cases hca : G.Adj c a
    · exact fin c cb (by linarith [fN c hca.symm]) dom
    · have K := T_key G y hy1 (by linarith) g k b c d gc gd g01 hg hgy hw1 hw2 (by
        intro l l1 l2
        have lb : l ≠ b := by rintro rfl; exact ncb l1
        have le : l ≠ e := by rintro rfl; exact hce l1
        have la : l ≠ a := by rintro rfl; exact hca l1
        refine ⟨cA.2 ⟨lb, fun q => le (hR l q.symm)⟩, ?_⟩
        by_cases q : G.Adj e l
        · exact ⟨a, fun r => by rw [r, fb] at fa; norm_num at fa, had, cA.2 ⟨hac.symm, hca⟩,
            cA.2 ⟨la, fun r => h2 l l2 ⟨r.symm, q⟩⟩⟩
        · exact ⟨e, heb, hed, cA.2 ⟨hec.symm, hce⟩, cA.2 ⟨le, fun r => q r.symm⟩⟩)
      refine fin d db (by linarith) fun l l1 _ l3 => Or.inl ?_
      by_cases lc : l = c
      · rw [lc]; exact hcd.symm
      rcases dom l lc l1 l3 with q | q
      · by_contra r
        have := (K l q l1).2
        rw [adj_one (cA.2 ⟨Ne.symm l1, r⟩)] at this
        norm_num at this
      · exact q
  · push Not at hT
    exact core_two_T G y hy1 (by linarith) g k b c d e gc gd g01 hg hgy hcd hw1 hw2 hbe hce h1.symm
      (fun j j1 j2 => ⟨hT j j1 j2, fun q => hce (hR j q ▸ j1)⟩)
theorem A2_scalar (z g p K w T : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 4/100) (g0 : 0 ≤ g) (gz : g ≤ z) (K0 : 0 ≤ K) (hT : T ≤ p + K) (hw : w * g ≤ z)
    (h1 : (1 - z) * (1 - g) ≤ (1 + T) * g) (h2 : 145/1000 * (p + K) ≤ 42/100 * w + 136/1000) : False := by
  have a1 : (96/100:ℝ) * (96/100) ≤ (1 - z) * (1 - g) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have a2 := mr hT g0
  have a3 := mr h2 g0
  linarith
theorem core_two_A2 {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx38 : 38/100 < x) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d e : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) (hac : a ≠ c) (had : a ≠ d)
    (rb : ∑ j, adjacency G b j * f j = x * m) (ra : ∑ j, adjacency G a j * (1 - f j) = x - x * m)
    (fN : ∀ j, G.Adj a j → 1 - f j ≤ x - x * m) (fR : ∀ j, G.Adj b j → f j ≤ x * m)
    (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d) (hmin : ∀ j, j ≠ b → f e ≤ f j) (fe : f e ≤ x * m)
    (hae : ¬ G.Adj a e) (hbe : G.Adj b e) (h0 : G.Adj a d) (h1 : G.Adj e d)
    (h2 : ∀ j, j ≠ d → ¬ (G.Adj a j ∧ G.Adj e j)) (hce : G.Adj c e) (hca : ¬ G.Adj c a) : False := by
  classical
  have ncb := (cA.1 hw1).2
  have ndb := (cA.1 hw2).2
  have cb : c ≠ b := hw1.ne
  have db : d ≠ b := hw2.ne
  have e0 := (f01 e).1
  have xm1 : x * m ≤ x := by
    have : 0 ≤ x - x * m := ra ▸ Finset.sum_nonneg fun j _ => mn (adj_nonneg _ _ _) (sn (f01 j).2)
    linarith
  have fd := fN d h0
  have re : ∑ j, adjacency G e j * (f j - f e) = x * m - x * f e := by
    have := hf e; unfold lap at this
    have h2 : ∑ j, adjacency G e j * (f j - f e) = - ∑ j, adjacency G e j * (f e - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), fb, adj_one hbe.symm] at re
  have ne : ∀ j ∈ Finset.univ.erase b, 0 ≤ adjacency G e j * (f j - f e) := fun j hj =>
    mn (adj_nonneg _ _ _) (sn (hmin j (Finset.mem_erase.1 hj).1))
  have s1 := Finset.single_le_sum ne (Finset.mem_erase.2 ⟨db, Finset.mem_univ d⟩)
  rw [adj_one h1, one_mul] at s1
  have p36 : 36/100 ≤ f e := phi_low x (f e) hx1 e0 (by linarith)
  have hR : ∀ j, G.Adj b j → j = e := by
    intro j hj
    by_contra q
    have s2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {e, j}) (f := fun j => adjacency G b j * f j)
      (fun i _ _ => mn (adj_nonneg _ _ _) (f01 i).1)
    rw [Finset.sum_pair (Ne.symm q), adj_one hbe, adj_one hj, rb] at s2
    linarith [hmin j hj.ne.symm]
  have hlow : ∀ j, j ≠ d → j ≠ b → G.Adj e j → f j ≤ x*m + 84/1000 := by
    intro j j1 j2 j3
    have s2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {d, j}) (t := Finset.univ.erase b) (f := fun j => adjacency G e j * (f j - f e))
      (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [db, j2]) (fun i hi _ => ne i hi)
    rw [Finset.sum_pair (Ne.symm j1), adj_one h1, adj_one j3] at s2
    have := low_num x (f e) x0 hx1 (fe.trans xm1)
    linarith
  have fc := hlow c hcd.ne cb hce.symm
  have fd94 : 94/100 ≤ f d := by linarith
  have ab : a ≠ b := by rintro rfl; linarith
  have ce : c ≠ e := hce.ne
  have cab : Gᶜ.Adj c a := cA.2 ⟨hac.symm, hca⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), ∀ v, v ∈ W ↔ v ≠ b ∧ f v ≤ 75/100 ∧ ¬ G.Adj d v :=
    ⟨Finset.univ.filter fun v => v ≠ b ∧ f v ≤ 75/100 ∧ ¬ G.Adj d v, by simp⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin n), ∀ v, v ∈ U ↔ v ≠ b ∧ f v ≤ 75/100 :=
    ⟨Finset.univ.filter fun v => v ≠ b ∧ f v ≤ 75/100, by simp⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin n), ∀ v, v ∈ K ↔ G.Adj c v ∧ v ≠ d ∧ 75/100 < f v :=
    ⟨Finset.univ.filter fun v => G.Adj c v ∧ v ≠ d ∧ 75/100 < f v, by simp⟩
  have WU : W ⊆ U := fun v hv => (hU v).2 ⟨((hW v).1 hv).1, ((hW v).1 hv).2.1⟩
  have cU : c ∈ U := (hU c).2 ⟨cb, by linarith⟩
  have eU : e ∈ U := (hU e).2 ⟨heb, by linarith⟩
  have cW : c ∉ W := fun h => ((hW c).1 h).2.2 hcd.symm
  have eW : e ∉ W := fun h => ((hW e).1 h).2.2 h1.symm
  have bU : b ∈ Uᶜ := by rw [Finset.mem_compl, hU]; intro h; exact h.1 rfl
  have dU : d ∈ Uᶜ := by rw [Finset.mem_compl, hU]; intro h; linarith [h.2]
  have K0 : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
  have pt : ∀ v ∈ U, (if v ∈ W then -(42/100) else 145/1000 : ℝ) + (if v = c then 142/1000 + 24/100 * (K.card : ℝ) else 0) + (if v = e then 142/1000 else 0)
      ≤ ∑ j ∈ U, adjacency G v j * (f v - f j) + adjacency G b v * f v := by
    intro v hv
    obtain ⟨v1, v2⟩ := (hU v).1 hv
    have hv0 := (f01 v).1
    have r := hf v
    unfold lap at r
    rw [← Finset.sum_add_sum_compl U, ← Finset.add_sum_erase _ _ bU, fb, adj_symm G v b, sub_zero] at r
    have np : ∀ j ∈ Uᶜ.erase b, 0 ≤ adjacency G v j * (f j - f v) := by
      intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      rw [Finset.mem_compl, hU] at j2
      refine mn (adj_nonneg _ _ _) ?_
      by_contra q
      exact j2 ⟨j1, by linarith⟩
    have neg : ∑ j ∈ Uᶜ.erase b, adjacency G v j * (f v - f j) = - ∑ j ∈ Uᶜ.erase b, adjacency G v j * (f j - f v) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [neg] at r
    have xv : 0 ≤ x * f v := mn x0.le hv0
    by_cases vW : v ∈ W
    · rw [if_pos vW, if_neg (show v ≠ c from fun q => cW (q ▸ vW)), if_neg (show v ≠ e from fun q => eW (q ▸ vW))]
      have := Finset.sum_nonneg np
      linarith
    rw [if_neg vW]
    have dv : G.Adj d v := by by_contra q; exact vW ((hW v).2 ⟨v1, v2, q⟩)
    have dmem : d ∈ Uᶜ.erase b := Finset.mem_erase.2 ⟨db, dU⟩
    have mar := mn (by linarith : 0 ≤ (1 - x) - 58/100) (by linarith : 0 ≤ 1 - f v)
    by_cases vc : v = c
    · subst vc
      rw [if_pos rfl, if_neg ce]
      have dK : d ∉ K := fun h => ((hK d).1 h).2.1 rfl
      have sb : insert d K ⊆ Uᶜ.erase b := by
        refine Finset.insert_subset dmem fun l hl => ?_
        obtain ⟨l1, l2, l3⟩ := (hK l).1 hl
        refine Finset.mem_erase.2 ⟨fun q => ncb (q ▸ l1), ?_⟩
        rw [Finset.mem_compl, hU]; intro h; linarith [h.2]
      have s3 := Finset.sum_le_sum_of_subset_of_nonneg sb (fun i hi _ => np i hi)
      rw [Finset.sum_insert dK, adj_one dv.symm] at s3
      have s4 : ∑ l ∈ K, (24/100:ℝ) ≤ ∑ l ∈ K, adjacency G v l * (f l - f v) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨l1, l2, l3⟩ := (hK l).1 hl
        rw [adj_one l1]; linarith
      rw [Finset.sum_const, nsmul_eq_mul] at s4
      linarith
    · rw [if_neg vc]
      have s3 := Finset.single_le_sum np dmem
      rw [adj_one dv.symm] at s3
      by_cases ve : v = e
      · rw [if_pos ve]
        have : f v ≤ 42/100 := by rw [ve]; linarith
        linarith
      · rw [if_neg ve]; linarith
  have S := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib (f := fun v => ∑ j ∈ U, adjacency G v j * (f v - f j)), cell_row_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos cU, if_pos eU, ← Finset.sum_sdiff WU,
    Finset.sum_congr rfl (g := fun _ => (145/1000:ℝ)) (fun v hv => if_neg (Finset.mem_sdiff.1 hv).2),
    Finset.sum_congr (s₁ := W) rfl (g := fun _ => (-(42/100):ℝ)) (fun v hv => if_pos hv), Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at S
  have S2 : ∑ v ∈ U, adjacency G b v * f v ≤ x * m := by
    rw [← rb]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => mn (adj_nonneg _ _ _) (f01 i).1
  have p2 : (2:ℝ) ≤ (U \ W).card := by
    have : 2 ≤ (U \ W).card := by
      rw [← Finset.card_pair ce]
      exact Finset.card_le_card (Finset.insert_subset (Finset.mem_sdiff.2 ⟨cU, cW⟩) (Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨eU, eW⟩)))
    exact_mod_cast this
  by_cases We : W = ∅
  · rw [We, Finset.card_empty] at S
    rw [We] at p2
    push_cast at S
    linarith
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.2 We
  have Wc : ∀ v ∈ W, G.Adj c v ∧ v ≠ d ∧ Gᶜ.Adj d v ∧ ¬ G.Adj a v ∧ ¬ G.Adj b v := by
    intro v hv
    obtain ⟨v1, v2, v3⟩ := (hW v).1 hv
    have vd : v ≠ d := by rintro rfl; linarith
    have vc : v ≠ c := fun q => cW (q ▸ hv)
    exact ⟨(dom v vc vd v1).resolve_right v3, vd, cA.2 ⟨vd.symm, v3⟩, fun q => by linarith [fN v q],
      fun q => eW (hR v q ▸ hv)⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : Finset (Fin n), ∀ v, v ∈ T0 ↔ G.Adj c v ∧ v ≠ d ∧ v ∉ W :=
    ⟨Finset.univ.filter fun v => G.Adj c v ∧ v ≠ d ∧ v ∉ W, by simp⟩
  obtain ⟨j, j1, j2, j3, jmin, jz, jc⟩ := T0_min G y hy1 (by linarith) g k w0 b c d a gc gd g01 hg hgy hw1 hw2 ab cab had
    (Wc w0 hw0).1 (Wc w0 hw0).2.2.1 (Wc w0 hw0).2.2.2.1 (Wc w0 hw0).2.2.2.2 T0
    (fun l l1 l2 l3 => by
      have : l ∈ W := by by_contra q; exact l3 ((hT0 l).2 ⟨l1, l2, q⟩)
      exact (Wc l this).2.2.2) (fun h => ((hT0 w0).1 h).2.2 hw0)
  have T0le : (T0.card : ℝ) ≤ (U \ W).card + K.card := by
    have : T0 ⊆ (U \ W) ∪ K := by
      intro v hv
      obtain ⟨v1, v2, v3⟩ := (hT0 v).1 hv
      by_cases q : f v ≤ 75/100
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨(hU v).2 ⟨fun r => ncb (r ▸ v1), q⟩, v3⟩)
      · exact Finset.mem_union_right _ ((hK v).2 ⟨v1, v2, not_le.1 q⟩)
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have Wz : (W.card : ℝ) * g j ≤ y - 1 := by
    have bW : b ∉ W := fun h => ((hW b).1 h).1 rfl
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert b W)) (f := fun j => adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j)
      (fun i _ _ => add_nonneg (mn (adj_nonneg _ _ _) (sn (g01 i).2)) (mn (adj_nonneg _ _ _) (g01 i).1))
    rw [hgy, Finset.sum_insert bW, adj_one hw1, adj_one hw2] at u
    have u2 : ∑ l ∈ W, g j ≤ ∑ l ∈ W, (adjacency Gᶜ c l * (1 - g l) + adjacency Gᶜ d l * g l) := by
      refine Finset.sum_le_sum fun l hl => ?_
      obtain ⟨l1, l2, l3, -, -⟩ := Wc l hl
      rw [adj_one l3]
      have := jmin l ⟨l1, l2, fun h => ((hT0 l).1 h).2.2 hl⟩
      linarith [mn (adj_nonneg Gᶜ c l) (sn (g01 l).2)]
    rw [Finset.sum_const, nsmul_eq_mul] at u2
    linarith
  exact A2_scalar (y-1) (g j) (U \ W).card K.card W.card T0.card (by linarith) (by linarith) (g01 j).1 jz K0 T0le Wz (by
    have e1 : 1 - (y-1) = 2 - y := by ring
    rw [e1]; exact jc) (by linarith)
theorem core_two_A {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx38 : 38/100 < x) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d e j0 : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) (hac : a ≠ c) (had : a ≠ d)
    (rb : ∑ j, adjacency G b j * f j = x * m) (ra : ∑ j, adjacency G a j * (1 - f j) = x - x * m)
    (fN : ∀ j, G.Adj a j → 1 - f j ≤ x - x * m) (fR : ∀ j, G.Adj b j → f j ≤ x * m)
    (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d) (hmin : ∀ j, j ≠ b → f e ≤ f j) (fe : f e ≤ x * m)
    (hae : ¬ G.Adj a e) (hbe : G.Adj b e) (h0 : G.Adj a j0) (h1 : G.Adj e j0)
    (h2 : ∀ j, j ≠ j0 → ¬ (G.Adj a j ∧ G.Adj e j)) : False := by
  have ab : a ≠ b := by rintro rfl; linarith
  have g01' : ∀ i, 0 ≤ (fun i => 1 - g i) i ∧ (fun i => 1 - g i) i ≤ 1 := fun i => ⟨by linarith [(g01 i).2], by linarith [(g01 i).1]⟩
  have gy' : ∑ j, (adjacency Gᶜ d j * (1 - (1 - g j)) + adjacency Gᶜ c j * (1 - g j)) = y := by
    rw [← hgy]; exact Finset.sum_congr rfl fun j _ => by ring
  have dom' := fun j j1 j2 j3 => (dom j j2 j1 j3).symm
  by_cases jd : G.Adj a d ∧ G.Adj e d
  · have j0d : d = j0 := by by_contra q; exact h2 d q jd
    subst j0d
    by_cases hce : G.Adj c e
    · exact core_two_A2 G x y x0 hy1 hx38 hx1 hs f g m k a b c d e fa fb f01 hf gc gd g01 hg hgy hab hab' hcd hw1 hw2 dom hac had rb ra fN fR
        heb hec hed hmin fe hae hbe h0 h1 h2 hce (fun q => h2 c hcd.ne ⟨q.symm, hce.symm⟩)
    · exact core_two_A1 G x y x0 hy1 hx38 hx1 hs f g m k a b c d e fa fb f01 hf gc gd g01 hg hgy hab hab' hcd hw1 hw2 dom hac had rb ra fN fR
        heb hec hed hmin fe hae hbe h0 h1 h2 hce
  by_cases jc : G.Adj a c ∧ G.Adj e c
  · have j0c : c = j0 := by by_contra q; exact h2 c q jc
    subst j0c
    by_cases hde : G.Adj d e
    · exact core_two_A2 G x y x0 hy1 hx38 hx1 hs f (fun i => 1 - g i) m (1-k) a b d c e fa fb f01 hf (by simp [gd]) (by simp [gc]) g01' (lap_flip _ g y k hg) gy'
        hab hab' hcd.symm hw2 hw1 dom' had hac rb ra fN fR
        heb hed hec hmin fe hae hbe h0 h1 h2 hde (fun q => h2 d hcd.ne.symm ⟨q.symm, hde.symm⟩)
    · exact core_two_A1 G x y x0 hy1 hx38 hx1 hs f (fun i => 1 - g i) m (1-k) a b d c e fa fb f01 hf (by simp [gd]) (by simp [gc]) g01' (lap_flip _ g y k hg) gy'
        hab hab' hcd.symm hw2 hw1 dom' had hac rb ra fN fR
        heb hed hec hmin fe hae hbe h0 h1 h2 hde
  rcases dom a hac had ab with q | q
  · have q3 : ¬ G.Adj e c := fun r => jc ⟨q.symm, r⟩
    have q2 : G.Adj d e := (dom e hec hed heb).resolve_left fun r => q3 r.symm
    exact core_two_B G x y x0 hy1 hx1 hs f g m k a b c d e fa fb f01 hf gc gd g01 hg hgy hab hcd hw1 hw2 dom rb ra fN fR heb hec hed hmin fe hae
      q.symm (fun r => jd ⟨r, q2.symm⟩) q3 q2.symm
  · have q3 : ¬ G.Adj e d := fun r => jd ⟨q.symm, r⟩
    have q2 : G.Adj c e := (dom e hec hed heb).resolve_right fun r => q3 r.symm
    exact core_two_B G x y x0 hy1 hx1 hs f (fun i => 1 - g i) m (1-k) a b d c e fa fb f01 hf (by simp [gd]) (by simp [gc])
      g01' (lap_flip _ g y k hg) gy' hab hcd.symm hw2 hw1 dom'
      rb ra fN fR heb hed hec hmin fe hae q.symm (fun r => jc ⟨r, q2.symm⟩) q3 q2.symm
theorem core_two_w {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) (hac : a ≠ c) (had : a ≠ d) : False := by
  classical
  have cb : c ≠ b := hw1.ne
  have db : d ≠ b := hw2.ne
  have ncb := (cA.1 hw1).2
  have ndb := (cA.1 hw2).2
  have ab : a ≠ b := by rintro rfl; linarith
  have na : ∀ j, 0 ≤ adjacency G a j * (1 - f j) := fun j => mn (adj_nonneg _ _ _) (sn (f01 j).2)
  have nb : ∀ j, 0 ≤ adjacency G b j * f j := fun j => mn (adj_nonneg _ _ _) (f01 j).1
  have rb : ∑ j, adjacency G b j * f j = x * m := by
    have := hf b; unfold lap at this; rw [fb] at this
    have h2 : ∑ j, adjacency G b j * f j = - ∑ j, adjacency G b j * (0 - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  have ra : ∑ j, adjacency G a j * (1 - f j) = x - x * m := by
    rw [Finset.sum_add_distrib, rb] at hfx; linarith
  have fN : ∀ j, G.Adj a j → 1 - f j ≤ x - x * m := by
    intro j h
    have := Finset.single_le_sum (f := fun j => adjacency G a j * (1 - f j)) (fun j _ => na j) (Finset.mem_univ j)
    rwa [ra, adj_one h, one_mul] at this
  have fR : ∀ j, G.Adj b j → f j ≤ x * m := by
    intro j h
    have := Finset.single_le_sum (f := fun j => adjacency G b j * f j) (fun j _ => nb j) (Finset.mem_univ j)
    rwa [rb, adj_one h, one_mul] at this
  have xm0 : 0 ≤ x * m := rb ▸ Finset.sum_nonneg fun j _ => nb j
  have xm1 : 0 ≤ x - x * m := ra ▸ Finset.sum_nonneg fun j _ => na j
  obtain ⟨r, hr⟩ : ∃ r, G.Adj b r := by
    have : Nontrivial (Fin n) := ⟨c, b, cb⟩
    exact hG.preconnected.exists_adj_of_nontrivial b
  obtain ⟨e, he, hmin⟩ := (Finset.univ.erase b).exists_min_image f ⟨c, by simp [cb]⟩
  have heb : e ≠ b := (Finset.mem_erase.1 he).1
  have hmin' : ∀ j, j ≠ b → f e ≤ f j := fun j hj => hmin j (by simp [hj])
  have fe : f e ≤ x * m := (hmin' r hr.ne.symm).trans (fR r hr)
  have e0 := (f01 e).1
  have hae : ¬ G.Adj a e := fun q => by linarith [fN e q]
  have hea : e ≠ a := by rintro rfl; linarith
  have re : ∑ j, adjacency G e j * (f j - f e) = x * m - x * f e := by
    have := hf e; unfold lap at this
    have h2 : ∑ j, adjacency G e j * (f j - f e) = - ∑ j, adjacency G e j * (f e - f j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), fb] at re
  have ne : ∀ j ∈ Finset.univ.erase b, 0 ≤ adjacency G e j * (f j - f e) := fun j hj =>
    mn (adj_nonneg _ _ _) (sn (hmin j hj))
  have xe : x * f e ≤ x * x := by nlinarith
  have xe0 : 0 ≤ x * f e := mn x0.le e0
  -- a common neighbour forces `b ~ e` and `x > .38`
  have common : ∀ j, G.Adj a j → G.Adj e j → G.Adj b e ∧ 38/100 < x := by
    intro j j1 j2
    have jb : j ≠ b := by rintro rfl; exact hab j1
    have s1 := Finset.single_le_sum ne (Finset.mem_erase.2 ⟨jb, Finset.mem_univ j⟩)
    rw [adj_one j2, one_mul] at s1
    have := fN j j1
    have hbe : G.Adj b e := by
      by_contra q
      rw [adj_zero (fun r => q r.symm)] at re
      nlinarith
    rw [adj_one hbe.symm] at re
    refine ⟨hbe, ?_⟩
    by_contra q
    push Not at q
    nlinarith
  have hec : e ≠ c := by
    rintro rfl
    rcases dom a hac had ab with q | q
    · exact hae q.symm
    · have hbe := (common d q.symm hcd).1
      exact ncb hbe.symm
  have hed : e ≠ d := by
    rintro rfl
    rcases dom a hac had ab with q | q
    · have hbe := (common c q.symm hcd.symm).1
      exact ndb hbe.symm
    · exact hae q.symm
  by_cases hcom : ∃ j, G.Adj a j ∧ G.Adj e j
  · obtain ⟨j0, h0, h1⟩ := hcom
    obtain ⟨hbe, h38⟩ := common j0 h0 h1
    refine core_two_A G hG x y x0 hy1 h38 hx1 hs f g m k a b c d e j0 fa fb f01 hf gc gd g01 hg hgy hab hab' hcd hw1 hw2 dom hac had rb ra fN fR
      heb hec hed hmin' fe hae hbe h0 h1 ?_
    rintro j hj ⟨q1, q2⟩
    have jb : j ≠ b := by rintro rfl; exact hab q1
    have j0b : j0 ≠ b := by rintro rfl; exact hab h0
    have s2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {j0, j}) (t := Finset.univ.erase b) (f := fun j => adjacency G e j * (f j - f e))
      (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [j0b, jb]) (fun i hi _ => ne i hi)
    rw [Finset.sum_pair hj.symm, adj_one h1, adj_one q2] at s2
    rw [adj_one hbe.symm] at re
    have p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j0, j}) (f := fun j => adjacency G a j * (1 - f j)) (fun i _ _ => na i)
    rw [Finset.sum_pair hj.symm, adj_one h0, adj_one q1, ra] at p
    nlinarith
  push Not at hcom
  have hN : ∀ j, ¬ (G.Adj a j ∧ G.Adj e j) := fun j q => hcom j q.1 q.2
  rcases dom a hac had ab with q | q
  · have q2 : G.Adj d e := (dom e hec hed heb).resolve_left fun r => hN c ⟨q.symm, r.symm⟩
    exact core_two_B G x y x0 hy1 hx1 hs f g m k a b c d e fa fb f01 hf gc gd g01 hg hgy hab hcd hw1 hw2 dom rb ra fN fR heb hec hed hmin' fe hae
      q.symm (fun r => hN d ⟨r, q2.symm⟩) (fun r => hN c ⟨q.symm, r⟩) q2.symm
  · have q2 : G.Adj c e := (dom e hec hed heb).resolve_right fun r => hN d ⟨q.symm, r.symm⟩
    exact core_two_B G x y x0 hy1 hx1 hs f (fun i => 1 - g i) m (1-k) a b d c e fa fb f01 hf (by simp [gd]) (by simp [gc])
      (fun i => ⟨by linarith [(g01 i).2], by linarith [(g01 i).1]⟩) (lap_flip _ g y k hg)
      (by rw [← hgy]; exact Finset.sum_congr rfl fun j _ => by ring) hab hcd.symm hw2 hw1 (fun j j1 j2 j3 => (dom j j2 j1 j3).symm)
      rb ra fN fR heb hed hec hmin' fe hae q.symm (fun r => hN c ⟨r, q2.symm⟩) (fun r => hN d ⟨q.symm, r⟩) q2.symm
theorem core_two_b {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (x y : ℝ) (x0 : 0 < x) (hy1 : 1 ≤ y) (hx1 : x < 42/100) (hs : x + y < 142/100)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m))
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k))
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c b) (hw2 : Gᶜ.Adj d b)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ b → G.Adj c j ∨ G.Adj d j) : False := by
  by_cases hac : a = c
  · subst hac
    exact core_two_ov G hG x y x0 hy1 hx1 hs f g m k b a d fa fb f01 hf hfx gc gd g01 hg hgy hab' hcd hw1 hw2 dom
  by_cases had : a = d
  · subst had
    exact core_two_ov G hG x y x0 hy1 hx1 hs f (fun i => 1 - g i) m (1-k) b a c fa fb f01 hf hfx (by simp [gd]) (by simp [gc])
      (fun i => ⟨by linarith [(g01 i).2], by linarith [(g01 i).1]⟩) (lap_flip _ g y k hg)
      (by rw [← hgy]; exact Finset.sum_congr rfl fun j _ => by ring) hab' hcd.symm hw2 hw1 (fun j j1 j2 j3 => (dom j j2 j1 j3).symm)
  exact core_two_w G hG x y x0 hy1 hx1 hs f g m k a b c d fa fb f01 hf hfx gc gd g01 hg hgy hab hab' hcd hw1 hw2 dom hac had
theorem core_two {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (x y : ℝ) (hx : x = algebraicConnectivity (by omega) G)
    (hy : y = algebraicConnectivity (by omega) Gᶜ) (hy1 : 1 ≤ y) (hx1 : x < 42/100) (hs : x + y < 142/100) (t : ℝ) (t0 : 0 < t) (t1 : t < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hst : x + y < 1 + t)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d w : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m)) (fm : ∑ i, f i = n * m)
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k)) (gm : ∑ i, g i = n * k)
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hw1 : Gᶜ.Adj c w) (hw2 : Gᶜ.Adj d w)
    (dom : ∀ j, j ≠ c → j ≠ d → j ≠ w → G.Adj c j ∨ G.Adj d j) : False := by
  have x0 : 0 < x := by rw [hx]; exact (spec (by omega) G hG).1
  have cw := (cA.1 hw1).2
  have dw := (cA.1 hw2).2
  have hcdne : c ≠ d := hcd.ne
  have g01' : ∀ i, 0 ≤ (fun i => 1 - g i) i ∧ (fun i => 1 - g i) i ≤ 1 := fun i => ⟨by linarith [(g01 i).2], by linarith [(g01 i).1]⟩
  have f01' : ∀ i, 0 ≤ (fun i => 1 - f i) i ∧ (fun i => 1 - f i) i ≤ 1 := fun i => ⟨by linarith [(f01 i).2], by linarith [(f01 i).1]⟩
  by_cases wb : w = b
  · subst wb
    exact core_two_b G hG x y x0 hy1 hx1 hs f g m k a w c d fa fb f01 hf hfx gc gd g01 hg hgy hab hab' hcd hw1 hw2 dom
  by_cases wa : w = a
  · subst wa
    exact core_two_b G hG x y x0 hy1 hx1 hs (fun i => 1 - f i) g (1-m) k b w c d (by simp [fb]) (by simp [fa]) f01' (lap_flip _ f x m hf)
      (by rw [← hfx]; exact Finset.sum_congr rfl fun j _ => by ring) gc gd g01 hg hgy (fun q => hab q.symm) (fun j q => hab' j ⟨q.2, q.1⟩) hcd hw1 hw2 dom
  have ac : a ≠ c := by
    rintro rfl
    by_cases e : b = d
    · rw [e] at hab; exact hab hcd
    rcases dom b (fun q => by rw [q, fa] at fb; norm_num at fb) e (Ne.symm wb) with k | k
    · exact hab k
    · exact hab' d ⟨hcd, k.symm⟩
  have ad : a ≠ d := by
    rintro rfl
    by_cases e : b = c
    · rw [e] at hab; exact hab hcd.symm
    rcases dom b e (fun q => by rw [q, fa] at fb; norm_num at fb) (Ne.symm wb) with k | k
    · exact hab' c ⟨hcd.symm, k.symm⟩
    · exact hab k
  have bc : b ≠ c := by
    rintro rfl
    rcases dom a ac ad (Ne.symm wa) with k | k
    · exact hab k.symm
    · exact hab' d ⟨k.symm, hcd⟩
  have bd : b ≠ d := by
    rintro rfl
    rcases dom a ac ad (Ne.symm wa) with k | k
    · exact hab' c ⟨k.symm, hcd.symm⟩
    · exact hab k.symm
  rcases dom a ac ad (Ne.symm wa) with k1 | k1
  · have k2 : G.Adj d b := (dom b bc bd (Ne.symm wb)).resolve_left fun e => hab' c ⟨k1.symm, e.symm⟩
    exact core_two_gen G x y x0 hy1 hx1 hs f g m k a b c d w fa fb f01 hf hfx gc gd g01 hg hgy hab hab' hcd hw1 hw2 dom k1.symm k2.symm
      (fun e => hab' d ⟨e, k2.symm⟩) (fun e => hab' c ⟨k1.symm, e⟩)
  · have k2 : G.Adj c b := (dom b bc bd (Ne.symm wb)).resolve_right fun e => hab' d ⟨k1.symm, e.symm⟩
    exact core_two_gen G x y x0 hy1 hx1 hs f (fun i => 1 - g i) m (1-k) a b d c w fa fb f01 hf hfx (by simp [gd]) (by simp [gc]) g01' (lap_flip _ g y k hg)
      (by rw [← hgy]; exact Finset.sum_congr rfl fun j _ => by ring) hab hab' hcd.symm hw2 hw1 (fun j j1 j2 j3 => (dom j j2 j1 j3).symm) k1.symm k2.symm
      (fun e => hab' c ⟨e, k2.symm⟩) (fun e => hab' d ⟨k1.symm, e⟩)
theorem core_anchored {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ DoubleLeaf G) (h2 : ¬ DoubleLeaf Gᶜ) (x y : ℝ) (hx : x = algebraicConnectivity (by omega) G)
    (hy : y = algebraicConnectivity (by omega) Gᶜ) (hxy : x ≤ y) (hs : x + y < 142/100) (t : ℝ) (t0 : 0 < t) (t1 : t < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hst : x + y < 1 + t)
    (f g : Fin n → ℝ) (m k : ℝ) (a b c d : Fin n) (fa : f a = 1) (fb : f b = 0) (f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hf : ∀ i, lap G f i = x * (f i - m)) (fm : ∑ i, f i = n * m)
    (hfx : ∑ j, (adjacency G a j * (1 - f j) + adjacency G b j * f j) = x)
    (gc : g c = 1) (gd : g d = 0) (g01 : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hg : ∀ i, lap Gᶜ g i = y * (g i - k)) (gm : ∑ i, g i = n * k)
    (hgy : ∑ j, (adjacency Gᶜ c j * (1 - g j) + adjacency Gᶜ d j * g j) = y)
    (hab : ¬ G.Adj a b) (hab' : ∀ j, ¬ (G.Adj a j ∧ G.Adj b j)) (hcd : G.Adj c d)
    (hcd' : ∑ j, adjacency Gᶜ c j * adjacency Gᶜ d j ≤ y) : False := by
  classical
  have hne : a ≠ b := by intro e; rw [e, fb] at fa; norm_num at fa
  have cb : ∀ j, j ≠ c → j ≠ d → ¬ (G.Adj c j ∨ G.Adj d j) → Gᶜ.Adj c j ∧ Gᶜ.Adj d j := by
    intro j j1 j2 j3
    push Not at j3
    exact ⟨cA.2 ⟨j1.symm, j3.1⟩, cA.2 ⟨j2.symm, j3.2⟩⟩
  have nn : ∀ j ∈ Finset.univ, 0 ≤ adjacency Gᶜ c j * adjacency Gᶜ d j := fun j _ => mn (adj_nonneg _ _ _) (adj_nonneg _ _ _)
  by_cases hw : ∃ w, Gᶜ.Adj c w ∧ Gᶜ.Adj d w
  · obtain ⟨w, w1, w2⟩ := hw
    have y1 : 1 ≤ y := by
      have := Finset.single_le_sum nn (Finset.mem_univ w)
      rw [adj_one w1, adj_one w2] at this
      linarith
    have x0 : 0 < x := by rw [hx]; exact (spec (by omega) G hG).1
    refine core_two hn G hG hC x y hx hy y1 (by linarith) hs t t0 t1 ht hst f g m k a b c d w fa fb f01 hf fm hfx gc gd g01 hg gm hgy
      hab hab' hcd w1 w2 ?_
    intro j j1 j2 j3
    by_contra hc
    obtain ⟨e1, e2⟩ := cb j j1 j2 hc
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, w}) (fun i hi _ => nn i hi)
    rw [Finset.sum_pair j3, adj_one e1, adj_one e2, adj_one w1, adj_one w2] at this
    linarith
  · push Not at hw
    have dom : ∀ j, j ≠ c → j ≠ d → G.Adj c j ∨ G.Adj d j := by
      intro j j1 j2
      by_contra hc
      obtain ⟨e1, e2⟩ := cb j j1 j2 hc
      exact hw j e1 e2
    have ac : a ≠ c := by
      rintro rfl
      by_cases e : b = d
      · rw [e] at hab; exact hab hcd
      rcases dom b hne.symm e with k | k
      · exact hab k
      · exact hab' d ⟨hcd, k.symm⟩
    have ad : a ≠ d := by
      rintro rfl
      by_cases e : b = c
      · rw [e] at hab; exact hab hcd.symm
      rcases dom b e hne.symm with k | k
      · exact hab' c ⟨hcd.symm, k.symm⟩
      · exact hab k
    have bc : b ≠ c := by
      rintro rfl
      rcases dom a ac ad with k | k
      · exact hab k.symm
      · exact hab' d ⟨k.symm, hcd⟩
    have bd : b ≠ d := by
      rintro rfl
      rcases dom a ac ad with k | k
      · exact hab' c ⟨k.symm, hcd.symm⟩
      · exact hab k.symm
    rcases dom a ac ad with k1 | k1
    · have k2 : G.Adj d b := (dom b bc bd).resolve_left fun e => hab' c ⟨k1.symm, e.symm⟩
      exact core_path hn G hG hC h1 h2 x y hx hy hxy hs t t0 t1 ht hst f g m k a b c d fa fb f01 hf fm hfx gc gd g01 hg gm hgy hab hab' hcd dom
        k1.symm k2.symm (fun e => hab' d ⟨e, k2.symm⟩) (fun e => hab' c ⟨k1.symm, e⟩)
    · have k2 : G.Adj c b := (dom b bc bd).resolve_right fun e => hab' d ⟨k1.symm, e.symm⟩
      refine core_path hn G hG hC h1 h2 x y hx hy hxy hs t t0 t1 ht hst f (fun i => 1 - g i) m (1 - k) a b d c fa fb f01 hf fm hfx
        (by simp [gd]) (by simp [gc]) (fun i => ⟨by linarith [(g01 i).2], by linarith [(g01 i).1]⟩) ?_ ?_ ?_ hab hab' hcd.symm
        (fun j j1 j2 => (dom j j2 j1).symm) k1.symm k2.symm (fun e => hab' c ⟨e, k2.symm⟩) (fun e => hab' d ⟨k1.symm, e⟩)
      · intro i
        have : lap Gᶜ (fun i => 1 - g i) i = - lap Gᶜ g i := by
          unfold lap
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hg]; ring
      · rw [Finset.sum_sub_distrib, gm]; simp; ring
      · rw [← hgy]
        exact Finset.sum_congr rfl fun j _ => by ring
theorem core_le {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ DoubleLeaf G) (h2 : ¬ DoubleLeaf Gᶜ)
    (hxy : algebraicConnectivity (by omega) G ≤ algebraicConnectivity (by omega) Gᶜ) (S t : ℝ) (t0 : 0 < t) (t1 : t < 1)
    (ht : t^3-((n:ℝ)+2)*t^2+(3*n-2)*t-n = 0) (hS1 : S < 142/100) (hS2 : S < 1 + t) :
    S < connectivitySum (by omega) G := by
  by_contra hs'
  push Not at hs'
  have hst := hs'.trans_lt hS2
  have hs := hs'.trans_lt hS1
  unfold connectivitySum at hst
  unfold connectivitySum at hs
  obtain ⟨f, m, a, b, fa, fb, f01, hf, fm, hfx⟩ := extrema (by omega) G hG
  obtain ⟨g, k, c, d, gc, gd, g01, hg, gm, hgy⟩ := extrema (by omega) Gᶜ hC
  have cx := extrema_cost G f a b fa fb f01 _ hfx
  have cy := extrema_cost Gᶜ g c d gc gd g01 _ hgy
  obtain ⟨p1, p2⟩ := extrema_far G a b _ (by linarith) cx
  have nn : 0 ≤ ∑ j, adjacency Gᶜ c j * adjacency Gᶜ d j := Finset.sum_nonneg fun j _ => mn (adj_nonneg _ _ _) (adj_nonneg _ _ _)
  have px := (spec (by omega) G hG).1
  have ncd : ¬ Gᶜ.Adj c d := by
    intro e; rw [adj_one e] at cy; linarith
  have hcd : c ≠ d := by intro e; rw [e, gd] at gc; norm_num at gc
  have acd : G.Adj c d := by
    by_contra e
    exact ncd (cA.2 ⟨hcd, e⟩)
  exact core_anchored hn G hG hC h1 h2 _ _ rfl rfl hxy hs t t0 t1 ht hst f g m k a b c d fa fb f01 hf fm hfx gc gd g01 hg gm hgy p1 p2 acd
    (by linarith [adj_nonneg Gᶜ c d])
theorem strict_core {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ DoubleLeaf G) (h2 : ¬ DoubleLeaf Gᶜ) :
    connectivitySum (by omega) (dandelion n) < connectivitySum (by omega) G := by
  obtain ⟨t, e2, t0, t1, ht⟩ := gd_red hn _ (gd_dandelion n hn)
  obtain ⟨s, e4, s0, s1, hs⟩ := gd_blue hn _ (gd_dandelion n hn)
  have hD := D_lt n hn t s t0 t1 s0 s1 ht hs
  have hD' : connectivitySum (by omega) (dandelion n) < 142/100 := by
    unfold connectivitySum; rw [← e2, ← e4]; exact hD
  have hD2 : connectivitySum (by omega) (dandelion n) < 1 + t := by
    unfold connectivitySum; rw [← e2, ← e4]; linarith
  rcases le_total (algebraicConnectivity (by omega) G) (algebraicConnectivity (by omega) Gᶜ) with h | h
  · exact core_le hn G hG hC h1 h2 h _ t t0 t1 ht hD' hD2
  · rw [← sum_compl _ G]
    exact core_le hn Gᶜ hC (by rwa [compl_compl]) h2 (by rwa [compl_compl]) (by rwa [compl_compl]) _ t t0 t1 ht hD' hD2
theorem strict_all {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (hC : Gᶜ.Connected)
    (h1 : ¬ GeneralizedDandelion G) (h2 : ¬ GeneralizedDandelion Gᶜ) :
    connectivitySum (by omega) (dandelion n) < connectivitySum (by omega) G := by
  by_cases a : DoubleLeaf G
  · exact strict_dl hn G hG hC h1 h2 a
  by_cases b : DoubleLeaf Gᶜ
  · rw [← sum_compl _ G]
    exact strict_dl hn Gᶜ hC (by rwa [compl_compl]) h2 (by rwa [compl_compl]) b
  exact strict_core hn G hG hC a b

end Prove2MeDandelionConnectivity.Proof_sharp_connectivity_sum

open Prove2MeDandelionConnectivity.Proof_sharp_connectivity_sum

theorem Prove2MeDandelionConnectivity.sharp_connectivity_sum (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hC : Gᶜ.Connected) :
    connectivitySum (by omega : 2 ≤ n) (dandelion n) ≤ connectivitySum (by omega : 2 ≤ n) G ∧
    (connectivitySum (by omega : 2 ≤ n) G = connectivitySum (by omega : 2 ≤ n) (dandelion n) ↔
      GeneralizedDandelion G ∨ GeneralizedDandelion Gᶜ) := by
  constructor
  · by_cases h : GeneralizedDandelion G ∨ GeneralizedDandelion Gᶜ
    · rcases h with h | h
      · exact (gd_sum hn G h).ge
      · rw [← sum_compl _ G]; exact (gd_sum hn Gᶜ h).ge
    · push Not at h
      exact (strict_all hn G hG hC h.1 h.2).le
  · constructor
    · intro he
      by_contra h
      push Not at h
      have := strict_all hn G hG hC h.1 h.2
      linarith
    · rintro (h | h)
      · exact gd_sum hn G h
      · rw [← sum_compl _ G]; exact gd_sum hn Gᶜ h
