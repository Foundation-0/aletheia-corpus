-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeFractionalGrid.Proof_exact_fractional_value.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeFractionalGrid

open Prove2MeFractionalGrid

open scoped BigOperators

namespace Prove2MeFractionalGrid.Proof_exact_fractional_value

lemma flow_ineq (n : ℕ) (w Q D : ℕ → ℕ → ℝ) (W : ℝ)
    (hD0 : ∀ j, D 0 j = 0) (hD0' : ∀ i, D i 0 = 0)
    (hD1 : ∀ i j, w i j + D i (j+1) ≤ D (i+1) (j+1))
    (hD2 : ∀ i j, w i j + D (i+1) j ≤ D (i+1) (j+1))
    (hQ1 : ∀ i j, i < n → j < n → Q i j ≤ Q i (j+1))
    (hQ2 : ∀ i j, i < n → j < n → Q (i+1) j ≤ Q i j)
    (hQn : ∀ i, i < n → Q i n = W) (hQ0 : ∀ j, j < n → Q n j = 0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i j * (Q i (j+1) - Q (i+1) j) ≤ W * D n n := by
  have key : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, w i j * (Q i (j+1) - Q (i+1) j) ≤
     ((Q i (j+1) * (D (i+1) (j+1) - D i (j+1)) - Q i j * (D (i+1) j - D i j))
      - (Q (i+1) j * (D (i+1) (j+1) - D (i+1) j) - Q i j * (D i (j+1) - D i j))) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have h1 := mul_nonneg (sub_nonneg.2 (hQ1 i j hi hj)) (sub_nonneg.2 (hD1 i j))
    have h2 := mul_nonneg (sub_nonneg.2 (hQ2 i j hi hj)) (sub_nonneg.2 (hD2 i j))
    linarith
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => key i hi j hj).trans ?_
  simp only [Finset.sum_sub_distrib]
  have e1 : ∀ i ∈ Finset.range n, (∑ j ∈ Finset.range n, Q i (j+1) * (D (i+1) (j+1) - D i (j+1))) - ∑ j ∈ Finset.range n, Q i j * (D (i+1) j - D i j) = W * (D (i+1) n - D i n) := by
    intro i hi
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => Q i j * (D (i+1) j - D i j))]
    rw [hD0', hD0', hQn i (Finset.mem_range.1 hi)]; ring
  have e2 : ∀ j ∈ Finset.range n, (∑ i ∈ Finset.range n, Q (i+1) j * (D (i+1) (j+1) - D (i+1) j)) - ∑ i ∈ Finset.range n, Q i j * (D i (j+1) - D i j) = 0 := by
    intro j hj
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => Q i j * (D i (j+1) - D i j))]
    rw [hD0, hD0, hQ0 j (Finset.mem_range.1 hj)]; ring
  have E1 := Finset.sum_congr rfl e1
  have E2 := Finset.sum_congr rfl e2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun i => D i n), hD0] at E1
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun j i => Q i j * (D i (j+1) - D i j))] at E2
  simp only [Finset.sum_const_zero] at E2
  linarith

noncomputable def DD (w : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 0
  | i+1, j+1 => w i j + max (DD w i (j+1)) (DD w (i+1) j)
termination_by i j => i + j

lemma DD_z1 (w : ℕ → ℕ → ℝ) (j : ℕ) : DD w 0 j = 0 := by rw [DD]
lemma DD_z2 (w : ℕ → ℕ → ℝ) (i : ℕ) : DD w i 0 = 0 := by cases i <;> rw [DD]
lemma DD_s (w : ℕ → ℕ → ℝ) (i j : ℕ) : DD w (i+1) (j+1) = w i j + max (DD w i (j+1)) (DD w (i+1) j) := by rw [DD]

lemma DD_nonneg (w : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 ≤ w i j) : ∀ m i j, i + j = m → 0 ≤ DD w i j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i j h
    rcases i with _ | i
    · rw [DD_z1]
    rcases j with _ | j
    · rw [DD_z2]
    rw [DD_s]
    have := ih (i + (j+1)) (by omega) i (j+1) rfl
    have := le_max_left (DD w i (j+1)) (DD w (i+1) j)
    linarith [hw i j]

lemma walk_exists (n : ℕ) (w : Vertex n → ℝ) (w' : ℕ → ℕ → ℝ)
    (hw' : ∀ i j (hi : i < n) (hj : j < n), w' i j = w (⟨i,hi⟩,⟨j,hj⟩)) (hw0 : ∀ i j, 0 ≤ w' i j) (h0 : 0 < n) :
    ∀ m i j (hi : i < n) (hj : j < n), i + j = m →
      ∃ p : (grid n).Walk (⟨0,h0⟩,⟨0,h0⟩) (⟨i,hi⟩,⟨j,hj⟩), p.length = i+j ∧
        (p.support.map w).sum = DD w' (i+1) (j+1) := by
  intro m
  induction m with
  | zero =>
    intro i j hi hj h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    refine ⟨SimpleGraph.Walk.nil, by simp, ?_⟩
    rw [DD_s, DD_z1, DD_z2, hw' 0 0 hi hj]; simp
  | succ m ih =>
    intro i j hi hj h
    have stepI : ∀ i', i = i' + 1 → DD w' (i+1) j ≤ DD w' i (j+1) → ∃ p : (grid n).Walk (⟨0,h0⟩,⟨0,h0⟩) (⟨i,hi⟩,⟨j,hj⟩), p.length = i+j ∧
        (p.support.map w).sum = DD w' (i+1) (j+1) := by
      rintro i' rfl hle
      obtain ⟨p, hp, hs⟩ := ih i' j (by omega) hj (by omega)
      have hadj : (grid n).Adj (⟨i', by omega⟩,⟨j,hj⟩) (⟨i'+1,hi⟩,⟨j,hj⟩) := by
        simp [grid, taxicab, Nat.dist]
      refine ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]; ring, ?_⟩
      rw [SimpleGraph.Walk.support_concat, DD_s, max_eq_left hle, hw' _ _ hi hj, ← hs]
      simp [add_comm]
    have stepJ : ∀ j', j = j' + 1 → DD w' i (j+1) ≤ DD w' (i+1) j → ∃ p : (grid n).Walk (⟨0,h0⟩,⟨0,h0⟩) (⟨i,hi⟩,⟨j,hj⟩), p.length = i+j ∧
        (p.support.map w).sum = DD w' (i+1) (j+1) := by
      rintro j' rfl hle
      obtain ⟨p, hp, hs⟩ := ih i j' hi (by omega) (by omega)
      have hadj : (grid n).Adj (⟨i, hi⟩,⟨j', by omega⟩) (⟨i,hi⟩,⟨j'+1,hj⟩) := by
        simp [grid, taxicab, Nat.dist]
      refine ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]; ring, ?_⟩
      rw [SimpleGraph.Walk.support_concat, DD_s, max_eq_right hle, hw' _ _ hi hj, ← hs]
      simp [add_comm]
    rcases i with _ | i
    · refine stepJ (j-1) (by omega) ?_
      rw [DD_z1]; exact DD_nonneg w' hw0 _ _ _ rfl
    rcases j with _ | j
    · refine stepI i rfl ?_
      rw [DD_z2]; exact DD_nonneg w' hw0 _ _ _ rfl
    rcases le_total (DD w' (i+1) (j+1+1)) (DD w' (i+1+1) (j+1)) with h | h
    · exact stepJ j rfl h
    · exact stepI i rfl h

def Feas (n : ℕ) (w : Vertex n → ℝ) : Prop := (∀ v, 0 ≤ w v) ∧
    ∀ u v (p : (grid n).Walk u v), p.length = taxicab u v → (p.support.map w).sum ≤ 2

lemma upper_orient (n : ℕ) (h0 : 0 < n) (w : Vertex n → ℝ) (hw : Feas n w) (Q : ℕ → ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hQ1 : ∀ i j, i < n → j < n → Q i j ≤ Q i (j+1))
    (hQ2 : ∀ i j, i < n → j < n → Q (i+1) j ≤ Q i j)
    (hQn : ∀ i, i < n → Q i n = W) (hQ0 : ∀ j, j < n → Q n j = 0) :
    ∑ v : Vertex n, w v * (Q v.1.val (v.2.val+1) - Q (v.1.val+1) v.2.val) ≤ 2 * W := by
  classical
  let w' : ℕ → ℕ → ℝ := fun i j => if h : i < n ∧ j < n then w (⟨i,h.1⟩,⟨j,h.2⟩) else 0
  have hw' : ∀ i j (hi : i < n) (hj : j < n), w' i j = w (⟨i,hi⟩,⟨j,hj⟩) := by
    intro i j hi hj; simp [w', hi, hj]
  have hw0 : ∀ i j, 0 ≤ w' i j := by
    intro i j; simp only [w']; split_ifs
    · exact hw.1 _
    · exact le_rfl
  have hf := flow_ineq n w' Q (DD w') W (DD_z1 w') (DD_z2 w')
    (fun i j => by rw [DD_s]; linarith [le_max_left (DD w' i (j+1)) (DD w' (i+1) j)])
    (fun i j => by rw [DD_s]; linarith [le_max_right (DD w' i (j+1)) (DD w' (i+1) j)]) hQ1 hQ2 hQn hQ0
  have hDn : DD w' n n ≤ 2 := by
    obtain ⟨p, hp, hs⟩ := walk_exists n w w' hw' hw0 h0 _ (n-1) (n-1) (by omega) (by omega) rfl
    have := hw.2 _ _ p (by rw [hp]; simp [taxicab, Nat.dist])
    rw [hs, Nat.sub_add_cancel h0] at this
    exact this
  have : ∑ v : Vertex n, w v * (Q v.1.val (v.2.val+1) - Q (v.1.val+1) v.2.val) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w' i j * (Q i (j+1) - Q (i+1) j) := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, w' i j * (Q i (j+1) - Q (i+1) j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => w' i j * (Q i (j+1) - Q (i+1) j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw' _ _ i.2 j.2]
  rw [this]
  nlinarith

def vrefl (n : ℕ) (v : Vertex n) : Vertex n := (v.1, v.2.rev)

lemma taxi_refl (n : ℕ) (x y : Vertex n) : taxicab (vrefl n x) (vrefl n y) = taxicab x y := by
  have := x.2.2; have := y.2.2
  simp only [taxicab, vrefl, Nat.dist, Fin.val_rev]; omega

lemma feas_refl (n : ℕ) (w : Vertex n → ℝ) (hw : Feas n w) : Feas n (fun v => w (vrefl n v)) := by
  refine ⟨fun v => hw.1 _, fun u v p hp => ?_⟩
  let f : (grid n) →g (grid n) := ⟨vrefl n, by
    intro a b h
    change taxicab _ _ = 1
    rw [taxi_refl]; exact h⟩
  have := hw.2 _ _ (p.map f) (by rw [SimpleGraph.Walk.length_map, hp]; exact (taxi_refl n u v).symm)
  rw [SimpleGraph.Walk.support_map, List.map_map] at this
  exact this

lemma upper_of_Q (n : ℕ) (h0 : 0 < n) (w : Vertex n → ℝ) (hw : Feas n w) (Q : ℕ → ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hQ1 : ∀ i j, i < n → j < n → Q i j ≤ Q i (j+1))
    (hQ2 : ∀ i j, i < n → j < n → Q (i+1) j ≤ Q i j)
    (hQn : ∀ i, i < n → Q i n = W) (hQ0 : ∀ j, j < n → Q n j = 0)
    (hcov : ∀ i j, i < n → j < n → 1 ≤ (Q i (j+1) - Q (i+1) j) + (Q i (n-1-j+1) - Q (i+1) (n-1-j))) :
    ∑ v, w v ≤ 4 * W := by
  have h1 := upper_orient n h0 w hw Q W hW hQ1 hQ2 hQn hQ0
  have h2 := upper_orient n h0 _ (feas_refl n w hw) Q W hW hQ1 hQ2 hQn hQ0
  have h3 : ∑ v : Vertex n, w (vrefl n v) * (Q v.1.val (v.2.val+1) - Q (v.1.val+1) v.2.val) = ∑ v : Vertex n, w v * (Q v.1.val (n-1-v.2.val+1) - Q (v.1.val+1) (n-1-v.2.val)) := by
    refine Finset.sum_nbij' (vrefl n) (vrefl n) (by simp) (by simp) (by intro a _; simp [vrefl]) (by intro a _; simp [vrefl]) ?_
    intro a _
    have := a.2.2
    have e : n - 1 - (vrefl n a).2.val = a.2.val := by simp only [vrefl, Fin.val_rev]; omega
    rw [e]; rfl
  rw [h3] at h2
  have : ∑ v, w v ≤ ∑ v : Vertex n, (w v * (Q v.1.val (v.2.val+1) - Q (v.1.val+1) v.2.val) + w v * (Q v.1.val (n-1-v.2.val+1) - Q (v.1.val+1) (n-1-v.2.val))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have := hcov v.1.val v.2.val v.1.2 v.2.2
    nlinarith [hw.1 v]
  rw [Finset.sum_add_distrib] at this
  linarith

lemma walk_lip (n : ℕ) (φ : Vertex n → ℤ) (hφ : ∀ x y, (grid n).Adj x y → φ y ≤ φ x + 1) :
    ∀ (u v : Vertex n) (p : (grid n).Walk u v), φ v ≤ φ u + p.length := by
  intro u v p
  induction p with
  | nil => simp
  | cons h p ih =>
    have := hφ _ _ h
    rw [SimpleGraph.Walk.length_cons]; push_cast; linarith

lemma walk_sum (n : ℕ) (φ : Vertex n → ℤ) (hφ : ∀ x y, (grid n).Adj x y → φ y ≤ φ x + 1)
    (w : Vertex n → ℝ) (G : ℤ → ℝ) (hG : ∀ x, w x ≤ G (φ x)) :
    ∀ (u v : Vertex n) (p : (grid n).Walk u v), φ v = φ u + p.length →
      (p.support.map w).sum ≤ ∑ r ∈ Finset.Icc (φ u) (φ v), G r := by
  intro u v p
  induction p with
  | nil => intro _; simpa using hG _
  | @cons a b c h p ih =>
    intro hl
    have h1 := hφ _ _ h
    have h2 := walk_lip n φ hφ _ _ p
    rw [SimpleGraph.Walk.length_cons] at hl; push_cast at hl
    have h3 : φ b = φ a + 1 := by linarith
    have h4 := ih (by linarith)
    rw [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    have h5 : Finset.Icc (φ a) (φ c) = insert (φ a) (Finset.Icc (φ b) (φ c)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h5, Finset.sum_insert (by simp [h3])]
    linarith [hG a]

lemma feas_of_G (n : ℕ) (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) (G : ℤ → ℝ)
    (hGs : ∀ a b : ℤ, ∑ r ∈ Finset.Icc a b, G r ≤ 2)
    (h1 : ∀ x : Vertex n, w x ≤ G ((x.1.val:ℤ) + x.2.val - (n-1)))
    (h2 : ∀ x : Vertex n, w x ≤ G (-((x.1.val:ℤ) + x.2.val - (n-1))))
    (h3 : ∀ x : Vertex n, w x ≤ G ((x.1.val:ℤ) - x.2.val))
    (h4 : ∀ x : Vertex n, w x ≤ G (-((x.1.val:ℤ) - x.2.val))) : Feas n w := by
  refine ⟨hw, fun u v p hp => ?_⟩
  have key : ∀ φ : Vertex n → ℤ, (∀ x y, taxicab x y = 1 → φ y ≤ φ x + 1) → (∀ x, w x ≤ G (φ x)) → φ v = φ u + taxicab u v → (p.support.map w).sum ≤ 2 := by
    intro φ a b c
    exact (walk_sum n φ a w G b u v p (by rw [hp, c])).trans (hGs _ _)
  have hc : ((v.1.val:ℤ) + v.2.val - (n-1) = ((u.1.val:ℤ) + u.2.val - (n-1)) + taxicab u v) ∨ (-((v.1.val:ℤ) + v.2.val - (n-1)) = -((u.1.val:ℤ) + u.2.val - (n-1)) + taxicab u v) ∨ ((v.1.val:ℤ) - v.2.val = ((u.1.val:ℤ) - u.2.val) + taxicab u v) ∨ (-((v.1.val:ℤ) - v.2.val) = -((u.1.val:ℤ) - u.2.val) + taxicab u v) := by
    simp only [taxicab, Nat.dist]; omega
  rcases hc with hc | hc | hc | hc
  · exact key (fun x => (x.1.val:ℤ) + x.2.val - (n-1)) (by intro x y h; simp only [taxicab, Nat.dist] at h ⊢; omega) h1 hc
  · exact key (fun x => -((x.1.val:ℤ) + x.2.val - (n-1))) (by intro x y h; simp only [taxicab, Nat.dist] at h ⊢; omega) h2 hc
  · exact key (fun x => (x.1.val:ℤ) - x.2.val) (by intro x y h; simp only [taxicab, Nat.dist] at h ⊢; omega) h3 hc
  · exact key (fun x => -((x.1.val:ℤ) - x.2.val)) (by intro x y h; simp only [taxicab, Nat.dist] at h ⊢; omega) h4 hc

lemma G_sum (A : ℤ → Prop) [DecidablePred A] (F : Finset ℤ) (hF : ∀ r, A r → r ∈ F) (m : ℕ) (hm : 0 < m) (hc : F.card ≤ m) (a b : ℤ) :
    ∑ r ∈ Finset.Icc a b, (if A r then (2:ℝ)/m else 0) ≤ 2 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((Finset.Icc a b).filter A).card ≤ m := by
    refine le_trans (Finset.card_le_card ?_) hc
    intro r hr; exact hF r (Finset.mem_filter.1 hr).2
  have h2 : (((Finset.Icc a b).filter A).card : ℝ) ≤ m := by exact_mod_cast h1
  have h3 : (0:ℝ) < m := by exact_mod_cast hm
  calc _ ≤ (m:ℝ) * (2/m) := by gcongr
    _ = 2 := by field_simp

lemma layer_card (n : ℕ) (M : Finset ℕ) (f : Vertex n → ℕ × ℕ) (hf : Function.Injective f) :
    ((Finset.univ : Finset (Vertex n)).filter (fun x => (f x).1 + (f x).2 ∈ M)).card ≤ ∑ m ∈ M, (m+1) := by
  classical
  rw [← Finset.card_image_of_injective _ hf]
  calc _ ≤ (M.biUnion fun m => Finset.HasAntidiagonal.antidiagonal m).card := by
        refine Finset.card_le_card ?_
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨_, hx, rfl⟩
    _ ≤ ∑ m ∈ M, (Finset.HasAntidiagonal.antidiagonal m).card := Finset.card_biUnion_le
    _ = _ := by simp

lemma active_card (n : ℕ) (M : Finset ℕ) (B : Finset (Vertex n)) (Act : Vertex n → Prop) [DecidablePred Act]
    (h : ∀ x ∈ B, Act x ∨ x.1.val + x.2.val ∈ M ∨ (n-1-x.1.val) + (n-1-x.2.val) ∈ M ∨ (n-1-x.1.val) + x.2.val ∈ M ∨ x.1.val + (n-1-x.2.val) ∈ M) :
    B.card ≤ (Finset.univ.filter Act).card + 4 * ∑ m ∈ M, (m+1) := by
  classical
  have inj : ∀ (f : Vertex n → ℕ × ℕ), (∀ x y, f x = f y → x.1.val = y.1.val ∧ x.2.val = y.2.val) → Function.Injective f := by
    intro f hf x y h
    have := hf x y h
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  have b1 := layer_card n M (fun x => (x.1.val, x.2.val)) (inj _ (by intro x y h; simpa using h))
  have b2 := layer_card n M (fun x => (n-1-x.1.val, n-1-x.2.val)) (inj _ (by
    intro x y h; have := x.1.2; have := x.2.2; have := y.1.2; have := y.2.2; simp only [Prod.mk.injEq] at h; omega))
  have b3 := layer_card n M (fun x => (n-1-x.1.val, x.2.val)) (inj _ (by
    intro x y h; have := x.1.2; have := x.2.2; have := y.1.2; have := y.2.2; simp only [Prod.mk.injEq] at h; omega))
  have b4 := layer_card n M (fun x => (x.1.val, n-1-x.2.val)) (inj _ (by
    intro x y h; have := x.1.2; have := x.2.2; have := y.1.2; have := y.2.2; simp only [Prod.mk.injEq] at h; omega))
  simp only at b1 b2 b3 b4
  have hs : B ⊆ (((((Finset.univ.filter Act) ∪ (Finset.univ.filter fun x : Vertex n => x.1.val + x.2.val ∈ M)) ∪ (Finset.univ.filter fun x : Vertex n => (n-1-x.1.val) + (n-1-x.2.val) ∈ M)) ∪ (Finset.univ.filter fun x : Vertex n => (n-1-x.1.val) + x.2.val ∈ M)) ∪ (Finset.univ.filter fun x : Vertex n => x.1.val + (n-1-x.2.val) ∈ M)) := by
    intro x hx
    have := h x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have c := Finset.card_le_card hs
  have c1 := (Finset.card_union_le _ _).trans' c
  have c2 := Finset.card_union_le (((Finset.univ.filter Act) ∪ (Finset.univ.filter fun x : Vertex n => x.1.val + x.2.val ∈ M)) ∪ (Finset.univ.filter fun x : Vertex n => (n-1-x.1.val) + (n-1-x.2.val) ∈ M)) (Finset.univ.filter fun x : Vertex n => (n-1-x.1.val) + x.2.val ∈ M)
  have c3 := Finset.card_union_le ((Finset.univ.filter Act) ∪ (Finset.univ.filter fun x : Vertex n => x.1.val + x.2.val ∈ M)) (Finset.univ.filter fun x : Vertex n => (n-1-x.1.val) + (n-1-x.2.val) ∈ M)
  have c4 := Finset.card_union_le (Finset.univ.filter Act) (Finset.univ.filter fun x : Vertex n => x.1.val + x.2.val ∈ M)
  omega

lemma sum_tri (t : ℕ) : 2 * ∑ m ∈ Finset.range t, (m+1) = t*(t+1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma sum_tri2 (s : ℕ) : 4 * ∑ m ∈ (Finset.range s).filter (fun m => m % 2 = s % 2), (m+1) = s^2 - s % 2 := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Finset.sum_filter]
  | more s ih _ =>
    have : (Finset.range (s+2)).filter (fun m => m % 2 = (s+2) % 2) = insert s ((Finset.range s).filter (fun m => m % 2 = s % 2)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), mul_add, ih]
    have h1 : s % 2 ≤ s^2 := by
      rcases Nat.eq_zero_or_pos s with h | h
      · simp [h]
      · have : 1 ≤ s^2 := Nat.one_le_pow _ _ h
        omega
    have h2 : (s+2)^2 = s^2 + 4*s + 4 := by ring
    rw [h2]; omega

lemma parity_card (n s : ℕ) (hn : Odd n) :
    (2 * (((Finset.univ : Finset (Vertex n)).filter (fun x => (x.1.val + x.2.val) % 2 = s % 2)).card : ℤ)) = n^2 + (-1)^s := by
  have h1 : ∀ x : Vertex n, (2 * (if (x.1.val + x.2.val) % 2 = s % 2 then (1:ℤ) else 0)) = 1 + (-1)^s * ((-1)^x.1.val * (-1)^x.2.val) := by
    intro x
    rw [← pow_add, ← pow_add]
    split_ifs with h
    · rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega)]; norm_num
    · rw [Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)]; norm_num
  have h2 : ∑ i : Fin n, ((-1:ℤ))^i.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((-1:ℤ))^i), neg_one_geom_sum, if_neg (Nat.not_even_iff_odd.2 hn)]
  have h3 : ∑ x : Vertex n, ((-1:ℤ)^x.1.val * (-1)^x.2.val) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only
    rw [← Finset.sum_mul_sum, h2]; norm_num
  rw [Finset.card_filter]; push_cast
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, ← Finset.mul_sum, h3]
  simp [Fintype.card_prod, sq]

lemma upper_of_S (N : ℕ) (w : Vertex (N+1) → ℝ) (hw : Feas (N+1) w) (S : ℕ → ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (h0 : ∀ a, S a 0 = 0) (hSW : ∀ a, a ≤ N → S a (N-a+1) = W)
    (h1 : ∀ a k, a + k ≤ N → S (a+1) k ≤ S a (k+1))
    (h2 : ∀ a k, a + k ≤ N → S a k ≤ S (a+1) k)
    (hcov : ∀ a k b l, a + k ≤ N → b + l ≤ N → (b:ℤ) = |(N:ℤ) - a - 2*k| → (a:ℤ) = |(N:ℤ) - b - 2*l| →
      1 ≤ (S a (k+1) - S a k) + (S b (l+1) - S b l)) :
    ∑ v, w v ≤ 4 * W := by
  let Q : ℕ → ℕ → ℝ := fun i k => if N+1 ≤ i+k then S (i+k-(N+1)) (N+1-i) else S (N+1-(i+k)) k
  have hP : ∀ i j, i < N+1 → j < N+1 → ∃ a k, a + k ≤ N ∧ (a:ℤ) = |(i:ℤ)+j-N| ∧ (N:ℤ)-a-2*k = i-j ∧ Q i (j+1) - Q (i+1) j = S a (k+1) - S a k := by
    intro i j hi hj
    by_cases h : N ≤ i + j
    · refine ⟨i+j-N, N-i, by omega, ?_, by omega, ?_⟩
      · rw [abs_of_nonneg (by omega)]; omega
      · simp only [Q]
        rw [if_pos (by omega), if_pos (by omega)]
        rw [show i+(j+1)-(N+1) = i+j-N by omega, show i+1+j-(N+1) = i+j-N by omega, show N+1-i = N-i+1 by omega, show N+1-(i+1) = N-i by omega]
    · refine ⟨N-(i+j), j, by omega, ?_, by omega, ?_⟩
      · rw [abs_of_nonpos (by omega)]; omega
      · simp only [Q]
        rw [if_neg (by omega), if_neg (by omega)]
        rw [show N+1-(i+(j+1)) = N-(i+j) by omega, show N+1-(i+1+j) = N-(i+j) by omega]
  refine upper_of_Q (N+1) (by omega) w hw Q W hW ?_ ?_ ?_ ?_ ?_
  · intro i j hi hj
    simp only [Q]
    by_cases h : N+1 ≤ i + j
    · rw [if_pos h, if_pos (by omega)]
      have := h2 (i+j-(N+1)) (N+1-i) (by omega)
      rwa [show i+(j+1)-(N+1) = i+j-(N+1)+1 by omega]
    · rw [if_neg h]
      by_cases h' : N+1 ≤ i + (j+1)
      · rw [if_pos h']
        have := h1 0 j (by omega)
        rwa [show i+(j+1)-(N+1) = 0 by omega, show N+1-(i+j) = 0+1 by omega, show N+1-i = j+1 by omega]
      · rw [if_neg h']
        have := h1 (N-(i+j)) j (by omega)
        rwa [show N+1-(i+(j+1)) = N-(i+j) by omega, show N+1-(i+j) = N-(i+j)+1 by omega]
  · intro i j hi hj
    simp only [Q]
    by_cases h : N+1 ≤ i + j
    · rw [if_pos h, if_pos (by omega)]
      have := h1 (i+j-(N+1)) (N-i) (by omega)
      rwa [show i+1+j-(N+1) = i+j-(N+1)+1 by omega, show N+1-(i+1) = N-i by omega, show N+1-i = N-i+1 by omega]
    · rw [if_neg h]
      by_cases h' : N+1 ≤ i + 1 + j
      · rw [if_pos h']
        have := h2 0 j (by omega)
        rwa [show i+1+j-(N+1) = 0 by omega, show N+1-(i+j) = 0+1 by omega, show N+1-(i+1) = j by omega]
      · rw [if_neg h']
        have := h2 (N-(i+j)) j (by omega)
        rwa [show N+1-(i+1+j) = N-(i+j) by omega, show N+1-(i+j) = N-(i+j)+1 by omega]
  · intro i hi
    simp only [Q]
    rw [if_pos (by omega)]
    have := hSW i (by omega)
    rwa [show i+(N+1)-(N+1) = i by omega, show N+1-i = N-i+1 by omega]
  · intro j hj
    simp only [Q]
    rw [if_pos (by omega), Nat.sub_self]; exact h0 _
  · intro i j hi hj
    obtain ⟨a, k, h3, h4, h5, h6⟩ := hP i j hi hj
    obtain ⟨b, l, g3, g4, g5, g6⟩ := hP i (N+1-1-j) hi (by omega)
    rw [h6, g6]
    have e : ((N+1-1-j : ℕ):ℤ) = N - j := by omega
    rw [e] at g4 g5
    refine hcov a k b l h3 g3 ?_ ?_
    · rw [g4, h5]; congr 1; ring
    · rw [h4, g5]; congr 1; ring

structure CData (N L t : ℕ) (W : ℝ) (c h x : ℕ → ℝ) : Prop where
  hN : t + L = N
  hL : t + 1 ≤ L
  hW1 : (t:ℝ) ≤ W
  hW2 : W ≤ t + 1
  hc : ∀ a, c (a+2) = c a
  hcN : ∀ a, a ≤ N → c (N-a) = c a
  hc1 : ∀ a, 1 ≤ 2 * c a
  h0 : ∀ a, a + 2 ≤ t + 1 → h (a+2) = h a
  hU : ∀ a, t ≤ a → a + 2 ≤ L → ((N:ℝ)-a-1) * (h (a+2) - h a) = 2 * x a
  hx : ∀ a, t ≤ a → a ≤ L → c a + h a - h (N-a) = x a
  hx0 : ∀ a, t ≤ a → a ≤ L → 0 ≤ x a
  hxL : x L * (t+1) = W
  hxL1 : x (L-1) * (t+2) = W
  hUm : ∀ a, t ≤ a → a + 3 ≤ L → h (a+2) - h a ≤ h (a+3) - h (a+1)

noncomputable def pp (L : ℕ) (c h : ℕ → ℝ) (a : ℕ) (v : ℤ) : ℝ :=
  if v.natAbs ≤ L then c a + h a - h v.natAbs else 0

lemma quasi (e : ℕ → ℝ) (m : ℕ) (s : ℝ) (hs : s ≤ 0) (hp : ∀ i j, i < j → j < m → 0 < e i → 0 ≤ e j)
    (ht : s + ∑ l ∈ Finset.range m, e l ≤ 0) (k : ℕ) (hk : k ≤ m) : s + ∑ l ∈ Finset.range k, e l ≤ 0 := by
  by_contra hc
  push Not at hc
  have h1 : 0 < ∑ l ∈ Finset.range k, e l := by linarith
  obtain ⟨i, hi, hi'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.range k) (f := fun _ => (0:ℝ)) (g := e) (by simpa using h1)
  rw [Finset.mem_range] at hi
  have h2 : ∑ l ∈ Finset.range k, e l ≤ ∑ l ∈ Finset.range m, e l := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk) ?_
    intro j hj hj'
    rw [Finset.mem_range] at hj hj'
    exact hp i j (by omega) hj hi'
  linarith

lemma par_const (f : ℕ → ℝ) (B : ℕ) (hf : ∀ a, a + 2 ≤ B → f (a+2) = f a) : ∀ k a, a + 2*k ≤ B → f (a+2*k) = f a := by
  intro k
  induction k with
  | zero => intro a _; rfl
  | succ k ih => intro a h; rw [show a + 2*(k+1) = (a+2*k)+2 by ring, hf _ (by omega), ih a (by omega)]

lemma par_const' (f : ℕ → ℝ) (B : ℕ) (hf : ∀ a, a + 2 ≤ B → f (a+2) = f a) (a b : ℕ) (ha : a ≤ B) (hb : b ≤ B) (h : a % 2 = b % 2) : f a = f b := by
  rcases le_total a b with h' | h'
  · have := par_const f B hf ((b-a)/2) a (by omega)
    rw [← this]; congr 1; omega
  · have := par_const f B hf ((a-b)/2) b (by omega)
    rw [← this]; congr 1; omega

lemma par_mono (f : ℕ → ℝ) (B : ℕ) (hf : ∀ a, a + 2 ≤ B → f a ≤ f (a+2)) : ∀ k a, a + 2*k ≤ B → f a ≤ f (a+2*k) := by
  intro k
  induction k with
  | zero => intro a _; exact le_rfl
  | succ k ih => intro a h; rw [show a + 2*(k+1) = (a+2*k)+2 by ring]; exact (ih a (by omega)).trans (hf _ (by omega))

lemma CData.incr {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) (a : ℕ) (ha : a + 2 ≤ L) : h a ≤ h (a+2) := by
  by_cases h1 : a + 2 ≤ t + 1
  · rw [H.h0 a h1]
  · have h2 := H.hU a (by omega) ha
    have h3 := H.hx0 a (by omega) (by omega)
    have h4 : (0:ℝ) < (N:ℝ)-a-1 := by
      have : (a:ℝ) + 2 ≤ N := by exact_mod_cast (by have := H.hN; omega : a + 2 ≤ N)
      linarith
    by_contra hc
    push Not at hc
    nlinarith

lemma CData.umono {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) (a : ℕ) (ha : a + 3 ≤ L) : h (a+2) - h a ≤ h (a+3) - h (a+1) := by
  by_cases h1 : a + 2 ≤ t + 1
  · rw [H.h0 a h1]; have := H.incr (a+1) (by omega)
    rw [show a+1+2 = a+3 by ring] at this; linarith
  · exact H.hUm a (by omega) ha

lemma CData.stride {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) (v : ℤ) (h1 : -(L:ℤ) ≤ v - 1) (h2 : v + 2 ≤ L) :
    h v.natAbs - h (v-1).natAbs ≤ h (v+2).natAbs - h (v+1).natAbs := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · by_cases hv1 : v = -1
    · subst hv1
      have := H.incr 0 (by omega)
      norm_num at this ⊢; linarith
    · have := H.umono ((-v).toNat - 2) (by omega)
      rw [show v.natAbs = (-v).toNat - 2 + 2 by omega, show (v-1).natAbs = (-v).toNat - 2 + 3 by omega, show (v+2).natAbs = (-v).toNat - 2 by omega, show (v+1).natAbs = (-v).toNat - 2 + 1 by omega]
      linarith
  · subst hv
    have := H.incr 0 (by omega)
    norm_num at this ⊢; linarith
  · have := H.umono (v.toNat - 1) (by omega)
    rw [show v.natAbs = v.toNat - 1 + 1 by omega, show (v-1).natAbs = v.toNat - 1 by omega, show (v+2).natAbs = v.toNat - 1 + 3 by omega, show (v+1).natAbs = v.toNat - 1 + 2 by omega]
    linarith

lemma CData.stride_k {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) (v : ℤ) (h1 : -(L:ℤ) ≤ v - 1) :
    ∀ k : ℕ, v + 2*k ≤ L → h v.natAbs - h (v-1).natAbs ≤ h (v+2*k).natAbs - h (v+2*k-1).natAbs := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    push_cast at hk ⊢
    have := H.stride (v+2*k) (by omega) (by omega)
    refine (ih (by omega)).trans ?_
    rw [show v + 2*((k:ℤ)+1) = v+2*k+2 by ring, show v+2*(k:ℤ)+2-1 = v+2*k+1 by ring]
    exact this

lemma CData.pp_nonneg {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) :
    ∀ m r, L - r = m → r ≤ L → ∀ v : ℤ, |v| ≤ N - r → (v - (N - r)) % 2 = 0 → 0 ≤ pp L c h r v := by
  have hN := H.hN
  have hL := H.hL
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hm hr v hv hp
    unfold pp
    split_ifs with hvL
    swap
    · exact le_rfl
    rw [abs_le] at hv
    by_cases h1 : t ≤ r
    · have h2 := H.hx r h1 hr
      have h3 := H.hx0 r h1 hr
      have h4 := par_mono h L (fun a ha => H.incr a ha) ((N - r - v.natAbs)/2) v.natAbs (by omega)
      rw [show v.natAbs + 2*((N - r - v.natAbs)/2) = N - r by omega] at h4
      linarith
    · have h2 := ih (L - (r+2)) (by omega) (r+2) rfl (by omega) v (by rw [abs_le]; omega) (by omega)
      unfold pp at h2
      rw [if_pos hvL, H.hc, H.h0 r (by omega)] at h2
      exact h2

lemma CData.cross {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) (r r' : ℕ) (hr : r ≤ L) (hr' : r' ≤ L)
    (hrr : r' = r + 1 ∨ r = r' + 1) (v v' : ℤ) (hvv : v' < v) (hp : (v - v') % 2 = 0) (hp' : (v - (N - r)) % 2 = 0)
    (hv1 : |v'| ≤ N - r) (hv2 : |v - 1| ≤ N - r')
    (h1 : 0 < pp L c h r v - pp L c h r' (v-1)) : 0 ≤ pp L c h r v' - pp L c h r' (v'-1) := by
  have hN := H.hN
  have hL := H.hL
  by_cases a1 : (v-1).natAbs ≤ L
  · by_cases a2 : v.natAbs ≤ L
    · by_cases a3 : (v'-1).natAbs ≤ L
      · have a4 : v'.natAbs ≤ L := by omega
        have := H.stride_k v' (by omega) ((v-v')/2).toNat (by omega)
        rw [show v' + 2*(((v-v')/2).toNat : ℤ) = v by omega] at this
        unfold pp at h1 ⊢
        rw [if_pos a1, if_pos a2] at h1
        rw [if_pos a3, if_pos a4]
        linarith
      · have b : pp L c h r' (v'-1) = 0 := by unfold pp; rw [if_neg a3]
        rw [b, sub_zero]
        exact H.pp_nonneg _ r rfl hr v' hv1 (by omega)
    · exfalso
      have b : pp L c h r v = 0 := by unfold pp; rw [if_neg a2]
      have := H.pp_nonneg _ r' rfl hr' (v-1) hv2 (by omega)
      linarith
  · by_cases a2 : v.natAbs ≤ L
    · have a3 : ¬ (v'-1).natAbs ≤ L := by omega
      have a4 : ¬ (v').natAbs ≤ L := by omega
      unfold pp; rw [if_neg a3, if_neg a4]; simp
    · exfalso
      unfold pp at h1; rw [if_neg a1, if_neg a2] at h1; simp at h1

lemma CData.row {N L t : ℕ} {W : ℝ} {c h x : ℕ → ℝ} (H : CData N L t W c h x) :
    ∀ m a, L - a = m → a ≤ L → ∑ l ∈ Finset.range (N-a+1), pp L c h a ((N:ℤ)-a-2*l) = W := by
  have hN := H.hN
  have hL := H.hL
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a hm ha
    by_cases h1 : a + 2 ≤ L
    · have h2 := ih (L-(a+2)) (by omega) (a+2) rfl h1
      rw [show N-a+1 = (N-(a+2)+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
      by_cases h3 : t ≤ a
      · have e1 : pp L c h a ((N:ℤ)-a-2*((0:ℕ):ℤ)) = x a := by
          unfold pp
          rw [if_pos (by omega), ← H.hx a h3 ha]
          congr 2; omega
        have e2 : pp L c h a ((N:ℤ)-a-2*((N-(a+2)+1+1:ℕ):ℤ)) = x a := by
          unfold pp
          rw [if_pos (by omega), ← H.hx a h3 ha]
          congr 2; omega
        have e3 : ∑ l ∈ Finset.range (N-(a+2)+1), pp L c h a ((N:ℤ)-a-2*((l+1:ℕ):ℤ)) = ∑ l ∈ Finset.range (N-(a+2)+1), (pp L c h (a+2) ((N:ℤ)-((a+2:ℕ):ℤ)-2*l) - (h (a+2) - h a)) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_range] at hl
          rw [show (N:ℤ)-a-2*((l+1:ℕ):ℤ) = (N:ℤ)-((a+2:ℕ):ℤ)-2*l by push_cast; ring]
          unfold pp
          rw [if_pos (by omega), if_pos (by omega), H.hc]; ring
        rw [e1, e2, e3, Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h4 := H.hU a h3 h1
        have h5 : ((N-(a+2)+1:ℕ):ℝ) = (N:ℝ)-a-1 := by
          rw [show N-(a+2)+1 = N-(a+1) by omega, Nat.cast_sub (by omega)]; push_cast; ring
        rw [h5]; linarith
      · have e1 : pp L c h a ((N:ℤ)-a-2*((0:ℕ):ℤ)) = 0 := by
          unfold pp
          rw [if_neg (by omega)]
        have e2 : pp L c h a ((N:ℤ)-a-2*((N-(a+2)+1+1:ℕ):ℤ)) = 0 := by
          unfold pp
          rw [if_neg (by omega)]
        have e3 : ∑ l ∈ Finset.range (N-(a+2)+1), pp L c h a ((N:ℤ)-a-2*((l+1:ℕ):ℤ)) = ∑ l ∈ Finset.range (N-(a+2)+1), pp L c h (a+2) ((N:ℤ)-((a+2:ℕ):ℤ)-2*l) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [show (N:ℤ)-a-2*((l+1:ℕ):ℤ) = (N:ℤ)-((a+2:ℕ):ℤ)-2*l by push_cast; ring]
          unfold pp
          rw [H.hc, H.h0 a (by omega)]
        rw [e1, e2, e3, h2]; ring
    · have h3 : ∀ l ∈ Finset.range (N-a+1), pp L c h a ((N:ℤ)-a-2*l) = x a := by
        intro l hl
        rw [Finset.mem_range] at hl
        unfold pp
        rw [if_pos (by omega), ← H.hx a (by omega) ha]
        congr 1
        exact par_const' h (t+1) H.h0 _ _ (by omega) (by omega) (by omega)
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rcases (show a = L ∨ a = L - 1 by omega) with rfl | rfl
      · rw [← H.hxL, show N - a = t by omega]; push_cast; ring
      · have := H.hxL1
        rw [← this, show N - (L-1) = t+1 by omega]; push_cast; ring

noncomputable def SS (N L : ℕ) (W : ℝ) (c h : ℕ → ℝ) (a k : ℕ) : ℝ :=
  if a ≤ L then ∑ l ∈ Finset.range k, pp L c h a ((N:ℤ)-a-2*l)
  else if k = 0 then 0 else if N - a + 1 ≤ k then W else k + (W - ((N:ℝ) - a + 1))/2

lemma SS_zero (N L : ℕ) (W : ℝ) (c h : ℕ → ℝ) (a : ℕ) : SS N L W c h a 0 = 0 := by
  unfold SS
  by_cases h1 : a ≤ L
  · rw [if_pos h1]; rfl
  · rw [if_neg h1, if_pos rfl]

lemma upper_core (N L t : ℕ) (W : ℝ) (c h x : ℕ → ℝ) (H : CData N L t W c h x) (w : Vertex (N+1) → ℝ) (hw : Feas (N+1) w) :
    ∑ v, w v ≤ 4 * W := by
  have hN := H.hN
  have hL := H.hL
  have hW1 := H.hW1
  have hW2 := H.hW2
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hNr : (t:ℝ) + L = N := by exact_mod_cast hN
  have hge : ∀ a k, L < a → a + k ≤ N → 1 ≤ SS N L W c h a (k+1) - SS N L W c h a k := by
    intro a k h1 h2
    have r1 : (L:ℝ) + 1 ≤ a := by exact_mod_cast h1
    have r2 : (a:ℝ) + k ≤ N := by exact_mod_cast h2
    unfold SS
    rw [if_neg (show ¬ a ≤ L by omega), if_neg (show ¬ a ≤ L by omega), if_neg (show ¬ k + 1 = 0 by omega)]
    by_cases h3 : k = 0
    · subst h3
      rw [if_pos rfl]
      split_ifs
      · have : a = N := by omega
        subst this
        linarith
      · push_cast; linarith
    · rw [if_neg h3, if_neg (by omega : ¬ N - a + 1 ≤ k)]
      split_ifs
      · have : a + k = N := by omega
        have : (a:ℝ) + k = N := by exact_mod_cast this
        linarith
      · push_cast; linarith
  have hge0 : ∀ a k, a + k ≤ N → 0 ≤ SS N L W c h a (k+1) - SS N L W c h a k := by
    intro a k h2
    by_cases h1 : a ≤ L
    · unfold SS
      rw [if_pos h1, if_pos h1, Finset.sum_range_succ, add_sub_cancel_left]
      exact H.pp_nonneg _ a rfl h1 _ (by rw [abs_le]; omega) (by omega)
    · linarith [hge a k (by omega) h2]
  have hSW : ∀ a, a ≤ N → SS N L W c h a (N-a+1) = W := by
    intro a ha
    unfold SS
    by_cases h1 : a ≤ L
    · rw [if_pos h1]; exact H.row _ a rfl h1
    · rw [if_neg h1, if_neg (by omega), if_pos le_rfl]
  have hSL : ∀ k, k ≤ t + 1 → SS N L W c h L k = k * x L := by
    intro k hk
    unfold SS
    rw [if_pos le_rfl]
    have : ∀ l ∈ Finset.range k, pp L c h L ((N:ℤ)-L-2*l) = x L := by
      intro l hl
      rw [Finset.mem_range] at hl
      unfold pp
      rw [if_pos (by omega), ← H.hx L (by omega) le_rfl]
      congr 1
      exact par_const' h (t+1) H.h0 _ _ (by omega) (by omega) (by omega)
    rw [Finset.sum_congr rfl this]; simp
  have hxL := H.hxL
  have hx0 := H.hx0 L (by omega) le_rfl
  refine upper_of_S N w hw (SS N L W c h) W (ht0.trans hW1) (SS_zero N L W c h) hSW ?_ ?_ ?_
  · intro a k hak
    rcases lt_trichotomy a L with h1 | h1 | h1
    · have q := quasi (fun l => pp L c h (a+1) ((N:ℤ)-(a+1:ℕ)-2*l) - pp L c h a ((N:ℤ)-(a+1:ℕ)-2*l-1)) (N-a) (-(pp L c h a ((N:ℤ)-a))) ?_ ?_ ?_ k (by omega)
      · rw [Finset.sum_sub_distrib] at q
        unfold SS
        rw [if_pos (by omega), if_pos (by omega), Finset.sum_range_succ']
        have e : ∀ l : ℕ, (N:ℤ)-(a+1:ℕ)-2*l-1 = (N:ℤ)-a-2*(l+1:ℕ) := by intro l; push_cast; ring
        simp only [e] at q
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        linarith
      · have := H.pp_nonneg _ a rfl (by omega) ((N:ℤ)-a) (by rw [abs_le]; omega) (by omega)
        linarith
      · intro i j hij hj hpos
        exact H.cross (a+1) a (by omega) (by omega) (Or.inr rfl) ((N:ℤ)-(a+1:ℕ)-2*i) _ (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) hpos
      · rw [Finset.sum_sub_distrib]
        have r1 := H.row _ a rfl (by omega)
        have r2 := H.row _ (a+1) rfl (by omega)
        rw [Finset.sum_range_succ'] at r1
        rw [show N-(a+1)+1 = N-a by omega] at r2
        have e : ∀ l : ℕ, (N:ℤ)-(a+1:ℕ)-2*l-1 = (N:ℤ)-a-2*(l+1:ℕ) := by intro l; push_cast; ring
        simp only [e]
        simp only [Nat.cast_zero, mul_zero, sub_zero] at r1
        linarith
    · subst h1
      rw [hSL (k+1) (by omega)]
      unfold SS
      rw [if_neg (show ¬ a + 1 ≤ a by omega)]
      have hk : (k:ℝ) ≤ t := by exact_mod_cast (by omega : k ≤ t)
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      split_ifs with h2 h3
      · subst h2; push_cast; linarith
      · have : k = t := by omega
        subst this; push_cast; linarith
      · push_cast
        have hy : x a = W/(t+1) := by field_simp; linarith
        rw [hy, ← sub_nonneg]
        rw [← hNr]
        have h4 : ((k:ℝ)+1)*(W/(t+1)) - (k + (W - ((t:ℝ) + a - (a+1) + 1))/2) = (2*(k+1)*W - (2*k + W - t)*(t+1))/(2*(t+1)) := by field_simp; ring
        rw [h4]
        apply div_nonneg _ (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hW2), mul_nonneg hk0 (sub_nonneg.2 hW1), mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hW1), mul_nonneg ht0 (sub_nonneg.2 hW1), mul_nonneg ht0 (sub_nonneg.2 hW2)]
    · by_cases hk : k = 0
      · subst hk; rw [SS_zero]; have := hge0 a 0 hak; rw [SS_zero] at this; linarith
      unfold SS
      rw [if_neg (show ¬ a + 1 ≤ L by omega), if_neg (show ¬ a ≤ L by omega), if_neg hk, if_neg (by omega : ¬ k + 1 = 0)]
      have r1 : (L:ℝ) + 1 ≤ a := by exact_mod_cast h1
      have r2 : (a:ℝ) + k ≤ N := by exact_mod_cast hak
      split_ifs <;> first | (exfalso; omega) | (push_cast; linarith)
  · intro a k hak
    rcases lt_trichotomy a L with h1 | h1 | h1
    · have q := quasi (fun l => pp L c h a ((N:ℤ)-a-2*l) - pp L c h (a+1) ((N:ℤ)-a-2*l-1)) (N-a) 0 le_rfl ?_ ?_ k (by omega)
      · rw [Finset.sum_sub_distrib] at q
        unfold SS
        rw [if_pos (by omega), if_pos (by omega)]
        have e : ∀ l : ℕ, (N:ℤ)-a-2*l-1 = (N:ℤ)-(a+1:ℕ)-2*l := by intro l; push_cast; ring
        simp only [e] at q
        linarith
      · intro i j hij hj hpos
        exact H.cross a (a+1) (by omega) (by omega) (Or.inl rfl) ((N:ℤ)-a-2*i) _ (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) hpos
      · rw [Finset.sum_sub_distrib]
        have r1 := H.row _ a rfl (by omega)
        have r2 := H.row _ (a+1) rfl (by omega)
        rw [Finset.sum_range_succ] at r1
        rw [show N-(a+1)+1 = N-a by omega] at r2
        have e : ∀ l : ℕ, (N:ℤ)-a-2*l-1 = (N:ℤ)-(a+1:ℕ)-2*l := by intro l; push_cast; ring
        simp only [e]
        have := H.pp_nonneg _ a rfl (by omega) ((N:ℤ)-a-2*(N-a:ℕ)) (by rw [abs_le]; omega) (by omega)
        linarith
    · subst h1
      rw [hSL k (by omega)]
      unfold SS
      rw [if_neg (show ¬ a + 1 ≤ a by omega)]
      have hk : (k:ℝ) ≤ t := by exact_mod_cast (by omega : k ≤ t)
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hx1 : x a ≤ 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      split_ifs with h2 h3
      · subst h2; push_cast; linarith
      · nlinarith
      · push_cast; nlinarith
    · by_cases hk : k = 0
      · subst hk; rw [SS_zero, SS_zero]
      unfold SS
      rw [if_neg (show ¬ a + 1 ≤ L by omega), if_neg (show ¬ a ≤ L by omega), if_neg hk, if_neg hk]
      have r1 : (L:ℝ) + 1 ≤ a := by exact_mod_cast h1
      have r2 : (a:ℝ) + k ≤ N := by exact_mod_cast hak
      split_ifs <;> first | (exfalso; omega) | (push_cast; linarith)
  · intro a k b l h1 h2 h3 h4
    by_cases ha : a ≤ L
    · by_cases hb : b ≤ L
      · unfold SS
        rw [if_pos ha, if_pos ha, if_pos hb, if_pos hb, Finset.sum_range_succ, Finset.sum_range_succ, add_sub_cancel_left, add_sub_cancel_left]
        unfold pp
        have e1 : ((N:ℤ)-a-2*k).natAbs = b := by rw [Int.abs_eq_natAbs] at h3; omega
        have e2 : ((N:ℤ)-b-2*l).natAbs = a := by rw [Int.abs_eq_natAbs] at h4; omega
        rw [e1, e2, if_pos hb, if_pos ha]
        have e3 : c b = c a := by
          rw [← H.hcN a (by omega)]
          exact par_const' c (N+N) (fun a _ => H.hc a) _ _ (by omega) (by omega) (by omega)
        rw [e3]; linarith [H.hc1 a]
      · linarith [hge b l (by omega) h2, hge0 a k h1]
    · linarith [hge a k (by omega) h1, hge0 b l h2]

noncomputable def hh (b : ℝ) (U : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => b
  | a+2 => hh b U a + U a

lemma hh_lin (b : ℝ) (U : ℕ → ℝ) : ∀ a, hh b U a = hh 0 U a + (if a % 2 = 1 then b else 0) := by
  intro a
  induction a using Nat.twoStepInduction with
  | zero => simp [hh]
  | one => simp [hh]
  | more a ih _ =>
    rw [hh, hh, ih, Nat.add_mod_right]; ring

lemma exists_h (N L t : ℕ) (hN : t + L = N) (hL : t + 1 ≤ L) (c x : ℕ → ℝ) (hc : ∀ a, c (a+2) = c a)
    (hcN : ∀ a, a ≤ N → c (N-a) = c a)
    (hxr : ∀ a, a ≤ N → x a + x (N-a) = 2 * c a)
    (hxs : ∀ a, a + 2 ≤ N → t ≤ a → a + 2 ≤ L → x (a+2) - x a = 2 * x a / ((N:ℝ)-a-1) + 2 * x (N-(a+2)) / (a+1)) :
    ∃ h : ℕ → ℝ, (∀ a, a + 2 ≤ t + 1 → h (a+2) = h a) ∧ (∀ a, t ≤ a → h (a+2) - h a = 2 * x a / ((N:ℝ)-a-1)) ∧
      (∀ a, t ≤ a → a ≤ L → c a + h a - h (N-a) = x a) := by
  let U : ℕ → ℝ := fun a => if t ≤ a then 2 * x a / ((N:ℝ)-a-1) else 0
  have key : ∀ b, (c t + hh b U t - hh b U L = x t) → ∃ h : ℕ → ℝ, (∀ a, a + 2 ≤ t + 1 → h (a+2) = h a) ∧ (∀ a, t ≤ a → h (a+2) - h a = 2 * x a / ((N:ℝ)-a-1)) ∧
      (∀ a, t ≤ a → a ≤ L → c a + h a - h (N-a) = x a) := by
    intro b hb
    have hstep : ∀ a, t ≤ a → hh b U (a+2) - hh b U a = 2 * x a / ((N:ℝ)-a-1) := by
      intro a ha
      rw [hh]; simp only [U]; rw [if_pos ha]; ring
    refine ⟨hh b U, ?_, hstep, ?_⟩
    · intro a ha
      rw [hh]; simp only [U]; rw [if_neg (by omega)]; ring
    · let Y : ℕ → ℝ := fun k => c (t+k) + hh b U (t+k) - hh b U (N-(t+k)) - x (t+k)
      have hY : ∀ k, k + 2 ≤ L - t → Y (k+2) = Y k := by
        intro k hk
        simp only [Y]
        have s1 := hstep (t+k) (by omega)
        have s2 := hstep (N-(t+k+2)) (by omega)
        have s3 := hxs (t+k) (by omega) (by omega) (by omega)
        have s4 := hc (t+k)
        rw [show N-(t+k+2)+2 = N-(t+k) by omega] at s2
        have s5 : (N:ℝ) - ((N-(t+k+2):ℕ):ℝ) - 1 = ((t+k:ℕ):ℝ)+1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [s5] at s2
        rw [show t+(k+2) = t+k+2 by ring, s4]
        linarith
      have hY0 : Y 0 = 0 := by
        simp only [Y, add_zero]; rw [show N - t = L by omega]; linarith
      have hYL : Y (L-t) = 0 := by
        simp only [Y]; rw [show t+(L-t) = L by omega, show N - L = t by omega]
        have a1 := hxr t (by omega)
        have a2 := hcN t (by omega)
        rw [show N - t = L by omega] at a1 a2
        linarith
      intro a h1 h2
      have hYr : Y (a-t) = - Y (L-a) := by
        simp only [Y]
        rw [show t+(a-t) = a by omega, show t+(L-a) = N-a by omega, show N-(N-a) = a by omega]
        have a1 := hxr a (by omega)
        have a2 := hcN a (by omega)
        linarith
      have : Y (a-t) = 0 := by
        by_cases hp : (a-t)%2 = 0
        · rw [← hY0]; exact par_const' Y (L-t) hY _ _ (by omega) (by omega) (by omega)
        · by_cases hq : (L-t)%2 = 1
          · rw [← hYL]; exact par_const' Y (L-t) hY _ _ (by omega) (by omega) (by omega)
          · have : Y (a-t) = Y (L-a) := par_const' Y (L-t) hY _ _ (by omega) (by omega) (by omega)
            linarith
      simp only [Y] at this
      rw [show t+(a-t) = a by omega] at this
      linarith
  by_cases hp : (t + L) % 2 = 0
  · apply key 0
    have hs : ∀ k, t + 2*k ≤ L → 2*(hh 0 U (t+2*k) - hh 0 U t + hh 0 U (N - t) - hh 0 U (N-(t+2*k))) = 2*(x (t+2*k) - x t) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have i1 := ih (by omega)
        have hstep : ∀ a, t ≤ a → hh 0 U (a+2) - hh 0 U a = 2 * x a / ((N:ℝ)-a-1) := by
          intro a ha
          rw [hh]; simp only [U]; rw [if_pos ha]; ring
        have s1 := hstep (t+2*k) (by omega)
        have s2 := hstep (N-(t+2*k+2)) (by omega)
        have s3 := hxs (t+2*k) (by omega) (by omega) (by omega)
        rw [show N-(t+2*k+2)+2 = N-(t+2*k) by omega] at s2
        have s5 : (N:ℝ) - ((N-(t+2*k+2):ℕ):ℝ) - 1 = ((t+2*k:ℕ):ℝ)+1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [s5] at s2
        rw [show t+2*(k+1) = t+2*k+2 by ring]
        linarith
    have := hs ((L-t)/2) (by omega)
    rw [show t+2*((L-t)/2) = L by omega, show N - t = L by omega, show N - L = t by omega] at this
    have a1 := hxr t (by omega)
    rw [show N - t = L by omega] at a1
    linarith
  · by_cases ht : t % 2 = 1
    · obtain ⟨b, hb⟩ : ∃ b, b = x t - c t - hh 0 U t + hh 0 U L := ⟨_, rfl⟩
      apply key b
      rw [hh_lin b U t, hh_lin b U L, if_pos ht, if_neg (by omega)]; linarith
    · obtain ⟨b, hb⟩ : ∃ b, b = -(x t - c t - hh 0 U t + hh 0 U L) := ⟨_, rfl⟩
      apply key b
      rw [hh_lin b U t, hh_lin b U L, if_neg ht, if_pos (by omega)]; linarith

noncomputable def xx (N : ℕ) (c e : ℕ → ℝ) (a : ℕ) : ℝ := c a + (c a * N * ((a:ℝ) - N/2) + e a)/(((a:ℝ)+1)*((N:ℝ)-a+1))

lemma core2 (N L t : ℕ) (W : ℝ) (hN : t + L = N) (hL : t + 1 ≤ L) (hW1 : (t:ℝ) ≤ W) (hW2 : W ≤ t + 1) (c e : ℕ → ℝ)
    (hc : ∀ a, c (a+2) = c a) (hcN : ∀ a, a ≤ N → c (N-a) = c a) (hc1 : ∀ a, 1 ≤ 2 * c a)
    (he : ∀ a, e (a+2) = e a) (heN : ∀ a, a ≤ N → e (N-a) = - e a)
    (hxL : xx N c e L * (t+1) = W) (hxL1 : xx N c e (L-1) * (t+2) = W)
    (hxt : W ≤ 2 * c t * (t+1)) (hxt1 : W ≤ 2 * c (t+1) * (t+2))
    (hxm : ∀ a, t ≤ a → a + 3 ≤ L → 0 ≤ xx N c e a → 0 ≤ xx N c e (a+1) → xx N c e a ≤ 2 * c a → xx N c e a * ((N:ℝ)-a-2) ≤ xx N c e (a+1) * ((N:ℝ)-a-1))
    (w : Vertex (N+1) → ℝ) (hw : Feas (N+1) w) : ∑ v, w v ≤ 4 * W := by
  have hxr : ∀ a, a ≤ N → xx N c e a + xx N c e (N-a) = 2 * c a := by
    intro a ha
    have ha' : (a:ℝ) ≤ N := by exact_mod_cast ha
    have p1 : (a:ℝ)+1 ≠ 0 := by positivity
    have p2 : (N:ℝ)-a+1 ≠ 0 := by linarith
    unfold xx
    rw [hcN a ha, heN a ha, Nat.cast_sub ha, show (N:ℝ) - (N - a) + 1 = a + 1 by ring]
    field_simp
    ring
  have hxs : ∀ a, a + 2 ≤ N → t ≤ a → a + 2 ≤ L → xx N c e (a+2) - xx N c e a = 2 * xx N c e a / ((N:ℝ)-a-1) + 2 * xx N c e (N-(a+2)) / (a+1) := by
    intro a ha _ _
    have ha' : (a:ℝ) + 2 ≤ N := by exact_mod_cast ha
    have a1 := hxr (a+2) ha
    rw [show xx N c e (N-(a+2)) = 2 * c a - xx N c e (a+2) by rw [hc] at a1; linarith]
    have p1 : (a:ℝ)+1 ≠ 0 := by positivity
    have p3 : (a:ℝ)+2+1 ≠ 0 := by positivity
    have p2 : (N:ℝ)-a+1 ≠ 0 := by linarith
    have p4 : (N:ℝ)-a-1 ≠ 0 := by linarith
    have p5 : (N:ℝ)-(a+2)+1 = N - a - 1 := by ring
    unfold xx
    rw [hc, he]; push_cast
    rw [p5]
    field_simp
    ring
  have hx0 : ∀ a, t ≤ a → a ≤ L → 0 ≤ xx N c e a := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro h1 h2
      have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
      by_cases h3 : a = t
      · subst h3
        have := hxr a (by omega)
        rw [show N - a = L by omega] at this
        by_contra hneg
        push Not at hneg
        nlinarith
      by_cases h4 : a = t + 1
      · subst h4
        have := hxr (t+1) (by omega)
        rw [show N - (t+1) = L-1 by omega] at this
        by_contra hneg
        push Not at hneg
        nlinarith
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a-2, by omega⟩
      have i1 := ih b (by omega) (by omega) (by omega)
      have i2 := hxs b (by omega) (by omega) h2
      have i3 := hxr (b+2) (by omega)
      have i4 := hc1 (b+2)
      have hb' : (b:ℝ) + 2 ≤ N := by exact_mod_cast (by omega : b + 2 ≤ N)
      by_contra hneg
      push Not at hneg
      have j1 : 0 ≤ 2 * xx N c e b / ((N:ℝ)-b-1) := div_nonneg (by linarith) (by linarith)
      have j2 : 0 ≤ 2 * xx N c e (N-(b+2)) / ((b:ℝ)+1) := div_nonneg (by linarith) (by positivity)
      linarith
  obtain ⟨h, k0, kU, kx⟩ := exists_h N L t hN hL c (xx N c e) hc hcN hxr hxs
  refine upper_core N L t W c h (xx N c e) ⟨hN, hL, hW1, hW2, hc, hcN, hc1, k0, ?_, kx, hx0, hxL, hxL1, ?_⟩ w hw
  · intro a h1 h2
    have ha' : (a:ℝ) + 2 ≤ N := by exact_mod_cast (by omega : a + 2 ≤ N)
    have p4 : (N:ℝ)-a-1 ≠ 0 := by linarith
    rw [kU a h1]; field_simp
  · intro a h1 h2
    have ha' : (a:ℝ) + 3 ≤ N := by exact_mod_cast (by omega : a + 3 ≤ N)
    have q := kU (a+1) (by omega)
    rw [show a+1+2 = a+3 by ring] at q
    rw [kU a h1, q, div_le_div_iff₀ (by linarith) (by push_cast; linarith)]
    have r1 := hx0 a h1 (by omega)
    have r2 := hx0 (a+1) (by omega) (by omega)
    have r3 := hxr a (by omega)
    have r4 := hx0 (N-a) (by omega) (by omega)
    have := hxm a h1 h2 r1 r2 (by linarith)
    push_cast
    nlinarith

lemma xx_mul (N : ℕ) (c e : ℕ → ℝ) (a : ℕ) (ha : a ≤ N) : xx N c e a * (((a:ℝ)+1)*((N:ℝ)-a+1)) = c a * (((a:ℝ)+1)*((N:ℝ)-a+1)) + c a * N * ((a:ℝ) - N/2) + e a := by
  have ha' : (a:ℝ) ≤ N := by exact_mod_cast ha
  have p1 : (a:ℝ)+1 ≠ 0 := by positivity
  have p2 : (N:ℝ)-a+1 ≠ 0 := by linarith
  unfold xx
  field_simp
  ring

lemma even_upper (N L t : ℕ) (W : ℝ) (hNo : N % 2 = 1) (hN : t + L = N) (hL : t + 1 ≤ L) (hW1 : (t:ℝ) ≤ W) (hW2 : W ≤ t + 1)
    (hWd : W * (2*(2*(L:ℝ)+1)) = ((N:ℝ)+1)^2 - 2*t*(t+1)) (w : Vertex (N+1) → ℝ) (hw : Feas (N+1) w) : ∑ v, w v ≤ 4 * W := by
  have hNr : (N:ℝ) = t + L := by exact_mod_cast hN.symm
  obtain ⟨E, hE⟩ : ∃ E, E = (W-t-1/2)/2 := ⟨_, rfl⟩
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  let e : ℕ → ℝ := fun a => if a % 2 = L % 2 then E else -E
  refine core2 N L t W hN hL hW1 hW2 (fun _ => 1/2) e (fun _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hw
  · intro a; simp only [e, Nat.add_mod_right]
  · intro a ha
    simp only [e]
    by_cases h : a % 2 = L % 2
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]; ring
  · have h := xx_mul N (fun _ => 1/2) e L (by omega)
    have he : e L = E := by simp [e]
    rw [he] at h
    have p : ((L:ℝ)+1) ≠ 0 := by positivity
    apply mul_left_cancel₀ p
    rw [hNr] at h hWd
    linear_combination h - (1/4) * hWd + hE
  · have h := xx_mul N (fun _ => 1/2) e (L-1) (by omega)
    have he : e (L-1) = -E := by simp only [e]; rw [if_neg (by omega)]
    rw [he, Nat.cast_sub (by omega)] at h
    have p : (L:ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ p
    rw [hNr] at h hWd
    push_cast at h
    linear_combination h - (1/4) * hWd - hE
  · linarith
  · linarith
  · intro a h1 h2 h3 h4 h5
    have q1 := xx_mul N (fun _ => 1/2) e a (by omega)
    have q2 := xx_mul N (fun _ => 1/2) e (a+1) (by omega)
    have ha' : (a:ℝ) + 3 ≤ N := by exact_mod_cast (by omega : a + 3 ≤ N)
    have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have he : e a - e (a+1) ≤ 1/2 := by
      simp only [e]
      by_cases h : a % 2 = L % 2
      · rw [if_pos h, if_neg (by omega)]; linarith
      · rw [if_neg h, if_pos (by omega)]; linarith
    generalize xx N (fun _ => 1/2) e a = X at *
    generalize xx N (fun _ => 1/2) e (a+1) = Y at *
    push_cast at q2
    have k1 : (Y - X) * (((a:ℝ)+1+1)*((N:ℝ)-(a+1)+1)) ≥ ((N:ℝ)-a-1) - X * ((N:ℝ) - 2*a - 1) := by
      nlinarith
    have k2 : 0 ≤ ((N:ℝ)-a-1) - X * ((N:ℝ) - 2*a - 1) := by
      rcases le_total 0 ((N:ℝ) - 2*a - 1) with h | h
      · nlinarith
      · nlinarith
    have k3 : X ≤ Y := by
      by_contra hc
      push Not at hc
      have : 0 < (((a:ℝ)+1+1)*((N:ℝ)-(a+1)+1)) := by apply mul_pos <;> linarith
      nlinarith
    nlinarith

lemma odd_step (N L a Wa Wb W x y : ℝ) (hW : 0 ≤ W) (hWa : 1/2 ≤ Wa) (hWb : 0 < Wb) (hL : 0 < L) (hd : (Wb - Wa) * (2*(L+1)) ≤ 1)
    (ha0 : 0 ≤ a) (ha : a + 3 ≤ N) (haL : N - a ≤ L) (hx0 : 0 ≤ x)
    (hx : x * ((a+1)*(N-a+1)) = W/(2*Wa) * ((a+1)*(N-a+1)) + W/(2*Wa) * N * (a - N/2))
    (hy : y * ((a+1+1)*(N-(a+1)+1)) = W/(2*Wb) * ((a+1+1)*(N-(a+1)+1)) + W/(2*Wb) * N * (a+1 - N/2)) :
    x * (N-a-2) ≤ y * (N-a-1) := by
  have q1 : 0 < (a+1)*(N-a+1) := by apply mul_pos <;> linarith
  have q2 : 0 < (a+1+1)*(N-(a+1)+1) := by apply mul_pos <;> linarith
  have hWa0 : 0 < Wa := by linarith
  have hx' : (x * (2*Wa)) * ((a+1)*(N-a+1)) = W * ((a+1)*(N-a+1) + N * (a - N/2)) := by
    have : (x * (2*Wa)) * ((a+1)*(N-a+1)) = (x * ((a+1)*(N-a+1))) * (2*Wa) := by ring
    rw [this, hx]; field_simp
  have hy' : (y * (2*Wb)) * ((a+1+1)*(N-(a+1)+1)) = W * ((a+1+1)*(N-(a+1)+1) + N * (a+1 - N/2)) := by
    have : (y * (2*Wb)) * ((a+1+1)*(N-(a+1)+1)) = (y * ((a+1+1)*(N-(a+1)+1))) * (2*Wb) := by ring
    rw [this, hy]; field_simp
  have hf : x * (2*Wa) ≤ y * (2*Wb) := by
    have e : (y * (2*Wb) - x * (2*Wa)) * (((a+1)*(N-a+1)) * ((a+1+1)*(N-(a+1)+1))) = W * N * ((N/2+1)^2 + (a-N/2)^2 + (a-N/2)) := by
      linear_combination ((a+1)*(N-a+1)) * hy' - ((a+1+1)*(N-(a+1)+1)) * hx'
    have p : 0 ≤ W * N * ((N/2+1)^2 + (a-N/2)^2 + (a-N/2)) := by
      apply mul_nonneg (mul_nonneg hW (by linarith))
      nlinarith [sq_nonneg (a-N/2+1/2)]
    by_contra hc
    push Not at hc
    have := mul_pos q1 q2
    nlinarith
  have hg : Wb * (N-a-2) ≤ Wa * (N-a-1) := by
    rcases le_total Wb Wa with h | h
    · nlinarith
    · nlinarith
  have hy0 : 0 ≤ y * (2 * Wb) := le_trans (by positivity) hf
  have : (x * (N-a-2)) * (2*Wa*Wb) ≤ (y * (N-a-1)) * (2*Wa*Wb) := by
    calc (x * (N-a-2)) * (2*Wa*Wb) = (x*(2*Wa)) * (Wb * (N-a-2)) := by ring
      _ ≤ (x*(2*Wa)) * (Wa * (N-a-1)) := by gcongr
      _ ≤ (y*(2*Wb)) * (Wa * (N-a-1)) := by
        apply mul_le_mul_of_nonneg_right hf
        apply mul_nonneg <;> linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_right this (by positivity)

lemma le_sc {x y p r : ℝ} (hp : 0 < p) (h : (x - y) * p = r) (hr : 0 ≤ r) : y ≤ x := by
  by_contra hc
  push Not at hc
  have := mul_neg_of_neg_of_pos (sub_neg.2 hc) hp
  linarith

lemma pos_sc {x p r : ℝ} (hp : 0 < p) (h : x * p = r) (hr : 0 < r) : 0 < x := by
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonpos_of_nonneg hc hp.le
  linarith

lemma odd_facts (t L A Wt Ws : ℝ) (ht0 : 0 ≤ t) (hL : t + 1 ≤ L) (hA' : A = (t+L)*(t+L+2)/2)
    (hA1 : L^2 ≤ A) (hA2 : A ≤ L^2 + 2*L) (hWt : Wt * (2*(L+1)) = A + 1 - t^2) (hWs : Ws * (2*L) = A + 1 - (t+1)^2) :
    t ≤ Wt ∧ Wt ≤ t + 1 ∧ Ws ≤ t + 1 ∧ (Ws - Wt) * (2*(L+1)) ≤ 1 ∧ (Wt - Ws) * (2*(L+1)) ≤ 1 ∧ 0 < Wt ∧ 0 < Ws := by
  have hLp : 0 < L := by linarith
  have p1 : 0 < 2*(L+1) := by linarith
  have p2 : 0 < 2*L := by linarith
  have b1 : (Wt - t) * (2*(L+1)) = (L+1)^2 - A := by rw [sub_mul, hWt, hA']; ring
  have b2 : (Ws - (t+1)) * (2*L) = L^2 - A := by rw [sub_mul, hWs, hA']; ring
  refine ⟨le_sc p1 b1 (by linarith), le_sc p1 (r := A + 1 - L^2) (by linarith) (by linarith), le_sc p2 (r := A - L^2) (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
  · refine le_sc hLp (r := A - L^2) ?_ (by linarith)
    linear_combination L * b1 - (L+1) * b2
  · refine le_sc hLp (r := L^2 + 2*L - A) ?_ (by linarith)
    linear_combination (L+1) * b2 - L * b1
  · refine pos_sc p1 (r := (L+1)^2 - A + t*(2*(L+1))) (by linarith) ?_
    have := mul_nonneg ht0 p1.le
    linarith
  · refine pos_sc p2 hWs ?_
    obtain ⟨d, hd⟩ : ∃ d, d = L - (t+1) := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by linarith
    have : L = t + 1 + d := by linarith
    rw [hA', this]
    nlinarith [mul_nonneg ht0 hd0, sq_nonneg t, sq_nonneg d]

set_option maxHeartbeats 1000000 in
lemma odd_upper (N L t : ℕ) (Wt Ws W : ℝ) (hNo : N % 2 = 0) (hN : t + L = N) (hL : t + 1 ≤ L)
    (hA1 : (L:ℝ)^2 ≤ N*(N+2)/2) (hA2 : (N:ℝ)*(N+2)/2 ≤ L^2 + 2*L)
    (hWt : Wt * (2*(L+1)) = (N:ℝ)*(N+2)/2 + 1 - t^2) (hWs : Ws * (2*L) = (N:ℝ)*(N+2)/2 + 1 - (t+1)^2)
    (h1 : Wt ≤ W) (h2 : Ws ≤ W) (h3 : W = Wt ∨ W = Ws)
    (w : Vertex (N+1) → ℝ) (hw : Feas (N+1) w) : ∑ v, w v ≤ 4 * W := by
  have hNr : (N:ℝ) = t + L := by exact_mod_cast hN.symm
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨A, hA⟩ : ∃ A, A = (N:ℝ)*(N+2)/2 := ⟨_, rfl⟩
  rw [← hA] at hA1 hA2 hWt hWs
  have hA' : A = ((t:ℝ)+L)*(t+L+2)/2 := by rw [hA, hNr]
  obtain ⟨c1, c2, c3, d1, d2, c0, c4⟩ := odd_facts t L A Wt Ws ht0 (by exact_mod_cast hL) hA' hA1 hA2 hWt hWs
  have hW0 : 0 < W := by linarith
  let c : ℕ → ℝ := fun a => if a % 2 = t % 2 then W/(2*Wt) else W/(2*Ws)
  refine core2 N L t W hN hL (by linarith) (by rcases h3 with h | h <;> linarith) c (fun _ => 0) ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => by simp) ?_ ?_ ?_ ?_ ?_ w hw
  · intro a; simp only [c, Nat.add_mod_right]
  · intro a ha
    simp only [c]
    by_cases h : a % 2 = t % 2
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · intro a
    simp only [c]
    split_ifs
    · rw [show 2 * (W/(2*Wt)) = W/Wt by field_simp, le_div_iff₀ c0]; linarith
    · rw [show 2 * (W/(2*Ws)) = W/Ws by field_simp, le_div_iff₀ c4]; linarith
  · have h := xx_mul N c (fun _ => 0) L (by omega)
    have he : c L = W/(2*Wt) := by simp only [c]; rw [if_pos (by omega)]
    have he' : c L * (2*Wt) = W := by rw [he]; field_simp
    have p : ((L:ℝ)+1) ≠ 0 := by positivity
    apply mul_left_cancel₀ p
    rw [hNr] at h
    rw [hA'] at hWt
    linear_combination h - c L * hWt + (L+1) * he'
  · have h := xx_mul N c (fun _ => 0) (L-1) (by omega)
    have he : c (L-1) = W/(2*Ws) := by simp only [c]; rw [if_neg (by omega)]
    have he' : c (L-1) * (2*Ws) = W := by rw [he]; field_simp
    rw [Nat.cast_sub (by omega)] at h
    have p : (L:ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ p
    rw [hNr] at h
    rw [hA'] at hWs
    push_cast at h
    linear_combination h - c (L-1) * hWs + L * he'
  · simp only [c]
    rw [if_pos trivial, show 2 * (W/(2*Wt)) * ((t:ℝ)+1) = W*(t+1)/Wt by field_simp, le_div_iff₀ c0]
    exact mul_le_mul_of_nonneg_left c2 hW0.le
  · simp only [c]
    rw [if_neg (by omega), show 2 * (W/(2*Ws)) * ((t:ℝ)+2) = W*(t+2)/Ws by field_simp, le_div_iff₀ c4]
    exact mul_le_mul_of_nonneg_left (by linarith) hW0.le
  · intro a g1 g2 g3 g4 g5
    have q1 := xx_mul N c (fun _ => 0) a (by omega)
    have q2 := xx_mul N c (fun _ => 0) (a+1) (by omega)
    have ha' : (a:ℝ) + 3 ≤ N := by exact_mod_cast (by omega : a + 3 ≤ N)
    have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have ha1 : (t:ℝ) ≤ a := by exact_mod_cast g1
    have hL3 : (3:ℝ) ≤ L := by exact_mod_cast (by omega : 3 ≤ L)
    have ht1 : (1:ℝ) ≤ t := by
      have : 1 ≤ t := by
        by_contra hc
        have h0 : (t:ℝ) = 0 := by exact_mod_cast (by omega : t = 0)
        rw [h0] at hA'
        nlinarith
      exact_mod_cast this
    have hWs2 : 1/2 ≤ Ws := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left (by linarith : (8:ℝ) ≤ 2*(L+1)) (by linarith : 0 ≤ Wt - Ws)
      linarith
    generalize xx N c (fun _ => 0) a = X at *
    generalize xx N c (fun _ => 0) (a+1) = Y at *
    push_cast at q2
    rw [add_zero] at q1 q2
    by_cases h : a % 2 = t % 2
    · have e1 : c a = W/(2*Wt) := by simp only [c]; rw [if_pos h]
      have e2 : c (a+1) = W/(2*Ws) := by simp only [c]; rw [if_neg (by omega)]
      rw [e1] at q1; rw [e2] at q2
      exact odd_step N L a Wt Ws W X Y hW0.le (by linarith) c4 (by linarith) d1 ha0 ha' (by linarith) g3 q1 q2
    · have e1 : c a = W/(2*Ws) := by simp only [c]; rw [if_neg h]
      have e2 : c (a+1) = W/(2*Wt) := by simp only [c]; rw [if_pos (by omega)]
      rw [e1] at q1; rw [e2] at q2
      exact odd_step N L a Ws Wt W X Y hW0.le hWs2 c0 (by linarith) d2 ha0 ha' (by linarith) g3 q1 q2

lemma lower_gen (n : ℕ) (A : ℤ → Prop) [DecidablePred A] (F : Finset ℤ) (hF : ∀ r, A r → r ∈ F) (m : ℕ) (hm : 0 < m) (hc : F.card ≤ m)
    (hneg : ∀ r, A r → A (-r)) (Act : Vertex n → Prop) [DecidablePred Act]
    (h1 : ∀ x, Act x → A ((x.1.val:ℤ) + x.2.val - (n-1))) (h2 : ∀ x, Act x → A ((x.1.val:ℤ) - x.2.val)) :
    ∃ w, Feas n w ∧ ∑ v, w v = (2:ℝ)/m * (Finset.univ.filter Act).card := by
  have hm' : (0:ℝ) ≤ 2/m := by positivity
  refine ⟨fun x => if Act x then (2:ℝ)/m else 0, ?_, ?_⟩
  · have key : ∀ (x : Vertex n) (r : ℤ), (Act x → A r) → (if Act x then (2:ℝ)/m else 0) ≤ (if A r then (2:ℝ)/m else 0) := by
      intro x r h
      by_cases hx : Act x
      · rw [if_pos hx, if_pos (h hx)]
      · rw [if_neg hx]; split_ifs
        · exact hm'
        · exact le_rfl
    refine feas_of_G n _ ?_ (fun r => if A r then (2:ℝ)/m else 0) (G_sum A F hF m hm hc) ?_ ?_ ?_ ?_
    · intro v; split_ifs
      · exact hm'
      · exact le_rfl
    · intro x; exact key x _ (h1 x)
    · intro x; exact key x _ (fun h => hneg _ (h1 x h))
    · intro x; exact key x _ (h2 x)
    · intro x; exact key x _ (fun h => hneg _ (h2 x h))
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma lower_even (n t : ℕ) (ht : t + 1 ≤ n) :
    ∃ w, Feas n w ∧ 2 * ((n : ℝ)^2 - 2*(t : ℝ)*(t+1)) / (2*(n : ℝ)-2*t-1) ≤ ∑ v, w v := by
  obtain ⟨w, hw, hs⟩ := lower_gen n (fun r => |r| ≤ ((n-1-t:ℕ):ℤ)) (Finset.Icc (-((n-1-t:ℕ):ℤ)) ((n-1-t:ℕ):ℤ))
    (by intro r hr; rw [Finset.mem_Icc]; exact abs_le.1 hr) (2*(n-1-t)+1) (by omega) (by rw [Int.card_Icc]; omega)
    (by intro r hr; simpa using hr)
    (fun x => |(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-t:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-t:ℕ):ℤ))
    (fun x h => h.1) (fun x h => h.2)
  refine ⟨w, hw, ?_⟩
  have hc := active_card n (Finset.range t) Finset.univ (fun x => |(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-t:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-t:ℕ):ℤ)) (by
    intro x _
    have := x.1.2; have := x.2.2
    simp only [abs_le, Finset.mem_range]; omega)
  have ht2 := sum_tri t
  have hu : (Finset.univ : Finset (Vertex n)).card = n^2 := by simp [sq]
  rw [hu] at hc
  have hc' : n^2 ≤ (Finset.univ.filter (fun x : Vertex n => |(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-t:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-t:ℕ):ℤ))).card + 2 * (t*(t+1)) := by omega
  have hr : ((n:ℝ))^2 ≤ ((Finset.univ.filter (fun x : Vertex n => |(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-t:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-t:ℕ):ℤ))).card : ℝ) + 2 * (t*(t+1)) := by exact_mod_cast hc'
  rw [hs]
  have e : ((2*(n-1-t)+1 : ℕ):ℝ) = 2*(n:ℝ)-2*t-1 := by
    rw [show n-1-t = n-(t+1) by omega]; push_cast [Nat.cast_sub ht]; ring
  have p : 0 < 2*(n:ℝ)-2*t-1 := by rw [← e]; positivity
  rw [e, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ p.le
  linarith

lemma lower_odd (n s : ℕ) (hn : Odd n) (hs : s + 1 ≤ n) :
    ∃ w, Feas n w ∧ checkerboardValue n s ≤ ∑ v, w v := by
  have hn' := Nat.odd_iff.1 hn
  obtain ⟨w, hw, hsum⟩ := lower_gen n (fun r => |r| ≤ ((n-1-s:ℕ):ℤ) ∧ (r - ((n-1-s:ℕ):ℤ)) % 2 = 0) ((Finset.range (n-1-s+1)).image (fun k : ℕ => ((n-1-s:ℕ):ℤ) - 2*k))
    (by
      rintro r ⟨hr, hr'⟩
      rw [abs_le] at hr
      rw [Finset.mem_image]
      exact ⟨((((n-1-s:ℕ):ℤ) - r)/2).toNat, by rw [Finset.mem_range]; omega, by omega⟩) (n-s) (by omega)
    (Finset.card_image_le.trans (by rw [Finset.card_range]; omega))
    (by rintro r ⟨hr, hr'⟩; exact ⟨by simpa using hr, by omega⟩)
    (fun x => (|(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-s:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-s:ℕ):ℤ)) ∧ (x.1.val + x.2.val) % 2 = s % 2)
    (fun x h => ⟨h.1.1, by have := h.2; omega⟩) (fun x h => ⟨h.1.2, by have := h.2; omega⟩)
  refine ⟨w, hw, ?_⟩
  have hc := active_card n ((Finset.range s).filter (fun m => m % 2 = s % 2)) (Finset.univ.filter (fun x => (x.1.val + x.2.val) % 2 = s % 2)) (fun x => (|(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-s:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-s:ℕ):ℤ)) ∧ (x.1.val + x.2.val) % 2 = s % 2) (by
    intro x hx
    have := (Finset.mem_filter.1 hx).2
    have := x.1.2; have := x.2.2
    simp only [abs_le, Finset.mem_range, Finset.mem_filter]; omega)
  have hp := parity_card n s hn
  rw [sum_tri2] at hc
  rw [hsum]
  generalize (Finset.univ.filter (fun x : Vertex n => (|(x.1.val:ℤ) + x.2.val - (n-1)| ≤ ((n-1-s:ℕ):ℤ) ∧ |(x.1.val:ℤ) - x.2.val| ≤ ((n-1-s:ℕ):ℤ)) ∧ (x.1.val + x.2.val) % 2 = s % 2)).card = K at *
  generalize (Finset.univ.filter (fun x : Vertex n => (x.1.val + x.2.val) % 2 = s % 2)).card = B at *
  have h3 : (n:ℤ)^2 + 1 - 2*(s:ℤ)^2 ≤ 2 * K := by
    have hsq : ((s^2 : ℕ):ℤ) = (s:ℤ)^2 := by push_cast; ring
    rcases Nat.even_or_odd s with h | h
    · rw [h.neg_one_pow] at hp
      have := Nat.even_iff.1 h
      omega
    · rw [h.neg_one_pow] at hp
      have := Nat.odd_iff.1 h
      have : 1 ≤ s^2 := Nat.one_le_pow _ _ (by omega)
      omega
  have h4 : (n:ℝ)^2 + 1 - 2*(s:ℝ)^2 ≤ 2 * K := by exact_mod_cast h3
  have p : (0:ℝ) < (n:ℝ) - s := by
    have : (s:ℝ) + 1 ≤ n := by exact_mod_cast hs
    linarith
  unfold checkerboardValue
  rw [Nat.cast_sub (by omega), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h4 p.le

lemma frac_eq (n : ℕ) (V : ℝ) (lo : ∃ w, Feas n w ∧ V ≤ ∑ v, w v) (hi : ∀ w, Feas n w → ∑ v, w v ≤ V) : fractional n = V := by
  unfold fractional
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨w, hw, h⟩ := lo
    exact ⟨w, hw.1, le_antisymm (hi w hw) h, hw.2⟩
  · rintro r ⟨w, h1, h2, h3⟩
    rw [← h2]; exact hi w ⟨h1, h3⟩

lemma even_main (n : ℕ) (hn : 4 ≤ n) (he : Even n) : fractional n = (Finset.univ : Finset (Fin (n/2+1))).sup' Finset.univ_nonempty
        (fun t => 2 * ((n : ℝ)^2 - 2*(t.val : ℝ)*(t.val+1)) / (2*(n : ℝ)-2*t.val-1)) := by
  obtain ⟨k, hk⟩ := he
  have hk' : n / 2 = k := by omega
  let g : ℕ → ℝ := fun t => 2 * ((n : ℝ)^2 - 2*(t : ℝ)*(t+1)) / (2*(n : ℝ)-2*t-1)
  obtain ⟨T, _, hT⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n/2+1))).Nonempty) (fun t => g t.val)
  have hmax : ∀ s, s ≤ k → g s ≤ g T.val := by
    intro s hs
    rw [← hT]
    exact Finset.le_sup' (fun t : Fin (n/2+1) => g t.val) (Finset.mem_univ (⟨s, by omega⟩ : Fin (n/2+1)))
  change fractional n = Finset.sup' _ _ (fun t : Fin (n/2+1) => g t.val)
  rw [hT]
  have hTk : T.val ≤ k := by have := T.2; omega
  generalize T.val = t at *
  have hnr : (n:ℝ) = 2 * k := by rw [hk]; push_cast; ring
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hg : ∀ s : ℕ, s ≤ k → g s * (2*(n:ℝ)-2*s-1) = 2 * ((n : ℝ)^2 - 2*(s : ℝ)*(s+1)) := by
    intro s hs
    have : (s:ℝ) ≤ k := by exact_mod_cast hs
    have p : 2*(n:ℝ)-2*s-1 ≠ 0 := by rw [hnr]; linarith
    exact div_mul_cancel₀ _ p
  have gt := hg t hTk
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have htk : (t:ℝ) ≤ k := by exact_mod_cast hTk
  have hW1 : (t:ℝ) ≤ g t / 4 := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      push_cast at gt ⊢
      by_contra hc; push Not at hc
      nlinarith
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t-1, by omega⟩
      have a1 := hmax s (by omega)
      have a2 := hg s (by omega)
      push_cast at gt ht0 htk ⊢
      have p : 0 ≤ 2*(n:ℝ)-2*s-1 := by rw [hnr]; linarith
      have := mul_le_mul_of_nonneg_right a1 p
      linarith
  have hlt : t + 1 ≤ k := by
    by_contra hc
    have : t = k := by omega
    subst this
    rw [hnr] at gt
    nlinarith
  have hltr : (t:ℝ) + 1 ≤ k := by exact_mod_cast hlt
  have hW2 : g t / 4 ≤ t + 1 := by
    have a1 := hmax (t+1) hlt
    have a2 := hg (t+1) hlt
    push_cast at a2
    have p : 0 ≤ 2*(n:ℝ)-2*(t+1)-1 := by rw [hnr]; linarith
    have := mul_le_mul_of_nonneg_right a1 p
    linarith
  refine frac_eq n _ (lower_even n t (by omega)) ?_
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n-1, by omega⟩
  intro w hw
  have hLr : ((N - t : ℕ):ℝ) = N - t := Nat.cast_sub (by omega)
  have := even_upper N (N-t) t (g t / 4) (by omega) (by omega) (by omega) hW1 hW2 (by
    rw [hLr]; push_cast at gt; linarith) w hw
  linarith

lemma odd_main (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) (t : ℕ) (ht : t = n-1-Nat.sqrt ((n^2-1)/2)) :
      fractional n = max (checkerboardValue n t) (checkerboardValue n (t+1)) := by
  obtain ⟨k, hk⟩ := ho
  have hA : (n^2-1)/2 = 2*(k*(k+1)) := by
    have : n^2 = 4*(k*(k+1)) + 1 := by rw [hk]; ring
    omega
  rw [hA] at ht
  have h1 := Nat.sqrt_le' (2*(k*(k+1)))
  have h2 := Nat.lt_succ_sqrt' (2*(k*(k+1)))
  rw [Nat.succ_eq_add_one] at h2
  generalize Nat.sqrt (2*(k*(k+1))) = L at *
  have hk1 : 1 ≤ k := by omega
  have hL1 : L ≤ 2*k := by
    by_contra hc
    have : 2*k+1 ≤ L := by omega
    nlinarith
  have hL2 : k + 1 ≤ L := by
    by_contra hc
    have : L ≤ k := by omega
    nlinarith
  have hLn : n = t + L + 1 := by omega
  have r1 : (L:ℝ)^2 ≤ 2*(k*(k+1)) := by exact_mod_cast h1
  have r2 : (2*((k:ℝ)*(k+1))) ≤ L^2 + 2*L := by
    have : 2*(k*(k+1)) ≤ L^2 + 2*L := by nlinarith
    exact_mod_cast this
  have ho' : Odd n := ⟨k, hk⟩
  refine frac_eq n _ ?_ ?_
  · rcases max_choice (checkerboardValue n t) (checkerboardValue n (t+1)) with h | h <;> rw [h]
    · exact lower_odd n t ho' (by omega)
    · exact lower_odd n (t+1) ho' (by omega)
  · obtain rfl : n = 2*k + 1 := hk
    intro w hw
    have hkr : (2*(k:ℝ)) = t + L := by exact_mod_cast (by omega : 2*k = t + L)
    have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have := odd_upper (2*k) L t (checkerboardValue (2*k+1) t / 4) (checkerboardValue (2*k+1) (t+1) / 4) (max (checkerboardValue (2*k+1) t) (checkerboardValue (2*k+1) (t+1)) / 4)
      (by omega) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith)
      (by
        unfold checkerboardValue
        push_cast
        rw [show 2*(k:ℝ)+1-t = L+1 by linarith]
        field_simp
        ring)
      (by
        unfold checkerboardValue
        push_cast
        rw [show 2*(k:ℝ)+1-(t+1) = L by linarith]
        field_simp
        ring)
      (by linarith [le_max_left (checkerboardValue (2*k+1) t) (checkerboardValue (2*k+1) (t+1))])
      (by linarith [le_max_right (checkerboardValue (2*k+1) t) (checkerboardValue (2*k+1) (t+1))])
      (by rcases max_choice (checkerboardValue (2*k+1) t) (checkerboardValue (2*k+1) (t+1)) with h | h <;> rw [h] <;> simp)
      w hw
    linarith

end Prove2MeFractionalGrid.Proof_exact_fractional_value

open Prove2MeFractionalGrid.Proof_exact_fractional_value

theorem Prove2MeFractionalGrid.exact_fractional_value :
    (∀ n : ℕ, 4 ≤ n → Even n →
      fractional n = (Finset.univ : Finset (Fin (n/2+1))).sup' Finset.univ_nonempty
        (fun t => 2 * ((n : ℝ)^2 - 2*(t.val : ℝ)*(t.val+1)) /
          (2*(n : ℝ)-2*t.val-1))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      let t := n-1-Nat.sqrt ((n^2-1)/2)
      fractional n = max (checkerboardValue n t) (checkerboardValue n (t+1))) := by
  exact ⟨fun n h1 h2 => even_main n h1 h2, fun n h1 h2 => odd_main n h1 h2 _ rfl⟩
