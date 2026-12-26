-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeParasharRigidity.Proof_triangular.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeParasharRigidity

open scoped Classical
open Filter Topology

open Prove2MeParasharRigidity

namespace Prove2MeParasharRigidity.Proof_triangular

theorem upper_of_lower_eq {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (x m : Mat n R) (hm : upper m) (hc : ∀ i, m i i = c i)
    (h : ∀ i j, j ≤ i → (bidiag c * x) i j = (x * m) i j) : upper x := by
  have key : ∀ j : ℕ, ∀ i : ℕ, ∀ (hi : i < n) (hj : j < n), j < i →
      x ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ihj =>
      intro i
      induction i with
      | zero => intro hi hj hlt; omega
      | succ i ihi =>
        intro hi hj hlt
        have hi' : i < n := by omega
        have e := h ⟨i, hi'⟩ ⟨j, hj⟩ (by simp only [Fin.mk_le_mk]; omega)
        rw [Matrix.mul_apply, Matrix.mul_apply] at e
        rw [Fintype.sum_eq_add (⟨i, hi'⟩ : Fin n) ⟨i + 1, hi⟩ (by simp)
          (by
            rintro ⟨k, hk⟩ ⟨h1, h2⟩
            have h1' : ¬ i = k := fun h => h1 (by simp [h])
            have h2' : ¬ i + 1 = k := fun h => h2 (by simp [h])
            simp [bidiag, h1', h2'])] at e
        rw [Fintype.sum_eq_single (⟨j, hj⟩ : Fin n)
          (by
            rintro ⟨k, hk⟩ h1
            have h1' : k ≠ j := fun h => h1 (by simp [h])
            rcases Nat.lt_or_gt_of_ne h1' with h2 | h2
            · rw [ihj k h2 i hi' hk (by omega), zero_mul]
            · rw [hm ⟨k, hk⟩ ⟨j, hj⟩ (by simpa using h2), mul_zero])] at e
        have b1 : bidiag c ⟨i, hi'⟩ ⟨i, hi'⟩ = c ⟨i, hi'⟩ := by simp [bidiag]
        have b2 : bidiag c ⟨i, hi'⟩ ⟨i + 1, hi⟩ = 1 := by simp [bidiag]
        rw [b1, b2, hc, one_mul] at e
        rcases Nat.lt_or_ge j i with h3 | h3
        · rw [ihi hi' hj h3] at e
          simpa using e
        · have h4 : i = j := by omega
          subst h4
          linear_combination e
  intro i j hij
  exact key j.val i.val i.isLt j.isLt hij

end Prove2MeParasharRigidity.Proof_triangular

open Prove2MeParasharRigidity.Proof_triangular

theorem Prove2MeParasharRigidity.triangular {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (x : Mat n R) :
    (∀ m : Mat n R, upper m → (∀ i, m i i = c i) → bidiag c * x = x * m → upper x) ∧
    ((∀ i j, j ≤ i → (x * bidiag c - bidiag c * x) i j = 0) → upper x) := by
  constructor
  · intro m hm hc h
    exact upper_of_lower_eq c x m hm hc (fun i j _ => by rw [h])
  · intro h
    refine upper_of_lower_eq c x (bidiag c) ?_ ?_ ?_
    · intro i j hij
      have h1 : ¬ i = j := by rintro rfl; exact lt_irrefl _ hij
      have h2 : ¬ i.val + 1 = j.val := by
        have : j.val < i.val := hij
        omega
      simp [bidiag, h1, h2]
    · intro i
      simp [bidiag]
    · intro i j hij
      have := h i j hij
      rw [Matrix.sub_apply] at this
      exact (sub_eq_zero.mp this).symm
