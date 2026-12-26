-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeTwoGapVariance

open scoped Classical
open Filter Topology

open Prove2MeTwoGapVariance

theorem Prove2MeTwoGapVariance.rayleigh (ρ b t : ℝ) (hl : -1 < ρ) (hr : ρ < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∃ x : Coords, normSq x = 1 ∧
      ((1+ρ) + t + ρ/(1+ρ)*t^2) / (1 + t/(2*(1+ρ))) ≤ 2 * form ρ b t x := by
  have h1 : 0 < 1 + ρ := by linarith
  have h2 : 0 < 1 - ρ := by linarith
  obtain ⟨p, hp, hp2⟩ : ∃ p : ℝ, 0 < p ∧ p^2 = (1+ρ)/2 :=
    ⟨Real.sqrt ((1+ρ)/2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨q, hq, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q^2 = (1-ρ)/2 :=
    ⟨Real.sqrt ((1-ρ)/2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨g, hg, hg2⟩ : ∃ g : ℝ, 0 < g ∧ g^2 = t/(2*(1+ρ)) :=
    ⟨Real.sqrt (t/(2*(1+ρ))), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨N, hN, hN2⟩ : ∃ N : ℝ, 0 < N ∧ N^2 = 1 + g^2 :=
    ⟨Real.sqrt (1+g^2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hρ : ρ = 2*p^2 - 1 := by linarith
  have hq' : q^2 = 1 - p^2 := by linarith
  have ht' : t = (2*p*g)^2 := by
    have : (2*p*g)^2 = 4 * p^2 * g^2 := by ring
    rw [this, hp2, hg2]
    field_simp
    try ring
  have hst : Real.sqrt t = 2*p*g := by
    rw [ht']; exact Real.sqrt_sq (by positivity)
  have hsr : Real.sqrt (1-ρ^2) = 2*p*q := by
    have : 1 - ρ^2 = (2*p*q)^2 := by
      have : (2*p*q)^2 = 4 * p^2 * q^2 := by ring
      rw [this, hp2, hq2]; ring
    rw [this]; exact Real.sqrt_sq (by positivity)
  refine ⟨![(p/N, q/N), (0, 0), (g*ρ/N, g*(2*p*q)/N)], ?_, ?_⟩
  · have e : normSq ![(p/N, q/N), (0, 0), (g*ρ/N, g*(2*p*q)/N)]
        = (p^2 + q^2 + g^2*(ρ^2 + 4*p^2*q^2)) / N^2 := by
      simp [normSq, Fin.sum_univ_three]
      field_simp
      try ring
    rw [e, hN2, div_eq_one_iff_eq (by positivity), hq', hρ]
    ring
  · have e : form ρ b t ![(p/N, q/N), (0, 0), (g*ρ/N, g*(2*p*q)/N)]
        = (p * ((ρ*p + 2*p*q^2) + 2*p*g*(g*(ρ^2 + 4*p^2*q^2)))
            + 2*p*g*(g*ρ)*(2*p*g*(g*(ρ^2 + 4*p^2*q^2)))) / N^2 := by
      simp [form, hst, hsr]
      field_simp
      try ring
    have hd : 1 + t/(2*(1+ρ)) = N^2 := by rw [hN2, hg2]
    have hn : ρ/(1+ρ)*t^2 = 2*ρ*t*g^2 := by
      rw [hg2]; field_simp
    have hs : ρ^2 + 4*p^2*q^2 = 1 := by rw [hq', hρ]; ring
    have hv : ρ*p + 2*p*q^2 = p := by rw [hq', hρ]; ring
    rw [e, hd, hn, hs, hv, ← mul_div_assoc]
    apply le_of_eq
    congr 1
    rw [ht', hρ]
    ring
