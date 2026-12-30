import Mathlib
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P

open Filter Topology UpperHalfPlane Metric LocalBranches
open scoped MatrixGroups Modular

theorem P5_of_P4 (hJ1 : J1) (hJ2 : J2) (hP4 : P4) : P5 := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, Bb, hBbfin, hBbover, hBbcov, -⟩ := hP4.2 n V i hi
  choose ρf hρf Bf hBffin hBfover hBfcov _hBfball using hP4.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ UpperHalfPlaneSet₅ then ball z0 (ρf z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have hKH : K ⊆ UpperHalfPlaneSet₅ := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U (fun z0 hz0 => by
    have h := hKH hz0
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (hρf z0 h))
  let Bg : ℂ → Set (Piece n) := fun z0 => if h : z0 ∈ UpperHalfPlaneSet₅ then Bf z0 h else ∅
  refine ⟨Bb ∪ ⋃ z0 ∈ t, Bg z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = modularJComplex₂ z0}, ?_, ?_⟩
  · refine hBbfin.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [Bg]
    split_ifs with h
    exacts [hBffin z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (hBbover β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [Bg] at hβ
      split_ifs at hβ with h
      · exact hBfover z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (modularJComplex₂ z0)
  · intro x hx
    obtain ⟨τ0, hτ0⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ0
    have hτ : modularJ (g • τ0) = x i := by rw [(hJ1.2.1 g τ0).1, hτ0]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • τ0 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have hzH : ∀ k, z k ∈ UpperHalfPlaneSet₅ := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • τ0).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have hjz : modularJTuple₂ z = x := by
      funext k
      simp only [modularJTuple₂, z]
      split_ifs with hk
      · subst hk
        rw [jC_coe_eq_jF, hτ]
      · rw [jC_coe_eq_jF, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • τ0 : ℍ) : ℂ) := by simp [z]
    have hxV : modularJTuple₂ z ∈ V.V := hjz ▸ hx
    have key : ∀ β : Piece n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = act γ (β.β u) →
        x ∈ modularJTuple₂ '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← hjz, h, jInvariantTuple_act hJ1 γ (fun k => beta_mem_Hc β (R_subset_Hc hu) k)]
    by_cases hY : Y < (g • τ0).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := hBbcov z hzH hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have hτK : ((g • τ0 : ℍ) : ℂ) ∈ K := ⟨g • τ0, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov hτK
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, hz0t, hz0⟩ := h0
      have hz0H := hKH (htK z0 hz0t)
      simp only [U, dif_pos hz0H] at hz0
      by_cases heq : ((g • τ0 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion hz0t ⟨hx, by rw [← heq, jC_coe_eq_jF, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < ρf z0 hz0H := by
          rw [hzi, ← dist_eq_norm]
          exact hz0
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := hBfcov z0 hz0H z hzH hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion hz0t (by simp only [Bg, dif_pos hz0H]; exact hβ)

end ZilberPinkModularCurves.P
