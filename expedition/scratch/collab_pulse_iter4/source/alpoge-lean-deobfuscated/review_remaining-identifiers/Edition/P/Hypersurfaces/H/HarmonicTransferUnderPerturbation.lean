/- Reading edition
Uses perturbation series estimates to construct a linear transfer to perturbed harmonic
representatives and prove injectivity of the original projection on the perturbed harmonic
space.
-/

import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces2.OperatorModel
namespace harmonicTransfer
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : HodgeData S)

theorem harmonic_projection_idempotent2 (u : S) : h.H (h.H u) = h.H u := by
  have e : h.H * (h.H + (h.D * h.D' + h.D' * h.D) * h.G) = h.H * 1 := by rw [h.split]
  rw [mul_add, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, h.HD, h.hHD, zero_mul, zero_mul, add_zero, zero_mul, add_zero, mul_one] at e
  exact LinearMap.congr_fun e u

theorem le (u : S) : ‖h.H u‖ ≤ ‖u‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) u (h.H (h.H u))
  rw [← h.eigen, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, harmonic_projection_idempotent2] at a
  rcases (norm_nonneg (h.H u)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right a z
end harmonicTransfer

theorem harmonic_transfer_of_series_bounds : HarmonicTermRecurrenceAndBounds → HarmonicTransportExists := by
  intro hSetup S _ _ h h₁ P P' x x' A A' δ N
  have := h₁.fin
  refine ⟨?_, fun u u1 u0 => ?_⟩
  · have ex : ∀ β, ∃ w ∈ (LinearMap.range h₁.H : Set S), HasProjectedSeriesLimit h h₁ A (h.H β) w := fun β =>
      cauchySeq_tendsto_of_isComplete (LinearMap.range h₁.H).complete_of_finiteDimensional (fun n => ⟨_, rfl⟩)
        (cauchySeq_of_le_geometric δ ‖h.H β‖ (by linarith [N.small]) fun n => by
          have b := ((hSetup S h h₁ P P' x x' A A' δ N _ (harmonicTransfer.harmonic_projection_idempotent2 h β)).1 n).2.2.2
          rw [dist_comm, dist_eq_norm, ← map_sub, Finset.sum_range_succ, add_sub_cancel_left, mul_comm]
          refine (harmonicTransfer.le h₁ _).trans (le_trans ?_ b)
          rw [graphNorm, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
    choose w hWMem22 hWSpec18 using ex
    refine ⟨linearMapOfTendsto (l := atTop) w (fun n => h₁.H ∘ₗ (∑ k ∈ Finset.range n, h.term A k) ∘ₗ h.H) (tendsto_pi_nhds.2 fun β => ?_), fun β hβ => ⟨?_, ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      exact hWSpec18 β
    · have := hWSpec18 β
      rwa [hβ] at this
    · obtain ⟨v, hv⟩ := hWMem22 β
      show h₁.H (w β) = w β
      rw [← hv, harmonicTransfer.harmonic_projection_idempotent2]
  have d : h.D u + A u = 0 := by
    have := LinearMap.congr_fun h₁.pairMap3 u
    rwa [Module.End.mul_apply, u1, N.decompLeft] at this
  have d' : h.D' u + A' u = 0 := by
    have := LinearMap.congr_fun h₁.pairEq u
    rwa [Module.End.mul_apply, u1, N.decomp] at this
  have g := h.remainderBound u
  have b := N.bound u
  have b' := N.bound' u
  rw [u0, sub_zero] at g
  rw [eq_neg_of_add_eq_zero_right d, norm_neg] at b
  rw [eq_neg_of_add_eq_zero_right d', norm_neg] at b'
  have p : 0 ≤ graphNorm h.D h.D' u := by rw [graphNorm]; positivity
  have q := mul_le_mul_of_nonneg_right N.small p
  rw [graphNorm] at *
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (h.D u), norm_nonneg (h.D' u)])
end SmoothHypersurfaces2.OperatorModel
