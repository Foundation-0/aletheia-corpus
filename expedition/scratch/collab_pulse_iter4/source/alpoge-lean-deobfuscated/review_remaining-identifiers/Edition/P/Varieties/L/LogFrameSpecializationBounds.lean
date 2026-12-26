/- Reading edition
Uses valuation frame existence to derive logarithmic frame bounds and specialized ratio
height bounds, bounding logarithmic heights of specialized ratios linearly in 1 + log M +
log of the discriminant.
-/

import P.Varieties.D.DerivationFrameProgramStatements
import P.Varieties.V.ValuationCriterionCoefficientControl

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.D

namespace ProjectiveVarieties2.K

theorem FrameExistence2.frames (frameIntegrality : RationalFrameIntegrality) : ForAllFramedSpecializations fun K _ _ _ _ _ _ _ x ψ τ _ => ∃ (M : ℕ) (f : K), f ≠ 0 ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ ρ, Frame ℚ O {z | Good ψ O x → O.valuation z = 1} τ ρ ∧
      ∀ i, f * one2 τ i * ρ ^ M ∈ O := by
  intro K ι _ _ _ s p m x ψ τ π top hAlgIndep20 hPiNe11 fr
  have hT : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) ''
      {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔ Good ψ O x) := by
    refine fun O hOValid => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩
    · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
      have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
        induction P using MvPolynomial.induction_on with
        | C c => rw [aeval_C]; exact hOValid c
        | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
        | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
      have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
      rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
      exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
    · rw [z, map_zero] at e
      exact zero_ne_one e
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  obtain ⟨M, f, hfNeZero, h⟩ := frameIntegrality K p m _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range x, top⟩)
    ((Set.toFinite {l | aeval x (ψ l) ≠ 0}).image fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) (by
      rintro _ ⟨l, -, rfl⟩
      exact ⟨(Set.finite_range x).insert _, top_unique (top.ge.trans
        (IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)))⟩) hAlgIndep20 hPiNe11 fun O hOValid => by
      simpa only [hT O hOValid, Good] using fr O hOValid
  exact ⟨M, f, hfNeZero, fun O hOValid => by simpa only [hT O hOValid] using h O hOValid⟩

theorem log_frame_bound_of_frames (frameIntegrality : RationalFrameIntegrality) (genericBound : GenericHeightBoundHolds) : FramedHeightBoundHolds := by
  intro K ι _ _ _ s p m x ψ τ π top hAlgIndep20 hPiNe11 fr
  obtain ⟨M, f, hFrame30, h⟩ := FrameExistence2.frames frameIntegrality K ι s p m x ψ τ π top hAlgIndep20 hPiNe11 fr
  exact genericBound K ι s p M x ψ τ f top hAlgIndep20 hFrame30 h

theorem specialized_ratio_height_bound (frameIntegrality : RationalFrameIntegrality) (logFrameBound : LogFrameSpecializationHeightBound) : B.SpecializedRatioHeightBound := by
  intro K ι _ _ _ s p m x ψ τ π top hAlgIndep20 hPiNe11 fr u₀ w r hw
  by_cases c : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, 0, by simp, fun F _ _ y M _ M0 on _ good => ?_⟩
    obtain ⟨-, l, e⟩ := good ⊤ (le_antisymm ((ValuationSubring.valuation_le_one_iff ⊤ (M : F)).2 trivial) (by
      have := (ValuationSubring.valuation_le_one_iff ⊤ (M : F)⁻¹).2 trivial
      rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 M0.ne'))] at this))
    rw [on _ (not_not.1 fun n => c ⟨l, n⟩), map_zero] at e
    exact absurd e zero_ne_one
  obtain ⟨M, f, hFrame30, h⟩ := FrameExistence2.frames frameIntegrality K ι s p m x ψ τ π top hAlgIndep20 hPiNe11 fr
  obtain ⟨u, w', u0, hw', hb⟩ := logFrameBound K ι s p M x ψ τ f top c hAlgIndep20 hFrame30 h
  obtain ⟨c, hb⟩ := hb r
  refine ⟨u, c, u0, fun F _ _ y N hr hYMem on ne good a => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ne
  have e := on (w a * u - w' a * u₀) (by rw [map_sub, map_mul, map_mul, hw, hw']; ring)
  rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff ne.2 ne.1] at e
  exact e ▸ hb F y N hr hYMem on ne.1 good a

theorem height_bound_of_specialized_ratio (h : B.SpecializedRatioHeightBound) : SpecializationRatioHeightBound := by
  intro K ι _ _ _ s p m x ψ τ π top hAlgIndep20 hPiNe11 fr u₀ w r j hw
  obtain ⟨u, c, u0, hb⟩ := h K ι s p m x ψ τ π top hAlgIndep20 hPiNe11 fr u₀ w r hw
  exact ⟨u, c, u0, fun F _ _ y M a b d e g i => (hb F y M a b d e g i).trans (le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (by positivity)))⟩

end ProjectiveVarieties2.K
