/- Reading edition
Combines a genus criterion, a growth function, box estimates, and quantitative matrix
descent with a section height bound to derive a height bound for finite solution sets.
-/

import P.Arithmetic.C.CurveDifferentialsAndRegularSections
import P.Arithmetic.Z.ZeroCoordinateReplacement
import P.Arithmetic.G.GlobalHeightTransferFromExceptionalBound

namespace ArithmeticCore.EffectiveSectionBounds

open MvPolynomial NumberField Height Module V.Vojta HeightTransfer2

theorem finiteSetBound_of_sectionBound (two : TwoIndependentDifferentials) {G G₁ G' : ℕ → ℕ} (hG : Good G) (hL : Lift G₁ G') (additionLawsExistIff : Size2.BoxEstimates G)
    (sectionFamily_exists : QuantitativeMatrixDescent G G₁) (periodBounds_simplify : SectionHeightBound G) : FiniteSetHeightBound G' := by
  intro g M E ρ hM hE fin hRho F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := sectionFamily_exists (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.growth_le_step (i := 1) (hL.1.add_two_le_growth _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.le_growth_iterate i s
  have hz : X.x ∈ affineSolutionSet E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := additionLawsExistIff.2.2.2.2.2.2.2.2.1 X.independentParameterField4 s _ X.x X.T P rfl hX
      (bounded_mono141 (by omega) (hE P hP)) h
    exact free ⟨H, H₀, bounded_mono141 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, HasCommonRegularMultiplier X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.eq_top_of_empty_breakpoints n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := exists_regular_transcendental_ratio X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨ZeroCoordinateReplacement.specialises_first_coord_eq_one h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.val_prod_le_add (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        contains_special_linear_of_regular X additionLawsExistIff.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := hRho X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (periodBounds_simplify (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.val_add_le (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, bounded_one⟩, fun i => bounded_mono141 one (bounded_variable2 i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).isSection2) F y sp).resolve_left
    fun h => free (exceptional_mono (hG.up (hG.growth_le_step le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.growth_le_step (hG.val_add_le le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.val_add_le hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (one_le_one_add_log_abs_discr4 F))
  rw [show count2 (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [count2]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end ArithmeticCore.EffectiveSectionBounds
