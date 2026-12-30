import AbcConjecture.NumberFields.Effective.LinearLifts.Main
import AbcConjecture.NumberFields.OneSidedEstimates.LinearLevel
import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.Level.ContinuedExactSystems
import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.Level.Assembly
import AbcConjecture.NumberFields.Effective.NumericalConstants

namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcNumberFields.E

theorem existsContinuedLevel_of_existsContinued (hEC : ExistsContinued) :
    ExistsContinuedLevel := by
  intro A d n J t 𝔖 hn hT hK hlog h𝔖 h𝔖card
  have hc := AbcNumberFields.E.Numerals.heightLaws_2000 d
  have hB := OneSided.big_of_linear hT hK (OneSided.log_le_of_depth hn hT hK hlog)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.t_ge.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hpow : ∀ k ≤ LiftsS.linearOrder n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := LiftsS.liftsAt_of_jets @LiftsS.allSizes d hc n J t (Q := fun p _ _ _ 𝒥 => HasContinued (p := p) 𝒥)
    (fun p η Λ => hEC p (A.res p) n η Λ hn) hn hT hK hlog
  have hη : 3 * FreeScale.eta t < 1 - 1 / 2 := by
    have : FreeScale.eta t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, tiled, hζ⟩ := exists_tiled_continued (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.b_ge; omega) (by linarith) hη (hpow _ (by unfold LiftsS.linearOrder; omega))
    (by linarith [hB.J_ge]) hlifts
  let W : FreeScale.FreeScaleData d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', tiled, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, hsizes, hc₀, -, hζ', -, hκ', hlam⟩ :=
    exists_lev_window (AbcNumberFields.E.ScaleData.IntervalPrimes.levWinOf AbcNumberFields.E.ScaleData.IntervalPrimes.winCard)
      (FreeScale.FreeScaleData.levLiftsOf FreeScale.FreeScaleData.scaleSumLifts_holds)
      (FreeScale.FreeScaleData.levCbOf AbcNumberFields.E.ScaleData.curveTile)
      FreeScale.FreeScaleData.levZeta FreeScale.FreeScaleData.KappaBounds.kapNum W 𝔖 h𝔖 h𝔖card
  refine ⟨S, hnum, by rw [hc₀]; exact hB, hsizes, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.win P hP
  rw [hζ', hκ', hlam]
  exact (hζ P hlo hhi).2

theorem continuedLevelOf : ContinuedLevelOf := existsContinuedLevel_of_existsContinued

end AbcNumberFields.DegreeFree
