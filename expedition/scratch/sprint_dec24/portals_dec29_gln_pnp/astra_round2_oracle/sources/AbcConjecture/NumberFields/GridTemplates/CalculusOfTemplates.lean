import AbcConjecture.NumberFields.GridTemplates.GridTerms
import AbcConjecture.NumberFields.GridTemplates.WeightedDegreeProduct
import AbcConjecture.NumberFields.GridTemplates.FittingTemplate
import AbcConjecture.NumberFields.GridTemplates.DimensionRecursion
import AbcConjecture.NumberFields.GridTemplates.LastStageVanishes
import AbcConjecture.NumberFields.GridTemplates.WellFormed
import AbcConjecture.NumberFields.GridTemplates.StageInduction
import AbcConjecture.NumberFields.GridTemplates.AdmissibleValues
import AbcConjecture.NumberFields.GridTemplates.Weights
import AbcConjecture.NumberFields.Calculus.MirrorAnnihilator
import AbcConjecture.NumberFields.Calculus.RelativeDimensionLowerBound
import AbcConjecture.NumberFields.Calculus.IndexLocality
import AbcConjecture.NumberFields.Calculus.ValueAtGridPoint
import AbcConjecture.NumberFields.Calculus.PlaceFormDegrees
import AbcConjecture.NumberFields.Effective.Homogenization.PrimePowerRepresentatives

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations MvPolynomial AbcNumberFields.E AbcNumberFields.E.Homog

theorem calcQ_of_large [Size] (span : C2) {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : Large ι κ φ n s k)
    (hF : ∀ x : Idx ι φ s k, (gridTemplate ι κ φ n s k x).IsWellFormedTemplate → (∀ l, (gridTemplate ι κ φ n s k x).τ l ≤ 1) →
      HoldsQ (gridTemplate ι κ φ n s k x) Q Q) :
    CalcQ ι κ φ n s k ((Q + 1) * Size.sz k) ((Q + 1) * Size.sz k) := by
  intro J pl w g τ γ M hJ hτ hpl hM hMJ
  have hs := hL.le
  have hk1 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := c8a ι κ φ n s k hι hκ hφ hn hnk hL
  have hszk : 1 ≤ Size.sz k := le_trans hk1 hk.le
  have hJpos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hszk) hJ
  obtain ⟨x, hA, hG, -⟩ := c8f ι φ s k hι hφ hk1 hs g τ γ (fun j f => lp (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJpos.le, by
      rw [div_le_iff₀ hJpos]; linarith [((hpl j hj).1 f).2.2.2]⟩, (hpl j hj).2.2.1, (hpl j hj).2.2.2⟩)
  have hM' : lp M ≤ ((gridTemplate ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJpos.le)
  have hJ0 : (Q : ℝ) ≤ J := by
    refine le_trans ?_ hJ
    exact_mod_cast (show Q ≤ (Q + 1) * Size.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hszk))
  obtain ⟨q, hq, hqM, hq2, hall⟩ := hF x (hwf x) (templateWeightLeOne_holds₂ ι κ φ n s k x hk1) J hJ0 M hM hM'
  refine ⟨q, hq, hqM, hq2, ?_⟩
  intro y e ρ hye hρ hplw
  obtain ⟨p, hp, N, hpqM, hkp, hkN, hN3, hRul⟩ := hall _ _
    (fractionValuesAdmissibleOfFit_holds₂ c8s ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x hJ hτ
      (fun j hj => ⟨(hpl j hj).1, (hpl j hj).2.1⟩) hqM hye (fun i => (hρ i).1) hplw hA)
  refine ⟨p, hp, hpqM, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hpqM (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdiv⟩ := reps_of_congr ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hplw hz
  exact gridLastStageVanishes_holds c1 c1e c1f span (gridStageProductMemOfParts_holds c1f c9c c9d c9y uniformizerPowMem_holds₂ taylorExpansionAtCopy_holds₂) c10 ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (yv (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => lp (fractionPointNumerators (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => lp (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdiv c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1) hkp hkN hN3
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hRul _ hrep) hA

end AbcNumberFields.BlockC.Gridded
