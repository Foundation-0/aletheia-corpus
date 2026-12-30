import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Defs
import AbcConjecture.NumberFields.GridTemplates.CalculusOfTemplates
import AbcConjecture.NumberFields.SharpBound.LocalizedCalculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc AbcNumberFields.DegreeFree.Two UniformInequality

private theorem logNorm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem totalDegree_map_le' {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem calcAdicBelow {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a) (hM : MachineBelow e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    HoldsBelow (fun F _ _ ι κ _ _ => CalcAdic F ι κ) e₀ n a (localFactor n B a) := by
  intro F _ _ ι κ _ _ s k J hιa hκa hsa hak hJ pl w g τ γ M hτ hpl hM0 hMJ
  letI := Sharp.sharpSize a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : Large ι κ Unit n s k := Sharp.large_of_eq_pow hιa hκa (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (Elimination.gridBound (Fintype.card ι) n (gM k s)) (gridSizeBound (Fintype.card ι) n (gM k s)))
  have card : Fintype.card (TemplateTower ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hιa]
  have hι := hιa.trans hak
  have hκ := hκa.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hk1 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1
  obtain ⟨hk, hwf⟩ := c8a ι κ Unit n s k hι hκ hU hn hnk hL
  have hszk : 1 ≤ Size.sz k := le_trans hk1 hk.le
  have hcq : ((localFactor n B a k : ℕ) : ℝ) ≤ J := le_trans ((levelLaws e₀ F).2.2.1 _) hJ
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < localFactor n B a k from Nat.mul_pos (Nat.succ_pos _) hszk)) hcq
  obtain ⟨x, hA, hG, -⟩ := c8f ι Unit s k hι hU hk1 hs (fun j _ => g j) τ γ (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hpl j hj).1, div_nonneg (logNorm_nonneg _) hJpos.le, by rw [div_le_iff₀ hJpos]; linarith [(hpl j hj).2.2.1]⟩,
      (hpl j hj).2.2.2.1, by simpa using (hpl j hj).2.2.2.2⟩)
  have hBle : B (5 * a ^ 2) (Size.sz k) ≤ localFactor n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hszk)
  have hJ0 : level e₀ (B (5 * a ^ 2) (gridTemplate ι κ Unit n s k x).k) F ≤ J := le_trans ((levelLaws e₀ F).2.1 _ _ hBle) hJ
  have hM' : logNorm M ≤ ((gridTemplate ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJpos.le)
  obtain ⟨q, hq, hqJ, hall⟩ := hM F _ J (hwf x) (tplOnePlace ι κ n s k x) (templateWeightLeOne_holds₂ ι κ Unit n s k x hk1) rfl card hJ0 M hM0 hM'
  refine ⟨q, hq, hqJ, ?_⟩
  intro y e ρ hye hρ hplw
  obtain ⟨p, hp, σ, N, hpq, hσM, hkp, hkN, hN3, hRul⟩ := hall _ _
    (valuesOfFit slowAtGrid F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (Size.sz k)) J pl w g τ γ M q y e ρ x hcq hτ
      (fun j hj => ⟨(hpl j hj).1, (hpl j hj).2.1, (hpl j hj).2.2.1⟩) hye (fun i => (hρ i).1) hplw hA)
  refine ⟨p, hp, σ, hpq, hσM, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, hroot⟩ := repsOfPoint F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact endStage mirrorRules mirrorEnd indexLocal gridSpanWith_min
    (algOfLeaves indexLocal c9c degStage relStage placeStage copyStage) recStage ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (templateNumerator (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(totalDegree_map_le' σ (ρ c)).trans (hρ c).1.1, hroot c⟩) hkp hkN hN3
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [hplw i i.2]) hG (hRul _ hrep) hA

end AbcNumberFields.BlockC.Gridded.Over
