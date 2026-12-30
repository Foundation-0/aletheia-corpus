import AbcConjecture.NumberFields.AllDegrees.WittCalculus.RecursionStatements
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.AdicPoints
import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
open UniformInequality

private theorem logNorm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem totalDegree_map_le' {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem calcAdicOf_of (hT : ThresholdLaws) (h1 : MirrorRules) (h1e : MirrorEnd) (h1f : IndexLocal) (h2 : GridSpan)
    (h8a : TemplatesWellFormed) (h8f : C8f) (h9 : AlgStage) (h10 : RecStage) (h10e : EndStage) (h11 : CountExceedsError)
    (hτ1 : E.Homog.TemplateWeightLeOne) (hop : TemplateOnePlace) (hsl : SlowAtGrid) (hV : AdicValuesAdmissibleOfFit) (hR : RepsOfPoint) :
    CalcAdicOf := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJ pl w g τ γ M hτ hpl hM0 hMJ
  have hk1 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1
  obtain ⟨hk, hwf⟩ := h8a ι κ Unit n s k hι hκ hU hn hnk hs
  have hszk : 1 ≤ szC k := le_trans hk1 hk.le
  have hcq : ((E.cqF B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) hJ
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.cqF B k from Nat.mul_pos (Nat.succ_pos _) hszk)) hcq
  obtain ⟨x, hA, hG, -⟩ := h8f ι Unit s k hι hU hk1 hs (fun j _ => g j) τ γ (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hpl j hj).1, div_nonneg (logNorm_nonneg _) hJpos.le, by rw [div_le_iff₀ hJpos]; linarith [(hpl j hj).2.2.1]⟩,
      (hpl j hj).2.2.2.1, by simpa using (hpl j hj).2.2.2.2⟩)
  have hBle : B (szC k) ≤ E.cqF B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hszk)
  have hJ0 : threshold (B (indexedTemplate ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ hBle) hJ
  have hM' : logNorm M ≤ ((indexedTemplate ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJpos.le)
  obtain ⟨q, hq, hqJ, hall⟩ := hM F _ J (hwf x) (hop ι κ n s k x) (hτ1 ι κ Unit n s k x hk1) hJ0 M hM0 hM'
  refine ⟨q, hq, hqJ, ?_⟩
  intro y e ρ hye hρ hplw
  obtain ⟨p, hp, σ, N, hpq, hσM, hkp, hkN, hN3, hRul⟩ := hall _ _
    (hV hsl h11 F ι κ n s k hι hκ hn hnk hs (B (szC k)) J pl w g τ γ M q y e ρ x hcq hτ
      (fun j hj => ⟨(hpl j hj).1, (hpl j hj).2.1, (hpl j hj).2.2.1⟩) hye (fun i => (hρ i).1) hplw hA)
  refine ⟨p, hp, σ, hpq, hσM, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, hroot⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact h10e h1 h1e h1f h2 h9 h10 h11 ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (templateNumerator (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(totalDegree_map_le' σ (ρ c)).trans (hρ c).1.1, hroot c⟩) hkp hkN hN3
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [hplw i i.2]) hG (hRul _ hrep) hA

end AbcNumberFields.DegreeFree.Calc
