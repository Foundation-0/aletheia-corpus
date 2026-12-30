import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement
import AbcConjecture.NumberFields.Effective.Correspondence.ConstantsArithmetic
import AbcConjecture.NumberFields.Effective.Correspondence.NumericalBounds
import AbcConjecture.NumberFields.Effective.Correspondence.Parameters

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree

theorem numericGlue : NumericGlue := by
  intro hcore ι _ _ dep n k hne hdep hι hn
  have hnum : E.EffectiveCorrespondence.DictionaryNatBoundDominates := E.EffectiveCorrespondence.dictionaryNatBoundOfConstant_holds E.EffectiveCorrespondence.dictionaryConstantBound_holds
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hne) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hne
    exact le_trans (hdep l).1 (hdep l).2
  have : Nonempty (WittPolynomials.Var dep) := by
    obtain ⟨l⟩ := hne
    exact ⟨⟨(l, 0), (hdep l).1⟩⟩
  have hb1 : 1 ≤ E.EffectiveCorrespondence.nb dep := Fintype.card_pos
  have hbk : E.EffectiveCorrespondence.nb dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittPolynomials.Var dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hdep β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.EffectiveCorrespondence.nb dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hord : ∀ β : WittPolynomials.Var dep, blockOrder₂ dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hdep β.1.1).2
  obtain ⟨hε0, hε1, hε100, hεC⟩ := E.EffectiveCorrespondence.dictionaryConstantBound_holds.2 (E.EffectiveCorrespondence.nb dep) k hk
  obtain ⟨hA1, hN, hAF, hvF, hσF⟩ := hnum (E.EffectiveCorrespondence.nb dep) n k hb1 hn1 hk
  obtain ⟨hA, hv, par⟩ := E.EffectiveCorrespondence.explicitParameterExistence_holds (WittPolynomials.Var dep) (blockOrder₂ dep) n
    (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) hε0 hε100 hn1 hord
  have core := hcore dep n k hne hdep hk (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) hε0 hε1 hε100 hεC
    (E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    (E.EffectiveCorrespondence.rhoPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    (E.EffectiveCorrespondence.vPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    (E.EffectiveCorrespondence.sigPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k)) hA hv par
  have hmono : (E.EffectiveCorrespondence.dictionaryNatBound (E.EffectiveCorrespondence.nb dep) n k : ℝ) ≤ E.EffectiveCorrespondence.dictionaryUniformBound k := by
    exact_mod_cast E.EffectiveCorrespondence.dictionaryBoundMonotone_holds _ _ _ _ _ _ hbk hn le_rfl
  refine ⟨⟨E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k), E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k, hA, hε0⟩,
    hAF.trans hmono, hε1, ?_, ?_, ?_⟩
  · show E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k / E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.EffectiveCorrespondence.dictionaryUniformBound k : ℝ) *
      (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k / E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hpairs⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hσF.trans hmono).trans hσ) hp
    refine ⟨?_, hpairs⟩
    calc (1 : ℝ) ≤ E.EffectiveCorrespondence.dictionaryNatBound (E.EffectiveCorrespondence.nb dep) n k *
          (E.EffectiveCorrespondence.vPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) / 2) := hvF
      _ ≤ E.EffectiveCorrespondence.dictionaryUniformBound k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
