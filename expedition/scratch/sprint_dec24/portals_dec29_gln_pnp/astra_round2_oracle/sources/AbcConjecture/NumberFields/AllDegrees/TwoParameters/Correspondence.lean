import AbcConjecture.NumberFields.AllDegrees.Words.Main
import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary Words Words.WittPointDictionary

open E.EffectiveCorrespondence in
theorem coreAt : CoreAt :=
  have layer : LayerS := layerE volLipE
  have count : CntLeS := cntLeE layer
  have total : TotalS := totalE (countAllE volLipE)
  have circ : ExplicitCircleLengthBound := circleLengthImplication_holds total (cokerE (countLowE volLipE))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := dictionary_stages_hold
  frameReduce h₃ (unitFrameCoreReduction_holds (situationsExistOf h₁ h₂ h₃ h₄ headOfCharacters moduleOfBlocks movedLength preimageExists)
    zeroAtoms movedValue letterPairs
    (h₆ genE (h₅ circ layer count) (letterTReduction_holds circ layer count) (letterCReduction_holds circ total count) circ total))

theorem dictionary_of_card_le {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hne : Nonempty ι)
    (hdep : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : Scale, s.A ≤ E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (ξ : CombOver W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : G.BlockVariableName dep → A → Witt p) {V : Type}
      (y : V → ι → Witt p), Continued ζ ξ (σ ^ 2) l → Unif (fun ω α => Z α ω) → IsFrame (Matrix.of w) → E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k * baseLength ξ Z w σ s ∧ ∀ x x' : LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) → x'.All (Letter.IsBoundedAdmissibleLetter k) →
        wordSize₂ x + wordSize₂ x' ≤ k →
        |ValLat.rel (wordValue ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (wordValue ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          baseLength ξ Z w σ s * relDim p dep (s.N * σ) y x x'| ≤ 1 / k * baseLength ξ Z w σ s := by
  have hnum : E.EffectiveCorrespondence.DictionaryNatBoundDominates := E.EffectiveCorrespondence.dictionaryNatBoundOfConstant_holds E.EffectiveCorrespondence.dictionaryConstantBound_holds
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hne
    exact le_trans (hdep l).1 (hdep l).2
  have : Nonempty (WittPolynomials.Var dep) := by
    obtain ⟨l⟩ := hne
    exact ⟨⟨(l, 0), (hdep l).1⟩⟩
  have hb1 : 1 ≤ E.EffectiveCorrespondence.nb dep := Fintype.card_pos
  have hbk : E.EffectiveCorrespondence.nb dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittPolynomials.Var dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hdep β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.EffectiveCorrespondence.nb dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hord : ∀ β : WittPolynomials.Var dep, blockOrder₂ dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hdep β.1.1).2
  obtain ⟨hε0, hε1, hε100, hεC⟩ := E.EffectiveCorrespondence.dictionaryConstantBound_holds.2 (E.EffectiveCorrespondence.nb dep) k hk
  obtain ⟨hA1, hN, hAF, hvF, hσF⟩ := hnum (E.EffectiveCorrespondence.nb dep) n k hb1 hn1 hk
  obtain ⟨hA, hv, par⟩ := E.EffectiveCorrespondence.explicitParameterExistence_holds (WittPolynomials.Var dep) (blockOrder₂ dep) n
    (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) hε0 hε100 hn1 hord
  have core := coreAt dep n k hne hdep hk (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) hε0 hε1 hε100 hεC
    (E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    (E.EffectiveCorrespondence.rhoPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    (E.EffectiveCorrespondence.vPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    (E.EffectiveCorrespondence.sigPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k)) hA hv par
  have hmono : (E.EffectiveCorrespondence.dictionaryNatBound (E.EffectiveCorrespondence.nb dep) n k : ℝ) ≤ E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k := by
    exact_mod_cast E.EffectiveCorrespondence.dictionaryBoundMonotone_holds _ _ _ _ _ _ hbk hn le_rfl
  refine ⟨⟨E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k), E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k, hA, hε0⟩,
    hAF.trans hmono, hε1, ?_, ?_, ?_⟩
  · show E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k / E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k : ℝ) *
      (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k / E.EffectiveCorrespondence.aPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hpairs⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hσF.trans hmono).trans hσ) hp
    refine ⟨?_, hpairs⟩
    calc (1 : ℝ) ≤ E.EffectiveCorrespondence.dictionaryNatBound (E.EffectiveCorrespondence.nb dep) n k *
          (E.EffectiveCorrespondence.vPar (E.EffectiveCorrespondence.nb dep) n (E.EffectiveCorrespondence.epsOf (E.EffectiveCorrespondence.nb dep) k) / 2) := hvF
      _ ≤ E.EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end AbcNumberFields.DegreeFree.Two
