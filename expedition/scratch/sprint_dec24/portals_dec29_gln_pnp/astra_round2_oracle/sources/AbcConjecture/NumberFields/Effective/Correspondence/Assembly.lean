import AbcConjecture.NumberFields.Effective.Correspondence.MainStatement

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord Scale)

theorem situationDictionaryExplicit_of (h1 : VolLipE) (h2 : GenE) (h3 : CountAllE) (h4 : CountLowE) (h5 : LayerE) (h6 : CntLeE)
    (h7 : TotalE) (h8 : CokerE) (h9 : CircleLengthImplication) (h10 : LetterTReduction) (h11 : LetterCReduction) (h12 : SituationReduction) : SituationDictionaryExplicit := by
  have vl : VolLipS := h1
  have ca : CountAllS := h3 vl
  have cl : CountLowS := h4 vl
  have la : LayerS := h5 vl
  have cn : CntLeS := h6 la
  have tot : TotalS := h7 ca
  have cok : CokerS := h8 cl
  have circ : ExplicitCircleLengthBound := h9 tot cok
  have lt : LetterTExplicit := h10 circ la cn
  have lc : LetterCExplicit := h11 circ tot cn
  have gen : GenS := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @circ @tot dep

theorem effective_dictionary_of_stages (h0 : G.BridgeG) (h1 : VolLipE) (h2 : GenE) (h3 : CountAllE) (h4 : CountLowE) (h5 : LayerE) (h6 : CntLeE)
    (h7 : TotalE) (h8 : CokerE) (h9 : CircleLengthImplication) (h10 : LetterTReduction) (h11 : LetterCReduction) (h12 : SituationReduction) (h13 : ExplicitParameterExistence)
    (h14 : DictionaryCoreReduction) (h15 : DictionaryConstantBound) (h16 : DictionaryNatBoundOfConstant) (h17 : DictionaryBoundMonotone) (h18 : DictionaryBoundComputable) : AbcNumberFields.E.DicEff := by
  have hsit : SituationDictionaryExplicit := situationDictionaryExplicit_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hnum : DictionaryNatBoundDominates := h16 h15
  refine ⟨dictionaryUniformBound, h18, fun a c hac => h17 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k hne hdep hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hne) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hne
    exact le_trans (hdep l).1 (hdep l).2
  haveI : Nonempty (WittJets.WittPolynomials.Var dep) := by
    obtain ⟨l⟩ := hne
    exact ⟨⟨(l, 0), (hdep l).1⟩⟩
  have hb1 : 1 ≤ nb dep := Fintype.card_pos
  have hbk : nb dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittJets.WittPolynomials.Var dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hdep β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc nb dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hord : ∀ β : WittJets.WittPolynomials.Var dep, WittJets.AutomorphicFormDictionary.blockOrder₂ dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hdep β.1.1).2
  obtain ⟨hε0, hε1, hε100, hεC⟩ := h15.2 (nb dep) k hk
  obtain ⟨hC0, -⟩ := h15.1 (nb dep) hb1
  obtain ⟨-, hN, hAF, hvF, hσF⟩ := hnum (nb dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ aPar (nb dep) n (epsOf (nb dep) k) := (hnum (nb dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hv, par⟩ := h13 (WittJets.WittPolynomials.Var dep) (WittJets.AutomorphicFormDictionary.blockOrder₂ dep) n
    (epsOf (nb dep) k) hε0 hε100 hn1 hord
  have core := h14 h0 dep n k hne hdep hk (dictionaryConst (nb dep)) (epsOf (nb dep) k) hε0 hC0 (hsit dep) hε1 hε100 hεC
    (aPar (nb dep) n (epsOf (nb dep) k)) (rhoPar (nb dep) n (epsOf (nb dep) k))
    (vPar (nb dep) n (epsOf (nb dep) k)) (sigPar (nb dep) n (epsOf (nb dep) k)) hA hv par
  have hmono : (dictionaryNatBound (nb dep) n k : ℝ) ≤ dictionaryUniformBound k := by
    exact_mod_cast h17 _ _ _ _ _ _ hbk hn le_rfl
  refine ⟨⟨aPar (nb dep) n (epsOf (nb dep) k), epsOf (nb dep) k, hA, hε0⟩, hAF.trans hmono, hε1, ?_, ?_, ?_⟩
  · show epsOf (nb dep) k / aPar (nb dep) n (epsOf (nb dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (dictionaryUniformBound k : ℝ) * (epsOf (nb dep) k / aPar (nb dep) n (epsOf (nb dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hσF.trans hmono).trans hσ
    obtain ⟨hl, hpairs⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hpairs⟩
    calc (1 : ℝ) ≤ dictionaryNatBound (nb dep) n k * (vPar (nb dep) n (epsOf (nb dep) k) / 2) := hvF
      _ ≤ dictionaryUniformBound k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end AbcNumberFields.E.EffectiveCorrespondence
