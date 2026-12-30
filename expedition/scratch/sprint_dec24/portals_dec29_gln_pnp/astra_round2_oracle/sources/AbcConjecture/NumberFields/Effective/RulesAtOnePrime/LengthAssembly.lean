import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem preQOf_of_stmts (hR : LatticeRuleInequality) (hRR : ReadRel) (hZ : ZeroRep) (hW1 : RuleWordBounds) (hD : PlaceDepthBound)
    (hJp : ScaleParameterPos) (h5 : PlaceSumBound) (hTA : TransferAdd) (hE : LengthTransferErrorBound) : PreQOf := by
  intro F hF T s m hT hτ hkm hA hε hN hmN J hJ M hM hMJ
  have hH : Hyp T s m := ⟨hT, hτ, hkm, hA, hε, hN, hmN⟩
  have hJ0 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ
  obtain ⟨q, hq, hqM, hq2, hqy⟩ := hF T s m hT hτ hkm hA hε hN hmN J hJ M hM hMJ
  have hJpos : 0 < J := hJp q J hq hJ0 hq2
  refine ⟨q, hq, hqM, hq2, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqy y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hpqM, hEx, hU, hmσ, hσp, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hpqM, hEx, hU, hmσ, hσp, fun y' hy' => ?_⟩
  have h0 := hZ T _ J q y e p y' hT hV hy'
  have hrd := hRR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdp := hD T _ J q y e hT hJpos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hγ0, hγk, hlen, hpl⟩ := hW1 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ∧ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1' := hdp r hr f hf
    have h2' := hpl f hf
    refine ⟨mul_nonneg h1'.1 h2'.1, ?_⟩
    have := mul_le_mul h1'.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0, hC⟩ := h5 r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2⟩ := hrd r hr
  have ht := hTA r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g)
    (fun f => ValLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' f.P))
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2 hrule
  have he := hE T.k m _ r.γ s.N hk hkm hmN hC0 hC hγ0 hγk
  exact ht.trans (add_le_add le_rfl he)

theorem preQOf_of (h1a : WordSizeUpBound) (h1b : RuleSize) (h2a : ScaleWordsAdmissible) (h2b : SmallWordsAdmissible) (h2c : MovingWordsAdmissible) (h2d : LiftedWordsLeM)
    (h2e : LeZetaNonnegPart) (h2f : KGe) (h3a : TightWord) (h3b : IotaWordBoundReduction) (h4a : ConTOf) (h4b : PlaceLOf) (h4c : RuleLOf) (h5a : EvP)
    (h5b : ZeroRep) (h5c : WordsAdmissibleReduction) (h6a : RelClose) (h6b : ReadRelOf) (h6c : TransferAdd) (h6d : LengthTransferErrorBound)
    (hW1 : RuleWordBounds) (hD : PlaceDepthBound) (hJp : ScaleParameterPos) (h5 : PlaceSumBound) : PreQOf :=
  have hIo := h3b h3a
  have hCon := h4a hIo h2a h2c h2b h1a h1b hW1
  have hPl := h4b hIo hCon h2b h2c h1a h1b hW1 h2f
  have hWo := h5c h1a h2b h2c h1b hW1
  preQOf_of_stmts (h4c hPl h3a h2b h2c h1a h2d h2e h1b hW1 h2f) (h6b h5a hWo h6a) h5b hW1 hD hJp h5 h6c h6d

end AbcNumberFields.E.MachineQ
