import AbcConjecture.NumberFields.Main
import AbcConjecture.NumberFields.Effective.Correspondence.ExplicitBound
import AbcConjecture.NumberFields.Effective.Homogenization.TemplateWeights
import AbcConjecture.NumberFields.Effective.Homogenization.AdmissibleValues
import AbcConjecture.NumberFields.Effective.Homogenization.PrimePowerRepresentatives
import AbcConjecture.NumberFields.Effective.Scale.SlopeLawsFreeParameter
import AbcConjecture.NumberFields.Effective.Scale.Lemmas
import AbcConjecture.NumberFields.LiouvilleRule.Model

namespace AbcNumberFields.E.Scale
def machineF (a k : ℕ) : ℕ := preFree a (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
def calcQF (k : ℕ) : ℕ := (machineF (5 * k ^ 2) (BlockC.szC k) + 1) * BlockC.szC k
end AbcNumberFields.E.Scale

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights MvPolynomial
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

open EffectiveCorrespondence in
theorem dictionary_of_card_le {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hne : Nonempty ι)
    (hdep : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : WittJets.Scale, s.A ≤ dictionaryNatBound (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ dictionaryNatBound (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (σ : ℝ)
      (E : G.BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      WittJets.Exact ζ (σ ^ 2) → JetTheory.Unif (fun ω α => E α ω) → dictionaryNatBound (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ dictionaryNatBound (a ^ 2) a k * G.relLengthModPrime s ζ E σ ∧ ∀ x x' : WittJets.LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) →
        x'.All (Letter.IsBoundedAdmissibleLetter k) → wordSize₂ x + wordSize₂ x' ≤ k →
        |ValLat.rel (G.evP s ζ E σ y x) (G.evP s ζ E σ y x') - G.relLengthModPrime s ζ E σ * dr p dep (s.N * σ) y x x'| ≤
          1 / k * G.relLengthModPrime s ζ E σ := by
  have hsit : SituationDictionaryExplicit := situationDictionaryExplicit_of volLipE genE countAllE countLowE layerE cntLeE totalE cokerE circleLengthImplication_holds letterTReduction_holds letterCReduction_holds situationReduction_holds
  have hnum : DictionaryNatBoundDominates := dictionaryNatBoundOfConstant_holds dictionaryConstantBound_holds
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hne
    exact le_trans (hdep l).1 (hdep l).2
  haveI : Nonempty (WittJets.WittPolynomials.Var dep) := by
    obtain ⟨l⟩ := hne
    exact ⟨⟨(l, 0), (hdep l).1⟩⟩
  have hb1 : 1 ≤ nb dep := Fintype.card_pos
  have hbk : nb dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittJets.WittPolynomials.Var dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hdep β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc nb dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hord : ∀ β : WittJets.WittPolynomials.Var dep, WittJets.AutomorphicFormDictionary.blockOrder₂ dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hdep β.1.1).2
  obtain ⟨hε0, hε1, hε100, hεC⟩ := dictionaryConstantBound_holds.2 (nb dep) k hk
  obtain ⟨hC0, -⟩ := dictionaryConstantBound_holds.1 (nb dep) hb1
  obtain ⟨-, hN, hAF, hvF, hσF⟩ := hnum (nb dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ aPar (nb dep) n (epsOf (nb dep) k) := (hnum (nb dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hv, par⟩ := explicitParameterExistence_holds (WittJets.WittPolynomials.Var dep) (WittJets.AutomorphicFormDictionary.blockOrder₂ dep) n
    (epsOf (nb dep) k) hε0 hε100 hn1 hord
  have core := dicCoreE G.bridgeG dep n k hne hdep hk (dictionaryConst (nb dep)) (epsOf (nb dep) k) hε0 hC0 (hsit dep) hε1 hε100 hεC
    (aPar (nb dep) n (epsOf (nb dep) k)) (rhoPar (nb dep) n (epsOf (nb dep) k))
    (vPar (nb dep) n (epsOf (nb dep) k)) (sigPar (nb dep) n (epsOf (nb dep) k)) hA hv par
  have hmono : (dictionaryNatBound (nb dep) n k : ℝ) ≤ dictionaryNatBound (a ^ 2) a k := by
    exact_mod_cast dictionaryBoundMonotone_holds _ _ _ _ _ _ hbk hn le_rfl
  refine ⟨⟨aPar (nb dep) n (epsOf (nb dep) k), epsOf (nb dep) k, hA, hε0⟩, hAF.trans hmono, hε1, ?_, ?_, ?_⟩
  · show epsOf (nb dep) k / aPar (nb dep) n (epsOf (nb dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (dictionaryNatBound (a ^ 2) a k : ℝ) * (epsOf (nb dep) k / aPar (nb dep) n (epsOf (nb dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hσF.trans hmono).trans hσ
    obtain ⟨hl, hpairs⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hpairs⟩
    calc (1 : ℝ) ≤ dictionaryNatBound (nb dep) n k * (vPar (nb dep) n (epsOf (nb dep) k) / 2) := hvF
      _ ≤ dictionaryNatBound (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem liftExponent_mono (M : ℕ) {n n' : ℕ} (h : n ≤ n') : ExponentBound₂ M n ≤ ExponentBound₂ M n' := by
  unfold ExponentBound₂ ScaleConstant₂ bW cW mW
  gcongr <;> norm_num

open MachineQ in
theorem preQAt_of_preFree_le (st : Stages) {T : Template} {s : WittJets.Scale} {m a : ℕ} {J : ℝ} (hH : Hyp T s m)
    (hn : T.n ≤ a) (hJ : (preFree a m : ℝ) ≤ J) : PreQAt T s m (preFree a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (order_le_of_hyp hH).2.2.1
  have k1 : 1 ≤ ExponentBound₂ 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold ExponentBound₂; omega)
  have mono : preFree T.n m ≤ preFree a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (liftExponent_mono 2000 hn) 2))
  have hF : WordSlopeLawsAtScale T s m (preFree a m) J := of_preFree_le G.modelExists scalePrerequisites_holds st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) hJ)
  have hIo := RulesAtPrimeProofs.ioLeOf RulesAtPrimeProofs.tightWord
  have hCon := conTOf hIo scaleWordsAdmissible_holds movingWordsAdmissible_holds smallWordsAdmissible_holds wszUp ruleSize RulesAtPrimeProofs.rule_word_bounds
  have hPl := placeL_of hIo hCon smallWordsAdmissible_holds movingWordsAdmissible_holds wszUp ruleSize RulesAtPrimeProofs.rule_word_bounds RulesAtPrimeProofs.eval_up_le_eval_up_K
  have hR : LatticeRuleInequality := lattice_rule_of_slope_laws hPl RulesAtPrimeProofs.tightWord smallWordsAdmissible_holds movingWordsAdmissible_holds wszUp RulesAtPrimeProofs.eval_up_le_eval_M RulesAtPrimeProofs.eval_M_le_corner ruleSize
    RulesAtPrimeProofs.rule_word_bounds RulesAtPrimeProofs.eval_up_le_eval_up_K
  have hRR : ReadRel := RulesAtPrimeProofs.readRelOf wordValueModPrime_eq_eval_up scalePrerequisites_holds.words relClose
  have hJ0 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ
  have hT := hH.wf
  intro M hM hMJ
  obtain ⟨q, hq, hqM, hq2, hqy⟩ := hF M hM hMJ
  have hJpos : 0 < J := scale_parameter_pos q J hq hJ0 hq2
  refine ⟨q, hq, hqM, hq2, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqy y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hpqM, hEx, hU, hmσ, hσp, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hpqM, hEx, hU, hmσ, hσp, fun y' hy' => ?_⟩
  have h0 := rep_origin_eq_zero T _ J q y e p y' hT hV hy'
  have hrd := hRR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdp := place_depth_bound T _ J q y e hT hJpos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hγ0, hγk, hlen, hpl⟩ := RulesAtPrimeProofs.rule_word_bounds T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ∧ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1' := hdp r hr f hf
    have h2' := hpl f hf
    refine ⟨mul_nonneg h1'.1 h2'.1, ?_⟩
    have := mul_le_mul h1'.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0, hC⟩ := place_sum_bound r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2⟩ := hrd r hr
  have ht := transferAdd r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g)
    (fun f => ValLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ValLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' f.P))
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2 hrule
  have he := lengthTransferErrorBound_holds T.k m _ r.γ s.N hk hH.k hH.mN hC0 hC hγ0 hγk
  exact ht.trans (add_le_add le_rfl he)

open MachineQ in
theorem holdsQ_of_card_le (st : Stages) {T : Template} {a : ℕ} (hT : T.IsWellFormedTemplate) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : HoldsQ T (machineF a T.k) (machineF a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have hk4 : T.k + 1 ≤ 20 * T.k ^ 4 := (sizes_before_prime T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hsε, hsN, hsN1, hs⟩ := dictionary_of_card_le T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, hkm, hAm, hmN⟩ := sizes_before_prime T.k (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hsN1
  intro J hJ M hM hMJ
  have hJ1 : ((preFree a (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJ
  have hJ0 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have hMm : AbcNumberFields.lp M ≤ ((2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hJ0)
  obtain ⟨q, hq, hqM, hq2, hy⟩ := preQAt_of_preFree_le st ⟨hT, hτ, hkm, hAm, hsε, hsN, hmN⟩ hn hJ1 M hM hMm
  have hJpos : 0 < J := scale_parameter_pos q J hq hJ0 hq2
  refine ⟨q, hq, hqM, hq2, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hpqM, hEx, hU, hmσ, hσp, hR⟩ := hy y e hV
  obtain ⟨hkN, hN3, hkp, hFσ⟩ :=
    sizes_at_prime T.k (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hsN1 hsN hmσ hσp
  refine ⟨p, hp, s.N * σ, hpqM, hkp, hkN, hN3, fun y' hy' => ?_⟩
  obtain ⟨hl0, hdic⟩ := hs p W ζ σ E y' hEx hU hFσ hσp
  have hRF := hR y' hy'
  have hdp := place_depth_bound T _ J q y e hT hJpos hV
  intro r hr
  obtain ⟨hS, hK, hKsz, hγ0, hγk, hlen, hpl⟩ := RulesAtPrimeProofs.rule_word_bounds T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ∧ AbcNumberFields.lp (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1' := hdp r hr f hf
    have h2' := hpl f hf
    refine ⟨mul_nonneg h1'.1 h2'.1, ?_⟩
    have := mul_le_mul h1'.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0, hC⟩ := place_sum_bound r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have herr := rule_error_bound T.k (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hl0 hC0 hC hγ0 hγk
  have hbaseLengthPos : 0 < G.relLengthModPrime s ζ E σ := by
    by_contra h
    push_neg at h
    have : (EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.relLengthModPrime s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hSsz : wordSize₂ r.S = 1 := rfl
  have ht := RulesAtPrimeProofs.length_dimension_transfer r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ) / J * f.g)
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' f.P))
    (fun f => ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AbcNumberFields.dr p T.dep (s.N * σ) y' r.S f.P)
    (fun f => AbcNumberFields.dr p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValLat.rel (G.evP s ζ E σ y' r.S) (G.evP s ζ E σ y' (r.K T.o)))
    (AbcNumberFields.dr p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relLengthModPrime s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hbaseLengthPos (by positivity) (fun f hf => (hc f hf).1)
    (hdic _ _ hS hK (by rw [hSsz]; omega))
    (fun f hf => ⟨hdic _ _ hS (hpl f hf).2.2.1 (by have := (hpl f hf).2.2.2.1; rw [hSsz]; omega),
      hdic _ _ hS (hpl f hf).2.2.2.2 (by rw [hSsz]; show 1 + 1 ≤ _; omega)⟩)
    (hRF r hr)
  exact ht.trans (add_le_add le_rfl herr)

open BlockC Homog in
theorem calcQWith_calcQF (st : Stages) : CalcQWith calcQF := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hJ hτ hpl hM hMJ
  have hk1 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := templatesWellFormed_of_countExceedsError c11 ι κ φ n s k hι hκ hφ hn hnk hs
  have hszk : 1 ≤ szC k := le_trans hk1 hk.le
  have hJpos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hszk) hJ
  obtain ⟨x, hA, hG, -⟩ := c8f ι φ s k hι hφ hk1 hs g τ γ (fun j f => lp (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJpos.le, by
      rw [div_le_iff₀ hJpos]; linarith [((hpl j hj).1 f).2.2.2]⟩, (hpl j hj).2.2.1, (hpl j hj).2.2.2⟩)
  have hM' : lp M ≤ ((indexedTemplate ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJpos.le)
  have hJ0 : ((machineF (5 * k ^ 2) (indexedTemplate ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hJ
    exact_mod_cast (show machineF (5 * k ^ 2) (szC k) ≤ calcQF k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hszk))
  have card : Fintype.card (TemplateTower ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, hqM, hq2, hall⟩ := holdsQ_of_card_le st (hwf x) (templateWeightLeOne_holds ι κ φ n s k x hk1) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J hJ0 M hM hM'
  refine ⟨q, hq, hqM, hq2, ?_⟩
  intro y e ρ hye hρ hplw
  obtain ⟨p, hp, N, hpqM, hkp, hkN, hN3, hRul⟩ := hall _ _
    (fractionValuesAdmissibleOfFit_holds c8s c11 ι κ φ n s k hι hκ hφ hn hnk hs (machineF (5 * k ^ 2) (szC k)) J pl w g τ γ M q y e ρ x hJ hτ
      (fun j hj => ⟨(hpl j hj).1, (hpl j hj).2.1⟩) hqM hye (fun i => (hρ i).1) hplw hA)
  refine ⟨p, hp, hpqM, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hpqM (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdiv⟩ := reps_of_congr ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hplw hz
  exact lastStageVanishes_holds c1 c1e c1f c2 (stageProductMemOfParts_holds c1f c11 c9c c9d c9y uniformizerPowMem_holds taylorExpansionAtCopy_holds) c10 c11 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (yv (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => lp (fractionPointNumerators (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => lp (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdiv c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1) hkp hkN hN3
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hRul _ hrep) hA

end AbcNumberFields.E.Scale
